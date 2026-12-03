#![allow(missing_docs)]

#[macro_use]
mod support;

use spawn_dsl::fold::compile_fold_spec;
use spawn_dsl::gate_spec::compile_gate_spec;

#[test]
fn fold_spec_compiles_sql_rust_ts_and_rejects_unrecorded_intent() {
    let spec = r"
protocol TaskLanding version 1 {
    enum Verdict { Pending, Accepted, Rejected }

    event task_gated effect {
        task_id: Int;
        revision: Int;
        verdict: Verdict;
    }

    event task_landed outcome_of(task_gated) {
        task_id: Int;
        main_commit: CommitId;
    }

    state LandingView {
        landed: Bool = false;
        main_commit: Option<CommitId> = null;
        last_verdict: Verdict = Verdict.Pending;
    }

    fold on task_gated {
        set last_verdict = event.verdict;
    }

    fold on task_landed {
        when state.landed == false;
        set landed = true;
        set main_commit = event.main_commit;
    }

    invariant gate_before_land {
        require_outcome task_gated -> task_landed;
    }

    invariant no_phantom_land {
        forbid_unrecorded_transition landed == true without task_landed;
    }
}
";

    let compiled = compile_fold_spec(spec).expect("valid FoldSpec");
    support::assert_contains(&compiled.sql, "create type task_landing_verdict as enum");
    support::assert_contains(
        &compiled.sql,
        "create or replace view task_landing_state as",
    );
    support::assert_contains(&compiled.rust, "pub enum TaskLandingEvent");
    support::assert_contains(
        &compiled.rust,
        "pub fn apply(&mut self, event: &TaskLandingEvent)",
    );
    support::assert_contains(&compiled.typescript, "export type TaskLandingEvent =");
    support::assert_contains(&compiled.typescript, "export function isTaskLandingEvent(");
    support::assert_contains(&compiled.typescript, "export function defaultLandingView(");
    support::assert_contains(
        &compiled.typescript,
        "export function applyTaskLandingEvent(",
    );

    // Buggy FoldSpec: `fold on task_gated` sets `landed = true` before `task_landed`!
    let buggy = spec.replace(
        "set last_verdict = event.verdict;",
        "set last_verdict = event.verdict;\n        set landed = true;",
    );
    let err = compile_fold_spec(&buggy).expect_err("must reject unrecorded transition");
    support::assert_contains(
        &err.to_string(),
        "causal invariant `no_phantom_land` violated",
    );
}

#[test]
fn gate_spec_compiles_to_ir_and_posix_sh_and_checks_semantics() {
    let src = r#"
scenario "check-version" ratchet {
    env SPAWN_LOG = "off";

    step "version output" {
        run "$SPAWN_BIN" "version";
        assert_exit 0;
        assert_stdout_contains "spawn ";
        metric "version_check" from_json "$.elapsed";
    }
}
"#;
    let bundle = compile_gate_spec(src).expect("valid GateSpec");
    assert!(bundle.ir.flags.ratchet);
    assert!(!bundle.ir.flags.task_only);
    assert_eq!(bundle.ir.steps.len(), 1);
    contains_all!(
        &bundle.posix_sh;
        "#!/bin/sh", "# rsi: ratchet", "export SPAWN_LOG='off'", "\"$SPAWN_BIN\" 'version'",
    );
    // R4 F2: `assert_stdout_contains` is a literal full-buffer byte-substring
    // check via `python3 -I` reading the secure mktemp capture files as raw
    // bytes (`needle_bytes in out_bytes`), never `grep -Fq -e` (which treats
    // newlines in the needle as OR patterns and mangles leading-dash / empty /
    // trailing-newline cases) and never command-substitution transport (which
    // strips trailing newlines and caps output at the pipe buffer).
    support::assert_contains(&bundle.posix_sh, "DSL_CONTAINS_PY=");
    support::assert_contains(
        &bundle.posix_sh,
        "needle = os.environ.get(\"DSL_CONTAINS_NEEDLE\", \"\")",
    );
    contains_all!(
        &bundle.posix_sh;
        "if needle_bytes in out_bytes:", "dsl_stdout_contains() {", "dsl_stdout_contains 'spawn '",
    );
    support::assert_not_contains(&bundle.posix_sh, "grep -Fq -e");
    // Every Run redirects into a secure mktemp out/err pair; EXIT/INT/TERM
    // traps remove the files, and the Python helper receives the paths as
    // raw-byte argv (no `$(...)` transport of the captured output).
    contains_all!(
        &bundle.posix_sh;
        "_dsl_out_file=$(mktemp", "_dsl_err_file=$(mktemp", "trap '_dsl_cleanup' EXIT",
    );
    support::assert_contains(&bundle.posix_sh, "trap '_dsl_cleanup; exit 130' INT");
    support::assert_contains(&bundle.posix_sh, "trap '_dsl_cleanup; exit 143' TERM");
    support::assert_contains(
        &bundle.posix_sh,
        "python3 -I -c \"$DSL_CONTAINS_PY\" \"$_dsl_out_file\" \"$_dsl_err_file\"",
    );

    // Conflicting ratchet + task_only must fail static check.
    let conflict = src.replace("ratchet", "ratchet task_only");
    let err = compile_gate_spec(&conflict).expect_err("must reject conflicting flags");
    support::assert_contains(&err.to_string(), "cannot declare both");

    // Missing assertion must fail static check.
    let no_assert = r#"
scenario "empty-asserts" {
    step "only run" {
        run "echo" "hi";
    }
}
"#;
    let err = compile_gate_spec(no_assert).expect_err("must require assertion");
    support::assert_contains(&err.to_string(), "assert_*");
}

#[test]
fn repo_specs_match_generated_artifacts_with_zero_drift() {
    use std::fs;
    use std::path::PathBuf;

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let specs_dir = repo_root.join("specs");
    let fold_dir = specs_dir.join("folds");
    let gen_fold_dir = specs_dir.join("generated/folds");
    let web_fold_dir = std::env::var_os("SPAWN_WEB_GENERATED_DIR").map(PathBuf::from);
    let gate_dir = specs_dir.join("gates");
    let gen_gate_dir = specs_dir.join("generated/gates");

    let mut fold_count = 0usize;
    for entry in fs::read_dir(&fold_dir).expect("read specs/folds") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|s| s.to_str()) != Some("fold") {
            continue;
        }
        fold_count += 1;
        let stem = path.file_stem().and_then(|s| s.to_str()).expect("stem");
        let src = fs::read_to_string(&path).expect("read .fold");
        let compiled = compile_fold_spec(&src).expect("compile .fold");

        let sql = fs::read_to_string(gen_fold_dir.join(format!("{stem}.sql"))).expect("read .sql");
        assert_eq!(sql, compiled.sql, "SQL drift for {stem}.fold");
        let rust = fs::read_to_string(gen_fold_dir.join(format!("{stem}.rs"))).expect("read .rs");
        assert_eq!(rust, compiled.rust, "Rust drift for {stem}.fold");
        let ts = fs::read_to_string(gen_fold_dir.join(format!("{stem}.ts"))).expect("read .ts");
        assert_eq!(ts, compiled.typescript, "TS drift for {stem}.fold");
        if let Some(web_fold_dir) = &web_fold_dir {
            let web_ts = fs::read_to_string(web_fold_dir.join(format!("{stem}.ts")))
                .expect("read optional web .ts");
            assert_eq!(
                web_ts, compiled.typescript,
                "SPAWN_WEB_GENERATED_DIR drift for {stem}.fold"
            );
        }
    }
    assert!(fold_count >= 2, "expected at least 2 .fold specs");

    let mut gate_count = 0usize;
    for entry in fs::read_dir(&gate_dir).expect("read specs/gates") {
        let path = entry.expect("entry").path();
        if path.extension().and_then(|s| s.to_str()) != Some("gate") {
            continue;
        }
        gate_count += 1;
        let stem = path.file_stem().and_then(|s| s.to_str()).expect("stem");
        let src = fs::read_to_string(&path).expect("read .gate");
        let bundle = compile_gate_spec(&src).expect("compile .gate");

        let mut expected_ir = serde_json::to_string_pretty(&bundle.ir).expect("serialize ir");
        expected_ir.push('\n');
        let ir = fs::read_to_string(gen_gate_dir.join(format!("{stem}.ir.json")))
            .expect("read .ir.json");
        assert_eq!(ir, expected_ir, "IR JSON drift for {stem}.gate");

        let sh = fs::read_to_string(gen_gate_dir.join(format!("{stem}.sh"))).expect("read .sh");
        assert_eq!(sh, bundle.posix_sh, "POSIX sh drift for {stem}.gate");
    }
    assert!(gate_count >= 2, "expected at least 2 .gate specs");
}
