#![allow(missing_docs)]

//! Focused tests for the #387 P0/P1 upgrades: duplicate-fold rejection, the
//! strengthened causal-invariant write proof, and the SQL/Rust/TS codegen
//! parity markers (simultaneous snapshots, NULL-safe equality, `Option`
//! wrapping, strict gate helpers, control-char rejection).

#[macro_use]
mod support;

use spawn_dsl::fold::compile_fold_spec;
use spawn_dsl::gate_spec::compile_gate_spec;

/// Synthetic protocol exercising every upgraded codegen path: an
/// `Option<String>` state compared with a concrete string literal, a concrete
/// event string flowing into an `Option<String>` state, an explicit
/// `optional` event field passed through to a nullable state, and an
/// assignment RHS that reads `state.*` (requiring the `prev` snapshot).
const CODEGEN_PARITY_SPEC: &str = r#"
protocol CodegenParity version 1 {
    enum Mode { Auto, Manual }

    event note_added {
        note: String;
        mode: Mode;
        maybe: String optional;
        tags: List<String>;
    }

    event mirror {
        on: Bool;
    }

    state Board {
        label: Option<String> = null;
        mode: Mode = Mode.Auto;
        last_note: Option<String> = null;
        mirrored: Bool = false;
        tag_list: Option<List<String>> = null;
    }

    fold on note_added {
        when state.label == "x";
        set last_note = event.note;
        set mode = event.mode;
        set label = event.maybe;
        set tag_list = event.tags;
    }

    fold on mirror {
        set mirrored = state.mirrored and event.on;
    }
}
"#;

#[test]
fn duplicate_fold_block_for_one_event_is_rejected() {
    let spec = r"
protocol DupFold version 1 {
    enum P { A, B }
    event e1 { x: Int; }
    state S { p: P = P.A; n: Int = 0; }
    fold on e1 { set n = event.x; }
    fold on e1 { set p = P.B; }
}
";
    let err = compile_fold_spec(spec).expect_err("two fold blocks on one event must fail");
    let msg = err.to_string();
    support::assert_contains(&msg, "duplicate `fold on e1`");
}

#[test]
fn dynamic_write_to_guarded_field_is_rejected_conservatively() {
    let spec = r"
protocol DynamicWrite version 1 {
    enum Verdict { Pending, Accepted, Rejected }
    event gated { v: Verdict; }
    event landed { }
    state S { last: Verdict = Verdict.Pending; }
    fold on gated { set last = event.v; }
    fold on landed { set last = Verdict.Accepted; }
    invariant no_phantom_land {
        forbid_unrecorded_transition last == Verdict.Accepted without landed;
    }
}
";
    let err = compile_fold_spec(spec).expect_err("dynamic guarded-field write must fail");
    let msg = err.to_string();
    contains_all!(
        &msg;
        "causal invariant `no_phantom_land` violated", "dynamic or non-disjoint", "fold on gated",
    );
}

#[test]
fn provably_disjoint_constant_writes_pass_the_causal_check() {
    let spec = r"
protocol DisjointPhases version 1 {
    enum Phase { Idle, Working, Stopping, Stopped }
    event start { }
    event request_stop { }
    event confirm { ok: Bool; }
    state S { phase: Phase = Phase.Idle; }
    fold on start { set phase = Phase.Working; }
    fold on request_stop { set phase = Phase.Stopping; }
    fold on confirm {
        when event.ok == true;
        set phase = Phase.Stopped;
    }
    invariant no_phantom_stop {
        forbid_unrecorded_transition phase == Phase.Stopped without confirm;
    }
}
";
    let compiled = compile_fold_spec(spec).expect("disjoint phase constants must be accepted");
    support::assert_contains(&compiled.sql, "is not distinct from");
    support::assert_contains(&compiled.rust, "if *ok {");
}

#[test]
fn equal_enum_constant_write_keeps_the_original_invariant_message() {
    let spec = r"
protocol EnumViolation version 1 {
    enum Phase { Idle, Working, Stopped }
    event gate { }
    event land { }
    state S { phase: Phase = Phase.Idle; }
    fold on gate { set phase = Phase.Stopped; }
    fold on land { set phase = Phase.Stopped; }
    invariant no_phantom {
        forbid_unrecorded_transition phase == Phase.Stopped without land;
    }
}
";
    let err =
        compile_fold_spec(spec).expect_err("equal constant write in a non-required fold must fail");
    let msg = err.to_string();
    support::assert_contains(&msg, "causal invariant `no_phantom` violated");
    // The exact substring asserted by tests/dsl_pipeline.rs for the Bool case.
    support::assert_contains(
        &msg,
        "`fold on gate` transitions `phase` without recording `land`",
    );
}

#[test]
fn rust_codegen_emits_prev_snapshot_and_option_some_wrapping() {
    let compiled = compile_fold_spec(CODEGEN_PARITY_SPEC).expect("parity spec compiles");
    let rust = &compiled.rust;

    // The mirror assignment RHS reads state.*, so the arm snapshots self.
    // R3 F6: the snapshot uses the collision-free `_dsl_prev` name (the
    // allocator avoids every event-field Rust ident).
    contains_all!(&rust; "let _dsl_prev = self.clone();", "self.mirrored = _dsl_prev.mirrored && *on;",);

    // Option<T> state compared with a concrete string literal renders as a
    // pure borrow pair: `label.as_deref() == Some("x")` (no move out of
    // `&mut self`, no `Some("x".to_string())` allocation on the literal side).
    support::assert_contains(rust, "if self.label.as_deref() == Some(\"x\") {");

    // Concrete event string into Option<String> state is wrapped; an explicit
    // optional event field (already Option) is passed through unchanged.
    contains_all!(
        &rust;
        "self.last_note = Some(note.clone());", "self.label.clone_from(maybe);", "self.mode = *mode;",
        "self.tag_list = Some(tags.clone());",
    );

    // The shipped specs keep their historical non-wrapped comparisons.
    let shipped = compile_fold_spec(
        &std::fs::read_to_string(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("specs/folds/session_lifecycle.fold"),
        )
        .expect("read session_lifecycle.fold"),
    )
    .expect("shipped spec compiles");
    support::assert_contains(&shipped.rust, "if self.phase == SessionPhase::Working {");
    support::assert_contains(&shipped.rust, "if *outcome == StopOutcome::Succeeded {");
    support::assert_contains(&shipped.rust, "self.last_stop_outcome = Some(*outcome);");
}

#[test]
fn ts_codegen_emits_optional_fields_validators_and_null_coalescing() {
    let compiled = compile_fold_spec(CODEGEN_PARITY_SPEC).expect("parity spec compiles");
    let ts = &compiled.typescript;

    // Optional keyword field becomes `name?: T | null`.
    support::assert_contains(ts, "maybe?: string | null;");
    // Full per-variant validator with nullable acceptance. R7 P1#2 routes
    // every string leaf through `wireStringOk` (a `typeof === "string"` guard
    // plus NUL / lone-surrogate hygiene) and R7 P1#6 reads wire fields via
    // bracket indexing.
    contains_all!(
        &ts;
        "wireStringOk(rec[\"maybe\"])",
        "(rec[\"maybe\"] === undefined || rec[\"maybe\"] === null || wireStringOk(rec[\"maybe\"]))",
    );
    // Nullable source flowing into nullable state gets `?? null`.
    support::assert_contains(ts, "label: event[\"maybe\"] ?? null,");
    // Enum value-set constant (exported so state-only enums stay used under
    // the web tsconfig `noUnusedLocals`) and includes check.
    contains_all!(
        &ts;
        "export const MODE_VALUES: readonly string[] = [\"auto\", \"manual\"];",
        "MODE_VALUES.includes(rec[\"mode\"])",
    );
    // Boolean check and full List element validation.
    contains_all!(
        &ts;
        "typeof rec[\"on\"] === \"boolean\"", "tags: globalThis.Array<string> }",
        "globalThis.Array.isArray(rec[\"tags\"]) && rec[\"tags\"].every((item) => wireStringOk(item))",
    );
    // List event field into nullable List state passes through (no coalesce:
    // the source is a required array).
    support::assert_contains(ts, "tag_list: event[\"tags\"],");
}

#[test]
fn sql_codegen_emits_idempotent_enum_snapshots_and_null_safe_guards() {
    let compiled = compile_fold_spec(CODEGEN_PARITY_SPEC).expect("parity spec compiles");
    let sql = &compiled.sql;

    // Idempotent enum creation with E-string literals and a collision-free
    // per-body dollar tag (the parity body contains no user dollar literals
    // → the first candidate `$dsl_0$` is selected for every block).
    contains_all!(
        &sql;
        "do $dsl_0$", "create type codegen_parity_mode as enum (E'auto', E'manual')",
        "when duplicate_object then", "$dsl_0$;",
    );
    // Event log table with the prescribed shape.
    contains_all!(
        &sql;
        "create table if not exists codegen_parity_events (", "seq bigserial primary key",
        "payload jsonb not null",
    );
    // All OUT columns initialized from defaults.
    contains_all!(
        &sql;
        "label := (null)::text;", "tag_list := (null)::jsonb;",
        "mode := (E'auto'::codegen_parity_mode)::codegen_parity_mode;",
    );
    // The replay loop row uses the indexed collision-free `_e0` record
    // variable (R4 F5/F6 allocator: never collides with raw state columns).
    contains_all!(
        &sql;
        "    _e0 record;",
        "for _e0 in select e.kind as kind, e.payload as payload from codegen_parity_events as e order by e.seq asc loop",
    );
    // Per-branch whole-state snapshots under deterministic `_p<index>` vars
    // following the state declaration order (label=0, mode=1, last_note=2,
    // mirrored=3, tag_list=4).
    contains_all!(&sql; "_p0 := label;", "_p4 := tag_list;", "_p3 := mirrored;",);
    // NULL-safe guard with E-string literal and snapshot reads in assignment RHS.
    contains_all!(
        &sql;
        "(label is not distinct from E'x')", "mirrored := (_p3 and (_e0.payload ->> E'on')::boolean);",
    );
    // Typed JSONB extraction preserving NULL, raw snake key as E-literal.
    contains_all!(
        &sql;
        "(_e0.payload ->> E'note')::text", "(_e0.payload ->> E'mode')::codegen_parity_mode",
    );
    // List fields stay JSONB via `->` and normalize JSON null to SQL NULL with
    // nullif so list comparisons are NULL-safe.
    support::assert_contains(
        sql,
        "tag_list := nullif((_e0.payload -> E'tags'), E'null'::jsonb);",
    );
    // Single return next and the view.
    contains_all!(&sql; "return next;", "create or replace view codegen_parity_state as",);
}

#[test]
fn gate_check_rejects_control_characters_in_name_and_step_labels() {
    let bad_name = r#"scenario "bad\nname" {
    step "ok" {
        run "true";
        assert_exit 0;
    }
}
"#;
    let err = compile_gate_spec(bad_name).expect_err("newline in scenario name must fail");
    support::assert_contains(
        &err.to_string(),
        "scenario name must not contain newlines or control characters",
    );

    let bad_label = r#"scenario "ok-name" {
    step "bad\tlabel" {
        run "true";
        assert_exit 0;
    }
}
"#;
    let err = compile_gate_spec(bad_label).expect_err("tab in step label must fail");
    contains_all!(&err.to_string(); "step label", "control characters",);
}

#[test]
fn gate_compiler_emits_real_json_metric_and_tick_helpers() {
    let json_gate = r#"
scenario "json-probe" {
    step "json" {
        run "python3" "-c" "print('{}')";
        assert_exit 0;
        assert_json_eq "$.a.b[0].c" "7";
        metric "probe" from_json "$.a.b[0].c";
    }
}
"#;
    let bundle = compile_gate_spec(json_gate).expect("json gate compiles");
    let sh = &bundle.posix_sh;
    contains_all!(&sh; "DSL_JSON_ASSERT_PY=", "DSL_JSON_METRIC_PY=",);
    // Shared strict path grammar + typed equality (NaN rejected, exact types).
    contains_all!(
        &sh;
        "def parse_path(path):", "def typed_eq(a, b):", "parse_constant=reject_constant", "METRIC %s %s=%s",
        "dsl_json_assert '$.a.b[0].c' '7'", "dsl_json_metric 'probe' '$.a.b[0].c'",
    );
    // A python-only gate must not require SPAWN_BIN.
    support::assert_not_contains(sh, "SPAWN_BIN");
    // The IR keeps the statements.
    assert_eq!(bundle.ir.steps.len(), 1);
    assert!(bundle.ir.steps[0].stmts.len() >= 4);

    let tick_gate = r#"
scenario "tick-probe" {
    step "wait" {
        tick_until state="completed" timeout_s=2;
        run "true";
        assert_exit 0;
    }
}
"#;
    let tick = compile_gate_spec(tick_gate).expect("tick gate compiles");
    let tsh = &tick.posix_sh;
    contains_all!(&tsh; "[ -x \"${SPAWN_BIN:-}\" ] || exit 2", "dsl_tick_until()",);
    // Monotonic deadline with per-call clamped subprocess timeouts (the R1
    // Seed timing observation: wall clock, not `date +%s` arithmetic).
    contains_all!(&tsh; "time.monotonic()", "deadline = time.monotonic() + timeout_s", "timed out after",);
    // New 3-arg helper form carries the optional session (empty here).
    support::assert_contains(tsh, "dsl_tick_until 'completed' 2 '' || exit 1");
}

#[test]
fn repo_json_metric_gate_is_present_and_compiles() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(root.join("specs/gates/check-json-metric.gate"))
        .expect("check-json-metric.gate exists");
    let bundle = compile_gate_spec(&src).expect("repo check-json-metric.gate compiles");
    // The metric names/paths are wired through the helper calls (the
    // `METRIC <name> <key>=<value>` line is produced at runtime by Python).
    support::assert_contains(&bundle.posix_sh, "dsl_json_metric 'json_score' '$.score'");
    support::assert_contains(
        &bundle.posix_sh,
        "dsl_json_metric 'json_item_id' '$.items[0].id'",
    );
    support::assert_contains(
        &bundle.posix_sh,
        "dsl_json_assert '$.items[0].name' 'alpha'",
    );
}
