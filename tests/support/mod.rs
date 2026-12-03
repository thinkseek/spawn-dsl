//! Shared assertion and fixture helpers for the integration test crates.

#![allow(dead_code)]
#![allow(unused_macros)]

macro_rules! contains_all {
    ($haystack:expr; $($needles:expr),+ $(,)?) => {{
        let haystack: &str = $haystack;
        $(support::assert_contains(haystack, $needles);)+
    }};
}

macro_rules! not_contains_all {
    ($haystack:expr; $($needles:expr),+ $(,)?) => {{
        let haystack: &str = $haystack;
        $(support::assert_not_contains(haystack, $needles);)+
    }};
}

use serde_json::Value;

/// Assert every field of `expected` recursively. Objects are partial
/// contracts; arrays and scalar values are exact.
#[track_caller]
pub fn assert_contract(actual: &Value, expected: &Value) {
    fn walk(actual: &Value, expected: &Value, path: &str) {
        match expected {
            Value::Object(expected_fields) => {
                let actual_fields = actual
                    .as_object()
                    .unwrap_or_else(|| panic!("{path}: expected object {expected}, got {actual}"));
                for (key, expected_value) in expected_fields {
                    let child_path = format!("{path}.{key}");
                    let actual_value = actual_fields.get(key).unwrap_or_else(|| {
                        panic!("{child_path}: missing field; actual object: {actual}")
                    });
                    walk(actual_value, expected_value, &child_path);
                }
            }
            _ => assert_eq!(actual, expected, "contract mismatch at {path}"),
        }
    }
    walk(actual, expected, "$");
}

pub fn named<'a>(ir: &'a Value, collection: &str, id_field: &str, id: &str) -> &'a Value {
    ir[collection]
        .as_array()
        .and_then(|entries| {
            entries
                .iter()
                .find(|entry| entry.get(id_field).and_then(Value::as_str) == Some(id))
        })
        .unwrap_or_else(|| panic!("missing {collection} entry {id_field}={id}"))
}

pub fn stage<'a>(ir: &'a Value, id: &str) -> &'a Value {
    named(ir, "stages", "id", id)
}

pub fn plugin<'a>(ir: &'a Value, name: &str) -> &'a Value {
    named(ir, "plugins", "name", name)
}

pub fn ids<'a>(ir: &'a Value, collection: &str, id_field: &str) -> Vec<&'a str> {
    ir[collection]
        .as_array()
        .unwrap_or_else(|| panic!("{collection} must be an array"))
        .iter()
        .map(|entry| {
            entry[id_field]
                .as_str()
                .unwrap_or_else(|| panic!("{collection}[].{id_field} must be a string"))
        })
        .collect()
}

#[track_caller]
pub fn assert_contains(haystack: &str, needle: &str) {
    assert!(
        haystack.contains(needle),
        "expected output to contain {needle:?}\n--- actual output ---\n{haystack}"
    );
}

#[track_caller]
pub fn assert_not_contains(haystack: &str, needle: &str) {
    assert!(
        !haystack.contains(needle),
        "expected output not to contain {needle:?}\n--- actual output ---\n{haystack}"
    );
}
