use std::fmt::Write as _;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use spark_json::{ParseOptions, Tape, Value, validate, validate_with_options};
use spark_json_sys as sys;

fn write_canonical_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0C' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn value_to_canonical_json(val: &Value, out: &mut String) {
    match val {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Int(i) => {
            let _ = write!(out, "{i}");
        }
        Value::Uint(u) => {
            let _ = write!(out, "{u}");
        }
        Value::Float(f) => {
            let _ = write!(out, "{f:?}");
        }
        Value::NumberRaw(raw) => out.push_str(raw),
        Value::String(s) => write_canonical_str(out, s),
        Value::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                value_to_canonical_json(item, out);
            }
            out.push(']');
        }
        Value::Object(fields) => {
            out.push('{');
            for (idx, (k, v)) in fields.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                write_canonical_str(out, k);
                out.push(':');
                value_to_canonical_json(v, out);
            }
            out.push('}');
        }
    }
}

/// Runs Nicolas Seriot's official `nst/JSONTestSuite` (`test_parsing/*.json`)
/// when `JSON_TEST_SUITE_DIR` points to the cloned corpus, including differential
/// semantic comparison of every `y_*.json` decoded Value against Python `json.loads`.
#[test]
fn nst_json_test_suite_compliance() {
    let Ok(dir) = std::env::var("JSON_TEST_SUITE_DIR") else {
        return;
    };
    let parsing_dir = Path::new(&dir).join("test_parsing");
    let mut entries: Vec<_> = fs::read_dir(&parsing_dir)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", parsing_dir.display()))
        .filter_map(Result::ok)
        .filter(|e| e.path().extension().is_some_and(|ext| ext == "json"))
        .collect();
    entries.sort_by_key(|e| e.file_name());
    assert!(
        entries.len() >= 300,
        "expected >= 300 JSONTestSuite files, found {}",
        entries.len()
    );

    let rfc_permissive = ParseOptions {
        reject_duplicate_keys: false,
        ..ParseOptions::default()
    };

    let mut y_total = 0usize;
    let mut n_total = 0usize;
    let mut i_total = 0usize;
    let mut i_accepted = 0usize;
    let mut i_rejected = 0usize;
    let mut i_report = Vec::new();
    let mut y_failures = Vec::new();
    let mut n_failures = Vec::new();
    let mut strict_dup_rejected = Vec::new();
    let mut diff_payload = String::new();

    for entry in entries {
        let name = entry.file_name().to_string_lossy().into_owned();
        let bytes = fs::read(entry.path()).expect("read test file");

        if name.starts_with("y_") {
            y_total += 1;
            match Tape::parse_with_options(&bytes, rfc_permissive) {
                Ok(tape) => {
                    let val = tape
                        .root()
                        .try_to_value()
                        .unwrap_or_else(|e| panic!("{name}: try_to_value failed: {e}"));
                    let _ = tape
                        .root()
                        .try_to_value_lossless()
                        .unwrap_or_else(|e| panic!("{name}: try_to_value_lossless failed: {e}"));
                    let mut canon = String::new();
                    value_to_canonical_json(&val, &mut canon);
                    let _ = writeln!(diff_payload, "{name}\t{canon}");
                }
                Err(err) => {
                    y_failures.push(format!("{name}: {err}"));
                }
            }
            if let Err(err) = validate(&bytes) {
                assert_eq!(
                    err.kind,
                    spark_json::ErrorKind::DuplicateKey,
                    "unexpected strict rejection on {name}: {err}"
                );
                strict_dup_rejected.push(name);
            }
        } else if name.starts_with("n_") {
            n_total += 1;
            if validate_with_options(&bytes, rfc_permissive).is_ok() {
                n_failures.push(format!("{name} (accepted in permissive mode)"));
            }
            if validate(&bytes).is_ok() {
                n_failures.push(format!("{name} (accepted in strict mode)"));
            }
        } else if name.starts_with("i_") {
            i_total += 1;
            let status = match Tape::parse(&bytes) {
                Ok(tape) => {
                    i_accepted += 1;
                    let _ = tape
                        .root()
                        .try_to_value()
                        .unwrap_or_else(|e| panic!("{name}: try_to_value failed: {e}"));
                    let _ = tape
                        .root()
                        .try_to_value_lossless()
                        .unwrap_or_else(|e| panic!("{name}: try_to_value_lossless failed: {e}"));
                    String::from("ACCEPT")
                }
                Err(e) => {
                    i_rejected += 1;
                    format!("REJECT({:?})", e.kind)
                }
            };
            i_report.push(format!("  {name}: {status}"));
        }
    }

    eprintln!(
        "JSONTestSuite summary: y={y_total} (failures={}), n={n_total} (failures={}), i={i_total} (accept={i_accepted}, reject={i_rejected}), strict_y_dup_rejected={strict_dup_rejected:?}",
        y_failures.len(),
        n_failures.len(),
    );
    eprintln!("i_* breakdown:\n{}", i_report.join("\n"));

    assert_eq!(y_total, 95, "expected 95 y_*.json files");
    assert_eq!(n_total, 188, "expected 188 n_*.json files");
    assert_eq!(i_total, 35, "expected 35 i_*.json files");
    assert_eq!(
        strict_dup_rejected,
        vec![
            String::from("y_object_duplicated_key.json"),
            String::from("y_object_duplicated_key_and_value.json"),
        ],
        "expected exact 2 duplicate-key rejections in strict mode"
    );
    assert_eq!(i_accepted, 10, "expected exact 10 i_*.json accepts");
    assert_eq!(i_rejected, 25, "expected exact 25 i_*.json rejects");

    assert!(
        y_failures.is_empty(),
        "RFC 8259 y_ cases failed:\n{}",
        y_failures.join("\n")
    );
    assert!(
        n_failures.is_empty(),
        "RFC 8259 n_ cases wrongly accepted:\n{}",
        n_failures.join("\n")
    );

    // Differential semantic check against Python's stdlib json.loads on all 95 y_*.json files
    let py_script = r#"
import json, math, os, sys

parsing_dir = sys.argv[1]
mismatches = []

def eq(a, b):
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if math.isinf(a) and math.isinf(b):
            return (a > 0) == (b > 0)
        if isinstance(a, int) and isinstance(b, int):
            return a == b
        return float(a) == float(b) or math.isclose(float(a), float(b), rel_tol=1e-12, abs_tol=0.0)
    if type(a) is not type(b):
        return False
    if isinstance(a, list):
        return len(a) == len(b) and all(eq(x, y) for x, y in zip(a, b))
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(eq(a[k], b[k]) for k in a)
    return a == b

checked = 0
for line in sys.stdin:
    line = line.rstrip("\n")
    if not line:
        continue
    name, spark_json_str = line.split("\t", 1)
    with open(os.path.join(parsing_dir, name), "rb") as f:
        raw = f.read().decode("utf-8")
    expected = json.loads(raw)
    got = json.loads(spark_json_str)
    checked += 1
    if not eq(expected, got):
        mismatches.append(f"{name}:\n  expected={expected!r}\n  got     ={got!r}\n  canon   ={spark_json_str!r}")

print(f"Differential check against Python json.loads: {checked} y_*.json files checked, {len(mismatches)} mismatches")
if mismatches:
    print("\n".join(mismatches), file=sys.stderr)
    sys.exit(1)
"#;

    let mut child = Command::new("python3")
        .arg("-c")
        .arg(py_script)
        .arg(&parsing_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn python3 for differential verification");

    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(diff_payload.as_bytes())
        .expect("write diff payload");

    let output = child.wait_with_output().expect("wait python3");
    eprintln!("{}", String::from_utf8_lossy(&output.stdout));
    assert!(
        output.status.success(),
        "differential mismatch vs Python json.loads:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Directly exercises defensive bounds and edge-case guards in the C ABI shim.
#[test]
fn c_abi_edge_cases_are_safe() {
    let mut out = [0u8; 8];
    // Length = 0 on empty input succeeds with 0 bytes written
    assert_eq!(sys::unescape_raw(b"", 0, 0, &mut out), (sys::STATUS_OK, 0));
    // Start_Pos out of bounds rejected cleanly
    assert_eq!(
        sys::unescape_raw(b"abc", 4, 0, &mut out),
        (sys::ERR_INVALID_ARGS, 0)
    );
    // Length out of bounds rejected cleanly
    assert_eq!(
        sys::unescape_raw(b"abc", 2, 2, &mut out),
        (sys::ERR_INVALID_ARGS, 0)
    );
    // Out_Cap = 0 with non-empty string returns ERR_TAPE_FULL cleanly
    let mut empty_out: [u8; 0] = [];
    assert_eq!(
        sys::unescape_raw(b"a", 0, 1, &mut empty_out),
        (sys::ERR_TAPE_FULL, 0)
    );
    // Integer decoders reject empty, out-of-bounds, and overflow cleanly
    assert_eq!(sys::parse_i64_raw(b"", 0, 0), None);
    assert_eq!(sys::parse_u64_raw(b"", 0, 0), None);
    assert_eq!(sys::parse_i64_raw(b"123", 4, 0), None);
    assert_eq!(sys::parse_i64_raw(b"-9223372036854775809", 0, 20), None);
    assert_eq!(sys::parse_i64_raw(b"9223372036854775808", 0, 19), None);
    assert_eq!(sys::parse_u64_raw(b"18446744073709551616", 0, 20), None);
    assert_eq!(sys::parse_u64_raw(b"-1", 0, 2), None);
    assert_eq!(sys::parse_i64_raw(b"01", 0, 2), None);
    assert_eq!(sys::parse_u64_raw(b"01", 0, 2), None);
}
