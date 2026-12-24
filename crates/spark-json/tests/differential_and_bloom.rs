use std::fmt::Write as _;
use std::io::Write;
use std::process::{Command, Stdio};
use std::time::Instant;

use spark_json::{
    ErrorKind, ParseOptions, Tape, TapeEntry, Value, parse, parse_value, parse_value_lossless,
};

struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn gen_range(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }
}

fn gen_json_string(rng: &mut Rng, out: &mut String) {
    out.push('"');
    let len = rng.gen_range(12);
    for _ in 0..len {
        match rng.gen_range(16) {
            0 => out.push_str("\\\""),
            1 => out.push_str("\\\\"),
            2 => out.push_str("\\n"),
            3 => out.push_str("\\t"),
            4 => out.push_str("\\u0000"),
            5 => out.push_str("\\u0041"),
            6 => out.push_str("\\u00e9"),
            7 => out.push_str("\\uD83D\\uDE00"),
            8 => out.push_str("café"),
            9 => out.push_str("日本語"),
            10 => out.push('🚀'),
            _ => {
                let ch = (b'a' + (rng.gen_range(26) as u8)) as char;
                out.push(ch);
            }
        }
    }
    out.push('"');
}

fn gen_json_value(rng: &mut Rng, depth: usize, out: &mut String) {
    let choice = if depth >= 4 {
        rng.gen_range(8)
    } else {
        rng.gen_range(12)
    };
    match choice {
        0 => out.push_str("null"),
        1 => out.push_str("true"),
        2 => out.push_str("false"),
        3 => {
            let specials = [
                "0",
                "-0",
                "1",
                "-1",
                "42",
                "-9223372036854775808",
                "9223372036854775807",
                "18446744073709551615",
                "3.141592653589793",
                "-0.000125e+4",
                "1e-10",
            ];
            out.push_str(specials[rng.gen_range(specials.len())]);
        }
        4 => {
            let v = (rng.next_u64() as i64) / 2;
            let _ = write!(out, "{v}");
        }
        5..=7 => gen_json_string(rng, out),
        8..=9 => {
            out.push('[');
            let n = rng.gen_range(5);
            for i in 0..n {
                if i > 0 {
                    out.push(',');
                }
                gen_json_value(rng, depth + 1, out);
            }
            out.push(']');
        }
        _ => {
            out.push('{');
            let n = rng.gen_range(5);
            for i in 0..n {
                if i > 0 {
                    out.push(',');
                }
                // Deterministic unique prefix guarantees valid strict-mode object keys
                let _ = write!(out, "\"k{i}_");
                match rng.gen_range(4) {
                    0 => out.push_str("\\u0061"),
                    1 => out.push('é'),
                    2 => out.push_str("\\uD83D\\uDE00"),
                    _ => out.push('x'),
                }
                out.push_str("\":");
                gen_json_value(rng, depth + 1, out);
            }
            out.push('}');
        }
    }
}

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

#[test]
fn differential_fuzz_500_random_documents_against_python_json_loads() {
    let mut rng = Rng(0x243F_6A88_85A3_08D3);
    let mut batch = String::new();

    for i in 0..500usize {
        let mut doc = String::new();
        gen_json_value(&mut rng, 0, &mut doc);

        let tape = parse(doc.as_bytes())
            .unwrap_or_else(|e| panic!("doc #{i} failed to parse: {e}\ndoc={doc}"));
        let val = tape.root().to_value();
        let mut canon = String::new();
        value_to_canonical_json(&val, &mut canon);
        let _ = writeln!(batch, "{doc}\t{canon}");
    }

    let py = r#"
import json, math, sys

def eq(a, b):
    if type(a) is bool or type(b) is bool:
        return type(a) is type(b) and a == b
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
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
for idx, line in enumerate(sys.stdin):
    doc, canon = line.rstrip("\n").split("\t", 1)
    expected = json.loads(doc)
    got = json.loads(canon)
    if not eq(expected, got):
        print(f"Mismatch #{idx}:\n  doc={doc}\n  expected={expected!r}\n  got={got!r}", file=sys.stderr)
        sys.exit(1)
    checked += 1
print(f"Differential fuzz: {checked} random nested documents matched Python json.loads with 0 mismatches")
"#;

    let mut child = Command::new("python3")
        .arg("-c")
        .arg(py)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn python3");

    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(batch.as_bytes())
        .expect("write batch");

    let out = child.wait_with_output().expect("wait python3");
    eprintln!("{}", String::from_utf8_lossy(&out.stdout));
    assert!(
        out.status.success(),
        "differential fuzz mismatch:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn bloom_filter_large_object_2000_keys_and_escaped_duplicate_rejection() {
    let mut json = String::from("{");
    for i in 0..2000usize {
        if i > 0 {
            json.push(',');
        }
        let _ = write!(json, "\"key_{i:04}\":{i}");
    }
    json.push('}');

    let tape = parse(json.as_bytes()).expect("2000-key unique object must parse");
    let root = tape.root();
    assert_eq!(root.get("key_0000").and_then(|n| n.as_i64()), Some(0));
    assert_eq!(root.get("key_1999").and_then(|n| n.as_i64()), Some(1999));

    // Appending a duplicate of key #0 (escaped via \u006b) must be caught despite full Bloom saturation
    let mut dup_escaped = json[..json.len() - 1].to_owned();
    dup_escaped.push_str(",\"\\u006bey_0000\":9999}");
    let err = parse(dup_escaped.as_bytes()).expect_err("escaped duplicate key must be rejected");
    assert_eq!(err.kind, ErrorKind::DuplicateKey);

    // Appending a literal duplicate of key #1337 must also be caught
    let mut dup_literal = json[..json.len() - 1].to_owned();
    dup_literal.push_str(",\"key_1337\":0}");
    let err = parse(dup_literal.as_bytes()).expect_err("literal duplicate key must be rejected");
    assert_eq!(err.kind, ErrorKind::DuplicateKey);
}

#[test]
fn throughput_smoke_benchmark() {
    let mut payload = String::from("{\"records\":[");
    for i in 0..200usize {
        if i > 0 {
            payload.push(',');
        }
        let _ = write!(
            payload,
            "{{\"id\":{i},\"name\":\"user_{i:04}\",\"active\":{},\"score\":{i}.75,\"tags\":[\"alpha\",\"beta\",\"café\"]}}",
            if i % 2 == 0 { "true" } else { "false" }
        );
    }
    payload.push_str("]}");
    let bytes = payload.as_bytes();

    let mut tape_buf = vec![TapeEntry::default(); bytes.len()];
    let strict = ParseOptions::default();
    let permissive = ParseOptions {
        reject_duplicate_keys: false,
        ..ParseOptions::default()
    };

    let iters = 200usize;
    let t0 = Instant::now();
    for _ in 0..iters {
        let len = Tape::parse_into(bytes, &mut tape_buf, strict).expect("strict parse");
        assert!(len > 1000);
    }
    let dt_strict = t0.elapsed();

    let t1 = Instant::now();
    for _ in 0..iters {
        let len = Tape::parse_into(bytes, &mut tape_buf, permissive).expect("permissive parse");
        assert!(len > 1000);
    }
    let dt_perm = t1.elapsed();

    let total_mib = (bytes.len() * iters) as f64 / (1024.0 * 1024.0);
    eprintln!(
        "Throughput ({} KiB payload x {iters}): strict={:.1} MiB/s, permissive={:.1} MiB/s",
        bytes.len() / 1024,
        total_mib / dt_strict.as_secs_f64(),
        total_mib / dt_perm.as_secs_f64(),
    );
}

#[test]
fn lossless_values_bounded_tape_and_numeric_edge_semantics() {
    // 1. Bounded tape memory budget via parse_with_max_tape
    let input = br#"{"a":[1,2,3],"b":"ok"}"#;
    let err = Tape::parse_with_max_tape(input, ParseOptions::default(), 4)
        .expect_err("must reject when token count exceeds max_tape_entries");
    assert_eq!(err.kind, ErrorKind::TapeFull);

    let err_zero = Tape::parse_with_max_tape(b"1", ParseOptions::default(), 0)
        .expect_err("max_tape_entries=0 must reject non-empty document");
    assert_eq!(err_zero.kind, ErrorKind::TapeFull);

    let err_empty = Tape::parse_with_max_tape(b"   ", ParseOptions::default(), 0)
        .expect_err("whitespace-only with max_tape_entries=0 still reports EmptyInput");
    assert_eq!(err_empty.kind, ErrorKind::EmptyInput);

    let tape = Tape::parse_with_max_tape(input, ParseOptions::default(), 16)
        .expect("sufficient max_tape_entries must succeed");
    assert_eq!(tape.entries().len(), 10);

    // 2. Lossless vs lossy materialization on precision-sensitive numbers
    let nums = br#"{
        "i64_min": -9223372036854775808,
        "u64_max": 18446744073709551615,
        "u64_over": 18446744073709551616,
        "exact_dec": 0.1,
        "tiny_underflow": 1e-400,
        "huge_overflow": 1e500,
        "neg_zero": -0
    }"#;
    let lossy = parse_value(nums).expect("lossy parse_value must succeed");
    assert_eq!(
        lossy.get("u64_over"),
        Some(&Value::Float(18446744073709551616.0))
    );
    assert_eq!(lossy.get("tiny_underflow"), Some(&Value::Float(0.0)));
    assert_eq!(
        lossy.get("huge_overflow"),
        Some(&Value::NumberRaw(String::from("1e500")))
    );

    let lossless = parse_value_lossless(nums).expect("lossless parse must succeed");
    assert_eq!(lossless.get("i64_min"), Some(&Value::Int(i64::MIN)));
    assert_eq!(lossless.get("u64_max"), Some(&Value::Uint(u64::MAX)));
    assert_eq!(
        lossless.get("u64_over"),
        Some(&Value::NumberRaw(String::from("18446744073709551616")))
    );
    assert_eq!(
        lossless.get("exact_dec"),
        Some(&Value::NumberRaw(String::from("0.1")))
    );
    assert_eq!(
        lossless.get("tiny_underflow"),
        Some(&Value::NumberRaw(String::from("1e-400")))
    );
    assert_eq!(
        lossless.get("huge_overflow"),
        Some(&Value::NumberRaw(String::from("1e500")))
    );

    // 3. Explicit `-0` semantics on Node vs Value
    let neg_zero_tape = parse(b"-0").expect("-0 is valid RFC 8259");
    let nz = neg_zero_tape.root();
    assert_eq!(nz.as_i64(), Some(0));
    assert_eq!(nz.as_u64(), None);
    let nz_f = nz.as_f64().expect("-0 parses as finite f64");
    assert_eq!(nz_f, 0.0);
    assert!(nz_f.is_sign_negative());
    assert_eq!(nz.try_to_value().expect("try_to_value").as_u64(), Some(0));

    // 4. Permissive-mode duplicate key `get()` returns first match in document order
    let perm = ParseOptions {
        reject_duplicate_keys: false,
        ..ParseOptions::default()
    };
    let dup_tape = Tape::parse_with_options(br#"{"a": 1, "\u0061": 2}"#, perm)
        .expect("permissive mode accepts duplicates");
    assert_eq!(dup_tape.root().get("a").and_then(|n| n.as_i64()), Some(1));
    assert_eq!(
        dup_tape
            .root()
            .try_to_value()
            .expect("try_to_value")
            .get("a")
            .and_then(Value::as_i64),
        Some(1)
    );
}
