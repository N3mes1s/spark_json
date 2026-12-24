use std::borrow::Cow;

use spark_json::{
    ErrorKind, MAX_NESTING_DEPTH, NodeKind, ParseOptions, Tape, TapeEntry, Value, parse,
    parse_value, validate, validate_with_options,
};

#[test]
fn parses_all_json_primitives_and_containers() {
    let input = r#"
    {
        "null_v": null,
        "true_v": true,
        "false_v": false,
        "zero": 0,
        "neg_zero": -0,
        "int_min": -9223372036854775808,
        "int_max": 9223372036854775807,
        "uint_max": 18446744073709551615,
        "float_v": -123.456e+2,
        "plain_str": "hello world",
        "escaped_str": "line1\n\t\"quote\"\\\/\b\f\r\u0041\uD83D\uDE00",
        "utf8_str": "café 日本語 🚀",
        "empty_arr": [],
        "empty_obj": {},
        "nested": [1, [2, {"deep": true}], null]
    }
    "#
    .as_bytes();

    let tape = parse(input).expect("valid strict RFC 8259 JSON must parse");
    let root = tape.root();
    assert_eq!(root.kind(), NodeKind::Object);

    assert!(root.get("null_v").unwrap().is_null());
    assert_eq!(root.get("true_v").unwrap().as_bool(), Some(true));
    assert_eq!(root.get("false_v").unwrap().as_bool(), Some(false));
    assert_eq!(root.get("zero").unwrap().as_i64(), Some(0));
    assert_eq!(root.get("neg_zero").unwrap().as_i64(), Some(0));
    assert_eq!(root.get("int_min").unwrap().as_i64(), Some(i64::MIN));
    assert_eq!(root.get("int_max").unwrap().as_i64(), Some(i64::MAX));
    assert_eq!(root.get("uint_max").unwrap().as_i64(), None);
    assert_eq!(root.get("uint_max").unwrap().as_u64(), Some(u64::MAX));
    assert_eq!(root.get("float_v").unwrap().as_i64(), None);
    assert!((root.get("float_v").unwrap().as_f64().unwrap() - (-12345.6)).abs() < 1e-9);

    // Unescaped string must borrow zero-copy from input
    let plain = root.get("plain_str").unwrap().as_str().unwrap();
    assert!(matches!(plain, Cow::Borrowed("hello world")));

    // Escaped string decoded by proved SPARK unescaper
    let escaped = root.get("escaped_str").unwrap().as_str().unwrap();
    assert_eq!(escaped, "line1\n\t\"quote\"\\/\x08\x0C\rA😀");

    // Multi-byte UTF-8 unescaped borrows zero-copy
    let utf8 = root.get("utf8_str").unwrap().as_str().unwrap();
    assert!(matches!(utf8, Cow::Borrowed("café 日本語 🚀")));

    // Nested traversal + raw_json subtree span
    let nested = root.get("nested").unwrap();
    assert_eq!(nested.raw_json(), Some(r#"[1, [2, {"deep": true}], null]"#));
    assert_eq!(nested.index(0).unwrap().as_i64(), Some(1));
    let inner = nested.index(1).unwrap();
    assert_eq!(inner.index(0).unwrap().as_i64(), Some(2));
    assert_eq!(
        inner.index(1).unwrap().get("deep").unwrap().as_bool(),
        Some(true)
    );
    assert!(nested.index(2).unwrap().is_null());
    assert!(nested.index(3).is_none());

    // Owned Value materialization
    let val = parse_value(input).unwrap();
    assert_eq!(val.get("int_min").and_then(Value::as_i64), Some(i64::MIN));
    assert_eq!(val.get("uint_max").and_then(Value::as_u64), Some(u64::MAX));
    assert_eq!(
        val.get("utf8_str").and_then(Value::as_str),
        Some("café 日本語 🚀")
    );
}

#[test]
fn rejects_duplicate_keys_including_escaped_equivalents() {
    let cases: &[&[u8]] = &[
        br#"{"admin": false, "admin": true}"#,
        br#"{"a": 1, "\u0061": 2}"#,
        br#"{"\u0061": 1, "a": 2}"#,
        br#"{"\n": 1, "\u000a": 2}"#,
        "{\"😀\": 1, \"\\uD83D\\uDE00\": 2}".as_bytes(),
        br#"{"outer": {"x": 1, "y": 2, "x": 3}}"#,
        br#"{"": 1, "": 2}"#,
    ];

    for case in cases {
        let err = parse(case).expect_err("duplicate key must be rejected");
        assert_eq!(
            err.kind,
            ErrorKind::DuplicateKey,
            "input: {}",
            String::from_utf8_lossy(case)
        );
    }

    // Same key in separate / nested objects is completely valid
    validate(br#"{"a": {"a": 1}, "b": {"a": 2}}"#).unwrap();

    // Opting out of duplicate-key rejection works when explicitly configured
    let permissive = ParseOptions {
        reject_duplicate_keys: false,
        ..ParseOptions::default()
    };
    validate_with_options(br#"{"a": 1, "\u0061": 2}"#, permissive).unwrap();
}

#[test]
fn enforces_strict_surrogate_pair_rules() {
    // Valid surrogate pairs
    let v = parse_value(br#""\uD83D\uDE00\uD834\uDD1E\uDBFF\uDFFF\uD800\uDC00""#).unwrap();
    assert_eq!(v.as_str(), Some("😀𝄞\u{10FFFF}\u{10000}"));

    // Invalid lone / mismatched / reversed surrogates
    let bad: &[&[u8]] = &[
        br#""\uD800""#,
        br#""\uDBFF""#,
        br#""\uDC00""#,
        br#""\uDFFF""#,
        br#""\uDC00\uD800""#,
        br#""\uD800\u0041""#,
        br#""\uD800a""#,
        br#""\uD800\n""#,
        br#""\uD800\uD800""#,
        br#""\uD800\u""#,
        br#""\uD800\uDC0""#,
    ];
    for case in bad {
        let err = validate(case).expect_err("invalid surrogate must fail");
        assert_eq!(
            err.kind,
            ErrorKind::InvalidSurrogate,
            "input: {}",
            String::from_utf8_lossy(case)
        );
    }
}

#[test]
fn enforces_strict_rfc3629_utf8() {
    let bad_utf8: &[&[u8]] = &[
        // Overlong encodings
        b"\"\xC0\xAF\"",
        b"\"\xC1\xBF\"",
        b"\"\xE0\x80\xAF\"",
        b"\"\xE0\x9F\xBF\"",
        b"\"\xF0\x80\x80\xAF\"",
        b"\"\xF0\x8F\xBF\xBF\"",
        // UTF-8 encoded UTF-16 surrogates (U+D800..U+DFFF)
        b"\"\xED\xA0\x80\"",
        b"\"\xED\xBF\xBF\"",
        // Code point > U+10FFFF
        b"\"\xF4\x90\x80\x80\"",
        b"\"\xF5\x80\x80\x80\"",
        // Lone continuation & invalid lead bytes
        b"\"\x80\"",
        b"\"\xBF\"",
        b"\"\xFE\"",
        b"\"\xFF\"",
        // Truncated multi-byte sequences before closing quote
        b"\"\xC2\"",
        b"\"\xE2\x82\"",
        b"\"\xF0\x9F\x98\"",
    ];

    for case in bad_utf8 {
        let err = validate(case).expect_err("invalid UTF-8 must fail");
        assert_eq!(err.kind, ErrorKind::InvalidUtf8, "bytes: {case:02X?}");
    }

    // Valid UTF-8 boundary code points: U+007F, U+0080, U+07FF, U+0800, U+D7FF, U+E000, U+FFFF, U+10000, U+10FFFF
    let boundary =
        "\"\u{007F}\u{0080}\u{07FF}\u{0800}\u{D7FF}\u{E000}\u{FFFF}\u{10000}\u{10FFFF}\"";
    let val = parse_value(boundary.as_bytes()).unwrap();
    assert_eq!(
        val.as_str(),
        Some("\u{007F}\u{0080}\u{07FF}\u{0800}\u{D7FF}\u{E000}\u{FFFF}\u{10000}\u{10FFFF}")
    );
}

#[test]
fn enforces_strict_rfc8259_numbers() {
    let good: &[&[u8]] = &[
        b"0",
        b"-0",
        b"1",
        b"-1",
        b"1234567890",
        b"0.0",
        b"-0.0",
        b"0.123456789",
        b"1e0",
        b"1E0",
        b"1e+0",
        b"1e-0",
        b"1.0e10",
        b"-1.23E-45",
        b"1e500",
    ];
    for case in good {
        validate(case).unwrap_or_else(|e| {
            panic!(
                "expected valid number {}, got {e}",
                String::from_utf8_lossy(case)
            )
        });
    }

    // Overflowing float returns None for as_f64() (no silent Infinity) and preserves raw text in Value
    let huge = parse(b"1e500").unwrap();
    assert_eq!(huge.root().as_f64(), None);
    assert_eq!(huge.root().to_value(), Value::NumberRaw("1e500".into()));

    let bad: &[&[u8]] = &[
        b"00",
        b"01",
        b"-01",
        b"+1",
        b".5",
        b"-.5",
        b"1.",
        b"1.e5",
        b"1e",
        b"1E",
        b"1e+",
        b"1e-",
        b"-",
        b"--1",
        b"1.2.3",
        b"1e2e3",
        b"NaN",
        b"Infinity",
        b"-Infinity",
        b"0x10",
        b"1_000",
    ];
    for case in bad {
        assert!(
            validate(case).is_err(),
            "expected invalid number to fail: {}",
            String::from_utf8_lossy(case)
        );
    }
}

#[test]
fn enforces_strict_strings_escapes_and_control_chars() {
    // Every unescaped control byte 0x00..=0x1F must be rejected inside strings
    for b in 0x00u8..=0x1Fu8 {
        let input = [b'"', b, b'"'];
        let err = validate(&input).expect_err("unescaped control char must fail");
        assert_eq!(err.kind, ErrorKind::InvalidString, "control byte 0x{b:02X}");
    }

    // Escaped NUL \u0000 is valid JSON!
    let nul = parse_value(br#""\u0000""#).unwrap();
    assert_eq!(nul.as_str(), Some("\0"));

    let bad_escapes: &[&[u8]] = &[
        br#""\a""#,
        br#""\x41""#,
        br#""\'""#,
        br#""\0""#,
        br#""\u""#,
        br#""\u123""#,
        br#""\u123G""#,
        br#""\"#,
        br#""unterminated"#,
    ];
    for case in bad_escapes {
        assert!(
            validate(case).is_err(),
            "expected invalid string/escape to fail: {}",
            String::from_utf8_lossy(case)
        );
    }
}

#[test]
fn enforces_strict_syntax_whitespace_and_bom_rejection() {
    // Valid whitespace: space, tab, LF, CR
    validate(b" \t\r\n{\t\r\n \"k\" \t:\r\n [ 1 , 2 ] }\r\n\t ").unwrap();

    // Reject empty / whitespace-only
    assert_eq!(validate(b"").unwrap_err().kind, ErrorKind::EmptyInput);
    assert_eq!(
        validate(b"   \t\r\n  ").unwrap_err().kind,
        ErrorKind::EmptyInput
    );

    // Reject UTF-8 BOM
    assert_eq!(
        validate(b"\xEF\xBB\xBF{}").unwrap_err().kind,
        ErrorKind::UnexpectedByte
    );

    // Reject non-RFC8259 whitespace (form feed, vertical tab, NBSP)
    assert!(validate(b"\x0C{}").is_err());
    assert!(validate(b"\x0B{}").is_err());
    assert!(validate("\u{00A0}{}".as_bytes()).is_err());

    let bad_syntax: &[&[u8]] = &[
        b"[1,]",
        b"[,1]",
        b"[,]",
        b"[1,,2]",
        br#"{"a":1,}"#,
        br#"{,"a":1}"#,
        br#"{"a" 1}"#,
        br#"{"a"::1}"#,
        br#"{1: 2}"#,
        br#"{a: 1}"#,
        br#"{"a": 1]"#,
        b"[1}",
        b"[1, 2",
        br#"{"a": 1"#,
        b"[]]",
        b"{}}",
        b"{} []",
        b"true false",
        b"123abc",
        b"true1",
        b"nul",
        b"nullx",
        b"/* comment */ {}",
        b"// comment\n{}",
        b"'single'",
    ];
    for case in bad_syntax {
        assert!(
            validate(case).is_err(),
            "expected syntax error for: {}",
            String::from_utf8_lossy(case)
        );
    }
}

#[test]
fn enforces_nesting_depth_limits_without_recursion() {
    let at_limit = format!(
        "{}{}",
        "[".repeat(MAX_NESTING_DEPTH as usize),
        "]".repeat(MAX_NESTING_DEPTH as usize)
    );
    validate(at_limit.as_bytes()).expect("exact MAX_NESTING_DEPTH must succeed");

    let over_limit = format!(
        "{}{}",
        "[".repeat(MAX_NESTING_DEPTH as usize + 1),
        "]".repeat(MAX_NESTING_DEPTH as usize + 1)
    );
    assert_eq!(
        validate(over_limit.as_bytes()).unwrap_err().kind,
        ErrorKind::MaxDepthExceeded
    );

    // Custom depth limit = 0 allows primitives, rejects containers
    let depth0 = ParseOptions {
        max_depth: 0,
        ..ParseOptions::default()
    };
    validate_with_options(b"42", depth0).unwrap();
    assert_eq!(
        validate_with_options(b"[]", depth0).unwrap_err().kind,
        ErrorKind::MaxDepthExceeded
    );

    // Invalid depth > MAX_NESTING_DEPTH rejected cleanly
    let invalid_depth = ParseOptions {
        max_depth: MAX_NESTING_DEPTH + 1,
        ..ParseOptions::default()
    };
    assert_eq!(
        validate_with_options(b"null", invalid_depth)
            .unwrap_err()
            .kind,
        ErrorKind::InvalidArgs
    );
}

#[test]
fn zero_allocation_parse_into_and_tape_full_handling() {
    let input = br#"{"a":[1,2,3],"b":true}"#;
    let mut small = [TapeEntry::default(); 4];
    assert_eq!(
        Tape::parse_into(input, &mut small, ParseOptions::default())
            .unwrap_err()
            .kind,
        ErrorKind::TapeFull
    );

    let mut exact = [TapeEntry::default(); 16];
    let len = Tape::parse_into(input, &mut exact, ParseOptions::default()).unwrap();
    // { "a" [ 1 2 3 ] "b" true } => 10 tape entries
    assert_eq!(len, 10);

    // Tape cap 0 on whitespace-only still reports EmptyInput, on "1" reports TapeFull
    let mut empty_buf: [TapeEntry; 0] = [];
    assert_eq!(
        Tape::parse_into(b"   ", &mut empty_buf, ParseOptions::default())
            .unwrap_err()
            .kind,
        ErrorKind::EmptyInput
    );
    assert_eq!(
        Tape::parse_into(b"1", &mut empty_buf, ParseOptions::default())
            .unwrap_err()
            .kind,
        ErrorKind::TapeFull
    );
}

#[test]
fn deterministic_adversarial_fuzz_never_panics_and_preserves_invariants() {
    // Xorshift64 deterministic PRNG to hammer parser with 10,000 mutated inputs
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next_u8 = || -> u8 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state & 0xFF) as u8
    };

    let alphabet: &[u8] =
        b"{}[],:\"\\u0123456789abcdefABCDEF-+eE.truefalsn \t\r\n\x00\x1F\x7F\x80\xC0\xED\xF4\xFF";
    let mut buf = Vec::with_capacity(128);

    for trial in 0..10_000usize {
        buf.clear();
        let len = (next_u8() as usize) % 64;
        for _ in 0..len {
            let b = if trial % 3 == 0 {
                next_u8()
            } else {
                alphabet[(next_u8() as usize) % alphabet.len()]
            };
            buf.push(b);
        }

        if let Ok(tape) = parse(&buf) {
            assert_tape_invariants(&buf, &tape);
        }
    }
}

fn token_first_byte(entry: TapeEntry) -> usize {
    if entry.kind == spark_json_sys::TOK_STRING || entry.kind == spark_json_sys::TOK_KEY {
        (entry.start_pos as usize) - 1
    } else {
        entry.start_pos as usize
    }
}

fn token_gap_start(entry: TapeEntry) -> usize {
    match entry.kind {
        spark_json_sys::TOK_ARRAY_START | spark_json_sys::TOK_OBJECT_START => {
            (entry.start_pos as usize) + 1
        }
        spark_json_sys::TOK_STRING | spark_json_sys::TOK_KEY => {
            (entry.start_pos as usize) + (entry.length as usize) + 1
        }
        _ => (entry.start_pos as usize) + (entry.length as usize),
    }
}

fn assert_tape_invariants(input: &[u8], tape: &Tape<'_>) {
    let entries = tape.entries();
    assert!(!entries.is_empty());
    assert!(tape.parsed_end() <= input.len());
    for (idx, entry) in entries.iter().enumerate() {
        assert_eq!(entry.reserved, 0, "reserved must be 0 at idx {idx}");
        if idx + 1 < entries.len() {
            let gap_start = token_gap_start(*entry);
            let next_start = token_first_byte(entries[idx + 1]);
            assert!(
                gap_start <= next_start,
                "overlapping tokens at idx {idx}: gap_start={gap_start} > next_start={next_start}"
            );
        }
        match entry.kind {
            spark_json_sys::TOK_ARRAY_START => {
                let end = entry.link as usize;
                assert!(end > idx && end < entries.len());
                assert_eq!(entries[end].kind, spark_json_sys::TOK_ARRAY_END);
                assert_eq!(entries[end].link as usize, idx);
            }
            spark_json_sys::TOK_OBJECT_START => {
                let end = entry.link as usize;
                assert!(end > idx && end < entries.len());
                assert_eq!(entries[end].kind, spark_json_sys::TOK_OBJECT_END);
                assert_eq!(entries[end].link as usize, idx);
            }
            spark_json_sys::TOK_NULL
            | spark_json_sys::TOK_FALSE
            | spark_json_sys::TOK_TRUE
            | spark_json_sys::TOK_NUMBER
            | spark_json_sys::TOK_STRING => {
                assert_eq!(entry.link, spark_json_sys::NO_LINK);
            }
            _ => {}
        }
    }
    tape.root()
        .try_to_value()
        .expect("verified tape must materialize via try_to_value");
    tape.root()
        .try_to_value_lossless()
        .expect("verified tape must materialize via try_to_value_lossless");
}

#[test]
fn structured_valid_json_mutation_fuzzer_preserves_all_tape_invariants() {
    let seeds: &[&[u8]] = &[
        br#"{"a":1,"b":[true,false,null,"hi\n\u0041\uD83D\uDE00"],"c":{"nested":-12.34e+5}}"#,
        br#"[[],[{}],{"k1":"","k2":0,"k3":-0,"k4":18446744073709551615}]"#,
        "{\"café\":\"日本語🚀\",\"\\u0078\":[1,2,3,4,5]}".as_bytes(),
    ];

    let mut state = 0xD1B5_4A32_D192_ED03u64;
    let mut next_usize = |bound: usize| -> usize {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state as usize) % bound
    };

    let splice_bytes: &[u8] = b"{}[],:\"\\u0123456789-eE. \t\r\n\x00\x80\xED\xFF";
    let mut accepted = 0usize;
    let mut rejected = 0usize;

    for trial in 0..5_000usize {
        let mut buf = seeds[trial % seeds.len()].to_vec();
        let mutations = 1 + next_usize(3);
        for _ in 0..mutations {
            if buf.is_empty() {
                break;
            }
            match next_usize(4) {
                0 => {
                    // Single byte replacement
                    let pos = next_usize(buf.len());
                    buf[pos] = splice_bytes[next_usize(splice_bytes.len())];
                }
                1 => {
                    // Single byte deletion (e.g., removing comma, colon, quote, or bracket)
                    let pos = next_usize(buf.len());
                    buf.remove(pos);
                }
                2 => {
                    // Single byte insertion
                    let pos = next_usize(buf.len() + 1);
                    let b = splice_bytes[next_usize(splice_bytes.len())];
                    buf.insert(pos, b);
                }
                _ => {
                    // Prefix truncation
                    let new_len = next_usize(buf.len());
                    buf.truncate(new_len);
                }
            }
        }

        match parse(&buf) {
            Ok(tape) => {
                accepted += 1;
                assert_tape_invariants(&buf, &tape);
            }
            Err(_) => {
                rejected += 1;
            }
        }
    }

    assert!(
        accepted > 100,
        "expected substantial accepted mutations, got {accepted}"
    );
    assert!(
        rejected > 1000,
        "expected substantial rejected mutations, got {rejected}"
    );
}
