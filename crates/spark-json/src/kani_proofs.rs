//! Formal Kani proof harnesses for `error`, `tape`, `value`, and top-level `lib` APIs.
//!
//! Node traversal, string decoding, and DOM materialization harnesses live in
//! [`crate::kani_node_proofs`].

use spark_json_sys as sys;

use crate::error::{ErrorKind, ParseError};
use crate::tape::{ParseOptions, Tape, initial_tape_capacity, next_tape_capacity};
use crate::value::Value;
use crate::{parse, parse_value_lossless, validate, validate_with_options};

#[kani::proof]
fn verify_error_kind_from_status_exhaustive() {
    let code: u32 = kani::any();
    let kind = ErrorKind::from_status(code);
    match code {
        sys::ERR_EMPTY_INPUT => assert_eq!(kind, ErrorKind::EmptyInput),
        sys::ERR_TRAILING_DATA => assert_eq!(kind, ErrorKind::TrailingData),
        sys::ERR_UNEXPECTED_BYTE => assert_eq!(kind, ErrorKind::UnexpectedByte),
        sys::ERR_UNEXPECTED_EOF => assert_eq!(kind, ErrorKind::UnexpectedEof),
        sys::ERR_INVALID_LITERAL => assert_eq!(kind, ErrorKind::InvalidLiteral),
        sys::ERR_INVALID_NUMBER => assert_eq!(kind, ErrorKind::InvalidNumber),
        sys::ERR_INVALID_STRING => assert_eq!(kind, ErrorKind::InvalidString),
        sys::ERR_INVALID_ESCAPE => assert_eq!(kind, ErrorKind::InvalidEscape),
        sys::ERR_INVALID_SURROGATE => assert_eq!(kind, ErrorKind::InvalidSurrogate),
        sys::ERR_INVALID_UTF8 => assert_eq!(kind, ErrorKind::InvalidUtf8),
        sys::ERR_MAX_DEPTH_EXCEEDED => assert_eq!(kind, ErrorKind::MaxDepthExceeded),
        sys::ERR_TAPE_FULL => assert_eq!(kind, ErrorKind::TapeFull),
        sys::ERR_DUPLICATE_KEY => assert_eq!(kind, ErrorKind::DuplicateKey),
        sys::ERR_EXPECTED_COLON => assert_eq!(kind, ErrorKind::ExpectedColon),
        sys::ERR_EXPECTED_COMMA_OR_END => assert_eq!(kind, ErrorKind::ExpectedCommaOrEnd),
        sys::ERR_EXPECTED_KEY => assert_eq!(kind, ErrorKind::ExpectedKey),
        _ => assert_eq!(kind, ErrorKind::InvalidArgs),
    }

    let err = ParseError::new(kind, kani::any());
    assert_eq!(err.kind, kind);
}

#[kani::proof]
fn verify_parse_options_flags() {
    let reject_duplicate_keys: bool = kani::any();
    let max_depth: u32 = kani::any();
    let opts = ParseOptions {
        reject_duplicate_keys,
        max_depth,
    };
    let expected = if reject_duplicate_keys {
        sys::C_FLAG_REJECT_DUPLICATE_KEYS
    } else {
        0
    };
    assert_eq!(opts.flags(), expected);

    let def = ParseOptions::default();
    assert!(def.reject_duplicate_keys);
    assert_eq!(def.max_depth, sys::MAX_NESTING_DEPTH);
}

#[kani::proof]
#[kani::unwind(20)]
fn verify_tape_retry_capacity_schedule_terminates() {
    let input_len: usize = kani::any();
    kani::assume(input_len <= sys::MAX_INPUT_SIZE as usize);
    let max_tape_entries: usize = kani::any();

    let (mut cap, max_allowed) = initial_tape_capacity(input_len, max_tape_entries);
    assert!(cap <= max_allowed);
    assert!(max_allowed <= sys::MAX_TAPE_SIZE as usize);
    assert!(max_allowed <= max_tape_entries);
    if max_allowed > 0 {
        assert!(cap >= 1);
    }

    let mut steps = 0u32;
    while cap < max_allowed {
        let next = next_tape_capacity(cap, max_allowed);
        assert!(next > cap);
        assert!(next <= max_allowed);
        cap = next;
        steps += 1;
    }
    assert_eq!(cap, max_allowed);
    // 4096 * 2^17 = 536_870_912 > MAX_TAPE_SIZE = 536_870_911.
    assert!(steps <= 17);
}

#[kani::proof]
#[kani::unwind(10)]
fn verify_tape_parse_into_and_validate() {
    let input_buf: [u8; 4] = kani::any();
    let input_len: usize = kani::any();
    kani::assume(input_len <= input_buf.len());

    let mut tape_buf: [sys::TapeEntry; 5] = [sys::TapeEntry::default(); 5];
    let tape_cap: usize = kani::any();
    kani::assume(tape_cap <= tape_buf.len());

    let opts = ParseOptions {
        reject_duplicate_keys: kani::any(),
        max_depth: kani::any(),
    };

    match Tape::parse_into(&input_buf[..input_len], &mut tape_buf[..tape_cap], opts) {
        Ok(n) => {
            assert!(n >= 1);
            assert!(n <= tape_cap);
        }
        Err(e) => {
            assert!(e.offset <= input_len);
        }
    }
}

#[kani::proof]
#[kani::unwind(6)]
fn verify_tape_parse_with_max_tape_termination_and_bounds() {
    let input_buf: [u8; 3] = kani::any();
    let input: &[u8] = match kani::any::<u8>() & 3 {
        0 => &input_buf[..0],
        1 => &input_buf[..1],
        2 => &input_buf[..2],
        _ => &input_buf[..3],
    };
    let max_tape_entries: usize = match kani::any::<u8>() % 5 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 3,
        _ => 4,
    };
    let opts = ParseOptions {
        reject_duplicate_keys: kani::any(),
        max_depth: kani::any(),
    };

    match Tape::parse_with_max_tape(input, opts, max_tape_entries) {
        Ok(tape) => {
            assert!(!tape.entries().is_empty());
            assert!(tape.entries().len() <= max_tape_entries);
            assert!(tape.parsed_end() <= input.len());
            let _root = tape.root();
        }
        Err(e) => {
            assert!(e.offset <= input.len());
        }
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn verify_top_level_parse() {
    let input_buf: [u8; 2] = kani::any();
    let input: &[u8] = match kani::any::<u8>() % 3 {
        0 => &input_buf[..0],
        1 => &input_buf[..1],
        _ => &input_buf[..2],
    };
    if let Ok(tape) = parse(input) {
        assert!(!tape.entries().is_empty());
        assert!(tape.parsed_end() <= input.len());
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn verify_top_level_validate() {
    let input_buf: [u8; 2] = kani::any();
    let input: &[u8] = match kani::any::<u8>() % 3 {
        0 => &input_buf[..0],
        1 => &input_buf[..1],
        _ => &input_buf[..2],
    };
    let _ = validate(input);
}

#[kani::proof]
#[kani::unwind(5)]
fn verify_top_level_validate_with_options() {
    let input_buf: [u8; 2] = kani::any();
    let input: &[u8] = match kani::any::<u8>() % 3 {
        0 => &input_buf[..0],
        1 => &input_buf[..1],
        _ => &input_buf[..2],
    };
    let _ = validate_with_options(
        input,
        ParseOptions {
            reject_duplicate_keys: kani::any(),
            max_depth: kani::any(),
        },
    );
}

#[kani::proof]
#[kani::unwind(2)]
#[kani::stub(Tape::parse, Tape::stub_parse_verified)]
#[kani::stub(
    crate::node::Node::try_to_value_lossless,
    crate::node::Node::stub_try_to_value_lossless
)]
fn verify_parse_value_lossless_top_level() {
    let input_buf: [u8; 2] = kani::any();
    let input: &[u8] = match kani::any::<u8>() % 3 {
        0 => &input_buf[..0],
        1 => &input_buf[..1],
        _ => &input_buf[..2],
    };
    match parse_value_lossless(input) {
        Ok(Value::Null | Value::Bool(_) | Value::Int(_) | Value::Uint(_)) | Err(_) => {}
        Ok(Value::NumberRaw(s) | Value::String(s)) => drop(s),
        Ok(other) => {
            kani::assert(false, "parse_value_lossless returned unexpected variant");
            core::mem::forget(other);
        }
    }
}

#[kani::proof]
#[kani::unwind(2)]
fn verify_value_scalar_accessors_exact_semantics() {
    let i: i64 = kani::any();
    let vi = Value::Int(i);
    assert_eq!(vi.as_i64(), Some(i));
    if i >= 0 {
        assert_eq!(vi.as_u64(), Some(i as u64));
    } else {
        assert_eq!(vi.as_u64(), None);
    }
    assert_eq!(vi.as_bool(), None);
    assert_eq!(vi.as_str(), None);
    assert_eq!(vi.get("k"), None);

    let u: u64 = kani::any();
    let vu = Value::Uint(u);
    assert_eq!(vu.as_u64(), Some(u));
    assert_eq!(vu.as_i64(), None);

    let b: bool = kani::any();
    let vb = Value::Bool(b);
    assert_eq!(vb.as_bool(), Some(b));
    assert_eq!(Value::Null.as_bool(), None);
}

#[kani::proof]
#[kani::unwind(3)]
fn verify_value_object_get_first_key_semantics() {
    let b: bool = kani::any();
    let obj = Value::Object(vec![
        ("a".to_owned(), Value::Int(1)),
        ("a".to_owned(), Value::Bool(b)),
    ]);
    assert_eq!(obj.get("a"), Some(&Value::Int(1)));
    assert_eq!(obj.get("c"), None);
}
