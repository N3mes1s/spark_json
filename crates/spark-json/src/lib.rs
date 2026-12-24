//! Safe Rust interface to the formally verified SPARK 2022 RFC 8259 JSON parser.
//!
//! All parsing, UTF-8 validation, escape/surrogate decoding, duplicate-key rejection,
//! and exact 64-bit integer parsing execute inside `SPARK_Mode => On` units proved by
//! `gnatprove` with zero unproven checks.
//!
//! # Strict RFC 8259 Profile
//!
//! By default (`ParseOptions::default()`), this crate enforces:
//! - Strict RFC 3629 UTF-8 (no overlongs, no UTF-8 encoded surrogates, no code points `> U+10FFFF`).
//! - No unpaired UTF-16 `\uD800`–`\uDFFF` surrogate escapes.
//! - No UTF-8 BOM, no comments, no trailing commas, and strict RFC 8259 whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`).
//! - Unique object keys under decoded Unicode scalar equality (accelerated by a proved zero-false-negative
//!   128-bit Bloom filter; worst-case O(N²) under Bloom saturation on very large flat objects).
//! - Maximum container nesting depth of 128 (`MAX_NESTING_DEPTH`) and maximum input size of 1 GiB − 1 (`MAX_INPUT_SIZE`).
//!
//! For untrusted inputs where memory usage must be bounded explicitly, prefer
//! [`Tape::parse_with_max_tape`] or zero-allocation [`Tape::parse_into`].

mod error;
#[cfg(kani)]
mod kani_materialize_proofs;
#[cfg(kani)]
mod kani_node_proofs;
#[cfg(kani)]
mod kani_proofs;
mod node;
mod tape;
mod value;

pub use error::{ErrorKind, ParseError};
pub use node::{ArrayIter, Node, NodeKind, ObjectIter};
pub use spark_json_sys::{MAX_INPUT_SIZE, MAX_NESTING_DEPTH, MAX_TAPE_SIZE, TapeEntry};
pub use tape::{ParseOptions, Tape};
pub use value::Value;

/// Parse `input` into a zero-copy verified [`Tape`] using strict default options.
pub fn parse(input: &[u8]) -> Result<Tape<'_>, ParseError> {
    Tape::parse(input)
}

/// Parse `input` into an owned [`Value`] using strict default options.
///
/// Exact 64-bit integers use the proved SPARK `Parse_I64` / `Parse_U64` decoders.
/// Fractional, exponential, or out-of-range integers fall back to finite IEEE-754
/// `f64` (`str::parse::<f64>()`, outside the SPARK proof), or [`Value::NumberRaw`]
/// if non-finite. For zero floating-point rounding loss, use [`parse_value_lossless`].
pub fn parse_value(input: &[u8]) -> Result<Value, ParseError> {
    let tape = Tape::parse(input)?;
    tape.root()
        .try_to_value()
        .map_err(|kind| ParseError::new(kind, 0))
}

/// Parse `input` into an owned [`Value`] without lossy `f64` rounding.
///
/// Exact 64-bit integers without fraction/exponent are decoded into [`Value::Int`]
/// or [`Value::Uint`] via the proved SPARK decoders; all other valid RFC 8259
/// numbers (decimals, exponents, and integers outside 64-bit range) are preserved
/// verbatim in [`Value::NumberRaw`].
pub fn parse_value_lossless(input: &[u8]) -> Result<Value, ParseError> {
    let tape = Tape::parse(input)?;
    tape.root()
        .try_to_value_lossless()
        .map_err(|kind| ParseError::new(kind, 0))
}

/// Validate that `input` is strict RFC 8259 JSON with unique object keys.
pub fn validate(input: &[u8]) -> Result<(), ParseError> {
    let _ = Tape::parse(input)?;
    Ok(())
}

/// Validate `input` with custom [`ParseOptions`].
pub fn validate_with_options(input: &[u8], options: ParseOptions) -> Result<(), ParseError> {
    let _ = Tape::parse_with_options(input, options)?;
    Ok(())
}
