use spark_json_sys::{self as sys, TapeEntry};

use crate::error::{ErrorKind, ParseError};
use crate::node::Node;

/// Strictness and resource-limit options for the SPARK JSON parser.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseOptions {
    /// Reject objects containing duplicate keys (under decoded Unicode scalar equality).
    ///
    /// Enabled by default. Uses a proved zero-false-negative 128-bit Bloom filter
    /// for O(1) miss rejection per pre-computed hash, falling back to exact decoded
    /// key comparison (O(N²) worst case under Bloom saturation on very large objects).
    pub reject_duplicate_keys: bool,
    /// Maximum allowed container nesting depth (`0..=128`).
    pub max_depth: u32,
}

impl Default for ParseOptions {
    fn default() -> Self {
        Self {
            reject_duplicate_keys: true,
            max_depth: sys::MAX_NESTING_DEPTH,
        }
    }
}

impl ParseOptions {
    #[must_use]
    pub const fn flags(self) -> u32 {
        if self.reject_duplicate_keys {
            sys::C_FLAG_REJECT_DUPLICATE_KEYS
        } else {
            0
        }
    }
}

/// A parsed flat JSON tape backed by the original input slice.
#[derive(Debug, Clone)]
pub struct Tape<'a> {
    input: &'a [u8],
    entries: Vec<TapeEntry>,
    parsed_end: usize,
}

impl<'a> Tape<'a> {
    /// Parse `input` using strict default options (RFC 8259 + duplicate-key rejection).
    ///
    /// Allocates a tape buffer dynamically up to `min(input.len() + 1, MAX_TAPE_SIZE)`
    /// entries (16 bytes each; theoretical ceiling ~8 GiB on huge inputs). For
    /// untrusted inputs with strict memory budgets, use [`Self::parse_with_max_tape`]
    /// or [`Self::parse_into`].
    pub fn parse(input: &'a [u8]) -> Result<Self, ParseError> {
        Self::parse_with_options(input, ParseOptions::default())
    }

    /// Parse `input` using explicit `options`.
    pub fn parse_with_options(input: &'a [u8], options: ParseOptions) -> Result<Self, ParseError> {
        Self::parse_with_max_tape(input, options, sys::MAX_TAPE_SIZE as usize)
    }

    /// Parse `input` using explicit `options` and an upper bound of `max_tape_entries`
    /// (each [`TapeEntry`] is 16 bytes).
    ///
    /// Returns [`ErrorKind::TapeFull`] if the input requires more than
    /// `max_tape_entries` tokens, preventing unbounded tape allocation on untrusted inputs.
    pub fn parse_with_max_tape(
        input: &'a [u8],
        options: ParseOptions,
        max_tape_entries: usize,
    ) -> Result<Self, ParseError> {
        if input.len() > sys::MAX_INPUT_SIZE as usize {
            return Err(ParseError::new(ErrorKind::InvalidArgs, 0));
        }

        let (mut cap, max_allowed) = initial_tape_capacity(input.len(), max_tape_entries);

        loop {
            let mut entries = vec![TapeEntry::default(); cap];
            let outcome = sys::parse_raw(input, &mut entries, options.flags(), options.max_depth);
            if outcome.status == sys::STATUS_OK {
                entries.truncate(outcome.tape_len as usize);
                return Ok(Self {
                    input,
                    entries,
                    parsed_end: outcome.parsed_end as usize,
                });
            }
            if outcome.status == sys::ERR_TAPE_FULL && cap < max_allowed {
                cap = next_tape_capacity(cap, max_allowed);
                continue;
            }
            return Err(ParseError::new(
                ErrorKind::from_status(outcome.status),
                outcome.error_pos as usize,
            ));
        }
    }

    /// Parse directly into a caller-supplied tape buffer with zero heap allocation.
    pub fn parse_into(
        input: &[u8],
        tape_buf: &mut [TapeEntry],
        options: ParseOptions,
    ) -> Result<usize, ParseError> {
        let outcome = sys::parse_raw(input, tape_buf, options.flags(), options.max_depth);
        if outcome.status == sys::STATUS_OK {
            Ok(outcome.tape_len as usize)
        } else {
            Err(ParseError::new(
                ErrorKind::from_status(outcome.status),
                outcome.error_pos as usize,
            ))
        }
    }

    /// Return the root JSON node on the tape.
    #[must_use]
    pub fn root(&self) -> Node<'a, '_> {
        Node::new(self.input, &self.entries, 0)
    }

    /// Raw verified tape entries produced by the SPARK core.
    #[must_use]
    pub fn entries(&self) -> &[TapeEntry] {
        &self.entries
    }

    /// Byte offset immediately after the root JSON value (before trailing whitespace).
    #[must_use]
    pub fn parsed_end(&self) -> usize {
        self.parsed_end
    }
}

/// Compute `(initial_capacity, max_allowed_capacity)` for [`Tape::parse_with_max_tape`].
pub(crate) const fn initial_tape_capacity(
    input_len: usize,
    max_tape_entries: usize,
) -> (usize, usize) {
    // Worst case for tokens is 1 token per byte (e.g. "[[[]]]"), capped at MAX_TAPE_SIZE.
    let max_plus_one = input_len.saturating_add(1);
    let max_tape = sys::MAX_TAPE_SIZE as usize;
    let max_needed = if max_plus_one < max_tape {
        max_plus_one
    } else {
        max_tape
    };
    let max_allowed = if max_tape_entries < max_needed {
        max_tape_entries
    } else {
        max_needed
    };
    if max_allowed == 0 {
        return (0, 0);
    }
    let clamped = if input_len < 16 {
        16
    } else if input_len > 4096 {
        4096
    } else {
        input_len
    };
    let initial = if clamped < max_allowed {
        clamped
    } else {
        max_allowed
    };
    (initial, max_allowed)
}

/// Compute the next geometric retry capacity after `ERR_TAPE_FULL`.
pub(crate) const fn next_tape_capacity(cap: usize, max_allowed: usize) -> usize {
    let doubled = cap.saturating_mul(2);
    if doubled < max_allowed {
        doubled
    } else {
        max_allowed
    }
}

#[cfg(kani)]
impl<'a> Tape<'a> {
    /// Compositional over-approximation of [`Self::parse`] for top-level wrapper
    /// harnesses; `Tape::parse` itself is proved directly without stubs in
    /// `verify_top_level_parse`.
    #[allow(dead_code)]
    pub(crate) fn stub_parse_verified(input: &'a [u8]) -> Result<Self, ParseError> {
        if input.is_empty() || kani::any() {
            let offset: usize = kani::any();
            kani::assume(offset <= input.len());
            return Err(ParseError::new(ErrorKind::from_status(kani::any()), offset));
        }
        let parsed_end: usize = kani::any();
        kani::assume(parsed_end <= input.len());
        Ok(Self {
            input,
            entries: vec![TapeEntry::default()],
            parsed_end,
        })
    }
}
