use core::fmt;
use spark_json_sys as sys;

/// Specific reason a JSON document was rejected by the SPARK parser.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    EmptyInput,
    TrailingData,
    UnexpectedByte,
    UnexpectedEof,
    InvalidLiteral,
    InvalidNumber,
    InvalidString,
    InvalidEscape,
    InvalidSurrogate,
    InvalidUtf8,
    MaxDepthExceeded,
    TapeFull,
    DuplicateKey,
    ExpectedColon,
    ExpectedCommaOrEnd,
    ExpectedKey,
    InvalidArgs,
}

impl ErrorKind {
    pub(crate) fn from_status(code: u32) -> Self {
        match code {
            sys::ERR_EMPTY_INPUT => Self::EmptyInput,
            sys::ERR_TRAILING_DATA => Self::TrailingData,
            sys::ERR_UNEXPECTED_BYTE => Self::UnexpectedByte,
            sys::ERR_UNEXPECTED_EOF => Self::UnexpectedEof,
            sys::ERR_INVALID_LITERAL => Self::InvalidLiteral,
            sys::ERR_INVALID_NUMBER => Self::InvalidNumber,
            sys::ERR_INVALID_STRING => Self::InvalidString,
            sys::ERR_INVALID_ESCAPE => Self::InvalidEscape,
            sys::ERR_INVALID_SURROGATE => Self::InvalidSurrogate,
            sys::ERR_INVALID_UTF8 => Self::InvalidUtf8,
            sys::ERR_MAX_DEPTH_EXCEEDED => Self::MaxDepthExceeded,
            sys::ERR_TAPE_FULL => Self::TapeFull,
            sys::ERR_DUPLICATE_KEY => Self::DuplicateKey,
            sys::ERR_EXPECTED_COLON => Self::ExpectedColon,
            sys::ERR_EXPECTED_COMMA_OR_END => Self::ExpectedCommaOrEnd,
            sys::ERR_EXPECTED_KEY => Self::ExpectedKey,
            _ => Self::InvalidArgs,
        }
    }
}

impl fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::EmptyInput => "empty JSON input",
            Self::TrailingData => "trailing non-whitespace data after root value",
            Self::UnexpectedByte => "unexpected byte",
            Self::UnexpectedEof => "unexpected end of input",
            Self::InvalidLiteral => "invalid JSON literal",
            Self::InvalidNumber => "invalid JSON number",
            Self::InvalidString => "invalid JSON string",
            Self::InvalidEscape => "invalid string escape sequence",
            Self::InvalidSurrogate => "unpaired UTF-16 surrogate escape",
            Self::InvalidUtf8 => "invalid UTF-8 byte sequence",
            Self::MaxDepthExceeded => "maximum nesting depth exceeded",
            Self::TapeFull => "tape buffer capacity exceeded",
            Self::DuplicateKey => "duplicate key in JSON object",
            Self::ExpectedColon => "expected ':' after object key",
            Self::ExpectedCommaOrEnd => "expected ',' or container close delimiter",
            Self::ExpectedKey => "expected quoted string key in JSON object",
            Self::InvalidArgs => "invalid parser arguments",
        };
        f.write_str(msg)
    }
}

/// Error returned when parsing or validating JSON fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseError {
    pub kind: ErrorKind,
    pub offset: usize,
}

impl ParseError {
    #[must_use]
    pub const fn new(kind: ErrorKind, offset: usize) -> Self {
        Self { kind, offset }
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} at byte offset {}", self.kind, self.offset)
    }
}

impl std::error::Error for ParseError {}
