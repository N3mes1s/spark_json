/// Owned JSON DOM value materialized from a verified [`crate::Tape`].
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Null,
    Bool(bool),
    Int(i64),
    Uint(u64),
    Float(f64),
    /// Preserves RFC 8259 numbers verbatim when not decoded as `Int`/`Uint`/`Float`
    /// (e.g., non-finite `1e500` in [`crate::Node::to_value`], or any fractional,
    /// exponential, or >64-bit number in [`crate::Node::to_value_lossless`]).
    NumberRaw(String),
    String(String),
    Array(Vec<Value>),
    Object(Vec<(String, Value)>),
}

impl Value {
    /// Look up `key` in a JSON object. When constructed from a permissive-mode
    /// parse with duplicate keys, returns the **first** matching field in document order.
    #[must_use]
    pub fn get(&self, key: &str) -> Option<&Self> {
        let Self::Object(fields) = self else {
            return None;
        };
        fields.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(v) => Some(*v),
            _ => None,
        }
    }

    /// Return an unsigned 64-bit integer for `Value::Uint` or non-negative `Value::Int`.
    /// Note: `Value::Int(0)` (including parsed from `"-0"`) returns `Some(0)`, whereas
    /// [`crate::Node::as_u64`] rejects `"-0"` directly under strict unsigned RFC 8259 syntax.
    #[must_use]
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Uint(v) => Some(*v),
            Self::Int(v) => u64::try_from(*v).ok(),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }
}
