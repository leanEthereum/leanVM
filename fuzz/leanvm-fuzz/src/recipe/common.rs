//! The pieces every recipe shares: the prover and rate, field values, counts, witness edits and signer choices.

use serde::{Deserialize, Serialize};
use verifier::E;

/// The streams `Prover::prove` takes.
pub type Witness = Vec<(String, Vec<Vec<E>>)>;

/// Which prover runs and at which rate.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct Exec {
    /// An index into the allowed provers, modulo their count.
    pub prover: u8,
    /// The rate's log is `1 + rate % 4`.
    pub rate: u8,
}

impl Exec {
    pub fn log_inv_rate(&self) -> usize {
        1 + usize::from(self.rate % 4)
    }
}

/// A field element, from the shapes provers treat specially to an arbitrary word.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum Value {
    Zero,
    One,
    Gen,
    GenPow(u32),
    Small(u8),
    Full(u128),
}

impl Value {
    /// The zkDSL source text of the value.
    pub fn render(&self) -> String {
        match self {
            Value::Zero => "0".into(),
            Value::One => "1".into(),
            Value::Gen => "GEN".into(),
            Value::GenPow(k) => format!("GEN ** {}", k % (1 << 30)),
            Value::Small(b) => b.to_string(),
            Value::Full(v) => zkdsl_compiler::f128_literal(word(*v)),
        }
    }

    /// The value as a word.
    pub fn to_e(&self) -> E {
        match self {
            Value::Full(v) => word(*v),
            other => zkdsl_compiler::parse_const(&other.render()).expect("a rendered value parses"),
        }
    }
}

/// The word whose bits are `v`'s, `c0` low.
pub fn word(v: u128) -> E {
    E::new(v as u64, (v >> 64) as u64)
}

/// A count near a power of two: `2^(log % 13) + [-1, 0, 1][delta % 3]`, within `1..=4096`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct Count {
    pub log: u8,
    pub delta: u8,
}

impl Count {
    pub fn n(&self) -> usize {
        let base = 1i64 << (self.log % 13);
        let delta = [-1, 0, 1][usize::from(self.delta % 3)];
        (base + delta).clamp(1, 4096) as usize
    }
}

/// An edit to a witness. Streams are indexed in name order, and an edit on an empty collection is skipped.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum WitnessEdit {
    SetWord {
        stream: u8,
        entry: u16,
        word: u16,
        value: Value,
    },
    DropEntry {
        stream: u8,
        entry: u16,
    },
    DupEntry {
        stream: u8,
        entry: u16,
    },
    Truncate {
        stream: u8,
        entry: u16,
    },
    Extend {
        stream: u8,
        entry: u16,
        value: Value,
    },
    SwapStreams {
        a: u8,
        b: u8,
    },
    DropStream {
        stream: u8,
    },
    DupStreamName {
        stream: u8,
    },
}

/// Applies `edits` in order to `witness`, after sorting its streams by name.
pub fn apply_witness_edits(witness: &mut Witness, edits: &[WitnessEdit]) {
    witness.sort_by(|a, b| a.0.cmp(&b.0));
    for edit in edits {
        apply_witness_edit(witness, edit);
    }
}

fn apply_witness_edit(witness: &mut Witness, edit: &WitnessEdit) {
    let n = witness.len();
    if n == 0 {
        return;
    }
    let pick = |i: u8| usize::from(i) % n;
    match edit {
        WitnessEdit::SetWord {
            stream,
            entry,
            word,
            value,
        } => {
            let entries = &mut witness[pick(*stream)].1;
            if entries.is_empty() {
                return;
            }
            let len = entries.len();
            let words = &mut entries[usize::from(*entry) % len];
            if words.is_empty() {
                return;
            }
            let len = words.len();
            words[usize::from(*word) % len] = value.to_e();
        }
        WitnessEdit::DropEntry { stream, entry } => {
            let entries = &mut witness[pick(*stream)].1;
            if !entries.is_empty() {
                let len = entries.len();
                entries.remove(usize::from(*entry) % len);
            }
        }
        WitnessEdit::DupEntry { stream, entry } => {
            let entries = &mut witness[pick(*stream)].1;
            if !entries.is_empty() {
                let i = usize::from(*entry) % entries.len();
                let copy = entries[i].clone();
                entries.insert(i, copy);
            }
        }
        WitnessEdit::Truncate { stream, entry } => {
            let entries = &mut witness[pick(*stream)].1;
            if !entries.is_empty() {
                let len = entries.len();
                entries[usize::from(*entry) % len].pop();
            }
        }
        WitnessEdit::Extend { stream, entry, value } => {
            let entries = &mut witness[pick(*stream)].1;
            if !entries.is_empty() {
                let len = entries.len();
                entries[usize::from(*entry) % len].push(value.to_e());
            }
        }
        WitnessEdit::SwapStreams { a, b } => {
            let (a, b) = (pick(*a), pick(*b));
            let (name_a, name_b) = (witness[a].0.clone(), witness[b].0.clone());
            witness.swap(a, b);
            // The names stay where they were: the entries change streams.
            witness[a].0 = name_a;
            witness[b].0 = name_b;
        }
        WitnessEdit::DropStream { stream } => {
            witness.remove(pick(*stream));
        }
        WitnessEdit::DupStreamName { stream } => {
            let copy = witness[pick(*stream)].clone();
            witness.push(copy);
        }
    }
}

/// A 32-byte message: one of 16 fixed ones, or any.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum MsgSel {
    Fixed(u8),
    Raw([u8; 32]),
}

impl MsgSel {
    pub fn message(&self) -> [u8; 32] {
        match self {
            MsgSel::Fixed(i) => fixed_message(*i),
            MsgSel::Raw(bytes) => *bytes,
        }
    }
}

/// Fixed message `i`: every byte `i ^ 0x4D`, but byte 0, `i % 16`.
pub fn fixed_message(i: u8) -> [u8; 32] {
    let mut message = [i ^ 0x4D; 32];
    message[0] = i % 16;
    message
}

/// A leanXMSS signature: key `key % 8` at its leaf `leaf % 16`, on `msg`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct XmssSel {
    pub key: u8,
    pub leaf: u8,
    pub msg: MsgSel,
}

/// A leanSPHINCS signature: key `key % 4` on fixed message `msg % 16`.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct SphincsSel {
    pub key: u8,
    pub msg: u8,
}
