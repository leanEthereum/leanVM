//! Operators on the pieces every recipe shares.

use super::Log;
use crate::recipe::{Count, Exec, MsgSel, Value, WitnessEdit, XmssSel};
use rand::Rng;

/// Exponents near the boundaries provers care about.
const GEN_POWS: [u32; 15] = [
    0,
    1,
    15,
    16,
    17,
    255,
    256,
    257,
    65_535,
    65_536,
    65_537,
    (1 << 28) - 1,
    1 << 28,
    (1 << 28) + 1,
    (1 << 30) - 1,
];

pub fn exec<R: Rng>(exec: &mut Exec, rng: &mut R, log: &mut Log) {
    if rng.random() {
        exec.prover = rng.random();
        log.push("exec.prover");
    } else {
        exec.rate = rng.random();
        log.push("exec.rate");
    }
}

pub fn random_value<R: Rng>(rng: &mut R) -> Value {
    match rng.random_range(0..6) {
        0 => Value::Zero,
        1 => Value::One,
        2 => Value::Gen,
        3 => Value::GenPow(GEN_POWS[rng.random_range(0..GEN_POWS.len())]),
        4 => Value::Small(rng.random()),
        _ => Value::Full(rng.random()),
    }
}

pub fn value<R: Rng>(value: &mut Value, rng: &mut R, log: &mut Log) {
    if rng.random() {
        *value = random_value(rng);
        log.push("value.variant");
    } else {
        *value = Value::GenPow(GEN_POWS[rng.random_range(0..GEN_POWS.len())]);
        log.push("value.genpow");
    }
}

/// A count at a power of two, one below or one above.
pub fn boundary_count<R: Rng>(rng: &mut R) -> Count {
    Count {
        log: rng.random_range(0..13),
        delta: rng.random_range(0..3),
    }
}

pub fn count<R: Rng>(count: &mut Count, rng: &mut R, log: &mut Log) {
    match rng.random_range(0..3) {
        0 => count.log = count.log.wrapping_add(1),
        1 => count.log = count.log.wrapping_sub(1),
        _ => count.delta = count.delta.wrapping_add(1),
    }
    log.push("count");
}

/// One of insert (made by `new`), delete, duplicate, swap two, reverse, keeping at most `cap` elements.
pub fn vec_op<T: Clone, R: Rng>(v: &mut Vec<T>, cap: usize, rng: &mut R, log: &mut Log, new: impl FnOnce(&mut R) -> T) {
    let n = v.len();
    match rng.random_range(0..5) {
        0 if n < cap => {
            let at = rng.random_range(0..=n);
            let element = new(rng);
            v.insert(at, element);
            log.push("vec.insert");
        }
        1 if n > 0 => {
            v.remove(rng.random_range(0..n));
            log.push("vec.delete");
        }
        2 if n > 0 && n < cap => {
            let i = rng.random_range(0..n);
            v.insert(i, v[i].clone());
            log.push("vec.dup");
        }
        3 if n > 1 => {
            v.swap(rng.random_range(0..n), rng.random_range(0..n));
            log.push("vec.swap");
        }
        4 if n > 1 => {
            v.reverse();
            log.push("vec.reverse");
        }
        _ if n < cap => {
            let element = new(rng);
            v.push(element);
            log.push("vec.push");
        }
        _ => {
            v.pop();
            log.push("vec.pop");
        }
    }
}

/// A witness edit; on `streams` (names and entry lengths, in name order) when given, in range.
pub fn random_witness_edit<R: Rng>(rng: &mut R, streams: Option<&[(String, Vec<usize>)]>) -> WitnessEdit {
    let (stream, entry, word) = match streams.filter(|s| !s.is_empty()) {
        Some(streams) => {
            let s = rng.random_range(0..streams.len());
            let entries = &streams[s].1;
            let e = if entries.is_empty() {
                0
            } else {
                rng.random_range(0..entries.len())
            };
            let words = entries.get(e).copied().unwrap_or(0).max(1);
            (s as u8, e as u16, rng.random_range(0..words) as u16)
        }
        None => (rng.random(), rng.random_range(0..4), rng.random_range(0..4)),
    };
    match rng.random_range(0..8) {
        0 | 1 => WitnessEdit::SetWord {
            stream,
            entry,
            word,
            value: random_value(rng),
        },
        2 => WitnessEdit::DropEntry { stream, entry },
        3 => WitnessEdit::DupEntry { stream, entry },
        4 => WitnessEdit::Truncate { stream, entry },
        5 => WitnessEdit::Extend {
            stream,
            entry,
            value: random_value(rng),
        },
        6 => WitnessEdit::SwapStreams {
            a: stream,
            b: rng.random(),
        },
        _ if rng.random() => WitnessEdit::DropStream { stream },
        _ => WitnessEdit::DupStreamName { stream },
    }
}

/// Insert, delete or mutate a field of one of `edits`.
pub fn witness_edits<R: Rng>(
    edits: &mut Vec<WitnessEdit>,
    cap: usize,
    streams: Option<&[(String, Vec<usize>)]>,
    rng: &mut R,
    log: &mut Log,
) {
    if edits.is_empty() || rng.random_ratio(1, 3) {
        vec_op(edits, cap, rng, log, |rng| random_witness_edit(rng, streams));
        return;
    }
    let i = rng.random_range(0..edits.len());
    match &mut edits[i] {
        WitnessEdit::SetWord { value, .. } | WitnessEdit::Extend { value, .. } => self::value(value, rng, log),
        WitnessEdit::DropEntry { entry, .. }
        | WitnessEdit::DupEntry { entry, .. }
        | WitnessEdit::Truncate { entry, .. } => {
            *entry = entry.wrapping_add(1);
            log.push("witness.entry");
        }
        WitnessEdit::SwapStreams { b, .. } => {
            *b = rng.random();
            log.push("witness.swap");
        }
        WitnessEdit::DropStream { stream } | WitnessEdit::DupStreamName { stream } => {
            *stream = stream.wrapping_add(1);
            log.push("witness.stream");
        }
    }
}

pub fn random_xmss<R: Rng>(rng: &mut R) -> XmssSel {
    XmssSel {
        key: rng.random_range(0..8),
        leaf: [0, 7, 8, 15, rng.random()][rng.random_range(0..5)],
        msg: if rng.random_ratio(3, 4) {
            MsgSel::Fixed(rng.random_range(0..16))
        } else {
            MsgSel::Raw(rng.random())
        },
    }
}
