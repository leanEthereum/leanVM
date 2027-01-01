//! A proof's bytes as the tokens its verifier reads, edits of them, and the verdict on an edited leanVM proof.
//!
//! The front of a proof is the transcript: announced sizes, scalars, digests and grinding nonces, in reading order. The
//! back is the Merkle openings, read from the end. [`tokens`] recovers both from what a walk read ([`verifier::Read`],
//! `lean_pcs::Replay`), so an edit can aim at one scalar, one nonce, one leaf or one sibling. Every byte of a proof is
//! read and bound, so any edit must be rejected.

use crate::{Finding, Source, catch};
use verifier::{Bytecode, E, MerklePath, Summary, VerifierError};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// The sizes a leanVM proof starts with.
    Announced,
    Scalar,
    /// A scalar whose high limbs are zero and low limb small: a grinding nonce, or rarely a small value.
    Nonce,
    /// A Keccak-256 root, sent as 32 bytes and bound as two scalars.
    Digest,
    Leaf,
    Sibling,
}

impl Part {
    pub fn name(self) -> &'static str {
        match self {
            Part::Announced => "announced",
            Part::Scalar => "scalar",
            Part::Nonce => "nonce",
            Part::Digest => "digest",
            Part::Leaf => "leaf",
            Part::Sibling => "sibling",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Token {
    pub at: usize,
    pub len: usize,
    pub part: Part,
}

/// One query of an opening: its leaf index, its leaf's word count and its path's height.
pub type Query = (u64, usize, usize);

pub fn queries<D>(paths: &[MerklePath<D>]) -> Vec<Query> {
    paths
        .iter()
        .map(|path| (path.leaf_index, path.leaf.len(), path.siblings.len()))
        .collect()
}

/// The tokens of `proof`, front first, then the back in reading order, given the scalars a walk read (`announced` of
/// them first), each opening's queries, and the tree's digest length. `None` if they do not tile the proof.
pub fn tokens(
    proof: &[u8],
    scalars: &[E],
    announced: usize,
    openings: &[Vec<Query>],
    sibling: usize,
) -> Option<Vec<Token>> {
    let mut tokens = Vec::new();
    let (mut at, mut i) = (0, 0);
    while i < scalars.len() {
        let s = scalars[i];
        if proof.get(at..at + 24) == Some(&s.to_bytes()[..]) {
            let part = if i < announced {
                Part::Announced
            } else if s.c1 == 0 && s.c2 == 0 && s.c0 < 1 << 32 {
                Part::Nonce
            } else {
                Part::Scalar
            };
            tokens.push(Token { at, len: 24, part });
            (at, i) = (at + 24, i + 1);
        } else {
            let high = scalars.get(i + 1)?;
            let words = [s.c0, s.c1, high.c0, high.c1].map(u64::to_le_bytes);
            if s.c2 != 0 || high.c2 != 0 || proof.get(at..at + 32) != Some(words.as_flattened()) {
                return None;
            }
            tokens.push(Token {
                at,
                len: 32,
                part: Part::Digest,
            });
            (at, i) = (at + 32, i + 2);
        }
    }
    let mut end = proof.len();
    // As `Transcript::open_merkle` reads an opening: the distinct leaves ascending, then level by level each sibling no
    // path gives.
    for opening in openings {
        let mut leaves = opening.clone();
        leaves.sort_unstable();
        leaves.dedup_by_key(|query| query.0);
        let mut back = Vec::new();
        for &(_, words, _) in &leaves {
            back.push((8 * words, Part::Leaf));
        }
        let mut nodes: Vec<u64> = leaves.iter().map(|query| query.0).collect();
        for _ in 0..leaves.first().map_or(0, |query| query.2) {
            let mut k = 0;
            while k < nodes.len() {
                if nodes[k].is_multiple_of(2) && nodes.get(k + 1) == Some(&(nodes[k] + 1)) {
                    k += 2;
                } else {
                    back.push((sibling, Part::Sibling));
                    k += 1;
                }
            }
            nodes = nodes.iter().map(|node| node >> 1).collect();
            nodes.dedup();
        }
        for (len, part) in back {
            end = end.checked_sub(len)?;
            tokens.push(Token { at: end, len, part });
        }
    }
    (end == at).then_some(tokens)
}

/// A scalar near `x` or on an edge.
pub fn perturb(x: E, src: &mut Source) -> E {
    let mut limbs = [x.c0, x.c1, x.c2];
    match src.below(6) {
        0 => limbs[src.below(3)] ^= 1 << src.below(64),
        1 => limbs[src.below(3)] = src.edgy_u64(),
        2 => limbs = [0; 3],
        3 => limbs = [1, 0, 0],
        4 => limbs[0] = limbs[0].wrapping_add(1),
        _ => {
            let y = src.scalar();
            limbs = [y.c0, y.c1, y.c2];
        }
    }
    E::new(limbs[0], limbs[1], limbs[2])
}

/// An announced size on an edge: zero, huge, one past a cap, a high limb set.
fn announced_edge(x: E, src: &mut Source) -> E {
    match src.below(6) {
        0 => E::ZERO,
        1 => E::new(u64::MAX, 0, 0),
        2 => E::new(1 << src.below(64), 0, 0),
        3 => E::new(src.below(70) as u64, 0, 0),
        4 => E::new(x.c0, 1 << src.below(64), src.below(2) as u64),
        _ => E::new(x.c0 ^ (1 << src.below(6)), 0, 0),
    }
}

fn read_scalar(bytes: &[u8]) -> E {
    let (words, _) = bytes.as_chunks::<8>();
    let [c0, c1, c2] = [0, 1, 2].map(|i| u64::from_le_bytes(words[i]));
    E::new(c0, c1, c2)
}

/// One edit of `proof`, named for the case's notes. `other` is another proof to splice from.
pub fn mutate(proof: &[u8], tokens: &[Token], src: &mut Source, other: Option<&[u8]>) -> (Vec<u8>, String) {
    let mut out = proof.to_vec();
    // An earlier edit may have moved or cut the bytes the tokens name.
    let tokens: Vec<Token> = tokens.iter().filter(|t| t.at + t.len <= proof.len()).copied().collect();
    if tokens.is_empty() || src.chance(1, 12) {
        let mut rng = src.rng();
        return (crate::source::mutate(proof, &mut rng, other), "havoc".into());
    }
    // A part first, so the rare ones (nonces, the announcement) are drawn as often as the scalars.
    let mut parts: Vec<Part> = tokens.iter().map(|t| t.part).collect();
    parts.sort_unstable();
    parts.dedup();
    let part = *src.pick(&parts);
    let of_part: Vec<Token> = tokens.iter().filter(|t| t.part == part).copied().collect();
    let t = *src.pick(&of_part);
    let span = t.at..t.at + t.len;
    let kind = match src.below(9) {
        0..=2 => {
            let bit = src.below(8 * t.len);
            out[t.at + bit / 8] ^= 1 << (bit % 8);
            "bit"
        }
        3 | 4 if t.len == 24 => {
            let x = read_scalar(&out[span.clone()]);
            let y = if part == Part::Announced && src.bool() {
                announced_edge(x, src)
            } else {
                perturb(x, src)
            };
            out[span].copy_from_slice(&y.to_bytes());
            "value"
        }
        3 | 4 => {
            let fill = src.bulk(t.len);
            out[span].copy_from_slice(&fill);
            "fill"
        }
        5 => {
            let u = *src.pick(&of_part);
            if u.len != t.len || u.at == t.at {
                out[t.at] ^= 0x80;
                "bit"
            } else {
                for k in 0..t.len {
                    out.swap(t.at + k, u.at + k);
                }
                "swap"
            }
        }
        6 => {
            if src.bool() {
                out.drain(span);
                "delete"
            } else {
                let copy = out[span].to_vec();
                out.splice(t.at..t.at, copy);
                "duplicate"
            }
        }
        7 => {
            if src.bool() {
                out.truncate(t.at);
                "truncate"
            } else {
                let len = if src.bool() {
                    24 * src.range(1, 4)
                } else {
                    src.range(1, 64)
                };
                let extra = src.bulk(len);
                out.splice(t.at..t.at, extra);
                "insert"
            }
        }
        _ => match other {
            Some(other) if !other.is_empty() => {
                // This proof up to a token, the other's from the same offset on.
                let cut = t.at.min(other.len());
                out.truncate(cut);
                out.extend_from_slice(&other[cut..]);
                "splice"
            }
            _ => {
                let len = src.range(1, 64);
                out.extend(src.bulk(len));
                "append"
            }
        },
    };
    (out, format!("{kind}/{}", part.name()))
}

/// Errors only a walk's reading raises, never one of the checks a replay skips. A verification that fails with one of
/// these read the same transcript as a replay up to it, so the replay fails with it too.
fn structural(error: VerifierError) -> bool {
    use VerifierError::*;
    matches!(
        error,
        ProofExhausted
            | ProofNotConsumed
            | AnnouncedHighLimb
            | PcsInverseRate
            | CommittedSize
            | AnnouncedTableSizes
            | StackedClaims
            | WhirShape
            | QueryCountLadder
            | WhirNoTerminalLevel
            | BytecodeShape
    )
}

/// Errors only a check raises, which a replay skips: a replay never returns one.
pub fn check_only(error: VerifierError) -> bool {
    use VerifierError::*;
    matches!(
        error,
        GrindingNonce
            | MerkleRootMismatch
            | GkrLayer(_)
            | BusCountZero
            | BytecodeValue
            | TableSumcheckTerminal
            | WhirFinalQuery
            | WhirTerminal
            | KeccakProduct
            | KeccakLayer
            | KeccakOpening
    )
}

/// What a walk of a proof gives.
pub type Walk = Result<Summary, VerifierError>;

/// Both walks of `proof`, a panic in either a finding.
pub fn walk_both(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    context: &str,
) -> Result<(Walk, Walk), Finding> {
    let verdict = catch(|| verifier::verify_execution(bytecode, public_input, proof))
        .map_err(|f| f.in_context(&format!("verify_execution: {context}")))?;
    let replay = catch(|| verifier::replay_unchecked(bytecode, public_input, proof))
        .map_err(|f| f.in_context(&format!("replay_unchecked: {context}")))?;
    crate::lean::verified(
        bytecode,
        public_input,
        proof,
        verdict.as_ref().map(|_| ()).map_err(|e| *e),
    );
    Ok((verdict, replay))
}

/// A verification and a replay of one proof agree: an accepted proof replays to the same summary, a structural
/// rejection is the replay's error too, a proof the replay cannot walk is rejected, and a replay checks nothing.
pub fn agree(verdict: &Walk, replay: &Walk, context: &str) -> Result<(), Finding> {
    let consistent = match (verdict, replay) {
        (_, Err(error)) if check_only(*error) => false,
        (Ok(summary), Ok(replayed)) => summary == replayed,
        (Ok(_), Err(_)) => false,
        (Err(error), _) if structural(*error) => replay.as_ref().err() == Some(error),
        (Err(_), _) => true,
    };
    if consistent {
        return Ok(());
    }
    let show = |r: &Walk| r.as_ref().map_or_else(|e| format!("{e:?}"), |_| "Ok".into());
    Err(Finding::high(
        format!("replay: verify {} but replay {}", show(verdict), show(replay)),
        context.to_string(),
    ))
}

/// `verify_execution` and `replay_unchecked` on a proof that must not verify: Critical if it verifies, High if the
/// walks disagree. Returns the verification's error, for notes.
pub fn judge_forgery(
    bytecode: &Bytecode,
    public_input: &[u8; 32],
    proof: &[u8],
    context: &str,
) -> Result<VerifierError, Finding> {
    let (verdict, replay) = walk_both(bytecode, public_input, proof, context)?;
    agree(&verdict, &replay, context)?;
    match verdict {
        Ok(_) => Err(Finding::critical(
            "soundness: a forged leanVM proof verifies",
            format!("{context}: {} bytes", proof.len()),
        )),
        Err(error) => Ok(error),
    }
}
