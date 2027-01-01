//! The `diff` group: the native verifier, `crates/verifier`, against its allocation-free port,
//! `formal/Bridge/rustc_vm/vm`, whose pinned assembly the Linux bindings run in its place (`bindings/proved_vm`), and,
//! with the feature `diff_asm` on 64-bit little-endian Linux, against that assembly itself. Each must accept exactly
//! what `crates/verifier` accepts: the port accepting what it rejects is Critical, the reverse High. The port tells
//! only its verdict, so the summaries are not compared.

use crate::findings::normalize;
use crate::mutate_proof::{Token, agree, queries, tokens, walk_both};
use crate::{Cost, Ctx, Finding, Source, Target, catch};
use isa::Program;
use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};
use verifier::VerifierError;

mod aggregate;
mod forge;
mod garbage;
mod proof;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "diff-proof",
        about: "honest proofs of the test programs and the guest at every rate, against another statement, and edited at their tokens (values, truncations, splices, havoc): the port of the verifier and its pinned assembly give crates/verifier's verdict",
        cost: Cost::Medium,
        run: proof::run,
    },
    &Target {
        name: "diff-garbage",
        about: "garbage proofs announcing sizes on the caps' edges: the port and its pinned assembly reject as crates/verifier does, never panic, and take time near its",
        cost: Cost::Cheap,
        run: garbage::run,
    },
    &Target {
        name: "diff-forge",
        about: "a malicious prover's proofs failing few checks (forged scalars it stays Fiat-Shamir consistent with, another statement's seed, a corrupted final WHIR level, an edited witness word), of the test programs and the guest: the port and its pinned assembly give crates/verifier's verdict",
        cost: Cost::Medium,
        run: forge::run,
    },
    &Target {
        name: "diff-aggregate",
        about: "aggregates of every shape (children, both schemes, leanPCS, blobs, every rate) and edits of them: AggregateProof::verify and the bindings' check through the port and its pinned assembly agree",
        cost: Cost::Heavy,
        run: aggregate::run,
    },
];

/// Whether this build links the pinned assembly.
pub const ASM: bool = cfg!(all(
    feature = "diff_asm",
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little",
    any(target_arch = "x86_64", target_arch = "aarch64")
));

/// A program prepared for the port, and for the assembly if it is linked.
pub struct Prepared {
    words: Vec<u64>,
    #[cfg(all(
        feature = "diff_asm",
        target_os = "linux",
        target_pointer_width = "64",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    asm: proved_vm::Prepared,
}

/// `program` prepared once, its IV and word count checked against `crates/verifier`'s.
pub fn prepared(program: &'static Program) -> Result<&'static Prepared, Finding> {
    static CACHE: OnceLock<Mutex<HashMap<usize, &'static Prepared>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    let key = program as *const Program as usize;
    if let Some(&p) = cache.lock().unwrap().get(&key) {
        return Ok(p);
    }
    let bytecode = program.stacked_bytecode();
    let words = catch(|| native_vm::prepare(bytecode)).map_err(|f| f.in_context("diff: native_vm::prepare"))?;
    let iv: Vec<u8> = words.iter().take(4).flat_map(|w| w.to_le_bytes()).collect();
    if iv != program.bytecode().fiat_shamir_iv() || words.get(4) != Some(&(bytecode.len() as u64)) {
        return Err(Finding::high(
            "diff: the port prepares another Fiat-Shamir IV or word count",
            format!("{} bytecode words", bytecode.len()),
        ));
    }
    let p: &'static Prepared = Box::leak(Box::new(Prepared {
        #[cfg(all(
            feature = "diff_asm",
            target_os = "linux",
            target_pointer_width = "64",
            target_endian = "little",
            any(target_arch = "x86_64", target_arch = "aarch64")
        ))]
        asm: proved_vm::prepare(bytecode),
        words,
    }));
    cache.lock().unwrap().insert(key, p);
    Ok(p)
}

thread_local! {
    /// The port's working area, reused across calls: a verdict must not depend on what an earlier call left.
    static WORK: RefCell<Vec<u64>> = RefCell::new(vec![0xa5a5_a5a5_a5a5_a5a5; native_vm::WORK_WORDS]);
}

/// How a call places its inputs: the working area refilled or left as the last call left it, the proof at an odd
/// address.
#[derive(Clone, Copy, Debug, Default)]
pub struct Placement {
    pub fill: Option<u64>,
    pub misalign: bool,
}

impl Placement {
    pub fn draw(src: &mut Source) -> Self {
        Self {
            fill: src.chance(1, 4).then(|| match src.below(3) {
                0 => 0,
                1 => u64::MAX,
                _ => src.u64(),
            }),
            misalign: src.chance(1, 4),
        }
    }
}

/// `proof` copied to an odd address if `misalign`, then `f` of it.
fn placed<T>(proof: &[u8], misalign: bool, f: impl FnOnce(&[u8]) -> T) -> T {
    if !misalign {
        return f(proof);
    }
    let mut buffer = vec![0u8; proof.len() + 1];
    buffer[1..].copy_from_slice(proof);
    f(&buffer[1..])
}

/// The port's verdict, `leanvm_verify` as cargo compiles it for this host.
pub fn port(prepared: &Prepared, public_input: &[u8; 32], proof: &[u8], placement: Placement) -> bool {
    WORK.with_borrow_mut(|work| {
        if let Some(fill) = placement.fill {
            work.fill(fill);
        }
        placed(proof, placement.misalign, |proof| {
            let mut ctx = [0u64; 10];
            ctx[0] = proof.as_ptr() as u64;
            ctx[1] = proof.len() as u64;
            ctx[2] = prepared.words.as_ptr() as u64;
            ctx[3] = prepared.words.len() as u64;
            for k in 0..4 {
                ctx[4 + k] = u64::from_le_bytes(public_input[8 * k..8 * k + 8].try_into().unwrap());
            }
            ctx[8] = work.as_mut_ptr() as u64;
            ctx[9] = work.len() as u64;
            // SAFETY: the context `leanvm_verify` documents: the proof and the prepared words are borrowed and
            // unchanged for the call, the working area is this thread's, initialized over its `WORK_WORDS` words, and
            // the three are distinct allocations.
            unsafe { native_vm::leanvm_verify(ctx.as_mut_ptr()) == 1 }
        })
    })
}

/// The pinned assembly's verdict, as the bindings call it, or `None` if it is not linked.
#[allow(unused_variables)]
pub fn asm(prepared: &Prepared, public_input: &[u8; 32], proof: &[u8], placement: Placement) -> Option<bool> {
    #[cfg(all(
        feature = "diff_asm",
        target_os = "linux",
        target_pointer_width = "64",
        target_endian = "little",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))]
    return Some(placed(proof, placement.misalign, |proof| {
        proved_vm::verify_execution(&prepared.asm, public_input, proof)
    }));
    #[allow(unreachable_code)]
    None
}

/// The three verdicts on one proof.
pub struct Verdicts {
    pub reference: Result<verifier::Summary, VerifierError>,
    pub port: bool,
    pub asm: Option<bool>,
}

impl Verdicts {
    pub fn accepted(&self) -> bool {
        self.reference.is_ok()
    }
}

/// How long the port may take beside `crates/verifier` before it is a finding: a multiple and a slack for noise.
const SLOWER: u32 = 8;
const SLACK: Duration = Duration::from_millis(500);

/// `crates/verifier`, the port and the assembly on `proof` of `program` on `public_input`: a Critical finding if the
/// port or the assembly accepts what `crates/verifier` rejects, High for the reverse, Medium if the port is much
/// slower (measured twice). A panic of `crates/verifier` is a finding; the port's aborts the process.
pub fn judge(
    ctx: &Ctx,
    program: &'static Program,
    public_input: &[u8; 32],
    proof: &[u8],
    placement: Placement,
    context: &str,
) -> Result<Verdicts, Finding> {
    let prepared = prepared(program)?;
    let timed = || {
        let start = Instant::now();
        let reference = catch(|| verifier::verify_execution(program.bytecode(), public_input, proof))
            .map_err(|f| f.in_context(&format!("verify_execution: {context}")));
        let reference_time = start.elapsed();
        let start = Instant::now();
        let port = port(prepared, public_input, proof, placement);
        (reference, reference_time, port, start.elapsed())
    };
    let (reference, reference_time, port_verdict, port_time) = timed();
    let reference = reference?;
    crate::lean::verified(
        program.bytecode(),
        public_input,
        proof,
        reference.as_ref().map(|_| ()).map_err(|e| *e),
    );
    let asm = asm(prepared, public_input, proof, placement);
    let show = |r: &Result<verifier::Summary, VerifierError>| match r {
        Ok(_) => "accepts".to_string(),
        Err(error) => format!("rejects ({})", normalize(&format!("{error:?}"))),
    };
    let detail = || {
        format!(
            "{context}: {} bytes, crates/verifier {}, port {}, asm {asm:?}, placement {placement:?}",
            proof.len(),
            show(&reference),
            if port_verdict { "accepts" } else { "rejects" }
        )
    };
    for (who, verdict) in [("the port", Some(port_verdict)), ("the pinned assembly", asm)] {
        let Some(verdict) = verdict else { continue };
        match (&reference, verdict) {
            (Err(error), true) => {
                return Err(Finding::critical(
                    format!(
                        "diff: {who} accepts a proof crates/verifier rejects with {}",
                        normalize(&format!("{error:?}"))
                    ),
                    detail(),
                ));
            }
            (Ok(_), false) => {
                return Err(Finding::high(
                    format!("diff: {who} rejects a proof crates/verifier accepts"),
                    detail(),
                ));
            }
            _ => {}
        }
    }
    if port_time > reference_time * SLOWER + SLACK {
        // Once more, so that a busy machine is not a finding.
        let (_, again_reference, _, again_port) = timed();
        if again_port > again_reference * SLOWER + SLACK {
            return Err(Finding::medium(
                "diff: the port takes far longer than crates/verifier",
                format!(
                    "{}\nport {port_time:?} and {again_port:?}, crates/verifier {reference_time:?} and {again_reference:?}",
                    detail()
                ),
            ));
        }
    }
    ctx.note(format!("crates/verifier {}", show(&reference)));
    // The port's time, bucketed: the corpus keeps a case that makes it slower, and its mutations climb.
    ctx.note(format!("port 2^{} us", port_time.as_micros().max(1).ilog2()));
    Ok(Verdicts {
        reference,
        port: port_verdict,
        asm,
    })
}

/// A proof's tokens, from a walk of it that must accept: what [`crate::mutate_proof::mutate`] aims at.
pub fn tokenize(
    program: &Program,
    public_input: &[u8; 32],
    proof: &[u8],
    context: &str,
) -> Result<Vec<Token>, Finding> {
    let (verdict, replay) = walk_both(program.bytecode(), public_input, proof, context)?;
    agree(&verdict, &replay, context)?;
    let summary =
        verdict.map_err(|e| Finding::high(format!("diff: honest proof rejected: {e:?}"), context.to_string()))?;
    let openings: Vec<_> = summary.read.openings.iter().map(|paths| queries(paths)).collect();
    tokens(
        proof,
        &summary.read.scalars,
        2 + summary.table_rows.len(),
        &openings,
        32,
    )
    .ok_or_else(|| Finding::low("fuzzer: an honest proof does not tokenize", context.to_string()))
}
