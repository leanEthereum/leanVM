//! The leanVM verifier's cases: the verifier fixtures (one directory per proof holding `bytecode.bin`,
//! `public_input.bin` and `proof.bin`), each with its honest proof and altered copies, and what the crate `verifier`
//! (`Bytecode::new`, then `verify_execution`) says of each.
//!
//! For a fixture `F` it writes `DIR/vm_F.program` (`native_vm::prepare` of the bytecode, little-endian words) and
//! `DIR/vm_F.public` (the public input as it is), and per case `DIR/vm_F_<name>.proof` and `DIR/vm_F_<name>.case`,
//! the text `expect 0` (or `1`), `work N` (`native_vm::WORK_WORDS`), then `program PATH`, `public PATH`,
//! `proof PATH`, one per line, absolute paths. The cases: `honest`, the proof as exported; the proof cut at the end
//! (`cut-1`, `cut-8`, `cut-half`, `cut-to-3`, `cut-to-0`) or at the front (`cut-front-16`); extended with zero bytes
//! at the end (`extra-1`, `extra-8`, `extra-32`) or at the front (`extra-front-16`); bit 0 and bit 7 flipped in the
//! first byte, in the announced sizes, in both ends of the first root and in the last byte; a bit
//! flipped at `RANDOM_FLIPS` pseudo-random positions; the public input with a bit flipped in its first and last
//! byte; and the bytecode with a bit flipped in an operand that keeps it a valid program.

use std::fs;
use std::panic::{self, AssertUnwindSafe};
use std::path::Path;

/// The altered copies with a bit flipped at a pseudo-random position, per fixture.
const RANDOM_FLIPS: usize = 8;

/// The proof's altered copies, by name, the last `random` of them a bit flipped at a pseudo-random position.
fn variants(proof: &[u8], random: usize) -> Vec<(String, Vec<u8>)> {
    let l = proof.len();
    let mut out = vec![
        ("honest".to_string(), proof.to_vec()),
        ("cut-1".into(), proof[..l - 1].to_vec()),
        ("cut-8".into(), proof[..l - 8].to_vec()),
        ("cut-front-16".into(), proof[16..].to_vec()),
        ("cut-half".into(), proof[..l / 2].to_vec()),
        ("cut-to-3".into(), proof[..3].to_vec()),
        ("cut-to-0".into(), Vec::new()),
        ("extra-1".into(), [proof, &[0]].concat()),
        ("extra-8".into(), [proof, &[0; 8]].concat()),
        ("extra-32".into(), [proof, &[0; 32]].concat()),
        ("extra-front-16".into(), [&[0; 16], proof].concat()),
    ];
    let scalar_bytes = verifier::E::ZERO.to_bytes().len();
    let rate = scalar_bytes * (1 + verifier::layout::N_TABLES);
    let root = rate + scalar_bytes;
    for (name, byte) in [
        ("first", 0),
        ("log-memory-mid", 8),
        ("log-memory-high", 16),
        ("rate", rate),
        ("root-first", root),
        ("root-last", root + 31),
        ("last", l - 1),
    ] {
        for bit in [0, 7] {
            let mut w = proof.to_vec();
            w[byte] ^= 1 << bit;
            out.push((format!("flip-{name}-bit-{bit}"), w));
        }
    }
    let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ l as u64;
    for k in 0..random {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let bit = (state >> 11) as usize % (8 * l);
        let mut w = proof.to_vec();
        w[bit / 8] ^= 1 << (bit % 8);
        out.push((format!("random-{k}-bit-{bit}"), w));
    }
    out
}

/// What the crate `verifier` says of a proof; a panic is a rejection, silenced.
fn verdict(bytecode: &verifier::Bytecode, public: &[u8; 32], proof: &[u8]) -> bool {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let result =
        panic::catch_unwind(AssertUnwindSafe(|| verifier::verify_execution(bytecode, public, proof).is_ok())).unwrap_or(false);
    panic::set_hook(hook);
    result
}

fn le_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Writes the cases of every fixture under `fixtures` to `dir`; returns their stems and verdicts, in order.
pub fn cases(dir: &Path, fixtures: &Path) -> Vec<(String, bool)> {
    let mut found: Vec<_> = fs::read_dir(fixtures)
        .unwrap_or_else(|e| panic!("{}: {e}", fixtures.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("proof.bin").is_file())
        .collect();
    found.sort();
    assert!(!found.is_empty(), "no fixture under {}", fixtures.display());

    let mut list = Vec::new();
    for fixture in found {
        let name = fixture.file_name().unwrap().to_str().unwrap().to_string();
        assert!(!name.contains('_'), "{name}: a fixture name with `_`");
        let read = |file: &str| fs::read(fixture.join(file)).unwrap_or_else(|e| panic!("{name}/{file}: {e}"));
        let (bytecode, public, proof) = (read("bytecode.bin"), read("public_input.bin"), read("proof.bin"));
        assert!(bytecode.len() % 8 == 0, "{name}: bytecode.bin is not whole words");
        let words: Vec<u64> = bytecode.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
        let program = verifier::Bytecode::new(&words).unwrap_or_else(|e| panic!("{name}: bytecode: {e}"));
        let public_digest: [u8; 32] = public[..].try_into().unwrap_or_else(|_| panic!("{name}: public input not 32 bytes"));

        let (program_path, public_path) = (dir.join(format!("vm_{name}.program")), dir.join(format!("vm_{name}.public")));
        fs::write(&program_path, le_bytes(&native_vm::prepare(&words))).unwrap();
        fs::write(&public_path, &public).unwrap();
        let mut emit_case = |variant: &str, prog_path: &Path, pub_path: &Path, p: &[u8], expect: bool| {
            let stem = format!("vm_{name}_{variant}");
            let proof_path = dir.join(format!("{stem}.proof"));
            fs::write(&proof_path, p).unwrap();
            let text = format!(
                "expect {}\nwork {}\nprogram {}\npublic {}\nproof {}\n",
                u8::from(expect),
                native_vm::WORK_WORDS,
                prog_path.display(),
                pub_path.display(),
                proof_path.display()
            );
            fs::write(dir.join(format!("{stem}.case")), text).unwrap();
            list.push((stem, expect));
        };

        for (variant, p) in variants(&proof, RANDOM_FLIPS) {
            let expect = verdict(&program, &public_digest, &p);
            assert!(expect || variant != "honest", "vm_{name}_{variant}: the crate rejects the honest proof");
            emit_case(&variant, &program_path, &public_path, &p, expect);
        }

        // Public input mutations (first and last byte).
        for (suffix, byte, bit) in [("lo", 0usize, 0u32), ("hi", 31, 7)] {
            let mut p = public_digest;
            p[byte] ^= 1 << bit;
            let expect = verdict(&program, &p, &proof);
            assert!(!expect, "vm_{name}_flip-public-{suffix}: mutated public input still verifies");
            let p_path = dir.join(format!("vm_{name}_flip-public-{suffix}.public"));
            fs::write(&p_path, p).unwrap();
            emit_case(&format!("flip-public-{suffix}"), &program_path, &p_path, &proof, expect);
        }

        // Bytecode operand mutations: slot 4 of instruction 0 (word `4 * n_insts`) is an unconstrained operand
        // across every opcode, so the mutated bytecode remains a valid LeanISA encoding.
        let n_insts = words.len() >> 4;
        for (suffix, bit) in [("lo", 0u32), ("hi", 63)] {
            let mut w_bc = words.clone();
            w_bc[4 * n_insts] ^= 1u64 << bit;
            let mut_prog = verifier::Bytecode::new(&w_bc).unwrap_or_else(|e| panic!("{name}: mutated bytecode: {e}"));
            let expect = verdict(&mut_prog, &public_digest, &proof);
            assert!(!expect, "vm_{name}_flip-bytecode-{suffix}: mutated bytecode still verifies");
            let b_path = dir.join(format!("vm_{name}_flip-bytecode-{suffix}.program"));
            fs::write(&b_path, le_bytes(&native_vm::prepare(&w_bc))).unwrap();
            emit_case(&format!("flip-bytecode-{suffix}"), &b_path, &public_path, &proof, expect);
        }
    }
    list
}
