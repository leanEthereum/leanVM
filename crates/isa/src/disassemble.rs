//! A bytecode disassembler, for the `DBG_DISASM` dump of the guest.

use std::collections::HashMap;
use std::fmt::Write;

use verifier::{E, K};

use crate::{DerefMode, Op, pretty_integer};

/// Render compiled bytecode as a human-readable disassembly. `fp[k]` is the cell
/// `m[fp·gᵏ]` (frame offset `k`); `*(p·gᵝ)` is the dereferenced cell. `SET`
/// constants that are small g-powers (code addresses, indices) show as `gʲ`.
pub fn disassemble(prog: &[Op]) -> String {
    // Reverse index for small g-powers, to pretty-print code addresses/indices.
    let mut gmap: HashMap<K, usize> = HashMap::new();
    let mut acc = K::ONE;
    for j in 0..(prog.len() + 512) {
        gmap.entry(acc).or_insert(j);
        acc = acc * K(2);
    }
    // A machine word is 192-bit; K-valued immediates (both high limbs zero) may be small
    // g-powers (code addresses, indices), shown as `gʲ`.
    let kfmt = |k: E| match (k.c1, k.c2) {
        (0, 0) => match gmap.get(&K(k.c0)) {
            Some(j) => format!("g^{j}"),
            None => format!("0x{:016x}", k.c0),
        },
        _ => format!("0x{:016x}{:016x}{:016x}", k.c2, k.c1, k.c0),
    };

    let mut out = String::new();
    for (pc, op) in prog.iter().enumerate() {
        let line = match op {
            Op::Set { o, k } => format!("SET    fp[{o}] = {}", kfmt(*k)),
            Op::Xor { a, b, c } => format!("XOR    fp[{c}] = fp[{a}] ^ fp[{b}]"),
            Op::Mul { a, b, c } => format!("MUL    fp[{c}] = fp[{a}] * fp[{b}]"),
            Op::Deref { o1, o2, o3, mode } => {
                let src = match mode {
                    DerefMode::Cell => format!("fp[{o3}]"),
                    DerefMode::Pc => "g²·pc".to_string(),
                    DerefMode::Fp => "fp".to_string(),
                };
                format!("DEREF  *(fp[{o1}]·g^{o2}) = {src}  [{mode:?}]")
            }
            Op::Jump { oc, od, of } => {
                format!("JUMP   if fp[{oc}]≠0: pc=fp[{od}], fp=fp[{of}]")
            }
            Op::Keccak {
                m,
                tail,
                b8,
                cap,
                out,
                x,
                flags,
            } => format!(
                "KECCAK fp[{out}..+{}] = keccak_f(fp[{}],fp[{}],fp[{}],fp[{}], tail=fp[{tail}..+4], b8=fp[{b8}], cap=fp[{cap}..+4], x=fp[{}..+2],fp[{}..+2]) {flags:?}",
                flags.written(),
                m[0],
                m[1],
                m[2],
                m[3],
                x[0],
                x[1],
            ),
        };
        writeln!(out, "{:>6}  {line}", pretty_integer(pc)).unwrap();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::KeccakFlags;

    /// A failed guest `assert` surfaces as a write-once conflict at a pc, which only the disassembly explains: it renders
    /// each opcode, one line an instruction.
    #[test]
    fn disassemble_covers_every_opcode() {
        let prog = [
            Op::Set {
                o: 1,
                k: E::new(4, 0, 0),
            },
            Op::Set {
                o: 2,
                k: E::new(1, 2, 3),
            },
            Op::Xor { a: 1, b: 2, c: 3 },
            Op::Mul { a: 1, b: 2, c: 3 },
            Op::Deref {
                o1: 1,
                o2: 2,
                o3: 3,
                mode: DerefMode::Pc,
            },
            Op::Jump { oc: 1, od: 2, of: 3 },
            Op::Keccak {
                m: [1, 2, 3, 4],
                tail: 5,
                b8: 6,
                cap: 7,
                out: 8,
                x: [9, 10],
                flags: KeccakFlags {
                    two: true,
                    ..KeccakFlags::default()
                },
            },
        ];
        let text = disassemble(&prog);
        assert_eq!(text.lines().count(), prog.len());
        assert!(text.contains("= g^2"), "a small g-power is shown as one: {text}");
        for mnemonic in ["SET", "XOR", "MUL", "DEREF", "JUMP", "KECCAK"] {
            assert!(text.contains(mnemonic), "disassembly is missing {mnemonic}");
        }
    }
}
