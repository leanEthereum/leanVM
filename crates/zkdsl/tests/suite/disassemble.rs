//! `disassemble` must render every one of the six opcodes without panicking,
//! so it stays usable for the `DBG_DISASM` workflow (a failed guest `assert`
//! surfaces as a write-once conflict, and the pc is all you get).

use isa::{DerefMode, KeccakFlags, Op};
use verifier::E;
use zkdsl::disassemble;

/// A hand-assembled program holding each opcode, one line an instruction.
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
