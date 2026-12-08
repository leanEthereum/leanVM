//! `disassemble` must render every one of the seven opcodes without panicking,
//! so it stays usable for the `DBG_DISASM` workflow (a failed guest `assert`
//! surfaces as a write-once conflict, and the pc is all you get).

use crate::common::compile;
use isa::pretty_integer;
use zkdsl_compiler::{disassemble, parse};

#[test]
fn disassemble_covers_every_opcode() {
    let src = "\
@inline
def pack64x2(a, b):
    assert_in_k(a, b)
    return a + 18446744073709551616 * b

def main():
    buff = HeapBuf(6)
    buff[1] = 1
    buff[GEN] = GEN
    for i in mul_range(1, GEN ** 4):
        buff[i * GEN ** 2] = buff[i] * buff[i * GEN]
    h = StackBuf(2)
    h[0] = 5
    h[1] = 7
    d = StackBuf(2)
    keccak(h, h, d)
    range_check(h[0], h[1], 0, 0)
    packed = pack64x2(5, 7)
    p = 1
    p[1] = buff[GEN ** 4] + packed
    p[GEN] = d[0]
    return
";

    let program = compile(&parse(src).expect("parse"));

    println!("\n=== zkDSL source ===\n{src}");
    println!(
        "=== compiled ISA ({} instructions) ===",
        pretty_integer(program.prog.len())
    );
    let text = disassemble(&program.prog);
    print!("{text}");

    for mnemonic in ["SET", "XOR", "MUL", "DEREF", "JUMP", "KECCAK", "RANGE"] {
        assert!(text.contains(mnemonic), "disassembly is missing {mnemonic}");
    }
}
