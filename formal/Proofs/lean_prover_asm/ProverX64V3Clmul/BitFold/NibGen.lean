module

public import Elf.X64.Sym.Exec

/-!
# `BitFold::new`'s nibble tables as the symbolic executor writes them

One pass of the nibble loop (`ProverX64V3Clmul.BitFold`'s cut at `.LBB744_22`, output byte `o` the
ghost 30, the chunk's eight weights region 5) runs both inner loops of 32 bytes unrolled. Byte `i` of
table `h` is the `xor` of byte `o` of the weights `4 h + t` over the set bits `t` of `i % 16`, which
the code builds in RDI and R8 along four tests. These are the symbolic values the walk gives, rebuilt
with the executor's own constructors, so that a decision compares them with the walk's leaves:

- `wordSym t`: the limb `o / 8` of weight `t`, read back from the stack copy (`(%rsp,%rcx,8)`, the
  executor's conditional over three slots);
- `termSym t`: that limb shifted right by `8 (o % 8)` (`shrx`);
- `nibRdi t0 i`: RDI after the four tests of byte `i`, the weights from `t0`;
- `laneSym t0 q`: lane `q` of the 32 bytes, assembled from the bytes stored.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `o >> 3`, the limb of the output byte `o` (ghost 30). -/
def limbIdx : Sym := .bin .shr .W64 (.var 30) (.lit 3)

/-- Limb `o / 8` of weight `t` of the chunk (region 5, 24 bytes a weight). -/
def wordSym (t : Nat) : Sym :=
  .ite (.cmp .eq .W64 limbIdx (.lit 0)) (.load 5 (24 * t) 8)
    (.ite (.cmp .eq .W64 limbIdx (.lit 1)) (.load 5 (24 * t + 8) 8) (.load 5 (24 * t + 16) 8))

/-- The shift `8 (o % 8)`, as `leal (,%rbp,8), %edx; andl $56, %edx` computes it. -/
def shiftSym : Sym := mkBin .and .W32 (truncTo .W32 (mkBin .mul .W64 (.var 30) (.lit 8))) (.lit 56)

/-- `shrx`: limb `o / 8` of weight `t` shifted right by `8 (o % 8)`. -/
def termSym (t : Nat) : Sym := mkBin .shr .W64 (wordSym t) shiftSym

/-- R8 and RDI after the test of bit 0 of `i`. -/
def nibStep0 (t0 i : Nat) : Sym × Sym :=
  if i.testBit 0 then (termSym t0, truncTo .W32 (termSym t0)) else (.lit 0, .lit 0)

/-- RDI after the four tests of byte `i`, the weights from `t0`. -/
def nibRdi (t0 i : Nat) : Sym :=
  let p0 := nibStep0 t0 i
  let rdi1 := if i.testBit 1 then
      mkBin .merge .W8 (termSym (t0 + 1)) (mkBin .xor .W8 (termSym (t0 + 1)) p0.1)
    else p0.2
  let p2 := if i.testBit 2 then
      (termSym (t0 + 2), mkBin .merge .W8 rdi1 (mkBin .xor .W8 rdi1 (termSym (t0 + 2))))
    else (p0.1, rdi1)
  if i.testBit 3 then
    mkBin .merge .W8 (termSym (t0 + 3)) (mkBin .xor .W8 (termSym (t0 + 3)) (truncTo .W32 p2.2))
  else p2.2

/-- The byte stored for byte `i`: `movb %dil`. -/
def nibByte (t0 i : Nat) : Sym := truncTo .W8 (nibRdi t0 i)

/-- `n` bytes from byte `i` of a table, assembled as a load of them (`assemble`). -/
def nibAsm (t0 : Nat) : Nat → Nat → Sym
  | _, 0 => .lit 0
  | i, n + 1 => mkBin .add .W64 (mkBytes (nibByte t0 i) 0 1) (mkBin .shl .W64 (nibAsm t0 (i + 1) n) (.lit 8))

/-- Lane `q < 4` of the table of the weights from `t0`. -/
def laneSym (t0 q : Nat) : Sym := nibAsm t0 (8 * q) 8

end

end ProverX64V3Clmul.BitFold
