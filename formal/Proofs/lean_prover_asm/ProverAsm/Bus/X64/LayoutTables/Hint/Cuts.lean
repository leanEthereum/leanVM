module

public import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.Cfg.At2
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint
public import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint2
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakColumnsClosure2SizeHint2

/-!
# `keccak_columns`' `size_hint`: the cuts

`size_hint(&chain)` (`KeccakColumnsClosure2SizeHint.code`) calls the inner chain's (`…SizeHint2.code`) on the ten words
from the chain's 48, then adds the two outer ranges' lengths. The inner function has no frame: it uses 16 bytes below
RSP. Region 0 is the frame, region 1 the 24 bytes of the result, region 2 the chain, read-only: its words are numbers,
but the three addresses at 56, 88 and 96 (8, 40 and 48 in the inner chain).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The inner chain's words that are numbers: `lanes("in")`'s range `0..25`, `out`'s `0..36`, the tags. -/
def chainI : List Write :=
  [⟨2, 0, 8, .lit 1⟩, ⟨2, 16, 8, .lit 2⟩, ⟨2, 24, 8, .lit 0⟩, ⟨2, 32, 8, .lit 25⟩, ⟨2, 56, 8, .lit 1⟩,
    ⟨2, 64, 8, .lit 0⟩, ⟨2, 72, 8, .lit 36⟩]

/-- The chain's words that are numbers: the counts' range `0..30`, `inw`'s `0..27`, the tags, the inner chain's. -/
def chainO : List Write :=
  [⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩, ⟨2, 16, 8, .lit 30⟩, ⟨2, 24, 8, .lit 1⟩, ⟨2, 32, 8, .lit 0⟩,
    ⟨2, 40, 8, .lit 27⟩, ⟨2, 48, 8, .lit 1⟩]

/-- The inner function's entry. -/
def entryI : Cut2 := Cut2.entry 16 [(5, 24), (4, 80)] [] chainI 0 [2]

/-- The outer function's entry; the call returns to 61. -/
def entryO : Cut2 := Cut2.entry 48 [(5, 24), (4, 128)] [] chainO 61 [2]

/-- The outer function's cut: the call's return. -/
def cutsO : List Nat := [61]

/-- After the call: the inner result in the frame (ghosts 18 to 20), the result's address in RBX, the chain's in R14. -/
def c1 : Cut2 where
  i := 61
  rs := [(17, 56), (5, 24), (4, 128)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13),
    (.r15, .var 15)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 1⟩, ⟨0, 8, 8, .var 18⟩, ⟨0, 16, 8, .var 19⟩,
    ⟨0, 24, 8, .var 20⟩] ++ chainO
  dirty := [(0, 0, 48)]
  ro := [2]

end

end ProverAsm.Bus.X64.LayoutTables.Hint
