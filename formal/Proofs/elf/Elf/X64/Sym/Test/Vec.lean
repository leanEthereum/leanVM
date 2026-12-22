module

public import Elf.X64.Sym

/-!
# Vector blocks through the x86-64 symbolic executor

A hand-written AVX2 block shaped like a round of Keccak-f on four lanes at once, in the forms the
`x86v3clmul` tier's Keccak uses: five 32-byte loads, the column parity of θ (`vpxor`), a rotation
by one as a shift pair (`vpsrlq`, `vpaddq`, `vpor`), χ (`vpandn`, `vpxor`), ι from a broadcast
round constant (`vpbroadcastq`), aligned 32-byte stack slots (`vmovdqa`), a rotation by a byte
(`vpshufb` by a constant mask), 32-byte stores, and `vzeroupper`. A carry-less product
(`vpclmulqdq`), a qword unpack, 128-bit insert and extract, and the EVEX `vpternlogd`. The
soundness theorem's axioms; the lanes the executor computes and stores, and their values.
-/

namespace NativeRustcX64.Sym.Test.Vec

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- info: 'NativeRustcX64.Sym.exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exec_sound

/-- info: 'NativeRustcX64.Sym.stepAvx_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepAvx_ok

/-- A vector instruction of 64-bit addresses. -/
abbrev vins {w : AvxWidth} (op : AvxOperation w) : Directive := .instr (.avx .W64 w op)

/-- `off(%rdi)`. -/
abbrev at_ (off : Int64) : AddrExpr := ⟨some (.reg .rdi), none, .int64 off⟩

/-- `off(%rsp)`. -/
abbrev stk (off : Int64) : AddrExpr := ⟨some (.reg .rsp), none, .int64 off⟩

/-- `%ymmN`. -/
abbrev Y (r : RegMm) : AvxRegOrMem .W256 := .avx (.ymm r)

/-- `%xmmN`. -/
abbrev X (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

/-- A shift count by an immediate. -/
abbrev imm (k : Int64) : AvxShiftCount := .imm8 (.int64 k)

/-- The byte mask that rotates each 64-bit lane left by 8 bits. -/
def rol8Mask : List Sym := [.lit 0x0605040302010007, .lit 0x0e0d0c0b0a09080f,
  .lit 0x0605040302010007, .lit 0x0e0d0c0b0a09080f]

def blk : List Directive := [
  .label "R",
  vins (.vmovdqu (Y .mm0) (.mem (at_ 0))),
  vins (.vmovdqu (Y .mm1) (.mem (at_ 32))),
  vins (.vmovdqu (Y .mm2) (.mem (at_ 64))),
  vins (.vmovdqu (Y .mm3) (.mem (at_ 96))),
  vins (.vmovdqu (Y .mm4) (.mem (at_ 128))),
  -- θ: the column parity of the five rows
  vins (.vpxor (Y .mm5) (Y .mm0) (Y .mm1)),
  vins (.vpxor (Y .mm5) (Y .mm5) (Y .mm2)),
  vins (.vpxor (Y .mm5) (Y .mm5) (Y .mm3)),
  vins (.vpxor (Y .mm5) (Y .mm5) (Y .mm4)),
  -- its rotation left by one, `(c >> 63) | (c + c)`
  vins (.vpsrl .W64 (Y .mm6) (Y .mm5) (imm 63)),
  vins (.vpadd .W64 (Y .mm7) (Y .mm5) (Y .mm5)),
  vins (.vpor (Y .mm6) (Y .mm6) (Y .mm7)),
  vins (.vmovdqu (.mem (at_ 160)) (Y .mm6)),
  -- χ: `a ^ (~b & c)`
  vins (.vpandn (Y .mm8) (Y .mm1) (Y .mm2)),
  vins (.vpxor (Y .mm8) (Y .mm8) (Y .mm0)),
  -- ι: a round constant broadcast from memory
  vins (.vpbroadcast .W64 (Y .mm9) (.mem (at_ 192))),
  vins (.vpxor (Y .mm8) (Y .mm8) (Y .mm9)),
  vins (.vmovdqu (.mem (at_ 224)) (Y .mm8)),
  -- a spill to and reload from an aligned stack slot
  vins (.vmovdqa (.mem (stk 64)) (Y .mm8)),
  vins (.vmovdqa (Y .mm10) (.mem (stk 64))),
  -- a rotation left by a byte, by a constant byte mask
  vins (.vpshufb (Y .mm11) (Y .mm0) (Y .mm12)),
  -- a shift left by 44 and right by 20, combined
  vins (.vpsll .W64 (Y .mm13) (Y .mm0) (imm 44)),
  vins (.vzeroupper : AvxOperation .W256)]

/-- RDI at a 256-byte input, RSP at a 128-byte frame whose base is 32-aligned (`alignFact`, a
bound a proof adds with `Match.withBound`); YMM12 the rotation mask. -/
def start : SState :=
  ((init [256, 128] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]).withBound (alignFact 1 32).1
    (alignFact 1 32).2).setVReg .mm12 rol8Mask

sym_block blk_exec := exec blk start

/-- Row `i`'s lane `j` as the executor names it: the 8 bytes it loads. -/
abbrev row (i j : Nat) : Sym := .load 0 (32 * i + 8 * j) 8

/-- Lane `j` of θ's parity. -/
def par (j : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (row 0 j) (row 1 j)) (row 2 j))
    (row 3 j)) (row 4 j)

/-- The rotated parity, lane by lane. -/
example : (exec blk start).map (fun r => loadSym r.1.mem 0 (160 + 8 * 2) 8) =
    some (.bin .or .W64 (.bin .shr .W64 (par 2) (.lit 63)) (.bin .add .W64 (par 2) (par 2))) := by
  rw [blk_exec]
  rfl

/-- χ and ι, lane by lane: the round constant is the broadcast qword. -/
example : (exec blk start).map (fun r => loadSym r.1.mem 0 (224 + 8 * 3) 8) =
    some (.bin .xor .W64 (.bin .xor .W64 (.bin .and .W64 (.un .not .W64 (row 1 3)) (row 2 3))
      (row 0 3)) (.load 0 192 8)) := by
  rw [blk_exec]
  rfl

/-- The aligned reload has the spilled lanes; the byte shuffle is a rotation right by 56 bits; the
shift is a shift; `vzeroupper` then leaves the low two lanes. -/
example : (exec blk start).map (fun r =>
    ((r.1.vreg .mm10).map (·.length), r.1.vreg .mm11, r.1.vreg .mm13)) =
    some (some 2, some [.bin .ror .W64 (row 0 0) (.lit 56), .bin .ror .W64 (row 0 1) (.lit 56)],
      some [.bin .shl .W64 (row 0 0) (.lit 44), .bin .shl .W64 (row 0 1) (.lit 44)]) := by
  rw [blk_exec]
  rfl

/-- An aligned access at an offset that is not a multiple of its size is not followed. -/
example : exec [vins (.vmovdqa (Y .mm2) (.mem (stk 72)))] start = none := by
  rfl

/-- Nor is one in a region whose base is not known aligned. -/
example : exec [vins (.vmovdqa (Y .mm2) (.mem (at_ 0)))] start = none := by
  rfl

/-- A carry-less product of the high qwords of each block, a qword unpack, a 128-bit insert and
extract, and the EVEX three-way xor. -/
def blk2 : List Directive := [
  vins (.vmovdqu (Y .mm0) (.mem (at_ 0))),
  vins (.vmovdqu (Y .mm1) (.mem (at_ 32))),
  vins (.vpclmulqdq (Y .mm2) (Y .mm0) (Y .mm1) (.int64 0x11)),
  vins (.vpunpckl .W64 (Y .mm3) (Y .mm0) (Y .mm1)),
  vins (.vextracti128 (X .mm4) (Y .mm0) (.int64 1)),
  vins (.vinserti128 (Y .mm5) (Y .mm1) (X .mm4) (.int64 0)),
  vins (.vpternlogd (Y .mm6) (Y .mm0) (Y .mm1) (.int64 0x96))]

def start2 : SState := (init [64] [(.rdi, .ptr 0 0)]).setVReg .mm6 (mkLanes 8 (.vreg .mm6))

sym_block blk2_exec := exec blk2 start2

example : (exec blk2 start2).map (fun r =>
    (r.1.vreg .mm2, r.1.vreg .mm3, r.1.vreg .mm5)) =
    some (some [.bin .clmul .W64 (row 0 1) (row 1 1), .bin .clmulhi .W64 (row 0 1) (row 1 1),
        .bin .clmul .W64 (row 0 3) (row 1 3), .bin .clmulhi .W64 (row 0 3) (row 1 3)],
      some [row 0 0, row 1 0, row 0 2, row 1 2],
      some [row 0 2, row 0 3, row 1 2, row 1 3]) := by
  rw [blk2_exec]
  rfl

/-! ## The values -/

/-- A lane of a carry-less product: the low and high halves of `BitVec.clmul`. -/
example [Kraken.Labels] (env : Env) (x y : Sym) :
    ((Sym.bin .clmulhi .W64 x y).eval env ++ (Sym.bin .clmul .W64 x y).eval env) =
      BitVec.clmul (x.eval env) (y.eval env) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sym.eval, BinOp.apply, ext, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  split
  · simp only [show i < 64 by omega, decide_true, Bool.true_and]
  · simp only [show i - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 + (i - 64) = i by omega]

theorem ternaryLogic_96 (a b c : BitVec 64) : BitVec.ternaryLogic a b c 0x96 = a ^^^ b ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ternaryLogic, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

variable [Kraken.Labels] (env : Env)

/-- The three-way xor's lanes. -/
example (x y z : Sym) :
    (ternSym 0x96 x y z).eval env = x.eval env ^^^ y.eval env ^^^ z.eval env := by
  rw [eval_ternSym, ternaryLogic_96]

end NativeRustcX64.Sym.Test.Vec
