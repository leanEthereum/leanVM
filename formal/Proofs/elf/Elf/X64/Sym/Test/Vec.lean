module

public import Elf.X64.Sym

/-!
# A vector block through the x86-64 symbolic executor

A hand-written AVX block shaped like a round of Keccak-f on four lanes at once: five 32-byte
loads, the column parity of theta (`vpternlogd $0x96`, a three-way xor), a chi step
(`vpternlogd $0xd2`, `a ^ (~b & c)`), 32-byte stores, a dword addition (`vpaddd`), moves between
the vector and general registers, a 16-byte legacy SSE move that keeps the upper lanes, and
`vzeroupper`. The soundness theorems' axioms; the lanes the executor computes and stores, and
their values.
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

/-- info: 'NativeRustcX64.Sym.extractLsb'_packedBinOp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms extractLsb'_packedBinOp

/-- A vector instruction of 64-bit addresses. -/
abbrev vins {w : AvxWidth} (op : AvxOperation w) : Directive := .instr (.avx .W64 w op)

/-- An instruction of 64-bit addresses. -/
abbrev ins {w : Width} (op : Operation w) : Directive := .instr (.regular .W64 w op)

/-- `off(%rdi)`. -/
abbrev at_ (off : Int64) : AddrExpr := ⟨some (.reg .rdi), none, .int64 off⟩

/-- `%ymmN`. -/
abbrev Y (r : RegMm) : AvxReg .W256 := .ymm r

/-- `%xmmN`. -/
abbrev X (r : RegMm) : AvxReg .W128 := .xmm r

def blk : List Directive := [
  .label "R",
  vins (.vmovdqu (.avx (Y .mm0)) (.mem (at_ 0))),
  vins (.vmovdqu (.avx (Y .mm1)) (.mem (at_ 32))),
  vins (.vmovdqu (.avx (Y .mm2)) (.mem (at_ 64))),
  vins (.vmovdqu (.avx (Y .mm3)) (.mem (at_ 96))),
  vins (.vmovdqu (.avx (Y .mm4)) (.mem (at_ 128))),
  -- theta: the column parity of the five rows, two three-way xors
  vins (.vmovdqu (.avx (Y .mm5)) (.avx (Y .mm0))),
  vins (.vpternlogd (.avx (Y .mm5)) (.avx (Y .mm1)) (.avx (Y .mm2)) (.int64 0x96)),
  vins (.vpternlogd (.avx (Y .mm5)) (.avx (Y .mm3)) (.avx (Y .mm4)) (.int64 0x96)),
  vins (.vmovdqu (.mem (at_ 160)) (.avx (Y .mm5))),
  -- chi: a ^ (~b & c)
  vins (.vmovdqu (.avx (Y .mm6)) (.avx (Y .mm0))),
  vins (.vpternlogd (.avx (Y .mm6)) (.avx (Y .mm1)) (.avx (Y .mm2)) (.int64 0xd2)),
  vins (.vmovdqu (.mem (at_ 192)) (.avx (Y .mm6))),
  -- dwords added, from memory
  vins (.vpaddd (.avx (Y .mm7)) (.avx (Y .mm0)) (.mem (at_ 32))),
  -- lane 1 of row 0 through RAX into a cleared register
  vins (.vmovOut .W64 (.reg (.low .rax .W64)) (X .mm1)),
  vins (.vmovIn .W64 (X .mm8) (.reg (.low .rax .W64))),
  -- a legacy SSE move keeps the upper lanes of its destination
  vins (.movdqu (.avx (X .mm0)) (.avx (X .mm4))),
  vins (.vmovdqu (.mem (at_ 224)) (.avx (Y .mm0))),
  vins (.vzeroupper : AvxOperation .W256)]

/-- RDI at the start of a 256-byte region: five 32-byte rows, then room for three. -/
def start : SState := init [256] [(.rdi, .ptr 0 0)]

sym_block blk_exec := exec blk start

/-- Row `i`'s lane `j` as the executor names it: the 8 bytes it loads. -/
abbrev row (i j : Nat) : Sym := .load 0 (32 * i + 8 * j) 8

/-- The theta parity stores, lane by lane, the xor of the five rows' lanes. -/
example : (exec blk start).map (fun r => loadSym r.1.mem 0 (160 + 8 * 2) 8) =
    some (ternSym 0x96 (ternSym 0x96 (row 0 2) (row 1 2) (row 2 2)) (row 3 2) (row 4 2)) := by
  rw [blk_exec]
  rfl

/-- Chi stores `a ^ (~b & c)` of rows 0, 1, 2, lane by lane. -/
example : (exec blk start).map (fun r => loadSym r.1.mem 0 (192 + 8 * 3) 8) =
    some (ternSym 0xd2 (row 0 3) (row 1 3) (row 2 3)) := by
  rw [blk_exec]
  rfl

/-- `vmovq` to RAX reads lane 0 of row 1, and back into a register whose other lanes are cleared;
after `vzeroupper` the `vpaddd` result keeps two lanes. -/
example : (exec blk start).map (fun r => (r.1.reg .rax, r.1.vreg .mm8, (r.1.vreg .mm7).map (·.length))) =
    some (some (row 1 0), some [row 1 0], some 2) := by
  rw [blk_exec]
  rfl

/-- The legacy move writes lanes 0 and 1 and keeps lanes 2 and 3 of row 0, which the store reads;
`vzeroupper` then leaves only the low two lanes of every register. -/
example : (exec blk start).map (fun r =>
    (loadSym r.1.mem 0 224 8, loadSym r.1.mem 0 (224 + 16) 8, r.1.vreg .mm0)) =
    some (row 4 0, row 0 2, some [row 4 0, row 4 1]) := by
  rw [blk_exec]
  rfl

/-- A block that reads a register it does not write first: its lanes the atoms `Sym.vreg`
(`Match.withVReg`, `vecOk_vreg`). -/
def blk2 : List Directive := [
  vins (.vpternlogd (.avx (Y .mm9)) (.avx (Y .mm9)) (.mem (at_ 0)) (.int64 0x3c)),
  vins (.vmovdqu (.mem (at_ 32)) (.avx (Y .mm9)))]

/-- RDI at the start of a 64-byte region; YMM9 live. -/
def start2 : SState := (init [64] [(.rdi, .ptr 0 0)]).setVReg .mm9 (mkLanes 8 (.vreg .mm9))

sym_block blk2_exec := exec blk2 start2

/-- The executor computes on the register's atoms and stores the result's lanes. -/
example : (exec blk2 start2).map (fun r => loadSym r.1.mem 0 (32 + 8) 8) =
    some (ternSym 0x3c (.vreg .mm9 1) (.vreg .mm9 1) (row 0 1)) := by
  rw [blk2_exec]
  rfl

/-- `off(%rsp)`. -/
abbrev stk (off : Int64) : AddrExpr := ⟨some (.reg .rsp), none, .int64 off⟩

/-- Aligned 32-byte stack slots: a spill and a reload, then a 16-byte aligned legacy load. -/
def blk3 : List Directive := [
  vins (.vmovdqu (.avx (Y .mm1)) (.mem (at_ 0))),
  vins (.vmovdqa32 (.mem (stk 64)) (.avx (Y .mm1))),
  vins (.vmovdqa32 (.avx (Y .mm2)) (.mem (stk 64))),
  vins (.movdqa (.avx (X .mm2)) (.mem (stk 80)))]

/-- RDI at a 32-byte input, RSP at a 128-byte frame whose base is 32- and so 16-aligned
(`alignFact`, bounds a proof adds with `Match.withBound`, one per access size). -/
def start3 : SState :=
  ((init [32, 128] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 0)]).withBound (alignFact 1 32).1
    (alignFact 1 32).2).withBound (alignFact 1 16).1 (alignFact 1 16).2

sym_block blk3_exec := exec blk3 start3

/-- The reload has the spilled lanes; the legacy load replaces the low two and keeps the others. -/
example : (exec blk3 start3).map (fun r => r.1.vreg .mm2) =
    some (some [row 0 2, row 0 3, row 0 2, row 0 3]) := by
  rw [blk3_exec]
  rfl

/-- An aligned access at an offset that is not a multiple of its size is not followed. -/
example : exec [vins (.vmovdqa32 (.avx (Y .mm2)) (.mem (stk 72)))] start3 = none := by
  rfl

/-- Nor is one in a region whose base is not known aligned. -/
example : exec [vins (.vmovdqa32 (.avx (Y .mm2)) (.mem (at_ 0)))] start3 = none := by
  rfl

/-- The byte mask that rotates each 64-bit lane left by 8 bits (Keccak's `rho` by a byte). -/
def rol8Mask : List Sym := [.lit 0x0605040302010007, .lit 0x0e0d0c0b0a09080f]

/-- A byte shuffle by a mask of literal lanes: the rotation it is, and one that is not one. -/
def blk4 : List Directive := [
  vins (.vmovdqu (.avx (X .mm0)) (.mem (at_ 0))),
  vins (.pshufb (.avx (X .mm0)) (.avx (X .mm1))),
  vins (.vmovdqu (.avx (X .mm2)) (.mem (at_ 0))),
  vins (.pshufb (.avx (X .mm2)) (.avx (X .mm3)))]

/-- XMM1 holds the rotation mask, XMM3 a mask that repeats byte 0 of each half. -/
def start4 : SState :=
  ((init [32] [(.rdi, .ptr 0 0)]).setVReg .mm1 rol8Mask).setVReg .mm3
    [.lit 0x0000000000000000, .lit 0x0808080808080808]

sym_block blk4_exec := exec blk4 start4

/-- The rotation mask rotates each lane right by 56 bits, that is left by 8. -/
example : (exec blk4 start4).map (fun r => r.1.vreg .mm0) =
    some (some [.bin .ror .W64 (row 0 0) (.lit 56), .bin .ror .W64 (row 0 1) (.lit 56)]) := by
  rw [blk4_exec]
  rfl

/-- The other mask's lanes are put together byte by byte. -/
example : (exec blk4 start4).map (fun r => (r.1.vreg .mm2).map (·.length)) = some (some 2) := by
  rw [blk4_exec]
  rfl

/-! ## The values -/

theorem ternaryLogic_96 (a b c : BitVec 64) : BitVec.ternaryLogic a b c 0x96 = a ^^^ b ^^^ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ternaryLogic, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem ternaryLogic_d2 (a b c : BitVec 64) :
    BitVec.ternaryLogic a b c 0xd2 = a ^^^ (~~~b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_ternaryLogic, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi, Bool.true_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

variable [Labels] (env : Env)

/-- The stored theta parity's value: the xor of the five rows' lanes. -/
example (j : Nat) :
    (ternSym 0x96 (ternSym 0x96 (row 0 j) (row 1 j) (row 2 j)) (row 3 j) (row 4 j)).eval env =
      (row 0 j).eval env ^^^ (row 1 j).eval env ^^^ (row 2 j).eval env ^^^ (row 3 j).eval env ^^^
        (row 4 j).eval env := by
  rw [eval_ternSym, eval_ternSym, ternaryLogic_96, ternaryLogic_96]

/-- The stored chi lane's value. -/
example (j : Nat) :
    (ternSym 0xd2 (row 0 j) (row 1 j) (row 2 j)).eval env =
      (row 0 j).eval env ^^^ (~~~(row 1 j).eval env &&& (row 2 j).eval env) := by
  rw [eval_ternSym, ternaryLogic_d2]

end NativeRustcX64.Sym.Test.Vec
