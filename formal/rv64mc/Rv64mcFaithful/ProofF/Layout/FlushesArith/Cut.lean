/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Cut

  **The cut predicates of `verifier::layout::flushes_arith`** (`Rv64mc.GenF.Verifier.Layout.FlushesArith`, 883
  instructions; `campaign/faithful/maps/flushes_arith.md`), in order from the entry, for the parts of `Parts.lean`.
  Each cut names, at its label, the frame's `sp` and saves, `sret` in `s1`, the callee-saved registers the rest of the
  function reads, the frame slots it reads, the ghost heap (the entry's live set and the blocks of the values built so
  far, each value's representation at its place, `Shared/Repr/Layout.lean`) and the Model's value built so far, a
  prefix of `Model.flushesArithRust`'s computation (`flushesArith_eq`).

  The cuts: the entry (`FlushesArithPre`, under `Fx`), `C70` (`state_step` and three operands), `C171` (both
  `memory_cols` done, the arms' dispatch at 172 in each arm's part), the multiplying arm's `C402`, `C490`, `C580`,
  `C668` (one product added and dropped each), the adding arm's `C300` (the first lane's sum), the arms' join `J772`
  (`result` at `sp + 0xf0`) and the return `CR` (label 880). The halt at label 882 (every inlined allocation's
  failure) is not a cut: the allocator sites' error branch goes to the part's `Stops`.

  The frame-independent pieces come from `Tables/Cut.lean`: `HeapAt` (the ghost heap at a cut), `sl` (a frame slot),
  `OpBuf` (an operands' buffer of `0x78` bytes, nothing in it yet) and `FormRegH` (a `Form` whose header is in
  registers). Every cut takes `D`, the bound on the ends of the blocks built since the entry and on the allocator's
  top, as an argument; `Parts.lean` instantiates it with the charges.

  ## Main definitions

  * `aF0`, `aF1`, `aF2`, `aF3`, `mLane`, `aSum`: `flushesArithRust`'s prefixes and `result`'s summands
  * `Fx`, `Saved`, `Base`, `Alc`, `Mid`
  * `C70`, `C171`, `C402`, `C490`, `C580`, `C668`, `C300`, `J772`, `CR`

  ## Main results

  * `aF3_full`: `memory` on `aF3` is `flushesArithRust`
  * `arithResult_true`, `arithResult_false`: `result` through `mLane` and `aSum`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Cut
import Rv64mcFaithful.ProofF.Layout.Flushes.Defs
import Rv64mc.GenF.Tmpl.Verifier.Layout.FlushesArith

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl OpBuf FormRegH)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

/-! ## The Model's prefixes of `flushes_arith` -/

/-- After `state_step(PC, FP)` on `Flushes::default()`. -/
def aF0 : Flushes := FlushesRust.stateStep {} ArithCol.pc ArithCol.fp

/-- After `bytecode(PC, CNT_BC, opcode, operands)`. -/
def aF1 (op : Nat) : Flushes := FlushesRust.bytecode aF0 ArithCol.pc ArithCol.cntBc op arithOperands

/-- After the first `memory_cols` (`prod(FP, O_A, 0)`, `CNT_A`, `VA`). -/
def aF2 (op : Nat) : Flushes :=
  FlushesRust.memoryCols (aF1 op) (prodRust ArithCol.fp ArithCol.oA 0) ArithCol.cntA ArithCol.va

/-- After the second `memory_cols` (`prod(FP, O_B, 0)`, `CNT_B`, `VB`). -/
def aF3 (op : Nat) : Flushes :=
  FlushesRust.memoryCols (aF2 op) (prodRust ArithCol.fp ArithCol.oB 0) ArithCol.cntB ArithCol.vb

/-- The products of the tower lane `k`, in the order `Form::sum` adds them. -/
def mLane (k : Nat) : List Form :=
  (towerLanesRust.getD k []).map fun x => prodRust (ArithCol.va.getD x.1 0) (ArithCol.vb.getD x.2.1 0) x.2.2

/-- The adding arm's lane `i`, `col(VA[i], 0) + col(VB[i], 0)`. -/
def aSum (i : Nat) : Form :=
  addRust (colRust (ArithCol.va.getD i 0) 0) (colRust (ArithCol.vb.getD i 0) 0)

theorem aF3_full (op : Nat) (mul : Bool) :
    FlushesRust.memory (aF3 op) (prodRust ArithCol.fp ArithCol.oC 0) ArithCol.cntC (arithResult mul) =
      flushesArithRust op mul := (flushesArith_eq op mul).symm

theorem arithResult_true : arithResult true = [formSumRust (mLane 0), formSumRust (mLane 1)] := rfl

theorem arithResult_false : arithResult false = [aSum 0, aSum 1] := rfl

/-! ## The run's fixed facts and the common part of every cut -/

/-- **The run's fixed facts**: the template and its link, the image's allocator and the two column slices the code
reads (`VA`, `VB`), the stack (`need` bytes below `top`, `sp = top - 0x1a0`), the entry's registers `R0` and memory
`m0`, the precondition and the ghost allocator at entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (sp : Word)
    (m0 : MachineState) (R0 : Reg → Word) (live : List Hole) (τ : Nat) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  dVA : DataWords env (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
    GenF.Verifier.Layout.FlushesArith.d_c16_493630ab_words
  dVB : DataWords env (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)
    GenF.Verifier.Layout.FlushesArith.d_c16_1f281a4e_words
  needLe : GenF.Needs.Verifier.Layout.FlushesArith ≤ need
  stk : env.stackLimit.toNat + need ≤ (sp + 0x1a0#64).toNat
  al : (sp + 0x1a0#64).toNat % 16 = 0
  win : WindowsH env (sp + 0x1a0#64) m0
  hsp : R0 .x2 = sp + 0x1a0#64
  pre : FlushesArithPre live [] τ R0 m0
  hheap : HeapPre env.alloc live [] τ m0

/-- **The saves** of the prologue (labels 1 to 13): `ra` at `sp + 0x198`, then `s0`, `s1`, `s2` to `s11`. -/
def Saved (sp : Word) (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl sp 0x198) = R0 .x1 ∧ M.getMem (sl sp 0x190) = R0 .x8 ∧ M.getMem (sl sp 0x188) = R0 .x9 ∧
    M.getMem (sl sp 0x180) = R0 .x18 ∧ M.getMem (sl sp 0x178) = R0 .x19 ∧ M.getMem (sl sp 0x170) = R0 .x20 ∧
    M.getMem (sl sp 0x168) = R0 .x21 ∧ M.getMem (sl sp 0x160) = R0 .x22 ∧ M.getMem (sl sp 0x158) = R0 .x23 ∧
    M.getMem (sl sp 0x150) = R0 .x24 ∧ M.getMem (sl sp 0x148) = R0 .x25 ∧ M.getMem (sl sp 0x140) = R0 .x26 ∧
    M.getMem (sl sp 0x138) = R0 .x27

/-- **What every cut before the epilogue says**: `sp`, the saves, `sret` in `s1` (label 16 on; the result is moved
there at 784 to 795, and `s1` is a scratch register after), the ghost heap, the memory written only where `StepW` of
the entry allows (the stack below the entry's `sp`, the allocator and its holes: never the entry's blocks in use,
the caller's stack or the result's slot), the static data and the code. -/
structure Base (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (B : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  hsp : r .x2 = sp
  saved : Saved sp R0 M
  sret : r .x9 = R0 .x10
  heap : HeapAt env live τ D B M g lv
  frame : FrameW (StepW env live (sp + 0x1a0#64)) m0 M
  static : env.Static M
  code : M.code = m0.code

/-- The allocator's static in `s6` and its `HoleList` in `s0` (from label 41 on). -/
def Alc (r : Reg → Word) : Prop := r .x22 = 0xa0002008#64 ∧ r .x8 = 0xa0002010#64

/-! ## Before `result` -/

/-- **After `state_step` and three operands** (label 70, F1's end): `aF0` at `sp + 0x18`; the operands' buffer
(`0x78` bytes) at `s4`, nothing in it yet; `col(O_A, 0)`, `col(O_B, 0)`, `col(O_C, 0)` at `sp + 0xc0`, `0xd8`,
`0x120`; `multiply` in `s2`, the opcode in `s3`. -/
def C70 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF ob c0 c1 c2, Base env sp R0 m0 live τ D (bF ++ [ob] ++ c0 ++ c1 ++ c2) r M g lv ∧ Alc r ∧
    r .x18 = R0 .x12 ∧ r .x19 = R0 .x11 ∧ FlushesAtH M (sl sp 0x18) aF0 bF ∧ OpBuf (r .x20) ob ∧
    FormAtH M (sl sp 0xc0) (arithOperands.getD 0 {}) c0 ∧ FormAtH M (sl sp 0xd8) (arithOperands.getD 1 {}) c1 ∧
    FormAtH M (sl sp 0x120) (arithOperands.getD 2 {}) c2

/-- **After both `memory_cols`** (label 171, F2's end; the dispatch on `multiply` at 172 is in each arm's part):
`aF3 opcode` at `sp + 0x18`, `multiply` in `s2`. -/
def C171 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base env sp R0 m0 live τ D bF r M g lv ∧ Alc r ∧ r .x18 = R0 .x12 ∧
    FlushesAtH M (sl sp 0x18) (aF3 (R0 .x11).toNat) bF

/-! ## `result` -/

/-- **What every cut inside `result` says**: `Base` with the `Flushes`' blocks and `result`'s temporaries `Bt`,
the allocator's registers, `aF3 opcode` at `sp + 0x18`. -/
def Mid (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (Bt : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base env sp R0 m0 live τ D (bF ++ Bt) r M g lv ∧ Alc r ∧ FlushesAtH M (sl sp 0x18) (aF3 (R0 .x11).toNat) bF

/-- **Multiplying, the first product added and dropped** (label 402, M1's end): lane 0's sum after one product, its
header in `s4`, `s5`, `s7` (`cap`, `ptr`, `len`), its capacity `4` (`add_scaled`'s regrowth from `0`); `s11 =
sp + 0x108` (the operand's slot). -/
def C402 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  R0 .x12 ≠ 0#64 ∧ ∃ bA, Mid env sp R0 m0 live τ D bA r M g lv ∧ r .x20 = 4#64 ∧ r .x27 = sl sp 0x108 ∧
    FormRegH M (r .x20) (r .x21) (r .x23) (formSumRust ((mLane 0).take 1)) bA

/-- **Multiplying, lane 0 summed** (label 490, M2's end): its header in `s5`, `s8`, `s7`; `s11 = sp + 0x108`. -/
def C490 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  R0 .x12 ≠ 0#64 ∧ ∃ b0, Mid env sp R0 m0 live τ D b0 r M g lv ∧ r .x27 = sl sp 0x108 ∧
    FormRegH M (r .x21) (r .x24) (r .x23) (formSumRust (mLane 0)) b0

/-- **Multiplying, lane 1's first product added and dropped** (label 580, M3's end): lane 0's header with its
capacity at `sp + 0x10`, its pointer and length in `s8`, `s7`; lane 1's sum after one product in `s5`, `s9`, `s10`,
its capacity `4`; `s11 = sp + 0x108`. -/
def C580 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  R0 .x12 ≠ 0#64 ∧ ∃ b0 b1, Mid env sp R0 m0 live τ D (b0 ++ b1) r M g lv ∧ r .x21 = 4#64 ∧
    r .x27 = sl sp 0x108 ∧ FormRegH M (M.getMem (sl sp 0x10)) (r .x24) (r .x23) (formSumRust (mLane 0)) b0 ∧
    FormRegH M (r .x21) (r .x25) (r .x26) (formSumRust ((mLane 1).take 1)) b1

/-- **Multiplying, lane 1's second product added and dropped** (label 668, M4's end): lane 0 as at `C580`; lane 1's
sum after two products in `s9`, `s10`, `s11`, its capacity `4`. -/
def C668 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  R0 .x12 ≠ 0#64 ∧ ∃ b0 b1, Mid env sp R0 m0 live τ D (b0 ++ b1) r M g lv ∧ r .x25 = 4#64 ∧
    FormRegH M (M.getMem (sl sp 0x10)) (r .x24) (r .x23) (formSumRust (mLane 0)) b0 ∧
    FormRegH M (r .x25) (r .x26) (r .x27) (formSumRust ((mLane 1).take 2)) b1

/-- **Adding, lane 0 summed** (label 300, A1's end): `col(VA[0], 0) + col(VB[0], 0)` at `sp + 0x120`. -/
def C300 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  R0 .x12 = 0#64 ∧ ∃ bA, Mid env sp R0 m0 live τ D bA r M g lv ∧ FormAtH M (sl sp 0x120) (aSum 0) bA

/-- **The arms' join** (label 772, M5's and A2's end): `result: [Form; 2]` at `sp + 0xf0`, `arithResult multiply`;
its first `Form`'s pointer and length also in `s3`, `s7` (which the drop at 796 reads). -/
def J772 (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ b0 b1, Mid env sp R0 m0 live τ D (b0 ++ b1) r M g lv ∧
    FormAtH M (sl sp 0xf0) ((arithResult (decide (R0 .x12 ≠ 0#64))).getD 0 {}) b0 ∧
    FormAtH M (sl sp 0x108) ((arithResult (decide (R0 .x12 ≠ 0#64))).getD 1 {}) b1 ∧
    r .x19 = M.getMem (sl sp 0xf8) ∧ r .x23 = M.getMem (sl sp 0x100)

/-! ## The return -/

/-- **The return** (label 880, the tail's end): `flushesArithRust opcode multiply` at `sret`, owning the blocks
built; `sp`, `ra` and the callee-saved registers restored; memory written only where `StepW` allows or in `sret`'s
48 bytes (the contract's `Out`). -/
def CR (env : EnvH) (sp : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ D : Nat)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bs, r .x2 = sp + 0x1a0#64 ∧ r .x1 = R0 .x1 ∧ r .x8 = R0 .x8 ∧ r .x9 = R0 .x9 ∧ r .x18 = R0 .x18 ∧
    r .x19 = R0 .x19 ∧ r .x20 = R0 .x20 ∧ r .x21 = R0 .x21 ∧ r .x22 = R0 .x22 ∧ r .x23 = R0 .x23 ∧
    r .x24 = R0 .x24 ∧ r .x25 = R0 .x25 ∧ r .x26 = R0 .x26 ∧ r .x27 = R0 .x27 ∧ HeapAt env live τ D bs M g lv ∧
    FlushesAtH M (R0 .x10) (flushesArithRust (R0 .x11).toNat (decide (R0 .x12 ≠ 0#64))) bs ∧
    FrameW (fun a => StepW env live (sp + 0x1a0#64) a ∨
      ((R0 .x10).toNat ≤ a.toNat ∧ a.toNat < (R0 .x10).toNat + GenF.Layouts.Flushes.byteSize)) m0 M ∧
    env.Static M ∧ M.code = m0.code

end Rv64mc.ProofF.Layout.FlushesArith
