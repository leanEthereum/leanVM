/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsLow

  **Part B34 of `verify_bus_balance`, its loop's state** (wave B2): `padding_weight`'s low part over the point's
  first `i` scalars (labels 3034 to 3147 compute it, one scalar an iteration), the block's facts that hold from
  label 3022 to `Pw`, and the loop's head at 3034.

  ## Main definitions

  * `lowTo`: `padding_weight`'s low part over the first `i` scalars
  * `Bd`: side `k`'s block `j`'s facts past its checks at 3018 and 3021
  * `Lh`: the loop's head at label 3034, scalar `i`

  ## Main results

  * `lowTo_zero`, `lowTo_succ`: the fold scalar by scalar
  * `step_limbs`: one scalar's step on limbs, as two `Model.eMul`s
  * `pw_mk`: `Pw` from `Core` past the block's `add_scaled`, the block's facts and the words
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)
open Rv64mc.ProofF.Layout.FormEval (FormFail)

/-- **`padding_weight`'s low part over the point's first `i` scalars** (`rows` the block's). -/
def lowTo (pt : List E) (rows i : Nat) : E :=
  (pt.take i).zipIdx.foldl (fun pad (rk : E × ℕ) => (1 + Model.bitE (BitVec.ofNat 64 rows) rk.2) * rk.1 +
    (1 + Model.bitE (BitVec.ofNat 64 rows) rk.2 + rk.1) * pad) 1

theorem lowTo_zero (pt : List E) (rows : Nat) : lowTo pt rows 0 = 1 := by simp [lowTo]

theorem lowTo_succ (pt : List E) (rows : Nat) {i : Nat} (hi : i < pt.length) :
    lowTo pt rows (i + 1) = (1 + Model.bitE (BitVec.ofNat 64 rows) i) * pt[i] +
      (1 + Model.bitE (BitVec.ofNat 64 rows) i + pt[i]) * lowTo pt rows i := by
  rw [lowTo, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.zipIdx_append,
    List.foldl_append, List.length_take, Nat.min_eq_left (by omega)]
  simp [lowTo]

/-- **One scalar's step on limbs**: `(1 + bit(n, i)) r + (1 + bit(n, i) + r) pad` as the sum of two products, the
bit's complement `c` times `r`, and `(c + r_0, r_1)` times `pad`. -/
theorem step_limbs (n : BitVec 64) (i : Nat) (r pad : E) :
    Model.limbs ((1 + Model.bitE n i) * r + (1 + Model.bitE n i + r) * pad) =
      Model.eAdd (Model.eMul ((n >>> (i % 64) ^^^ 18446744073709551615#64) &&& 1#64, 0#64) (Model.limbs r))
        (Model.eMul (((n >>> (i % 64) ^^^ 18446744073709551615#64) &&& 1#64) ^^^ (Model.limbs r).1,
          (Model.limbs r).2) (Model.limbs pad)) := by
  rw [← Model.eAdd_eq, ← Model.eMul_eq, ← Model.eMul_eq, ← Model.eAdd_eq (1 + _) r, limbs_one_bit]
  simp only [Model.eAdd, BitVec.zero_xor]

section

variable (l : Model.LayoutRust) (bc : Model.BytecodeRust) (t : Model.TState)

/-- **Side `k`'s block `j` (`b`) past its checks at 3018 and 3021**: `AsForm`'s Model and checks, the owner within
the tables, `log_rows` within the point. -/
structure Bd (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E)
    (S : SideVals) (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) : Prop where
  block : (sideBlocks l k)[j]? = some b
  jlt : j < min S.tsel.length (sideBlocks l k).length
  model : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range k, ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2
  blocks_ok : ∀ b' ∈ (sideBlocks l k).take j, ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
    (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
    V.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding)
  blk_owner : ¬ fs.length ≤ b.owner
  blk_side : ¬ (fs.getD b.owner []).length ≤ k
  blk_coords : ¬ (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1.length < b.coordinates.length
  blk_table : ¬ l.tables.length ≤ b.owner
  blk_rows : ¬ V.mid.pt.length < b.logRows

end

section

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **The block's frame words from label 3034 to `Pw`**: `j` at `sp + 0x190`, the partial total `pr` at `sp + 0x198`,
`sp + 0x188`, the selector at `sp + 0x1a8`, `sp + 0x1a0`, the block's form at `sp + 0x520` (owning `bfb`, capacity
`partialCap b |coords|`). -/
structure Bw (bfb : List Hole) (V : Bcv) (fp0 fp1 : List E) (k : Nat) (S : SideVals) (j : Nat) (b : BusBlock)
    (pr : E) : Prop where
  blk : m.getMem (spOf R0 + 0x190#64) = BitVec.ofNat 64 j
  part : (m.getMem (spOf R0 + 0x198#64), m.getMem (spOf R0 + 0x188#64)) = Model.limbs pr
  sel : (m.getMem (spOf R0 + 0x1a8#64), m.getMem (spOf R0 + 0x1a0#64)) = Model.limbs (S.tsel.getD j 0)
  form : FormAtH m (spOf R0 + 0x520#64) (Model.blockFormRust b (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2) bfb ∧
    m.getMem (spOf R0 + 0x520#64) = BitVec.ofNat 64 (partialCap b b.coordinates.length)

/-- **The loop's head, label 3034**, scalar `i < log_rows` of side `k`'s block `j` (`b`): `Core` past the block's
`add_scaled` at some registers, the block's facts and frame words, `log_rows`, `rows` and the owner at `sp + 0x1b8`,
`sp + 0x1b0`, `sp + 0x180`; the stack pointer, `i` at `x19`, scalar `i`'s second word at `x18`, the low part so far
as `x21`, `x23`, `rows` and `log_rows` at `x12`, `x11`. -/
structure Lh (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm bt bfb : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fs : List (List Form)) (ts : List E) (S : SideVals)
    (j : Nat) (b : BusBlock) (fj : List (List Form)) (pr : E) (i : Nat) : Prop where
  core : ∃ R, Core env l bs live0 R0 m0 τ0 live R m bc bL wb bp bm bk bb bfs bfm bt bfb V tb fp0 fp1 k ts S
    (blocksTo l V.mid.pt k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
    (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
      alignSize (4 * GenF.Layouts.E.byteSize))
  bd : Bd l bc t V tb fp0 fp1 k fs ts S j b fj pr
  bw : Bw l R0 m bfb V fp0 fp1 k S j b pr
  words : m.getMem (spOf R0 + 0x1b8#64) = BitVec.ofNat 64 b.logRows ∧
    m.getMem (spOf R0 + 0x1b0#64) = BitVec.ofNat 64 b.rows ∧ m.getMem (spOf R0 + 0x180#64) = BitVec.ofNat 64 b.owner
  sp : regs .x2 = spOf R0
  idx : regs .x19 = BitVec.ofNat 64 i ∧ i < b.logRows
  ptr : regs .x18 = m.getMem (spOf R0 + 0x2e0#64) + BitVec.ofNat 64 (16 * i) + 8#64
  low : (regs .x21, regs .x23) = Model.limbs (lowTo V.mid.pt b.rows i)
  rows : regs .x12 = BitVec.ofNat 64 b.rows ∧ regs .x11 = BitVec.ofNat 64 b.logRows

end

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}

/-- **`Pw` from `Core` past the block's `add_scaled`** (at any registers), the block's facts and frame words, and
`Pw`'s registers. -/
theorem pw_mk {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv}
    {tb : Model.TState} {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {b : BusBlock} {fj : List (List Form)} {pr : E} {R : Reg → Word}
    (hC : Core env l bs live0 R0 m0 τ0 live R m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)))
    (hd : Bd l bc t B tb fp0 fp1 k fs ts S j b fj pr) (hw : Bw l R0 m bfb B fp0 fp1 k S j b pr)
    (r2 : regs .x2 = spOf R0) (ra : regs .x26 = allocW env ∧ regs .x27 = allocW env + 8#64)
    (low : (regs .x21, regs .x21 ^^^ regs .x22) = Model.limbs (lowTo B.mid.pt b.rows b.logRows))
    (owner : regs .x13 = BitVec.ofNat 64 b.owner ∧ regs .x10 = BitVec.ofNat 64 (16 * b.owner))
    (rows : regs .x12 = BitVec.ofNat 64 b.rows ∧ regs .x11 = BitVec.ofNat 64 b.logRows) :
    Pw env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j b fj pr :=
  ⟨⟨r2, hC.fr.frame, hC.fr.saved, hC.fr.proof⟩, ⟨hC.sd.res, ra, hC.sd.tables, hC.sd.alloc_slots⟩, hd.block, low,
    owner, rows, ⟨hw.blk, hd.jlt⟩, hw.part, hw.sel, hw.form, hC.loop, hC.records, hC.layouts, hC.rest, hC.forms,
    hC.totals, hC.perm, hC.allocator, hC.budget.imp fun τ hτ => ⟨hτ.1, by omega⟩, hC.transcript, hd.model, hd.early,
    hd.sides_ok, hd.blocks_ok, hd.blk_owner, hd.blk_side, hd.blk_coords, hd.blk_table, hd.blk_rows⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance.Bf
