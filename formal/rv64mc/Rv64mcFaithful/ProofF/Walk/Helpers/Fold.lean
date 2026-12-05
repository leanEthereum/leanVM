/-
  Rv64mcFaithful.ProofF.Walk.Helpers.Fold

  **`Iter<Table>::fold` with `walk`'s closure 2 of the faithful image** (`Rv64mc.GenF.Core.Slice.Iter.IterTable.
  AsIterator.FoldUsizeMapFoldRefTableH135d2bfa`, 32 instructions, no stack) meets `FoldTablesC`
  (`Helpers/Defs.lean`). The prologue computes the table count as the byte length's high product by `⌈2^66 / 5⌉`
  shifted right by `6` (`count`); the loop (label 14) runs by `Total.loop` with the tables left as the measure
  (`Inv`), each pass reading the next opcode, indexing `N_CONSTRAINTS` (`d_c48_401b839e`, whose six words in
  `env.data` are `total`'s hypothesis) and adding the word to the sum (`sumTo`). The bounds check's panic is
  unreachable: every opcode is below `6` (`not_six_le`).

  ## Main definitions

  * `sumTo`, `Inv`

  ## Main results

  * `count_nat`, `count`, `sumTo_succ`, `shl3`, `dec`, `not_six_le`, `sumTo_length`, `total`, `total_image`
-/

import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Core
import Rv64mcFaithful.ProofF.Walk.Helpers.Defs

namespace Rv64mc.ProofF.Walk.Helpers.Fold

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.GenF.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa (Link tmpl)

/-- The count's arithmetic: `80 n` times `⌈2^66 / 5⌉` is `16 n` plus `64 n` times `2^64`. -/
theorem count_nat (n : Nat) (h : 80 * n < 2 ^ 64) :
    80 * n % 2 ^ 128 * (14757395258967641293 % 2 ^ 64 % 2 ^ 128) % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 / 2 ^ 6 =
      n % 2 ^ 64 := by
  have hC : 14757395258967641293 % 2 ^ 64 % 2 ^ 128 = 14757395258967641293 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm : 80 * n * 14757395258967641293 = 16 * n + 64 * n * 2 ^ 64 := by omega
  rw [hC, Nat.mod_eq_of_lt (a := 80 * n) (by omega),
    Nat.mod_eq_of_lt (a := 80 * n * 14757395258967641293) (by omega), hm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_of_lt (a := 16 * n) (by omega)]
  omega

/-- **The table count as the image computes it**: the byte length's high product by `⌈2^66 / 5⌉`, shifted right by
`6`, is the length over `80`. -/
theorem count {s : Word} {n : Nat} (h : GenF.Layouts.Table.byteSize * n < 2 ^ 64) :
    BinOp.mulhu.eval (s + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * n) - s) 14757395258967641293#64 >>> 6 =
      BitVec.ofNat 64 n := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  simp only [GenF.Layouts.Table.byteSize] at h ⊢
  simp only [BinOp.eval, BitVec.toNat_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show 80 * n < 2 ^ 64 from h)]
  exact count_nat n h

/-- The constraints of the first `j` tables. -/
def sumTo (ts : List Model.TableRust) (j : Nat) : Nat := ((ts.take j).map Model.TableRust.nConstraints).sum

/-- One more table. -/
theorem sumTo_succ (ts : List Model.TableRust) {j : Nat} (h : j < ts.length) :
    sumTo ts (j + 1) = sumTo ts j + Model.nConstraintsRust.getD ts[j].opcode 0 := by
  rw [sumTo, sumTo, List.take_add_one, List.getElem?_eq_getElem h]
  simp only [Option.toList, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero]
  rfl

/-- An opcode times `8`, as the image indexes `N_CONSTRAINTS`. -/
theorem shl3 (o : Nat) : BitVec.ofNat 64 o <<< 3 = BitVec.ofNat 64 (8 * o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The count of tables left, decremented. -/
theorem dec {k : Nat} (h0 : 0 < k) (h : k < 2 ^ 64) :
    BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- An opcode below `6` is below `6` as a word. -/
theorem not_six_le {o : Nat} (h : o < 6) : ¬ 6#64 ≤ BitVec.ofNat 64 o := by
  intro h'
  have ho : (BitVec.ofNat 64 o).toNat = o := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h6 : (6#64).toNat = 6 := rfl
  rw [BitVec.le_def, ho, h6] at h'
  omega

/-- All the tables. -/
theorem sumTo_length (ts : List Model.TableRust) :
    sumTo ts ts.length = (ts.map Model.TableRust.nConstraints).sum := by
  rw [sumTo, List.take_length]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **The loop at its head** (label 14), `k` tables left after `j`: the sum of the first `j` in `a0`, the next
table's opcode word in `a1`, `k` in `a2`, `6` in `a4`, `N_CONSTRAINTS` in `a5`, every other register the entry's
with the return address and the stack top; the memory the entry's. -/
def Inv (ts : List Model.TableRust) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ j v10 v11 v12 v13, R = Tactic.rf (regs .x0) ret top (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7)
      (regs .x8) (regs .x9) v10 v11 v12 v13 6#64 (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo)
      (regs .x16) (regs .x17) (regs .x18) (regs .x19) (regs .x20) (regs .x21) (regs .x22) (regs .x23) (regs .x24)
      (regs .x25) (regs .x26) (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31) ∧
    M = m ∧ j + k = ts.length ∧ 0 < k ∧ v10 = BitVec.ofNat 64 (sumTo ts j) ∧
    v11 = regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode) ∧
    v12 = BitVec.ofNat 64 k

/-- **`Iter<Table>::fold` with closure 2 meets `FoldTablesC`**, with no stack, given `N_CONSTRAINTS`' six words in
the static data. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : ∀ k, k < 6 → (L.d_c48_401b839e.addr + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data) (need : Nat) :
    FoldTablesC env p i need := by
  intro ts
  rv_autoTH hp stop [28] with [hL]
  all_goals have hb : GenF.Layouts.Table.byteSize * ts.length < 2 ^ 64 := by omega
  · exact fun _ _ => rfl
  · have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hpre_6] at this
    have h0 : ts.length = 0 := by simp only [GenF.Layouts.Table.byteSize] at this; omega
    rw [List.length_eq_zero_iff.1 h0]
    rfl
  refine Total.loop (I := rvIsa) (Inv ts L ret top regs m) ?_ ts.length _ _ ⟨0, _, _, _, _, rfl, rfl, by omega,
    ?_, ?_, rfl, count hb⟩
  rotate_left
  · exact Nat.pos_of_ne_zero fun h0 => hc (by simp [h0])
  · simp [sumTo]
  intro k R M ⟨j, v10, v11, v12, v13, hR, hM, hjk, hk0, h10, h11, h12⟩ ih
  subst hR hM h10 h11 h12
  have hj : j < ts.length := by omega
  have hkl : k < 2 ^ 64 := by simp only [GenF.Layouts.Table.byteSize] at hb; omega
  obtain ⟨hrd, hop, hv⟩ := hpre_8 j hj
  have h1 : GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode < 2 ^ 64 := by
    simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.opcode] at hb ⊢; omega
  have h2 : (regs .x10).toNat + (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode) < 2 ^ 64 := by
    simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.opcode] at hpre_6 ⊢; omega
  have hA : (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode)).toNat =
      (regs .x10).toNat + (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hdat : L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + MachineState.getMem M
      (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode)) <<< 3 =
      L.d_c48_401b839e.addr + BitVec.ofNat 64 (8 * ts[j].opcode) := by
    rw [hv, hL.d_c48_401b839e, shl3]
  have hval : M.getMem (L.d_c48_401b839e.addr + BitVec.ofNat 64 (8 * ts[j].opcode)) =
      BitVec.ofNat 64 (Model.nConstraintsRust.getD ts[j].opcode 0) := env.static_data M hpre_4 _ (hd _ hop)
  have hwin := hpre_10.data_ok _ (hd _ hop)
  rv_symTH hp stop [28] with [hL]
  all_goals first
    | exact fun _ _ => rfl
    | (rw [hdat]; exact hwin.1)
    | (rw [hdat]; exact hwin.2)
    | (rw [hv] at hc; exact absurd hc (not_six_le hop))
    | (rcases hrd with h | ⟨h, -⟩
       · omega
       have h3 : ((regs .x10).toNat + (GenF.Layouts.Table.byteSize * j + GenF.Layouts.Table.opcode)) / 8 * 8 <
           2 ^ 64 := by omega
       rw [hA, inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at h
       rw [inWindow_iff, hA]
       simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.opcode] at h hpre_5 ⊢
       omega)
    | (have hk1 : k = 1 := by
         rw [dec hk0 hkl] at hc
         have := congrArg BitVec.toNat hc
         rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
         exact by simp at this; omega
       rw [hdat, hval]
       rw [BitVec.ofNat_add_ofNat, Nat.add_comm, ← sumTo_succ ts hj, ← sumTo_length]
       congr 2
       omega)
    | (have hk1 : k - 1 ≠ 0 := fun h => hc (by rw [dec hk0 hkl, h])
       refine ih (k - 1) _ _ (by omega) ⟨j + 1, _, _, _, _, rfl, rfl, by omega, by omega, ?_, ?_, dec hk0 hkl⟩
       · rw [hdat, hval]
         rw [sumTo_succ ts hj, BitVec.ofNat_add_ofNat, Nat.add_comm]
       · rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
         congr 2)

/-- **`Iter<Table>::fold` with closure 2 of the faithful image meets `FoldTablesC`**, at every stack, given
`N_CONSTRAINTS`' six words at `0xa0000a08` in the static data (the first part of `Bus.TableSumcheck.Tab6`'s). -/
theorem total_image (env : EnvH)
    (hd : ∀ k, k < 6 → (0xa0000a08#64 + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data) (need : Nat) :
    FoldTablesC env (liftProg GenF.fns) GenF.Idx.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa
      need :=
  total GenF.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa.tmpl_eq
    GenF.Core.Slice.Iter.IterTable.AsIterator.FoldUsizeMapFoldRefTableH135d2bfa.wf hd need

end Rv64mc.ProofF.Walk.Helpers.Fold

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.total

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.total_image

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.count_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.count_nat

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.count

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.sumTo_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.sumTo_succ

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.shl3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.shl3

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.dec

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.not_six_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.not_six_le

/-- info: 'Rv64mc.ProofF.Walk.Helpers.Fold.sumTo_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.Fold.sumTo_length
