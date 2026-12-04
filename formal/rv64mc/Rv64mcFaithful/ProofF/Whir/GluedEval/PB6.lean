/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB6

  **`B6Goal`** (labels 148 to 157): the query's term added to the sum; to query `k + 1`, or after the last to GE.

  ## Main results

  * `tot_succ`, `b6_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Lemmas

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat}

/-- **The sum after query `k`**: the sum before it plus its term. -/
theorem tot_succ {s : Model.SubspaceRust} {x qw : List E} {qs : List Word} {k : Nat}
    (hk : k < min qw.length qs.length) :
    Model.limbs (tot s x qw qs (k + 1)) = ((Model.limbs (tot s x qw qs k)).1 ^^^
        (Model.limbs (qTerm s x (qw.getD k 0, qs.getD k 0))).1,
      (Model.limbs (tot s x qw qs k)).2 ^^^ (Model.limbs (qTerm s x (qw.getD k 0, qs.getD k 0))).2) := by
  have hz : k < (qw.zip qs).length := by rw [List.length_zip]; exact hk
  have h1 : k < qw.length := by omega
  have h2 : k < qs.length := by omega
  unfold tot
  rw [List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append, List.getElem_zip,
    List.foldl_cons, List.foldl_nil, ← Model.eAdd_eq]
  simp only [Model.eAdd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some]

/-- **The queries' count** is below `2^64`: the weight's `queries` is a vector. -/
theorem QF0.qs_lt {X : Ctx} {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust}
    {bR bI : List Hole} {r : Reg → Word} {M : MachineState} (h : QF0 X ml qs qw s bR bI r M) : qs.length < 2 ^ 64 := by
  obtain ⟨-, ⟨hgw, -⟩, hg, -⟩ := h
  rw [hg] at hgw
  obtain ⟨-, bq, bw, -, hq, -, -⟩ := hgw
  obtain ⟨cap, ptr, buf, ebs, -, -, -, hle, hlt, -⟩ := hq
  omega

set_option rv_sym.heap true in
theorem b6_proof : B6Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s k bR bI hH hk4 hkE r M hG
  obtain ⟨hQF, hMk, hk, h68, h70, h78, h23, h26, hHp⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hQF.1.1.1
  have hq := hQF.1.qs_lt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, s48, s40⟩ := hQF.2
  have s48' : M.getMem (X.sp + 72#64) = X.regs .x13 := s48
  have s40' : M.getMem (X.sp + 64#64) = BitVec.ofNat 64 (min qw.length qs.length) := s40
  have h68' : M.getMem (X.sp + 104#64) = BitVec.ofNat 64 k := h68
  have h70' : M.getMem (X.sp + 112#64) = (Model.limbs (tot s X.x qw qs k)).1 := h70
  have h78' : M.getMem (X.sp + 120#64) = (Model.limbs (tot s X.x qw qs k)).2 := h78
  have hts := tot_succ (s := s) (x := X.x) hk
  obtain ⟨m8, m18, m19, m20, m21, m22, m25⟩ := hMk
  have hR := And.intro h2 (And.intro m8 (And.intro m18 (And.intro m19 (And.intro m20 (And.intro m21
    (And.intro m22 (And.intro m25 (And.intro h23 h26))))))))
  unfold AtV at hk4 hkE ⊢
  rv_introT hR
  rv_symTH hp stop [316, 2900]
  · -- the next query
    rw [h68', s40', ← BitVec.ofNat_add] at hc
    have hk1 : k + 1 < min qw.length qs.length := by
      refine lt_of_le_of_ne (by omega) fun e => hc (by rw [e])
    refine hk4 _ _ ⟨hQF.regs (Tactic.rf_get_x2 ..), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hk1, ?_, ?_, ?_, ?_, hHp⟩
    · exact Tactic.rf_get_x8 ..
    · exact Tactic.rf_get_x18 ..
    · exact Tactic.rf_get_x19 ..
    · exact Tactic.rf_get_x20 ..
    · exact Tactic.rf_get_x21 ..
    · exact Tactic.rf_get_x22 ..
    · exact Tactic.rf_get_x25 ..
    · rw [Tactic.rf_get_x13, h68', ← BitVec.ofNat_add]
    · rw [Tactic.rf_get_x15, h70', hts, BitVec.xor_comm]
    · rw [Tactic.rf_get_x14, h78', hts, BitVec.xor_comm]
    · rw [Tactic.rf_get_x27]; exact s48'
  · -- the queries done
    rw [h68', s40', ← BitVec.ofNat_add] at hc
    have hq1 : k + 1 = min qw.length qs.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine hkE _ _ ⟨hQF.1.regs (Tactic.rf_get_x2 ..), ?_, ?_, hq1 ▸ hHp⟩
    · rw [Tactic.rf_get_x15, ← hq1, h70', hts, BitVec.xor_comm]
    · rw [Tactic.rf_get_x14, ← hq1, h78', hts, BitVec.xor_comm]

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b6_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b6_proof

end Rv64mc.ProofF.Whir.GluedEval
