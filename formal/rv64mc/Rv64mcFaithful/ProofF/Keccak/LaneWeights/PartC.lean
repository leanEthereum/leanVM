/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartC

  **Part C of `try_from_fn`'s loop**: from label 124 (`Md`) the second product `beta * inner` (three `clmul` calls
  and the inlined reduction) added to `eq_lane[j]`, lane `j`'s weight stored, the cursors stepped, then back to the
  head with lane `j + 1` (`Hd`) or, past the last lane, to label 191 (`Ex`).

  ## Main results

  * `ofNat_succ`, `partC`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.PartA

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)

theorem ofNat_succ (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needM : Nat} {top ret : Word}
  {m : MachineState} {regs : Reg → Word} {eqLane : List E} {beta : E} {Q : State rvIsa → Prop} {rest : List Frame}

set_option maxHeartbeats 410000 in
-- one executor run: label 124 to the head or label 191, three calls to `clmul`, two stores
set_option rv_sym.heap true in
/-- **Part C**: from label 124 of lane `j`, its weight stored, to the head of lane `j + 1` or past the last lane. -/
theorem partC (F : Fx env p i L need needC needM top m regs eqLane beta) {j : Nat} {R : Reg → Word}
    {M : MachineState} (hH : Md env m top ret regs eqLane beta j R M)
    (hnext : ∀ R' M', Hd env m top ret regs eqLane beta (j + 1) R' M' → At p i Q ret top rest 58 R' M')
    (hexit : ∀ R' M', Ex env m top ret regs eqLane beta R' M' → At p i Q ret top rest 382 R' M') :
    At p i Q ret top rest 248 R M := by
  obtain ⟨hj, h2, h9, h21, h22, h23, h18, h19, h20, h48, h38, h40, hS⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hC := F.hC
  have hW := F.win
  have hstk := F.stk
  have hn := F.hn
  have hcode := hS.2.2.2.2
  have hstat := hS.2.2.2.1
  have hst : env.stackLimit.toNat + 592 ≤ top.toNat := by omega
  have hlim := env.stackLimit.isLt
  have hkS := keep_of_slots (L := slots top ret regs eqLane.length (Model.limbs beta) ++
      [(top + 18446744073709551096#64, BitVec.ofNat 64 j),
        (top + 18446744073709551080#64, (Model.limbs (eqLane.getD j 0)).1),
        (top + 18446744073709551088#64, (Model.limbs (eqLane.getD j 0)).2)]) (fun q hq => by
      rcases List.mem_append.1 hq with h | h
      · exact hS.1 q h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl
        · exact h48
        · exact h38
        · exact h40) (top + 18446744073709551024#64)
  simp only [slots, List.cons_append, List.nil_append, List.foldl] at hkS
  have hR := And.intro h2 (And.intro h9 (And.intro h21 (And.intro h22 (And.intro h23 h18))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [382] with [hL] using [hC]
  all_goals
    have hS3 := ((hS.call (by omega) hst hret1_18 hret1_14 hret1_15 hret1_19).call (by omega) hst hret2_18
      hret2_14 hret2_15 hret2_19).call (by omega) hst hret3_18 hret3_14 hret3_15 hret3_19
    rw [ofNat_succ j] at hc
    have hwf := hW.winFacts
    unfold WinFacts at hwf
    obtain ⟨hq, -⟩ := slice_facts F
    have hlen := F.len
  -- the next lane
  · have hj1 : j + 1 < 25 := by
      by_contra h; exact hc ((ofNat_inj (a := j + 1) (b := 25) (by omega) (by omega)).2 (by omega))
    refine hnext _ _ ⟨hj1, rfl, by rw [Tactic.rf_get_x15], by rw [Tactic.rf_get_x16, ofNat_succ j],
      by rw [Tactic.rf_get_x17], by rw [Tactic.rf_get_x18, ofNat_succ j], ?_, ?_,
      hS3.push hj hst h20 ?_ ?_⟩
    · rw [Tactic.rf_get_x19, toNat_add_ofNat (by omega), h19]; ring
    · rw [Tactic.rf_get_x20, toNat_add_ofNat (by omega), h20]; ring
    · rw [lw_fst hj, eMul_eq_halves']; field_norm; ac_rfl
    · rw [lw_snd hj, eMul_eq_halves']; field_norm; ac_rfl
  -- past the last lane
  · have h25 : j + 1 = 25 := (ofNat_inj (by omega) (by omega)).1 hc
    refine hexit _ _ ⟨rfl, h25 ▸ hS3.push hj hst h20 ?_ ?_⟩
    · rw [lw_fst hj, eMul_eq_halves']; field_norm; ac_rfl
    · rw [lw_snd hj, eMul_eq_halves']; field_norm; ac_rfl

end Rv64mc.ProofF.Keccak.LaneWeights
