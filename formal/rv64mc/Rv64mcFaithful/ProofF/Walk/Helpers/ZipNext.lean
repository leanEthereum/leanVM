/-
  Rv64mcFaithful.ProofF.Walk.Helpers.ZipNext

  **`Zip<IntoIter<usize, 2>, IntoIter<(u64, u64), 2>>::next` of the faithful image** (`Rv64mc.GenF.Core.Iter.
  Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next`, 27 instructions, no
  call, no stack) meets `ZipNextC` (`Helpers/Defs.lean`). Each range's start is `0` or `1` where it is below its end
  (`start_cases`), so every load and store is at a fixed offset of the `Zip` or the slot.

  ## Main results

  * `ZipNext.start_cases`, `ZipNext.ne_of_toNat_ne`, `ZipNext.total`, `ZipNext.total_image`

  ## Tactics

  * `ne_tac` (local): two addresses differ, by their numbers
-/

import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Core
import Rv64mcFaithful.ProofF.Walk.Helpers.Defs

namespace Rv64mc.ProofF.Walk.Helpers.ZipNext

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift
open Rv64mc.GenF.Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next
  (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- A range's start below its end, the end at most `2`: the start is `0` or `1`. -/
theorem start_cases {x y : Word} (h1 : x.toNat ≤ y.toNat) (h2 : y.toNat ≤ 2) (hne : ¬ y = x) :
    x = 0#64 ∨ x = 1#64 := by
  bv_omega

/-- Two words with different numbers differ. -/
theorem ne_of_toNat_ne {x y : Word} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (congrArg _ e)

/-- Two addresses apart, as numbers. -/
local macro "ne_tac" : tactic =>
  `(tactic| (apply ne_of_toNat_ne; (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

-- The symbolic run's goals, each closed at its fixed offsets.
set_option maxHeartbeats 640000 in
/-- **`Zip::next` meets `ZipNextC`**, with no stack. -/
theorem total (hp : p[i]? = some (tmpl L)) (need : Nat) : ZipNextC env p i need := by
  rv_autoTH hp
  all_goals try refine (start_cases hpre_11 hpre_12 hc_1).elim (fun ha => ?_) (fun ha => ?_)
  all_goals try refine (start_cases hpre_13 hpre_14 hc).elim (fun hb => ?_) (fun hb => ?_)
  all_goals have h11 := (regs .x11).isLt; have h10 := (regs .x10).isLt
  all_goals try simp only [ha] at *
  all_goals try simp only [hb] at *
  all_goals try simp only [BitVec.reduceHShiftLeft, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
  all_goals have hwf := hpre_16.winFacts
  all_goals unfold WinFacts at hwf
  all_goals
    have hE := hpre_16.heapEnd_le
    have h10b : (regs .x10).toNat + 32 ≤ 2 ^ 64 := by rcases hpre_6 with h | h | h <;> omega
    have h11b : (regs .x11).toNat + 80 ≤ 2 ^ 64 := by rcases hpre_9 with h | h | h <;> omega
  all_goals first
    | (rcases hpre_8 with h | ⟨h, -⟩
       · omega
       rw [inWindow_iff] at h ⊢
       simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
       omega)
    | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (intro a ha
       have hO : ¬ ZipNextOut regs m a := fun h => ha (Or.inr h)
       unfold ZipNextOut at hO
       clear hpre_6 hpre_8 hpre_9 hwf hpre_11 hpre_12 hpre_13 hpre_14
       simp (disch := ne_tac) only [MachineState.getMem_setMem_ne])
    | (first
        | rw [ite_eq_right (Ne.symm hc_1), ite_eq_left hc.symm]
        | rw [ite_eq_right (Ne.symm hc_1), ite_eq_right (Ne.symm hc)]
        | rw [ite_eq_left hc.symm]
       clear hpre_6 hpre_8 hpre_9 hwf hpre_11 hpre_12 hpre_13 hpre_14
       repeat' constructor
       all_goals simp (disch := ne_tac) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne])

/-- **`Zip::next` of the faithful image meets `ZipNextC`**, at every stack. -/
theorem total_image (env : EnvH) (need : Nat) :
    ZipNextC env (liftProg GenF.fns)
      GenF.Idx.Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next
      need :=
  total GenF.Core.Iter.Adapters.Zip.ZipIntoIterUsizeN2IntoIterTU64U64EN2.AsZipImplIntoIterUsizeN2Hde75014b.Next.tmpl_eq
    need

end Rv64mc.ProofF.Walk.Helpers.ZipNext

/-- info: 'Rv64mc.ProofF.Walk.Helpers.ZipNext.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.ZipNext.total

/-- info: 'Rv64mc.ProofF.Walk.Helpers.ZipNext.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.ZipNext.total_image

/-- info: 'Rv64mc.ProofF.Walk.Helpers.ZipNext.start_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.ZipNext.start_cases

/-- info: 'Rv64mc.ProofF.Walk.Helpers.ZipNext.ne_of_toNat_ne' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Walk.Helpers.ZipNext.ne_of_toNat_ne
