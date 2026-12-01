/-
  Rv64mc.Proof.MainT.S64

  `main`'s part `S64` (labels 64 to 73 and 91, 92): the stream's buffer and the reader in registers; with elements
  to copy, the copy loop's setup (`ICp`), else the words left checked (`halt` when none) and `I93`. No store, no call
  but `halt`'s.

  ## Main results

  * `s64`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- The copy loop's word equation at its entry: `x8 - 1 = (x8 + ~(2 x18)) + x18 + x18`. -/
theorem cp_words (a b : Word) :
    a + 18446744073709551615#64 = a + (b <<< 1 ^^^ 18446744073709551615#64) + b + b := by
  have h1 : b <<< 1 ^^^ 18446744073709551615#64 = ~~~(b <<< 1) := BitVec.xor_allOnes
  have h2 : b <<< 1 = b + b := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]; omega
  rw [h1, BitVec.not_eq_neg_add, h2]
  grind

/-- **`S64`**: from `I64`, the copy loop's head `ICp` with elements to copy, else `I93`; or the abort. -/
theorem s64 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) : S64 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gCp : Goes env p i Q ret top rest regs m 148 ICp := houts (148, ICp) (by simp)
  have g93 : Goes env p i Q ret top rest regs m 186 I93 := houts (186, I93) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨-, -, hend⟩ := hC
  obtain ⟨M0, hFr, h9, h8, h80, hB⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rv_introT hR'
  rv_symT hp stop [148, 186] with [hL, hlim] using [hhalt]
  all_goals
    have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
    have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
      simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
    have hq := hFr.2.2.1.2
    rw [e1, e2, ← h9, ← h8] at hq
    obtain ⟨hq0, hq8, hql⟩ := hq
    have h8n : (R .x8).toNat ≠ 0 := fun h => h80 (BitVec.eq_of_toNat_eq (by simpa using h))
    have e11 : (R .x9 + 8#64).toNat = (R .x9).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e12 : (R .x8 + 18446744073709551615#64).toNat = (R .x8).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    clear hW' hW hst
  · refine g93 _ _ ⟨M0, ⟨rfl, hFr.2⟩, hB, hc, ?_, ?_, ?_⟩ <;>
      simp only [Tactic.rf_get_x10, Tactic.rf_get_x11, e11, e12] <;> omega
  · have h18 : (R .x18).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    rcases id hB with h0 | ⟨-, hB1, -⟩
    · omega
    have e13 : (M.getMem (top + 18446744073709551448#64) + 8#64).toNat =
        (M.getMem (top + 18446744073709551448#64)).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine gCp _ _ ⟨M0, ⟨rfl, hFr.2⟩, h9, h8, hB, rfl, cp_words _ _, hc, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf_get_x9, Tactic.rf_get_x8, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, Tactic.rf_get_x15, Tactic.rf_get_x18, Tactic.rf_get_x20, e11, e12, e13]
    all_goals omega

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.s64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.s64
