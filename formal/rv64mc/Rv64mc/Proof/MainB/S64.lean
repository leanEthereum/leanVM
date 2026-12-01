/-
  Rv64mc.Proof.MainB.S64

  `main`'s part `S64B` (labels 64 to 73 and 91, 92) with no abort: `MainT.s64`'s run with `BcW` and the decoder. With
  scalars to read, the copy loop's setup (`ICpB`), the decoder unchanged; with none, the decoder passes from the
  stream to the phases' count without a word (`s64_zero`), and the `halt` on no word left for that count is its abort.

  ## Main results

  * `s64_sub1`, `s64_zero`, `s64B`
-/

import Rv64mc.Proof.MainB.Callees
import Rv64mc.Proof.MainT.S64

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes)
open Rv64mc.Proof.MainT (cp_words)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

theorem s64_sub1 (x : Word) : x - 1#64 = x + 18446744073709551615#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **No scalar left**: the decoder passes to the phases' count, reading no word. -/
theorem s64_zero {words : List Word} {bc : List LeanVM.Parameters.K} {pi : LeanVM.Protocol.Digest}
    {acc : List LeanVM.Parameters.E} {pos : Nat} {ptr len : Word}
    (h : DecodeAt words (.stream bc pi 0 acc) pos ptr len) :
    DecodeAt words (.phaseCount ⟨bc, pi, acc⟩) pos ptr len := by
  have := h.advance (k := 0) (s' := .phaseCount ⟨bc, pi, acc⟩) (by have := h.2.2.1; omega) rfl
  simpa using this

/-- **`S64B`**: from `I64B`, the copy loop's head `ICpB` with scalars to read, else `I93B`; no abort. -/
theorem s64B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (words : List Word) : S64B env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gCp : Goes env p i Q ret top rest regs m 148 (ICpB words) := houts (148, ICpB words) (by simp)
  have g93 : Goes env p i Q ret top rest regs m 186 (I93B words) := houts (186, I93B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨-, -, hd, -⟩ := hC
  obtain ⟨M0, ⟨hFr, h9, h8, h80, hB⟩, hbw, bc, pi, pos, hD, hbud⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hFr.1
  rw [s64_sub1] at hD
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rv_introT hR'
  rv_symT hp stop [148, 186, 554] with [hlim]
  · have e0 : (R .x18).toNat = 0 := by rw [hc_1]; rfl
    have hD2 := s64_zero (e0 ▸ hD)
    exact absurd (hD2.abort (by rw [hD2.len_eq_zero.1 hc]; rfl)) hd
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
  · have e0 : (R .x18).toNat = 0 := by rw [hc_1]; rfl
    have hD2 := s64_zero (e0 ▸ hD)
    have ho : owe (.stream bc pi (R .x18).toNat []) = 0 := by simp only [owe, e0]
    rw [ho] at hbud
    refine g93 _ _ ⟨M0, ⟨⟨rfl, hFr.2⟩, hB, hc, ?_, ?_, ?_⟩, hbw, _, pos, hD2, hbud⟩ <;>
      simp only [Tactic.rf_get_x10, Tactic.rf_get_x11, e11, e12] <;> omega
  · have h18 : (R .x18).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
    rcases id hB with h0 | ⟨-, hB1, -⟩
    · omega
    have e13 : (M.getMem (top + 18446744073709551448#64) + 8#64).toNat =
        (M.getMem (top + 18446744073709551448#64)).toNat + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine gCp _ _ ⟨M0, ⟨⟨rfl, hFr.2⟩, h9, h8, hB, rfl, cp_words _ _, hc, Nat.le_refl _, ?_, ?_, ?_, ?_⟩, hbw, bc,
      pi, [], pos, hD, hbud⟩
    all_goals simp only [Tactic.rf_get_x9, Tactic.rf_get_x8, Tactic.rf_get_x11, Tactic.rf_get_x12,
      Tactic.rf_get_x13, Tactic.rf_get_x15, Tactic.rf_get_x18, Tactic.rf_get_x20, e11, e12, e13]
    all_goals omega

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.s64B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.s64B
