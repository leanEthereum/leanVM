/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Forms

  The forms at the side loop's start with their values: `from_elem::<Vec<Form>>`'s result (`ElemsT` with every
  `Form` empty, each copy three long, the buffer live) holds `forms0`'s value, `n` copies of three empty `Form`s
  (`forms0_at`).

  ## Main results

  * `form_empty_at`, `forms0_at`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.FwLem

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)

variable {env : Env} {M : MachineState}

/-- **An empty `Form`**: a vector of terms of capacity `0`. -/
theorem form_empty_at {a : Word} (hF : Layout.FormReprT.FormT env M a) (hc : vecCap M a = 0#64) :
    Spec.Bus.LiveFormAt env M a {} := by
  have hb := Layout.FormReprT.vecT_buf hF.1
  rw [hc] at hb
  have hl : vecLen M a = 0#64 := by
    have h := hb.2.1
    simp only [BitVec.toNat_zero, Nat.le_zero] at h
    exact BitVec.eq_of_toNat_eq h
  have hlt := Layout.FormReprT.vecT_lt hF.1
  refine ⟨vecPtr M a, 0, ⟨rfl, by rw [hc], by rw [hl]; rfl, Nat.le_refl _, by decide, ?_⟩, .inl rfl⟩
  have := (vecPtr M a).isLt
  exact ⟨by simpa using this, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-- **`forms0`'s value**: `n` `Vec<Form>`s, each three empty `Form`s, their buffer live. -/
theorem forms0_at {S : Word} {n : Nat} (hV : VecT env M S 24) (hl : vecLen M S = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hLv : env.Live M (vecPtr M S) (n * 24))
    (hE : Layout.FromElemVecFormT.ElemsT env True M (vecPtr M S) n)
    (hCL : ∀ i, i < n → vecLen M (vecPtr M S + BitVec.ofNat 64 (24 * i)) = 3#64) :
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (Spec.Bus.FormsAt env)) M S
      (List.replicate n (List.replicate 3 ({} : Form))) := by
  obtain ⟨hE1, -, hE3⟩ := hE
  have hb := Layout.FormReprT.vecT_buf hV
  have hln : (vecLen M S).toNat = n := by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨vecPtr M S, (vecCap M S).toNat, ⟨rfl, by simp, by rw [hl, List.length_replicate],
    by rw [List.length_replicate]; omega, by omega, fun k hk => ?_⟩, ?_⟩
  · rw [List.length_replicate] at hk
    rw [List.getElem_replicate]
    obtain ⟨⟨hVk, hFk⟩, -⟩ := hE1 k hk
    have hbk := Layout.FormReprT.vecT_buf hVk
    have hl3 := hCL k hk
    have hl3n : (vecLen M (vecPtr M S + BitVec.ofNat 64 (24 * k))).toNat = 3 := by rw [hl3]; rfl
    refine ⟨_, (vecCap M (vecPtr M S + BitVec.ofNat 64 (24 * k))).toNat, ⟨rfl, by simp, by rw [hl3]; rfl,
      by simp only [List.length_replicate]; omega, by omega, fun s hs => ?_⟩, ?_⟩
    · rw [List.length_replicate] at hs
      rw [List.getElem_replicate]
      exact form_empty_at (hFk s (by omega)) (hE3 trivial k hk s (by omega))
    · rcases hbk.1 with h0 | ⟨-, hL, -⟩
      · omega
      · rw [hl3n] at hL
        simpa only [List.length_replicate, Layouts.Vec.byteSize, Nat.mul_comm] using hL
  · simpa only [List.length_replicate, Layouts.Vec.byteSize, Nat.mul_comm] using hLv

end Rv64mc.Proof.Bus.BusBalW.Mid
