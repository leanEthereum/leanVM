/-
  Rv64mc.Proof.Bus.BusBalT.SideB5

  The block loop's `add_scaled` calls into the constant form (template label 725), the facts each one needs and
  keeps: the owner's `Vec<Form>` header in the forms' buffer under `XMem` (`ffm_x`), the constant form's buffer
  below `NEXT` and, nonempty, at or above `Nc` (`cc_buf`), `add_scaled`'s precondition with a coordinate's terms as
  `other` (`pre725`, `other` below `Nc`), and `CnMem` across the call (`cmem_add`: what `add_scaled` writes is the
  constant form's header and its buffer, at or above `Nc`, and its heap after is its heap before or fresh,
  `self_foot`).

  ## Main results

  * `ffm_x`, `cc_buf`, `pre725`, `cmem_add`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB4

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The owner's `Vec<Form>` header under `XMem`**: in the forms' buffer, at or above `NEXT` at the entry, its 24
    bytes below `W`. -/
theorem ffm_x {k j W : Nat} {M1 M : MachineState} {t1 t2 t3 : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : XMem env ret top regs m k M1 t1 t2 t3 W M)
    (ho : (OWm top k M1 j m).toNat < (vecLen M1 (FH top)).toNat) :
    (FFm top k M1 j m).toNat = (vecPtr M1 (FH top)).toNat + 24 * (OWm top k M1 j m).toNat ∧
      (env.next m).toNat ≤ (FFm top k M1 j m).toNat ∧ (FFm top k M1 j m).toNat + 24 ≤ W := by
  obtain ⟨-, -, hK, -, -, -, -, M0, -, -, -, -, -, hP, hb⟩ := h
  have ep := (forms_hdr hK hlim).1
  have el := (forms_hdr hK hlim).2
  have hnx : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  simp only [FFm, FH] at ho hb hP ⊢
  rw [← ep]
  rw [← el] at ho
  rcases hP.2.1.1 with h0 | ⟨-, -, hlt⟩
  · omega
  have e : (vecPtr M (top + 18446744073709551128#64) + BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat)).toNat =
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (OWm top k M1 j m).toNat := toNat_add_ofNat (by omega)
  have e23 : (vecPtr M (top + 18446744073709551128#64) +
      BitVec.ofNat 64 (24 * (OWm top k M1 j m).toNat + 23)).toNat =
      (vecPtr M (top + 18446744073709551128#64)).toNat + 24 * (OWm top k M1 j m).toNat + 23 :=
    toNat_add_ofNat (by omega)
  have h1 := (hb _ (.inl ⟨Nat.le_refl _, by omega⟩)).1
  have h2 := (hb _ (.inl ⟨by rw [e23]; omega, by rw [e23]; omega⟩)).2
  rw [e23] at h2
  exact ⟨e, by omega, by omega⟩

/-- **The constant form's buffer**: none, or below `NEXT` and at or above `Nc`. -/
theorem cc_buf {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word}
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M) :
    (vecCap M (CC top)).toNat = 0 ∨ (Nc ≤ (vecPtr M (CC top)).toNat ∧
      (vecPtr M (CC top)).toNat + 40 * (vecCap M (CC top)).toNat ≤ (env.next M).toNat) := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨⟨-, ⟨-, -, h3, -⟩, -⟩, -⟩, hfoot, -⟩ := hM
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  by_cases hc : (vecCap M (CC top)).toNat = 0
  · exact .inl hc
  rcases h3 with h3 | ⟨-, h3, -⟩
  · exact .inl h3
  · unfold Env.Live at h3
    exact .inr ⟨hfoot _ (.inl ⟨Nat.le_refl _, by omega⟩), by omega⟩

/-- **`add_scaled`'s precondition at label 725**: `self` the constant form (on the stack), `other` the terms `T`, `L`
    of a `Form`, below `Nc`. -/
theorem pre725 {k j Nc : Nat} {M1 M : MachineState} {t1 t2 t3 cnt T L : Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hb : BufT env M L T 40) (hT : TermsT env M T L.toNat) (hTl : L.toNat = 0 ∨ T.toNat + 40 * L.toNat ≤ Nc)
    {R : Reg → Word} (h2 : R .x2 = top + 18446744073709550464#64) (h10 : R .x10 = CC top) (h11 : R .x11 = T)
    (h12 : R .x12 = L) : Layout.AddScaledT.PreT env R M := by
  have hlay := env.layout
  have htop := hW.top_le
  have hnM := hM.1.1.1.1.2.1
  have hNM := hM.2.2.2.2.2.2.2.1
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hcb := cc_buf hM
  unfold Layout.AddScaledT.PreT
  rw [h2, h10, h11, h12]
  refine ⟨hM.2.2.2.2.2.2.2.2.1, ⟨.inr (by rw [eC]; tn), by omega⟩, hb, hT, ?_, ?_⟩
  · exact hcb.imp id fun h => .inr (by omega)
  · rcases hTl with h | h
    · exact .inl h
    · exact .inr ⟨.inl (by omega), hcb.imp id fun h' => .inl (by omega)⟩

/-- **`CnMem` across `add_scaled` into the constant form**: it writes the constant form's header and its buffer (at
    or above `Nc`), and leaves the constant form's heap at or above `Nc` (`self_foot`). -/
theorem cmem_add {out' : Word → Prop} {k j Nc : Nat} {M1 M X : MachineState} {t1 t2 t3 cnt : Word}
    (hC : Ctx env top regs m) (hW : Windows env top m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hf : env.Frame (top + 18446744073709550464#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (CC top) 24 a ∨ InRange (vecPtr M (CC top)) (40 * (vecCap M (CC top)).toNat) a)
    (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hF : FormT env X (CC top)) (hkf : KeptOrFresh env M X (CC top))
    (hg : Layout.AddScaledFreshT.Ghost env M (CC top) X) :
    CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc X := by
  have hlay := env.layout
  have htop := hW.top_le
  have hcb := cc_buf hM
  obtain ⟨hX, hS, hL, hj, hc1, hc2, hn0, hNc, -, hfoot, ho, hkl, h100⟩ := hM
  have hnM := hX.1.1.1.2.1
  have hnx := (env.next M).isLt
  have hf1 := hf.1
  have eC : (CC top).toNat = top.toNat - 176 := by tn
  have hout' : ∀ a, out' a → (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) ∨
      (Nc ≤ a.toNat ∧ a.toNat < (env.next X).toNat) := fun a h => by
    rcases hout a h with h | h
    · unfold InRange at h; rw [eC] at h; exact .inl ⟨by omega, by omega⟩
    · unfold InRange at h
      rcases hcb with h0 | h0
      · omega
      · exact .inr ⟨by omega, by omega⟩
  obtain ⟨hX', kk⟩ := xmem_out hC hlim hX hn0 hf hc hs hout' hk
  have no : ∀ a : Word, (a.toNat < Nc ∨ top.toNat - 1152 ≤ a.toNat ∧ a.toNat < top.toNat - 176) → ¬ out' a :=
    fun a ha h => by
      rcases hout a h with h | h
      · unfold InRange at h; rw [eC] at h; omega
      · unfold InRange at h; rcases hcb with h0 | h0 <;> omega
  have kx : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → x.toNat < top.toNat - 176 → X.getMem x = M.getMem x :=
    fun x h1 h2 => kk x (.inr h1) (no x (.inr ⟨h1, h2⟩))
  have frd : FRD top M X := by
    constructor
    · intro x h1 h2
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by norm_num) _))
    · intro x h1 h2
      exact kx x (Nat.le_trans (Nat.sub_le_sub_left (by norm_num) _) h1)
        (Nat.lt_of_lt_of_le h2 (Nat.sub_le_sub_left (by norm_num) _))
  obtain ⟨-, -, eF⟩ := ffm_x hlim hX ho
  have rF : ∀ d : Nat, d < 24 → X.getMem (FFm top k M1 j m + BitVec.ofNat 64 d) =
      M.getMem (FFm top k M1 j m + BitVec.ofNat 64 d) := fun d hd => by
    have e : (FFm top k M1 j m + BitVec.ofNat 64 d).toNat = (FFm top k M1 j m).toNat + d :=
      toNat_add_ofNat (by omega)
    exact kk _ (.inl (by rw [e]; omega)) (no _ (.inl (by rw [e]; omega)))
  refine ⟨hX', slT_keep (by omega) frd hS, slL_keep (by omega) frd hL, hj, hc1, hc2, hn0, by omega, hF, ?_, ho,
    by rw [rF 16 (by omega)]; exact hkl, ?_⟩
  · intro b hb
    rcases self_foot hF hkf hg b hb with h | h
    · exact hfoot b h
    · omega
  · rw [kx _ (by tn) (by tn), rF 8 (by omega)]; exact h100

end Rv64mc.Proof.Bus.BusBalT
