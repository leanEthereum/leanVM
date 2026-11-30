/-
  Rv64mc.Proof.Bus.BusBalW.Block.Forms740

  The forms' values across `add_scaled` into one of them (template label 740): `add_scaled` writes the `Form`
  `(o, s0)`'s header and its terms' buffer, and fresh memory; `FSep` keeps every other word the forms' values read
  apart from those (the `Vec<Form>`s' headers in the forms' buffer, the other `Form`s' headers in their `Vec<Form>`s'
  buffers, their heaps), so the forms hold their values but at `(o, s0)`, which holds `add_scaled`'s `self` value
  (`formsV_740`), and `FormsSep` holds again.

  ## Main results

  * `formsV_740`
-/

import Rv64mc.Proof.Bus.BusBalW.Block.Keep

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Bus.BusBalT (FH FPiece FormFoot FSep BusFormsT)
open Rv64mc.Spec.Bus
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq vecCap_eq)

variable {env : Env}

/-- **The forms after `add_scaled` into the `Form` `(o, s0)`**: their values with `g` at `(o, s0)`, `FormsSep`. -/
theorem formsV_740 {H W : Word} {M X : MachineState} {fs : List (List Form)} {o s0 : Nat} {g : Form}
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M H fs)
    (hS : FormsSep M (vecPtr M H) fs)
    (hF : FSep env W M (vecPtr M H) (vecLen M H).toNat)
    (ho : o < fs.length) (hs : s0 < fs[o].length) (hN : (env.next M).toNat ≤ (env.next X).toNat)
    (hH : ∀ j, j < 3 → X.getMem (H + BitVec.ofNat 64 (8 * j)) = M.getMem (H + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat → ¬ InRange (FHd M (vecPtr M H) o s0) 24 c →
      ¬ InRange (vecPtr M (FHd M (vecPtr M H) o s0)) (40 * (vecCap M (FHd M (vecPtr M H) o s0)).toNat) c →
      X.getMem c = M.getMem c)
    (hg : SelfV env 0#64 (FHd M (vecPtr M H) o s0) X g.terms) :
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) X H (fs.set o (fs[o].set s0 g)) ∧
      FormsSep X (vecPtr X H) (fs.set o (fs[o].set s0 g)) := by
  obtain ⟨ptr, cap, hv, hl⟩ := hV
  have ep : vecPtr M H = ptr := hv.ptr_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have en : (vecLen M H).toNat = fs.length := by
    rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eX : vecPtr X H = ptr := by
    have := hH 1 (by omega); rw [← ep]; simpa [vecPtr] using this
  rw [ep, en] at hF
  rw [ep] at hS hk hg
  rw [eX]
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  unfold Env.Live at hl
  simp only [Layouts.Vec.byteSize] at hl
  have hnx := (env.next M).isLt
  have eI : ∀ i, i < fs.length → (ptr + BitVec.ofNat 64 (24 * i)).toNat = ptr.toNat + 24 * i := fun i hi =>
    toNat_add_ofNat (by omega)
  -- each `Vec<Form>`: its length and buffer
  have hEl : ∀ i (hi : i < fs.length), (vecLen M (ptr + BitVec.ofNat 64 (24 * i))).toNat = fs[i].length ∧
      (vecPtr M (ptr + BitVec.ofNat 64 (24 * i))).toNat + 24 * fs[i].length ≤ (env.next M).toNat := fun i hi => by
    obtain ⟨p2, c2, hv2, hl2⟩ := hv.elems i hi
    have hcl2 := hv2.cap_lt
    have hle2 := hv2.len_le
    have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
    unfold Env.Live at hl2
    simp only [Layouts.Form.byteSize] at hl2
    exact ⟨by rw [hv2.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by rw [ep2]; exact hl2⟩
  have eH : ∀ i (hi : i < fs.length) s, s < fs[i].length →
      (FHd M ptr i s).toNat = (vecPtr M (ptr + BitVec.ofNat 64 (24 * i))).toNat + 24 * s := fun i hi s hs' =>
    toNat_add_ofNat (by have := (hEl i hi).2; omega)
  obtain ⟨elo, blo⟩ := hEl o ho
  have eSo := eH o ho s0 hs
  -- the self's header lies in its `Vec<Form>`'s buffer
  have hsub : ∀ c : Word, InRange (FHd M ptr o s0) 24 c →
      InRange (vecPtr M (ptr + BitVec.ofNat 64 (24 * o))) (24 * (vecLen M (ptr + BitVec.ofNat 64 (24 * o))).toNat) c :=
    fun c hc => by unfold InRange at hc ⊢; rw [elo]; omega
  -- (A) the `Vec<Form>`s' headers kept
  have kA : ∀ i, i < fs.length → ∀ c : Word, InRange (ptr + BitVec.ofNat 64 (24 * i)) 24 c →
      X.getMem c = M.getMem c := fun i hi c hc => by
    have e := eI i hi
    have hcP : InRange ptr (24 * fs.length) c := by unfold InRange at hc ⊢; rw [e] at hc; omega
    refine hk c (by unfold InRange at hcP; omega) (fun h => ?_) (fun h => ?_)
    · rcases f2 o ho with h0 | h0
      · rw [elo] at h0; omega
      · have := hsub c h; unfold InRange at this hcP; unfold Spec.Transcript.Apart at h0; omega
    · exact (f4 o s0 c ho (by rw [elo]; exact hs) (.inl h)).1 hcP
  -- (B) the other `Form`s' headers kept
  have kB : ∀ i (hi : i < fs.length) s, s < fs[i].length → (i ≠ o ∨ s ≠ s0) → ∀ c : Word,
      InRange (FHd M ptr i s) 24 c → X.getMem c = M.getMem c := fun i hi s hs' hne c hc => by
    have e := eH i hi s hs'
    obtain ⟨eli, bli⟩ := hEl i hi
    have hci : InRange (vecPtr M (ptr + BitVec.ofNat 64 (24 * i))) (24 * (vecLen M (ptr + BitVec.ofNat 64
        (24 * i))).toNat) c := by unfold InRange at hc ⊢; rw [eli]; rw [e] at hc; omega
    refine hk c (by unfold InRange at hci; rw [eli] at hci; omega) (fun h => ?_) (fun h => ?_)
    · by_cases hio : i = o
      · subst hio
        have hs0 : s ≠ s0 := hne.resolve_left (fun h => h rfl)
        unfold InRange at hc h; rw [e] at hc; rw [eSo] at h; omega
      · have hso := hsub c h
        have hap : Rv64mc.Proof.Layout.FromElemVecFormT.BufApart M (ptr + BitVec.ofNat 64 (24 * i))
            (ptr + BitVec.ofNat 64 (24 * o)) ∨ Rv64mc.Proof.Layout.FromElemVecFormT.BufApart M
            (ptr + BitVec.ofNat 64 (24 * o)) (ptr + BitVec.ofNat 64 (24 * i)) := by
          rcases Nat.lt_or_gt_of_ne hio with h' | h'
          · exact .inl (f3 i o h' ho)
          · exact .inr (f3 o i h' hi)
        unfold InRange at hso hci
        rcases hap with h0 | h0 <;> unfold Rv64mc.Proof.Layout.FromElemVecFormT.BufApart at h0 <;>
          unfold Layout.PairT.Apart at h0 <;> omega
    · exact (f4 o s0 c ho (by rw [elo]; exact hs) (.inl h)).2 i hi hci
  -- (C) the other `Form`s' heaps kept
  have kC : ∀ i (hi : i < fs.length) s, s < fs[i].length → (i ≠ o ∨ s ≠ s0) → ∀ c : Word,
      FormFoot M (FHd M ptr i s) c → X.getMem c = M.getMem c := fun i hi s hs' hne c hc => by
    obtain ⟨eli, -⟩ := hEl i hi
    have hsl : s < (vecLen M (ptr + BitVec.ofNat 64 (24 * i))).toNat := by rw [eli]; exact hs'
    have hlt := (f1 c (.inr (.inr ⟨i, s, hi, hsl, hc⟩))).2
    refine hk c hlt (fun h => (f4 i s c hi hsl hc).2 o ho (hsub c h)) (fun h => ?_)
    exact f5 i s o s0 c hi ho hsl (by rw [elo]; exact hs) (hne.imp id id) hc (.inl h)
  -- the other `Form`s' values kept
  have hform : ∀ i (hi : i < fs.length) s (hs' : s < fs[i].length), (i ≠ o ∨ s ≠ s0) →
      LiveFormAt env X (FHd M ptr i s) fs[i][s] := fun i hi s hs' hne => by
    obtain ⟨p2, c2, hv2, -⟩ := hv.elems i hi
    have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
    have hF0 := hv2.elems s hs'
    simp only [Layouts.Form.byteSize] at hF0
    have e := eH i hi s hs'
    have eF : FHd M ptr i s = p2 + BitVec.ofNat 64 (24 * s) := by simp only [FHd, ep2]
    rw [← eF] at hF0
    have hb2 := (hEl i hi).2
    exact Layout.AddScaledVals.formIn_mono (formIn_foot hF0 (fun jj hj => kB i hi s hs' hne _ (by
      have e8 : (FHd M ptr i s + BitVec.ofNat 64 (8 * jj)).toNat = (FHd M ptr i s).toNat + 8 * jj :=
        toNat_add_ofNat (by omega)
      unfold InRange; rw [e8]; omega)) (kC i hi s hs' hne)) hN
  -- the `Vec<Form>`s' headers' words
  have hhd : ∀ i, i < fs.length → ∀ jj, jj < 3 →
      X.getMem (ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * jj)) =
        M.getMem (ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * jj)) := fun i hi jj hj =>
    kA i hi _ (by
      have e8 : (ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * jj)).toNat = ptr.toNat + 24 * i + 8 * jj := by
        rw [toNat_add_ofNat (by rw [eI i hi]; omega), eI i hi]
      unfold InRange; rw [e8, eI i hi]; omega)
  have ePX : ∀ i, i < fs.length →
      vecPtr X (ptr + BitVec.ofNat 64 (24 * i)) = vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) :=
    fun i hi => by have := hhd i hi 1 (by omega); simpa [vecPtr] using this
  have eFX : ∀ i, i < fs.length → ∀ s, FHd X ptr i s = FHd M ptr i s := fun i hi s => by simp only [FHd, ePX i hi]
  -- the other `Form`s' `Sep` kept
  have hsepK : ∀ i (hi : i < fs.length) s (hs' : s < fs[i].length), (i ≠ o ∨ s ≠ s0) →
      ∀ t (ht : t < fs[i][s].terms.length),
      Layout.AddScaledVals.Sep X (FHd M ptr i s) (vecPtr X (FHd M ptr i s)) (vecCap X (FHd M ptr i s)).toNat
        (vecPtr X (FHd M ptr i s) + BitVec.ofNat 64 (40 * t)) fs[i][s].terms[t] := fun i hi s hs' hne t ht => by
    obtain ⟨p2, c2, hv2, -⟩ := hv.elems i hi
    have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
    have hF0 := hv2.elems s hs'
    simp only [Layouts.Form.byteSize] at hF0
    have eF : FHd M ptr i s = p2 + BitVec.ofNat 64 (24 * s) := by simp only [FHd, ep2]
    rw [← eF] at hF0
    obtain ⟨-, hle', hcb⟩ := form_parts hF0
    have hb2 := (hEl i hi).2
    have e := eH i hi s hs'
    have kH : ∀ o', o' < 24 → X.getMem (FHd M ptr i s + BitVec.ofNat 64 o') =
        M.getMem (FHd M ptr i s + BitVec.ofNat 64 o') := fun o' ho' => kB i hi s hs' hne _ (by
      have e8 : (FHd M ptr i s + BitVec.ofNat 64 o').toNat = (FHd M ptr i s).toNat + o' := toNat_add_ofNat (by omega)
      unfold InRange; rw [e8]; omega)
    have epX : vecPtr X (FHd M ptr i s) = vecPtr M (FHd M ptr i s) := kH 8 (by omega)
    have ecX : vecCap X (FHd M ptr i s) = vecCap M (FHd M ptr i s) := by
      have := kH 0 (by omega); simpa [vecCap, Layouts.Vec.cap] using this
    rw [epX, ecX]
    have hq : (vecPtr M (FHd M ptr i s)).toNat + 40 * (vecCap M (FHd M ptr i s)).toNat < 2 ^ 64 := by
      rcases hcb with h0 | ⟨-, h2⟩
      · omega
      · omega
    have eT : (vecPtr M (FHd M ptr i s) + BitVec.ofNat 64 (40 * t) + 8#64).toNat =
        (vecPtr M (FHd M ptr i s)).toNat + 40 * t + 8 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have k8 := kC i hi s hs' hne (vecPtr M (FHd M ptr i s) + BitVec.ofNat 64 (40 * t) + 8#64)
      (.inl (by unfold InRange; rw [eT]; omega))
    have := hS i hi s hs' t ht
    unfold Layout.AddScaledVals.Sep at this ⊢
    rw [k8]
    exact this
  have hlen : (fs.set o (fs[o].set s0 g)).length = fs.length := List.length_set ..
  refine ⟨⟨ptr, cap, ⟨eX, ?_, ?_, by rw [hlen]; exact hle, hcl, fun i hi => ?_⟩,
    by unfold Env.Live; simp only [Layouts.Vec.byteSize]; rw [hlen]; omega⟩, ?_⟩
  · have := hH 0 (by omega); rw [← hv.cap_eq]; simpa [vecCap, Layouts.Vec.cap] using this
  · have := hH 2 (by omega); rw [hlen, ← hv.len_eq]; simpa [vecLen, Layouts.Vec.len] using this
  · rw [hlen] at hi
    obtain ⟨p2, c2, hv2, hl2⟩ := hv.elems i hi
    have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
    have hcl2 := hv2.cap_lt
    have hle2 := hv2.len_le
    unfold Env.Live at hl2
    simp only [Layouts.Form.byteSize] at hl2
    simp only [Layouts.Vec.byteSize, List.getElem_set]
    by_cases hio : o = i
    · subst hio
      simp only [ite_true]
      have hl' : (fs[o].set s0 g).length = fs[o].length := List.length_set ..
      refine ⟨p2, c2, ⟨by rw [ePX o ho, ep2], ?_, ?_, by rw [hl']; exact hle2, hcl2, fun s hs' => ?_⟩, ?_⟩
      · have := hhd o ho 0 (by omega); rw [← hv2.cap_eq]; simpa [vecCap, Layouts.Vec.cap] using this
      · have := hhd o ho 2 (by omega); rw [hl', ← hv2.len_eq]; simpa [vecLen, Layouts.Vec.len] using this
      · rw [hl'] at hs'
        simp only [Layouts.Form.byteSize, List.getElem_set]
        have eF : p2 + BitVec.ofNat 64 (24 * s) = FHd M ptr o s := by simp only [FHd, ep2]
        rw [eF]
        by_cases hss : s0 = s
        · subst hss; simp only [ite_true]; exact hg.1
        · simp only [hss, ite_false]; exact hform o ho s hs' (.inr (Ne.symm hss))
      · unfold Env.Live; simp only [Layouts.Form.byteSize]; rw [hl']; omega
    · simp only [hio, ite_false]
      refine ⟨p2, c2, Layout.FormInKeep.vecAt_move hv2 (hhd i hi) fun _ s hs' => ?_, by
        unfold Env.Live; exact Nat.le_trans (by simpa using hl2) hN⟩
      simp only [Layouts.Form.byteSize]
      have eF : p2 + BitVec.ofNat 64 (24 * s) = FHd M ptr i s := by simp only [FHd, ep2]
      rw [eF]
      exact hform i hi s hs' (.inl (Ne.symm hio))
  · intro i hi s hs t ht
    rw [hlen] at hi
    rw [eFX i hi]
    simp only [List.getElem_set] at hs ht ⊢
    by_cases hio : o = i
    · subst hio
      simp only [ite_true, List.getElem_set] at hs ht ⊢
      rw [List.length_set] at hs
      by_cases hss : s0 = s
      · subst hss
        simp only [ite_true] at ht ⊢
        exact hg.2 t ht
      · simp only [hss, ite_false] at ht ⊢
        exact hsepK o ho s hs (.inr (Ne.symm hss)) t ht
    · simp only [hio, ite_false] at hs ht ⊢
      exact hsepK i hi s hs (.inl (Ne.symm hio)) t ht

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.formsV_740' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.formsV_740
