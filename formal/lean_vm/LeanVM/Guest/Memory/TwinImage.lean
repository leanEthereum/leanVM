/-
  LeanVM.Guest.Memory.TwinImage

  Two images of corresponding writes read related words (`image_rel`), and two resolutions of the
  temporaries' chains along one chain structure resolve to related words (`resolveF_rel`).
-/

module

public import LeanVM.Guest.Memory.Discharge
import LeanVM.Semantics.Lemmas

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-! ## Images -/

section Image

variable {κ : ℕ} {Rv : E → E → Prop}

/-- An address no write names reads `0`. -/
theorem image_apply_none {ws : List Write} {i : Fin (2 ^ κ)} (h : ∀ q ∈ ws, q.1 ≠ addressOfIndex i) :
    image κ ws i = 0 := by
  unfold image
  rw [List.find?_eq_none.mpr fun q hq => by simpa using h q hq]

/-- **Two images of corresponding writes read related words**: each write of either has one at its address
in the other, the first's related to the second's. -/
theorem image_rel (hκ : κ < 64) (h0 : Rv 0 0) {ws1 ws2 : List Write} (hc1 : Consistent ws1)
    (hc2 : Consistent ws2) (hf : ∀ q1 ∈ ws1, ∃ q2 ∈ ws2, q2.1 = q1.1 ∧ Rv q1.2 q2.2)
    (hb : ∀ q2 ∈ ws2, ∃ q1 ∈ ws1, q1.1 = q2.1) (A : K) :
    ((image κ ws1).read A = none ∧ (image κ ws2).read A = none) ∨
      ∃ w1 w2, (image κ ws1).read A = some w1 ∧ (image κ ws2).read A = some w2 ∧ Rv w1 w2 := by
  by_cases hA : ∃ i : Fin (2 ^ κ), A = addressOfIndex i
  · right
    obtain ⟨i, rfl⟩ := hA
    by_cases hw : ∃ q1 ∈ ws1, q1.1 = addressOfIndex i
    · obtain ⟨q1, hq1, he1⟩ := hw
      obtain ⟨q2, hq2, he2, hr⟩ := hf q1 hq1
      refine ⟨q1.2, q2.2, ?_, ?_, hr⟩
      · rw [← he1]; exact image_read hκ hc1 hq1 ⟨i, he1⟩
      · rw [← he1, ← he2]; exact image_read hκ hc2 hq2 ⟨i, he2.trans he1⟩
    · have h2 : ∀ q ∈ ws2, q.1 ≠ addressOfIndex i := fun q hq he => by
        obtain ⟨q1, hq1, he1⟩ := hb q hq
        exact hw ⟨q1, hq1, he1.trans he⟩
      refine ⟨0, 0, ?_, ?_, h0⟩
      · rw [MemoryImage.read_gpow hκ, image_apply_none fun q hq he => hw ⟨q, hq, he⟩]
      · rw [MemoryImage.read_gpow hκ, image_apply_none h2]
  · left
    exact ⟨(MemoryImage.read_eq_none_iff _).mpr fun i hi => hA ⟨i, hi⟩,
      (MemoryImage.read_eq_none_iff _).mpr fun i hi => hA ⟨i, hi⟩⟩

/-- `image_rel` for two log-sizes known equal. -/
theorem image_rel2 {κ1 κ2 : ℕ} (he : κ1 = κ2) (hκ : κ1 < 64) (h0 : Rv 0 0) {ws1 ws2 : List Write}
    (hc1 : Consistent ws1) (hc2 : Consistent ws2) (hf : ∀ q1 ∈ ws1, ∃ q2 ∈ ws2, q2.1 = q1.1 ∧ Rv q1.2 q2.2)
    (hb : ∀ q2 ∈ ws2, ∃ q1 ∈ ws1, q1.1 = q2.1) (A : K) :
    ((image κ1 ws1).read A = none ∧ (image κ2 ws2).read A = none) ∨
      ∃ w1 w2, (image κ1 ws1).read A = some w1 ∧ (image κ2 ws2).read A = some w2 ∧ Rv w1 w2 := by
  subst he
  exact image_rel hκ h0 hc1 hc2 hf hb A

end Image

/-! ## Resolutions -/

section Resolve

variable {α : Type} {W1 W2 : K → E → Prop} {Θ1 Θ2 : α → Prop} {c a : α → K} {Rv : E → E → Prop}

theorem iterR_congr (hn : ∀ x, nextR Θ1 c a x = nextR Θ2 c a x) :
    ∀ (n : ℕ) (x : K), iterR Θ1 c a n x = iterR Θ2 c a n x
  | 0, _ => rfl
  | n + 1, x => by
      rw [iterR, iterR, iterR_congr hn n x]
      congr 1
      funext y
      exact hn y

theorem termR_congr (hn : ∀ x, nextR Θ1 c a x = nextR Θ2 c a x) {x e : K} :
    TermR Θ1 c a x e ↔ TermR Θ2 c a x e := by
  unfold TermR
  simp only [iterR_congr hn, hn]

/-- **Two resolutions along one chain structure are related**, the fixed words at each address existing in
both or neither, and related. -/
theorem resolveF_rel (hn : ∀ x, nextR Θ1 c a x = nextR Θ2 c a x)
    (hex : ∀ x, (∃ w, W1 x w) ↔ ∃ w, W2 x w) (hR : ∀ x w1 w2, W1 x w1 → W2 x w2 → Rv w1 w2) (h0 : Rv 0 0)
    (x : K) : Rv (resolveF W1 Θ1 c a x) (resolveF W2 Θ2 c a x) := by
  classical
  unfold resolveF
  by_cases h : ∃ e, TermR Θ1 c a x e
  · have h' : ∃ e, TermR Θ2 c a x e := let ⟨e, he⟩ := h; ⟨e, (termR_congr hn).mp he⟩
    rw [dite_eq_left h, dite_eq_left h']
    have he : Classical.choose h' = Classical.choose h :=
      termR_unique (Classical.choose_spec h') ((termR_congr hn).mp (Classical.choose_spec h))
    rw [he]
    set e := Classical.choose h
    unfold baseR
    by_cases hw : ∃ w, W1 e w
    · have hw' := (hex e).mp hw
      rw [dite_eq_left hw, dite_eq_left hw']
      exact hR e _ _ (Classical.choose_spec hw) (Classical.choose_spec hw')
    · have hw' : ¬ ∃ w, W2 e w := fun h2 => hw ((hex e).mpr h2)
      rw [dite_eq_right hw, dite_eq_right hw']
      exact h0
  · have h' : ¬ ∃ e, TermR Θ2 c a x e := fun ⟨e, he⟩ => h ⟨e, (termR_congr hn).mpr he⟩
    rw [dite_eq_right h, dite_eq_right h']
    exact h0

/-- **Two chain structures with the same cells and reads give the same steps**: each temporary of either
has one of the other at its cell reading its address, and a cell of the first reads one address. -/
theorem nextR_congr (h12 : ∀ τ, Θ1 τ → ∃ τ', Θ2 τ' ∧ c τ' = c τ ∧ a τ' = a τ)
    (h21 : ∀ τ, Θ2 τ → ∃ τ', Θ1 τ' ∧ c τ' = c τ ∧ a τ' = a τ)
    (hu : ∀ τ τ', Θ1 τ → Θ1 τ' → c τ = c τ' → a τ = a τ') (x : K) :
    nextR Θ1 c a x = nextR Θ2 c a x := by
  classical
  unfold nextR
  by_cases h : ∃ τ, Θ1 τ ∧ c τ = x
  · have h' : ∃ τ, Θ2 τ ∧ c τ = x := by
      obtain ⟨τ, hτ, hc⟩ := h
      obtain ⟨τ', hτ', hc', -⟩ := h12 τ hτ
      exact ⟨τ', hτ', hc'.trans hc⟩
    rw [dite_eq_left h, dite_eq_left h']
    obtain ⟨hτ1, hc1⟩ := Classical.choose_spec h
    obtain ⟨hτ2, hc2⟩ := Classical.choose_spec h'
    obtain ⟨τ', hτ', hc', ha'⟩ := h21 _ hτ2
    rw [← ha', hu _ τ' hτ1 hτ' (hc1.trans (hc2.symm.trans hc'.symm))]
  · have h' : ¬ ∃ τ, Θ2 τ ∧ c τ = x := fun ⟨τ, hτ, hc⟩ => by
      obtain ⟨τ', hτ', hc', -⟩ := h21 τ hτ
      exact h ⟨τ', hτ', hc'.trans hc⟩
    rw [dite_eq_right h, dite_eq_right h']

end Resolve

end

end LeanVM.Guest.Memory
