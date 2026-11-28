/-
  Rv64mc.Proof.Layout.FormInKeep

  `Spec.Layout.FormIn lo hi`, a `Form` whose buffers lie in `[lo, hi)`, is kept by whatever keeps that region and
  its header (`formIn_keep`), and moves with its header's three words (`formIn_move`). The same for a `Vec<Form>`
  with its buffer and its `Form`s' in `[lo, hi)` (`CoordsIn`, the value of one coordinate vector of a `Flushes`).

  ## Main definitions

  * `KeepsIn`, `CoordsIn`

  ## Main results

  * `formIn_move`, `formIn_keep`, `coordsIn_move`
-/

import Rv64mc.Spec.Layout.Repr

namespace Rv64mc.Proof.Layout.FormInKeep

open RiscvZkvm.Rv64 Rv64mc.Spec.Layout

/-- `m'` has `m`'s words at every address in `[lo, hi)`. -/
def KeepsIn (m m' : MachineState) (lo hi : Word) : Prop :=
  ∀ b : Word, lo.toNat ≤ b.toNat → b.toNat < hi.toNat → m'.getMem b = m.getMem b

/-- **The `Vec<Form>` `fs` at `a`**, its buffer and every `Form`'s in `[lo, hi)`. -/
def CoordsIn (lo hi : Word) (m : MachineState) (a : Word) (fs : List LeanVM.Protocol.Verifier.Form) : Prop :=
  ∃ q cap, VecAt (ElemsAt Layouts.Vec.byteSize (FormIn lo hi)) m a q cap fs ∧
    BufIn lo hi q cap Layouts.Vec.byteSize

theorem keeps_of {m m' : MachineState} {lo hi a : Word} {n : Nat} (h : KeepsIn m m' lo hi)
    (hr : n = 0 ∨ Region lo hi a n) : Keeps m m' a n := fun b hb => by
  unfold InRange at hb
  rcases hr with hr | hr
  · omega
  · unfold Region at hr; exact h b (by omega) (by omega)

/-- **A vector header moved**: the three words at `a'` in `m'` are those at `a` in `m`. -/
theorem vecAt_move {α : Type} {E : MachineState → Word → List α → Prop} {m m' : MachineState} {a a' ptr : Word}
    {cap : Nat} {xs : List α} (h : VecAt E m a ptr cap xs)
    (hw : ∀ j, j < 3 → m'.getMem (a' + BitVec.ofNat 64 (8 * j)) = m.getMem (a + BitVec.ofNat 64 (8 * j)))
    (he : E m ptr xs → E m' ptr xs) : VecAt E m' a' ptr cap xs := by
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  simp only [Nat.mul_zero, Nat.mul_one] at h0 h1 h2
  exact ⟨by unfold vecPtr; simp only [Layouts.Vec.ptr]; rw [h1]; exact h.ptr_eq,
    by unfold vecCap; simp only [Layouts.Vec.cap]; rw [h0]; exact h.cap_eq,
    by unfold vecLen; simp only [Layouts.Vec.len]; rw [show (8 * 2 : Nat) = 16 from rfl] at h2; rw [h2]; exact h.len_eq,
    h.len_le, h.cap_lt, he h.elems⟩

/-- The `k`-th element of `ElemsAt size` within a region-held buffer. -/
theorem elem_region {lo hi q : Word} {cap size n k : Nat} (hb : BufIn lo hi q cap size) (hn : n ≤ cap)
    (hk : k < n) (hq : q.toNat + size * n < 2 ^ 64) :
    Region lo hi (q + BitVec.ofNat 64 (size * k)) size := by
  have e : (q + BitVec.ofNat 64 (size * k)).toNat = q.toNat + size * k := toNat_add_ofNat (by
    have := Nat.mul_le_mul_left size (show k + 1 ≤ n by omega); rw [Nat.mul_succ] at this; omega)
  rcases hb with hb | ⟨h1, h2⟩
  · omega
  · unfold Region; rw [e]
    have := Nat.mul_le_mul_left size (show k + 1 ≤ cap by omega); rw [Nat.mul_succ] at this
    exact ⟨by omega, by omega⟩

/-- **A term kept** by its region. -/
theorem termIn_keep {lo hi a : Word} {m m' : MachineState} {t}
    (h : TermIn lo hi m a t) (hr : Region lo hi a Layouts.VecUsizeE.byteSize) (hk : KeepsIn m m' lo hi) :
    TermIn lo hi m' a t := by
  obtain ⟨q, cap, hv, hb, he⟩ := h
  simp only [Layouts.VecUsizeE.byteSize] at hr
  have ha : a.toNat + 40 < 2 ^ 64 := by unfold Region at hr; have := hi.isLt; omega
  refine ⟨q, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega)
    (keeps_of hk (.inr ⟨hr.1, by simp only [Layouts.Vec.byteSize]; have := hr.2; omega⟩))
    (fun hw => hw.keep (keeps_of hk ?_)), hb, he.keep ?_ (keeps_of hk (.inr ?_))⟩
  · rcases hb with hb | hb
    · have := hv.len_le; simp only [List.length_map]; left; omega
    · right; refine ⟨hb.1, ?_⟩; have := hb.2; have := hv.len_le; simp only [List.length_map]
      have := Nat.mul_le_mul_left 8 this; omega
  · simp only [Layouts.VecUsizeE.f1, Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]; omega
  · simp only [Layouts.VecUsizeE.f1, Layouts.E.byteSize]; unfold Region at hr ⊢
    rw [toNat_add_ofNat (by omega)]; omega

/-- **A `Form` moved**: its header's three words copied from `a` in `m` to `a'` in `m'`, its region kept. -/
theorem formIn_move {lo hi a a' : Word} {m m' : MachineState} {f : LeanVM.Protocol.Verifier.Form}
    (h : FormIn lo hi m a f)
    (hw : ∀ j, j < 3 → m'.getMem (a' + BitVec.ofNat 64 (8 * j)) = m.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hk : KeepsIn m m' lo hi) : FormIn lo hi m' a' f := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, vecAt_move hv hw fun he => ⟨he.1, fun k hk' => ?_⟩, hb⟩
  exact termIn_keep (he.2 k hk') (elem_region hb hv.len_le hk' he.1) hk

/-- **A `Form` kept** by its header and its region. -/
theorem formIn_keep {lo hi a : Word} {m m' : MachineState} {f : LeanVM.Protocol.Verifier.Form}
    (h : FormIn lo hi m a f) (ha : ∀ j, j < 3 → m'.getMem (a + BitVec.ofNat 64 (8 * j)) =
      m.getMem (a + BitVec.ofNat 64 (8 * j))) (hk : KeepsIn m m' lo hi) : FormIn lo hi m' a f :=
  formIn_move h ha hk

/-- **A `Vec<Form>` moved**: its header's three words copied, its region kept. -/
theorem coordsIn_move {lo hi a a' : Word} {m m' : MachineState} {fs : List LeanVM.Protocol.Verifier.Form}
    (h : CoordsIn lo hi m a fs)
    (hw : ∀ j, j < 3 → m'.getMem (a' + BitVec.ofNat 64 (8 * j)) = m.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hk : KeepsIn m m' lo hi) : CoordsIn lo hi m' a' fs := by
  obtain ⟨q, cap, hv, hb⟩ := h
  refine ⟨q, cap, vecAt_move hv hw fun he => ⟨he.1, fun k hk' => ?_⟩, hb⟩
  have hr := elem_region hb hv.len_le hk' he.1
  simp only [Layouts.Vec.byteSize] at hr ⊢
  have hra : (q + BitVec.ofNat 64 (24 * k)).toNat + 24 < 2 ^ 64 := by unfold Region at hr; have := hi.isLt; omega
  refine formIn_move (he.2 k hk') (fun j hj => hk _ ?_ ?_) hk <;> unfold Region at hr <;>
    rw [toNat_add_ofNat (by omega)] <;> omega

end Rv64mc.Proof.Layout.FormInKeep
