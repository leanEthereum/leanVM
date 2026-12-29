module

public import ProverAsm.Model.Witness.Columns.WinsH

/-!
# `build`'s windows pairwise apart, the `KECCAK` input lanes' empty

`build`'s windows after `split_stack`, the `KECCAK` words' buffers and `q_keccak`'s spare slots, for any
placements that `split_stack` carves:

- `splitStack_winsApart`: pairwise apart (`WinsApart`). `carve` hands out consecutive ranges of the stack
  (`CarveInv`); each word and input gets a buffer of its own (`VirtInv`); the spare slots are consecutive ranges of
  `q_keccak`'s window, which is apart from every other window and is itself dropped (`SpareInv`);
- `splitStack_lanes`: the `KECCAK` input lanes' windows empty when those columns are not placed (`EmptyOn`): no
  step sets them.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## Windows apart -/

/-- Two windows share no slot: other buffers, or slot ranges apart. -/
def Win.Apart (w w' : Win) : Prop := w.buf ≠ w'.buf ∨ w.off + w.len ≤ w'.off ∨ w'.off + w'.len ≤ w.off

/-- **The windows pairwise apart**, the empty ones aside: two columns' nonempty windows share no slot. -/
def WinsApart (wins : Array Win) : Prop :=
  ∀ c c', c ≠ c' → (wins.getD c Win.empty).len ≠ 0 → (wins.getD c' Win.empty).len ≠ 0 →
    (wins.getD c Win.empty).Apart (wins.getD c' Win.empty)

theorem getD_set_ne {W : Array Win} {x c : Nat} (w : Win) (h : c ≠ x) :
    (W.set! x w).getD c Win.empty = W.getD c Win.empty := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Ne.symm h, ↓reduceIte]

theorem getD_set_self (W : Array Win) (x : Nat) (w : Win) :
    (W.set! x w).getD x Win.empty = w ∨ (W.set! x w).getD x Win.empty = Win.empty := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    ↓reduceIte]
  split <;> simp

/-- A nonempty window after `set!` at `x`: the new one at `x`, the old one elsewhere. -/
theorem getD_set_nonempty {W : Array Win} {x c : Nat} {w : Win} (hl : ((W.set! x w).getD c Win.empty).len ≠ 0) :
    (c = x ∧ (W.set! x w).getD c Win.empty = w) ∨ (c ≠ x ∧ (W.set! x w).getD c Win.empty = W.getD c Win.empty) := by
  by_cases hc : c = x
  · subst hc
    rcases getD_set_self W c w with e | e
    · exact .inl ⟨rfl, e⟩
    · rw [e] at hl
      exact absurd rfl hl
  · exact .inr ⟨hc, getD_set_ne w hc⟩

theorem Win.Apart.symm {w w' : Win} (h : w.Apart w') : w'.Apart w := by
  rcases h with h | h | h
  · exact .inl (Ne.symm h)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- A window within `qk`'s slots is apart from what `qk` is apart from. -/
theorem Win.Apart.within {w qk s : Win} (h : w.Apart qk) (hb : s.buf = qk.buf) (h1 : qk.off ≤ s.off)
    (h2 : s.off + s.len ≤ qk.off + qk.len) : s.Apart w := by
  rcases h with h | h | h
  · exact .inl fun e => h (e.symm.trans hb)
  · exact .inr (.inr (by omega))
  · exact .inr (.inl (by omega))

/-- **`set!` keeps the windows apart** when the new window is apart from every other nonempty one. -/
theorem WinsApart.set {W : Array Win} (h : WinsApart W) {x : Nat} {w : Win}
    (hx : ∀ c, c ≠ x → (W.getD c Win.empty).len ≠ 0 → w.len ≠ 0 → w.Apart (W.getD c Win.empty)) :
    WinsApart (W.set! x w) := by
  intro c c' hne hl hl'
  rcases getD_set_nonempty hl with ⟨hc, e⟩ | ⟨hc, e⟩ <;>
    rcases getD_set_nonempty hl' with ⟨hc', e'⟩ | ⟨hc', e'⟩
  · exact absurd (hc.trans hc'.symm) hne
  · rw [e] at hl
    rw [e'] at hl'
    rw [e, e']
    exact hx c' hc' hl' hl
  · rw [e] at hl
    rw [e'] at hl'
    rw [e, e']
    exact (hx c hc hl hl').symm
  · rw [e] at hl
    rw [e'] at hl'
    rw [e, e']
    exact h c c' hne hl hl'

/-! ## `carve` -/

/-- `carve`'s windows: pairwise apart, each nonempty one a window of the stack below the slots placed. -/
def CarveInv (W : Array Win) (placed : Nat) : Prop :=
  WinsApart W ∧ ∀ c, (W.getD c Win.empty).len ≠ 0 → (W.getD c Win.empty).buf = .stack ∧
    (W.getD c Win.empty).off + (W.getD c Win.empty).len ≤ placed

theorem carveInv_replicate (n placed : Nat) : CarveInv (Array.replicate n Win.empty) placed := by
  have e : ∀ c, (Array.replicate n Win.empty).getD c Win.empty = Win.empty := fun c => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> rfl
  exact ⟨fun c _ _ hl => absurd (by rw [e]; rfl) hl, fun c hl => absurd (by rw [e]; rfl) hl⟩

theorem carve_inv (qLen : Nat) :
    ∀ (L : List (Nat × Placement)) (W : Array Win) (placed : Nat) {W' : Array Win} {placed' : Nat},
      CarveInv W placed → carve qLen L W placed = some (W', placed') → CarveInv W' placed'
  | [], W, placed, W', placed', h, hc => by
    simp only [carve, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    exact h
  | (c, p) :: rest, W, placed, W', placed', h, hc => by
    simp only [carve] at hc
    split at hc
    · refine carve_inv qLen rest _ _ ⟨h.1.set fun c' _ hl' _ => .inr (.inr (h.2 c' hl').2), fun c' hl' => ?_⟩ hc
      rcases getD_set_nonempty hl' with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hl' ⊢
      · exact ⟨rfl, Nat.le_refl _⟩
      · exact ⟨(h.2 c' hl').1, Nat.le_trans (h.2 c' hl').2 (Nat.le_add_right _ _)⟩
    · cases hc

/-! ## The words' and inputs' buffers -/

/-- The windows pairwise apart, a word's (an input's) buffer only at its column. -/
def VirtInv (W : Array Win) : Prop :=
  WinsApart W ∧ ∀ c, (W.getD c Win.empty).len ≠ 0 →
    (∀ w, (W.getD c Win.empty).buf = .word w → c = keccakBase + keccakOut + w) ∧
    (∀ v, (W.getD c Win.empty).buf = .input v → c = keccakBase + keccakInw + v)

theorem VirtInv.of_carve {W : Array Win} {placed : Nat} (h : CarveInv W placed) : VirtInv W :=
  ⟨h.1, fun c hl => ⟨fun w e => (by rw [(h.2 c hl).1] at e; cases e), fun v e => (by rw [(h.2 c hl).1] at e; cases e)⟩⟩

theorem VirtInv.setWord {W : Array Win} (h : VirtInv W) (w steps : Nat) :
    VirtInv (W.set! (keccakBase + keccakOut + w) ⟨.word w, 0, steps⟩) := by
  refine ⟨h.1.set fun c hc hl _ => .inl fun e => hc ((h.2 c hl).1 w e.symm), fun c hl => ?_⟩
  rcases getD_set_nonempty hl with ⟨hc, e⟩ | ⟨-, e⟩ <;> rw [e] at hl ⊢
  · exact ⟨fun w' e' => (by cases e'; exact hc), fun v e' => (by cases e')⟩
  · exact h.2 c hl

theorem VirtInv.setInput {W : Array Win} (h : VirtInv W) (v steps : Nat) :
    VirtInv (W.set! (keccakBase + keccakInw + v) ⟨.input v, 0, steps⟩) := by
  refine ⟨h.1.set fun c hc hl _ => .inl fun e => hc ((h.2 c hl).2 v e.symm), fun c hl => ?_⟩
  rcases getD_set_nonempty hl with ⟨hc, e⟩ | ⟨-, e⟩ <;> rw [e] at hl ⊢
  · exact ⟨fun w' e' => (by cases e'), fun v' e' => (by cases e'; exact hc)⟩
  · exact h.2 c hl

theorem virtInv_virtual {W : Array Win} (h : VirtInv W) (steps : Nat) : VirtInv (virtualWindows W steps) := by
  unfold virtualWindows
  exact fold_inv (fun _ W => VirtInv W) _ _ _
    (fold_inv (fun _ W => VirtInv W) _ _ _ h fun w _ W hW => hW.setWord w steps) fun v _ W hW => hW.setInput v steps

/-! ## `q_keccak`'s spare slots -/

/-- The windows pairwise apart after the first `j` spare slots of `qk`: each nonempty one a spare slot `k < j` or
apart from `qk`. -/
def SpareInv (qk : Win) (steps j : Nat) (W : Array Win) : Prop :=
  WinsApart W ∧ ∀ c, (W.getD c Win.empty).len ≠ 0 →
    (∃ k < j, W.getD c Win.empty = ⟨qk.buf, qk.off + qkeccakSlots * steps + k * steps, steps⟩) ∨
      (W.getD c Win.empty).Apart qk

theorem SpareInv.step {qk : Win} {steps j : Nat} {W : Array Win} (h : SpareInv qk steps j W)
    (hj : j < (qk.len - qkeccakSlots * steps) / steps) (x : Nat) :
    SpareInv qk steps (j + 1) (W.set! x ⟨qk.buf, qk.off + qkeccakSlots * steps + j * steps, steps⟩) := by
  have hst : 0 < steps := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
  have h1 : (j + 1) * steps ≤ qk.len - qkeccakSlots * steps :=
    Nat.le_trans (Nat.mul_le_mul_right steps hj) (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h1
  refine ⟨h.1.set fun c _ hl _ => ?_, fun c hl => ?_⟩
  · rcases h.2 c hl with ⟨k, hk, e⟩ | ha
    · rw [e]
      have : (k + 1) * steps ≤ j * steps := Nat.mul_le_mul_right steps hk
      rw [Nat.succ_mul] at this
      exact .inr (.inr (by dsimp only; omega))
    · exact ha.within rfl (show qk.off ≤ qk.off + qkeccakSlots * steps + j * steps by omega)
        (show qk.off + qkeccakSlots * steps + j * steps + steps ≤ qk.off + qk.len by omega)
  · rcases getD_set_nonempty hl with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hl ⊢
    · exact .inl ⟨j, Nat.lt_succ_self _, rfl⟩
    · exact (h.2 c hl).imp (fun ⟨k, hk, e'⟩ => ⟨k, by omega, e'⟩) id

/-- **`build`'s windows** are pairwise apart, and each nonempty one is a spare slot of `q_keccak`'s window or apart
from
that window, whatever placements `split_stack` carves, when that window is not empty. -/
theorem splitStack_spare {pl : List (Option Placement)} {b0 b : Bufs} {wins : Array Win}
    (hs : splitStack b0 pl = some (b, wins)) (steps : Nat)
    (hq : ((virtualWindows wins steps).getD qkeccak Win.empty).len ≠ 0) :
    SpareInv ((virtualWindows wins steps).getD qkeccak Win.empty) steps
      ((((virtualWindows wins steps).getD qkeccak Win.empty).len - qkeccakSlots * steps) / steps)
      (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
        ((virtualWindows wins steps).getD qkeccak Win.empty) steps) := by
  have hC : ∃ placed, CarveInv wins placed := by
    unfold splitStack at hs
    split at hs
    · rename_i wins' placed hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.2]
      exact ⟨placed, carve_inv _ _ _ _ (carveInv_replicate _ 0) hc⟩
    · cases hs
  have hV : VirtInv (virtualWindows wins steps) := virtInv_virtual (VirtInv.of_carve hC.choose_spec) steps
  have hW3 : WinsApart ((virtualWindows wins steps).set! qkeccak Win.empty) :=
    hV.1.set fun _ _ _ h => absurd rfl h
  unfold spareWindows
  refine fold_inv (fun j W => SpareInv ((virtualWindows wins steps).getD qkeccak Win.empty) steps j W) _ _ _
      ⟨hW3, fun c hl => .inr ?_⟩
    fun j hj W hW => hW.step hj _
  rcases getD_set_nonempty hl with ⟨-, e⟩ | ⟨hc, e⟩ <;> rw [e] at hl ⊢
  · exact absurd rfl hl
  · exact hV.1 c qkeccak hc hl hq

/-- **`build`'s windows are pairwise apart**, whatever placements `split_stack` carves, when `q_keccak`'s window is
not
empty. -/
theorem splitStack_winsApart {pl : List (Option Placement)} {b0 b : Bufs} {wins : Array Win}
    (hs : splitStack b0 pl = some (b, wins)) (steps : Nat)
    (hq : ((virtualWindows wins steps).getD qkeccak Win.empty).len ≠ 0) :
    WinsApart (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps) := (splitStack_spare hs steps hq).1

/-- **Each nonempty window of `build`'s is apart from `q_keccak`'s states** (its first `50 · steps` slots), when they
fit in its window. -/
theorem splitStack_states {pl : List (Option Placement)} {b0 b : Bufs} {wins : Array Win}
    (hs : splitStack b0 pl = some (b, wins)) {steps : Nat} (h0 : 0 < steps)
    (hle : qkeccakSlots * steps ≤ ((virtualWindows wins steps).getD qkeccak Win.empty).len) {c : Nat}
    (hl : ((spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps).getD c Win.empty).len ≠ 0) :
    ((spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps).getD c Win.empty).Apart
        ⟨((virtualWindows wins steps).getD qkeccak Win.empty).buf, ((virtualWindows wins steps).getD qkeccak
            Win.empty).off,
          qkeccakSlots * steps⟩ := by
  have hpos : 0 < qkeccakSlots * steps := Nat.mul_pos (by decide) h0
  have hq : ((virtualWindows wins steps).getD qkeccak Win.empty).len ≠ 0 := by omega
  rcases (splitStack_spare hs steps hq).2 c hl with ⟨k, -, e⟩ | ha
  · rw [e]
    exact .inr (.inr (Nat.le_add_right _ _))
  · rcases ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (by dsimp only; omega))

/-! ## The `KECCAK` input lanes -/

/-- The windows at the columns `P` holds are empty. -/
def EmptyOn (P : Nat → Prop) (W : Array Win) : Prop := ∀ c, P c → (W.getD c Win.empty).len = 0

theorem EmptyOn.set {P : Nat → Prop} {W : Array Win} (h : EmptyOn P W) {x : Nat} (hx : ¬ P x) (w : Win) :
    EmptyOn P (W.set! x w) := fun c hc => by
  rw [getD_set_ne w fun e => hx (by rw [← e]; exact hc)]
  exact h c hc

/-- The `KECCAK` input lanes' columns. -/
abbrev LaneCol (c : Nat) : Prop := keccakBase + keccakIn ≤ c ∧ c < keccakBase + keccakOut

theorem emptyOn_carve (qLen : Nat) :
    ∀ (L : List (Nat × Placement)) (W : Array Win) (placed : Nat) {W' : Array Win} {placed' : Nat},
      (∀ cp ∈ L, ¬ LaneCol cp.1) → EmptyOn LaneCol W → carve qLen L W placed = some (W', placed') →
      EmptyOn LaneCol W'
  | [], W, placed, W', placed', _, h, hc => by
    simp only [carve, Option.some.injEq, Prod.mk.injEq] at hc
    exact hc.1 ▸ h
  | (c, p) :: rest, W, placed, W', placed', hL, h, hc => by
    simp only [carve] at hc
    split at hc
    · exact emptyOn_carve qLen rest _ _ (fun cp hcp => hL cp (List.mem_cons_of_mem _ hcp))
        (h.set (hL _ List.mem_cons_self) _) hc
    · cases hc

/-- **The `KECCAK` input lanes' windows are empty** when `split_stack` places none of their columns. -/
theorem splitStack_lanes {pl : List (Option Placement)}
    (hpl : ∀ c, LaneCol c → pl.getD c none = none) {b0 b : Bufs} {wins : Array Win}
    (hs : splitStack b0 pl = some (b, wins)) (steps : Nat) :
    EmptyOn LaneCol (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps) := by
  have hO : keccakOut = keccakIn + 25 := rfl
  have hI : keccakInw = keccakOut + keccakOutputWords := rfl
  have hC : keccakCnt = keccakInw + keccakInputWords := rfl
  have h1 : EmptyOn LaneCol wins := by
    unfold splitStack at hs
    split at hs
    · rename_i wins' placed hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.2]
      refine emptyOn_carve _ _ _ _ (fun cp hcp hl => ?_) (fun c _ => ?_) hc
      · have := placedOrder_getD_of_mem hcp
        rw [hpl _ hl] at this
        cases this
      · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        split <;> rfl
    · cases hs
  have h2 : EmptyOn LaneCol (virtualWindows wins steps) := by
    unfold virtualWindows
    exact fold_inv (fun _ W => EmptyOn LaneCol W) _ _ _
      (fold_inv (fun _ W => EmptyOn LaneCol W) _ _ _ h1 fun w _ W hW => hW.set (by omega) _)
      fun v _ W hW => hW.set (by omega) _
  have h3 := h2.set (x := qkeccak) (by
    show ¬ (keccakBase + keccakIn ≤ 5 ∧ 5 < keccakBase + keccakOut)
    rw [keccakBase_eq]
    omega) Win.empty
  unfold spareWindows
  exact fold_inv (fun _ W => EmptyOn LaneCol W) _ _ _ h3 fun k _ W hW => hW.set (by
    unfold spareLocal
    split <;> omega) _

end ProverAsm.Model.Witness.Columns

end
