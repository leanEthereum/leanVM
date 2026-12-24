module

public import ProverAsm.Model.Witness.Columns.Windows
public import ProverAsm.Model.Witness.Columns.Facts
import Mathlib.Tactic.SplitIfs

/-!
# The windows the fills write through

After `split_stack`, the `KECCAK` words' buffers and `q_keccak`'s spare slots handed out
(`buildWins_getD`): a column with a block of its own but `q_keccak` its block, `q_keccak` none, a
spare slot's column its slot of `q_keccak`, an output or input word its buffer, an input lane none.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

theorem size_fold_set (n : Nat) (idx : Nat → Nat) (val : Nat → Win) (wins : Array Win) :
    (Nat.fold n (fun k _ w ↦ w.set! (idx k) (val k)) wins).size = wins.size :=
  fold_inv (fun _ w ↦ w.size = wins.size) n _ wins rfl fun _ _ w hw ↦ by simp [hw]

/-- **A fold of `set!`s at `base + k`**, `k < n`: those slots hold `val`, the others keep theirs. -/
theorem getD_fold_set_add {α : Type} (n base m : Nat) (hn : n = m) (val : Nat → α) (xs : Array α)
    (hlt : base + m ≤ xs.size) (c : Nat) (d : α) :
    (Nat.fold n (fun k _ w ↦ w.set! (base + k) (val k)) xs).getD c d =
      if base ≤ c ∧ c < base + m then val (c - base) else xs.getD c d := by
  subst hn
  refine (fold_inv (fun i w ↦ w.size = xs.size ∧ ∀ c, w.getD c d =
      if base ≤ c ∧ c < base + i then val (c - base) else xs.getD c d) n _ xs
    ⟨rfl, fun c ↦ by simp; omega⟩ fun i hi w ⟨hs, hw⟩ ↦ ⟨by simp [hs], fun c ↦ ?_⟩).2 c
  have := hw c
  simp only [Array.getD_eq_getD_getElem?] at this ⊢
  simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hc : base + i = c
  · subst hc
    simp [hs, show base + i < xs.size by omega]
  · simp only [hc, ↓reduceIte, this]
    by_cases h1 : base ≤ c ∧ c < base + i
    · simp [h1, show base ≤ c ∧ c < base + (i + 1) by omega]
    · simp [h1, show ¬ (base ≤ c ∧ c < base + (i + 1)) by omega]

theorem size_fold_set_add {α : Type} (n base : Nat) (val : Nat → α) (xs : Array α) :
    (Nat.fold n (fun k _ w ↦ w.set! (base + k) (val k)) xs).size = xs.size :=
  fold_inv (fun _ w ↦ w.size = xs.size) n _ xs rfl fun _ _ w hw ↦ by simp [hw]

/-- The windows after `split_stack` at `ks`'s placements, with the `KECCAK` words' and spare slots'. -/
def buildWinOf (ks : List Nat) (steps : Nat) (c : Nat) : Win :=
  if 73 ≤ c ∧ c < 87 then ⟨.stack, offOf ks qkeccak + qkeccakSlots * steps + (c - 73) * steps, steps⟩
  else if 116 ≤ c ∧ c < 152 then ⟨.word (c - 116), 0, steps⟩
  else if 152 ≤ c ∧ c < 179 then ⟨.input (c - 152), 0, steps⟩
  else if c ∈ blockColsOf ks ∧ c ≠ qkeccak then ⟨.stack, offOf ks c, 2 ^ ks.getD c 0⟩
  else Win.empty

theorem buildWinOf_of_block {ks : List Nat} {steps c : Nat} (hc : c ∈ blockColsOf ks)
    (h5 : c ≠ qkeccak) (h1 : ¬ (73 ≤ c ∧ c < 87)) (h2 : ¬ (116 ≤ c ∧ c < 179)) :
    buildWinOf ks steps c = ⟨.stack, offOf ks c, 2 ^ ks.getD c 0⟩ := by
  unfold buildWinOf
  simp only [h1, show ¬ (116 ≤ c ∧ c < 152) by omega, show ¬ (152 ≤ c ∧ c < 179) by omega, hc, h5,
    ne_eq, not_false_eq_true, and_self, ↓reduceIte]

theorem buildWinOf_spare {ks : List Nat} {steps c : Nat} (h1 : 73 ≤ c) (h2 : c < 87) :
    buildWinOf ks steps c =
      ⟨.stack, offOf ks qkeccak + qkeccakSlots * steps + (c - 73) * steps, steps⟩ := by
  unfold buildWinOf
  simp only [h1, h2, and_self, ↓reduceIte]

theorem buildWinOf_word {ks : List Nat} {steps w : Nat} (hw : w < 36) :
    buildWinOf ks steps (116 + w) = ⟨.word w, 0, steps⟩ := by
  unfold buildWinOf
  simp only [show ¬ (73 ≤ 116 + w ∧ 116 + w < 87) by omega, show 116 ≤ 116 + w by omega,
    show 116 + w < 152 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem buildWinOf_input {ks : List Nat} {steps v : Nat} (hv : v < 27) :
    buildWinOf ks steps (152 + v) = ⟨.input v, 0, steps⟩ := by
  unfold buildWinOf
  simp only [show ¬ (73 ≤ 152 + v ∧ 152 + v < 87) by omega, show ¬ (116 ≤ 152 + v ∧ 152 + v < 152) by omega,
    show 152 ≤ 152 + v by omega, show 152 + v < 179 by omega, and_self, ↓reduceIte,
    Nat.add_sub_cancel_left]

theorem virtualWindows_eq (wins : Array Win) (steps : Nat) :
    virtualWindows wins steps = Nat.fold keccakInputWords (fun v _ w ↦ w.set! (152 + v)
      (⟨.input v, 0, steps⟩ : Win)) (Nat.fold keccakOutputWords (fun w _ ws ↦ ws.set! (116 + w)
        (⟨.word w, 0, steps⟩ : Win)) wins) := by
  rfl

/-- `q_keccak`'s window and those before the words are kept. -/
theorem virtualWindows_getD_low (wins : Array Win) (steps : Nat) (hs : 179 ≤ wins.size) {c : Nat}
    (hc : c < 116) : (virtualWindows wins steps).getD c Win.empty = wins.getD c Win.empty := by
  rw [virtualWindows_eq, getD_fold_set_add keccakInputWords 152 27 keccakInputWords_eq _ _
    (by rw [size_fold_set]; omega), getD_fold_set_add keccakOutputWords 116 36 keccakOutputWords_eq _ _
    (by omega)]
  simp only [show ¬ (152 ≤ c ∧ c < 152 + 27) by omega, show ¬ (116 ≤ c ∧ c < 116 + 36) by omega,
    ↓reduceIte]

/-- **The windows the fills write through.** -/
theorem buildWins_getD (ks : List Nat) (wins : Array Win) (h steps : Nat) (hsteps : steps = 2 ^ h)
    (hsize : wins.size = 210)
    (hwins : ∀ c, wins.getD c Win.empty =
      if c ∈ blockColsOf ks then ⟨.stack, offOf ks c, 2 ^ ks.getD c 0⟩ else Win.empty)
    (hk5 : ks.getD qkeccak 0 = h + 6) (h5mem : qkeccak ∈ blockColsOf ks)
    (c : Nat) :
    (spareWindows ((virtualWindows wins steps).set! qkeccak Win.empty)
      ((virtualWindows wins steps).getD qkeccak Win.empty) steps).getD c Win.empty =
      buildWinOf ks steps c := by
  have hp : 0 < steps := hsteps ▸ Nat.two_pow_pos h
  rw [virtualWindows_eq wins steps]
  have h1 := getD_fold_set_add keccakOutputWords 116 36 keccakOutputWords_eq
    (fun w ↦ (⟨.word w, 0, steps⟩ : Win)) wins (by omega)
  have hs1 := size_fold_set keccakOutputWords (116 + ·) (fun w ↦ (⟨.word w, 0, steps⟩ : Win)) wins
  have h2 := getD_fold_set_add keccakInputWords 152 27 keccakInputWords_eq
    (fun v ↦ (⟨.input v, 0, steps⟩ : Win)) _ (by rw [hs1]; omega)
  have hs2 := size_fold_set keccakInputWords (152 + ·) (fun v ↦ (⟨.input v, 0, steps⟩ : Win))
    (Nat.fold keccakOutputWords (fun w _ ws ↦ ws.set! (116 + w) (⟨.word w, 0, steps⟩ : Win)) wins)
  generalize hW : Nat.fold keccakInputWords (fun v _ w ↦ w.set! (152 + v) (⟨.input v, 0, steps⟩ : Win))
    (Nat.fold keccakOutputWords (fun w _ ws ↦ ws.set! (116 + w) (⟨.word w, 0, steps⟩ : Win)) wins) = W
    at h2 hs2
  have hW : ∀ c, W.getD c Win.empty = if 152 ≤ c ∧ c < 179 then ⟨.input (c - 152), 0, steps⟩
      else if 116 ≤ c ∧ c < 152 then ⟨.word (c - 116), 0, steps⟩ else wins.getD c Win.empty := by
    intro c; rw [h2, h1]
  have h5 : W.getD qkeccak Win.empty = ⟨.stack, offOf ks qkeccak, 2 ^ (h + 6)⟩ := by
    rw [hW, hwins]
    simp only [show ¬ (152 ≤ qkeccak ∧ qkeccak < 179) by decide,
      show ¬ (116 ≤ qkeccak ∧ qkeccak < 152) by decide, h5mem, ↓reduceIte, hk5]
  rw [h5]
  unfold spareWindows
  have hcount : (2 ^ (h + 6) - qkeccakSlots * steps) / steps = 14 := by
    rw [qkeccakSlots_eq, hsteps, Nat.pow_add, show 2 ^ 6 = 64 from rfl,
      show 2 ^ h * 64 - 50 * 2 ^ h = 14 * 2 ^ h by omega, Nat.mul_div_cancel _ (Nat.two_pow_pos h)]
  have hsp : ∀ k < 18, keccakBase + spareLocal k = 73 + k := fun k hk ↦ by
    rw [keccakBase_eq]; simp [spareLocal, keccakIn_eq, hk]
  generalize hn : (2 ^ (h + 6) - qkeccakSlots * steps) / steps = n
  rw [hcount] at hn
  subst hn
  have hfold : Nat.fold 14 (fun k _ wins ↦ wins.set! (keccakBase + spareLocal k)
      (⟨Buf.stack, offOf ks qkeccak + qkeccakSlots * steps + k * steps, steps⟩ : Win))
        (W.set! qkeccak Win.empty) =
      Nat.fold 14 (fun k _ wins ↦ wins.set! (73 + k)
      (⟨Buf.stack, offOf ks qkeccak + qkeccakSlots * steps + k * steps, steps⟩ : Win))
        (W.set! qkeccak Win.empty) := by
    congr 1; funext k hk wins; rw [hsp k (by omega)]
  rw [hfold, getD_fold_set_add 14 73 14 rfl _ _ (by rw [Array.size_set!, hs2, hs1]; omega)]
  unfold buildWinOf
  by_cases hc1 : 73 ≤ c ∧ c < 87
  · have a1 : 73 ≤ c := hc1.1
    have a2 : c < 73 + 14 := by omega
    simp only [a1, a2, and_self, ↓reduceIte]
  have hn1 : ¬ (73 ≤ c ∧ c < 73 + 14) := by omega
  simp only [hn1, ↓reduceIte]
  have hWs : W.size = 210 := by rw [hs2, hs1, hsize]
  have hset : (W.set! qkeccak Win.empty).getD c Win.empty =
      if c = qkeccak then Win.empty else W.getD c Win.empty := by
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases hc5 : c = qkeccak
    · subst hc5; simp [hWs, qkeccak]
    · simp [Ne.symm hc5, hc5]
  rw [hset, hW, hwins]
  by_cases hc5 : c = qkeccak
  · subst hc5
    simp only [↓reduceIte, show ¬ (116 ≤ qkeccak ∧ qkeccak < 152) by decide,
      show ¬ (152 ≤ qkeccak ∧ qkeccak < 179) by decide, ne_eq, not_true_eq_false, and_false]
  by_cases hi : 152 ≤ c ∧ c < 179
  · simp only [hc5, hi, and_self, ↓reduceIte, show ¬ (116 ≤ c ∧ c < 152) by omega]
  by_cases hw : 116 ≤ c ∧ c < 152
  · simp only [hc5, hw, hi, and_self, ↓reduceIte]
  simp only [hw, hi, hc5, ↓reduceIte, ne_eq, not_false_eq_true, and_true]

/-! ## The windows pairwise apart -/

/-- Two windows share no slot: other buffers, or slot ranges apart. -/
def Win.Apart (w w' : Win) : Prop := w.buf ≠ w'.buf ∨ w.off + w.len ≤ w'.off ∨ w'.off + w'.len ≤ w.off

/-- **The windows pairwise apart**, the empty ones aside: two columns' nonempty windows share no slot. -/
def WinsApart (wins : Array Win) : Prop :=
  ∀ c c', c ≠ c' → (wins.getD c Win.empty).len ≠ 0 → (wins.getD c' Win.empty).len ≠ 0 →
    (wins.getD c Win.empty).Apart (wins.getD c' Win.empty)

/-- Windows of one buffer whose ranges share no slot are apart. -/
theorem Win.apart_of {w w' : Win} (hl : w.len ≠ 0) (hl' : w'.len ≠ 0)
    (h : ∀ p, w.off ≤ p → p < w.off + w.len → w'.off ≤ p → p < w'.off + w'.len → False) : w.Apart w' := by
  by_cases h1 : w.off + w.len ≤ w'.off
  · exact .inr (.inl h1)
  by_cases h2 : w'.off + w'.len ≤ w.off
  · exact .inr (.inr h2)
  by_cases ho : w.off ≤ w'.off
  · exact (h w'.off ho (by omega) (Nat.le_refl _) (by omega)).elim
  · exact (h w.off (Nat.le_refl _) (by omega) (by omega) (by omega)).elim

variable {ks : List Nat} {h steps : Nat}

/-- A nonempty window of the stack lies in a block `c₀`: its column's own, or `q_keccak`'s for a spare slot's
column. -/
theorem buildWinOf_stack (hsteps : steps = 2 ^ h) (hk5 : ks.getD qkeccak 0 = h + 6)
    (h5mem : qkeccak ∈ blockColsOf ks) {c : Nat} (hl : (buildWinOf ks steps c).len ≠ 0)
    (hb : (buildWinOf ks steps c).buf = .stack) :
    ∃ c₀ ∈ blockColsOf ks, (c₀ = qkeccak ↔ 73 ≤ c ∧ c < 87) ∧ (¬ (73 ≤ c ∧ c < 87) → c₀ = c) ∧
      offOf ks c₀ ≤ (buildWinOf ks steps c).off ∧
      (buildWinOf ks steps c).off + (buildWinOf ks steps c).len ≤ offOf ks c₀ + 2 ^ ks.getD c₀ 0 := by
  by_cases hs : 73 ≤ c ∧ c < 87
  · rw [buildWinOf_spare hs.1 hs.2]
    refine ⟨qkeccak, h5mem, ⟨fun _ => hs, fun _ => rfl⟩, fun h' => absurd hs h', by simp only; omega, ?_⟩
    simp only
    rw [hk5, qkeccakSlots_eq, Nat.pow_add, ← hsteps]
    have : (c - 73) * steps + steps ≤ 14 * steps := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold buildWinOf at hl hb ⊢
    simp only [hs, ↓reduceIte] at hl hb ⊢
    by_cases hw : 116 ≤ c ∧ c < 152
    · simp [hw] at hb
    by_cases hi : 152 ≤ c ∧ c < 179
    · simp [hw, hi] at hb
    simp only [hw, hi, ↓reduceIte] at hl hb ⊢
    by_cases hc : c ∈ blockColsOf ks ∧ c ≠ qkeccak
    · simp only [hc, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact ⟨c, hc.1, by simp_all, fun _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
    · simp [hc, Win.empty] at hl

/-- **The windows `build`'s fills write through are pairwise apart** (`buildWinOf`): the blocks tile the stack
(`blocks_tile`), the spare slots' windows are `q_keccak`'s block's, `steps` slots each, and each `KECCAK` word's
window has a buffer of its own. -/
theorem buildWinOf_apart (hsteps : steps = 2 ^ h) (hk5 : ks.getD qkeccak 0 = h + 6)
    (h5mem : qkeccak ∈ blockColsOf ks) {c c' : Nat} (hne : c ≠ c') (hl : (buildWinOf ks steps c).len ≠ 0)
    (hl' : (buildWinOf ks steps c').len ≠ 0) : (buildWinOf ks steps c).Apart (buildWinOf ks steps c') := by
  refine (Classical.em ((buildWinOf ks steps c).buf = (buildWinOf ks steps c').buf)).elim (fun hb => ?_) .inl
  cases hbc : (buildWinOf ks steps c).buf with
  | word w =>
    rw [hbc] at hb
    have hw : ∀ {x}, (buildWinOf ks steps x).buf = .word w → x = 116 + w := fun {x} hx => by
      unfold buildWinOf at hx
      split_ifs at hx with h1 h2 h3 <;> simp only [Buf.word.injEq, reduceCtorEq, Win.empty] at hx
      omega
    exact absurd ((hw hbc).trans (hw hb.symm).symm) hne
  | input v =>
    rw [hbc] at hb
    have hv : ∀ {x}, (buildWinOf ks steps x).buf = .input v → x = 152 + v := fun {x} hx => by
      unfold buildWinOf at hx
      split_ifs at hx with h1 h2 h3 <;> simp only [Buf.input.injEq, reduceCtorEq, Win.empty] at hx
      omega
    exact absurd ((hv hbc).trans (hv hb.symm).symm) hne
  | stack =>
    rw [hbc] at hb
    obtain ⟨c₀, hc₀, hq, hn, hlo, hhi⟩ := buildWinOf_stack hsteps hk5 h5mem hl hbc
    obtain ⟨c₀', hc₀', hq', hn', hlo', hhi'⟩ := buildWinOf_stack hsteps hk5 h5mem hl' hb.symm
    refine Win.apart_of hl hl' fun p h1 h2 h3 h4 => ?_
    have e : c₀ = c₀' := (blocks_tile ks).2.1 c₀ hc₀ c₀' hc₀' p ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst e
    by_cases hs : 73 ≤ c ∧ c < 87
    · have hs' : 73 ≤ c' ∧ c' < 87 := hq'.mp (hq.mpr hs)
      rw [buildWinOf_spare hs.1 hs.2] at h1 h2
      rw [buildWinOf_spare hs'.1 hs'.2] at h3 h4
      simp only at h1 h2 h3 h4
      rcases Nat.lt_or_gt_of_ne (show c - 73 ≠ c' - 73 by omega) with hlt | hlt
      · have : (c - 73) * steps + steps ≤ (c' - 73) * steps := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
        omega
      · have : (c' - 73) * steps + steps ≤ (c - 73) * steps := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
        omega
    · have hs' : ¬ (73 ≤ c' ∧ c' < 87) := fun h' => hs (hq.mp (hq'.mpr h'))
      exact hne ((hn hs).symm.trans (hn' hs'))

/-- **The windows of `build`'s fills** (`buildWins_getD`) are pairwise apart. -/
theorem winsApart_of {wins : Array Win} (hw : ∀ c, wins.getD c Win.empty = buildWinOf ks steps c)
    (hsteps : steps = 2 ^ h) (hk5 : ks.getD qkeccak 0 = h + 6) (h5mem : qkeccak ∈ blockColsOf ks) :
    WinsApart wins := fun c c' hne hl hl' => by
  rw [hw] at hl hl' ⊢
  rw [hw]
  exact buildWinOf_apart hsteps hk5 h5mem hne hl hl'

end ProverAsm.Model.Witness.Columns

end
