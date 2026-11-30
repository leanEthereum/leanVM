module

public import X86.Pilot.LayoutOfMidDefs
public import X86.Pilot.LayoutOfKappaEnd

/-!
# `cpu::layout::layout_of`: small facts for the `table_blocks` calls

Ranges (`notIn_fresh`, `ap_new`), the headers' frame offsets (`vo`, `hv`), the sides' lists (`sideB`), a block read
at another place (`BlockAt.move`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem apart_symm {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := Or.symm h

/-- A byte not data memory is off a range that is. -/
theorem notIn_fresh {d : DataMem} {B a : BitVec 64} {n : Nat} (hm : Mapped d B n) (ha : d.get? a = none) :
    ¬InRange B n a := fun hin => by
  obtain ⟨i, hi, rfl⟩ := in_off' hin
  have := hm i hi
  rw [ha] at this
  exact absurd this (by decide)

/-- A byte data memory is off a range that is not. -/
theorem notIn_some {d : DataMem} {B a : BitVec 64} {n : Nat} (hf : ∀ i < n, d.get? (B + BitVec.ofNat 64 i) = none)
    (ha : (d.get? a).isSome) : ¬InRange B n a := fun hin => by
  obtain ⟨i, hi, rfl⟩ := in_off' hin
  rw [hf i hi] at ha
  exact absurd ha (by decide)

theorem fresh_of_kept {d0 d : DataMem} (hk : Kept d0 d) {a : BitVec 64} (h : d.get? a = none) : d0.get? a = none := by
  cases e : d0.get? a with
  | none => rfl
  | some y => have := hk a (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)

/-- **A new range apart from an old one**: each byte of `A` in `O` or not data memory, `B` data memory off `O`. -/
theorem ap_new {d : DataMem} {A O B : BitVec 64} {nA nO nB : Nat} (hA : NoWrap A nA) (hnA : 0 < nA) (hnB : 0 < nB)
    (hfa : ∀ i < nA, ¬InRange O nO (A + BitVec.ofNat 64 i) → d.get? (A + BitVec.ofNat 64 i) = none)
    (hmB : Mapped d B nB) (hBO : ∀ i < nB, ¬InRange O nO (B + BitVec.ofNat 64 i)) : Apart A nA B nB :=
  apart_of_out hA hnA hnB fun i hi hin => by
    obtain ⟨j, hj, e⟩ := in_off' hin
    by_cases hO : InRange O nO (A + BitVec.ofNat 64 j)
    · rw [← e] at hO; exact hBO i hi hO
    · have h1 := hfa j hj hO
      rw [← e] at h1
      have := hmB i hi
      rw [h1] at this
      exact absurd this (by decide)

/-- Off a block of size `blkAt`. -/
theorem notIn_blk {d : DataMem} {v a : BitVec 64} {e : Nat}
    (h : capAt d v ≠ 0 → ¬InRange (ptrAt d v) (capAt d v * e) a) :
    ¬InRange (ptrAt d v) (blkAt d v e) a := by
  unfold blkAt
  split
  · intro hin; unfold InRange at hin; omega
  · next hc => exact h hc

theorem in_blk {d : DataMem} {v a : BitVec 64} {e : Nat} (h : InRange (ptrAt d v) (blkAt d v e) a) :
    capAt d v ≠ 0 ∧ InRange (ptrAt d v) (capAt d v * e) a := by
  unfold blkAt at h
  split at h
  · unfold InRange at h; omega
  · next hc => exact ⟨hc, h⟩

theorem vo_vH (m : MachineData) {i : Nat} (hi : i < 3) : vo m i ∈ vH m := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [vo, vH] <;> rfl

theorem vH_vo {m : MachineData} {v : BitVec 64} (hv : v ∈ vH m) : ∃ i < 3, v = vo m i := by
  simp only [vH, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩

theorem hvO_lt (i : Nat) : hvO i = 32 ∨ hvO i = 80 ∨ hvO i = 144 := by
  unfold hvO; split <;> simp

section
variable [XHost]

theorem sideB_zero (m : MachineData) (t i : Nat) : sideB m t 0 i = oldB m t i := by simp [sideB]

theorem sideB_succ_ne (m : MachineData) {t s i : Nat} (h : i ≠ s) : sideB m t (s + 1) i = sideB m t s i := by
  unfold sideB
  by_cases h1 : i < s
  · simp [h1, show i < s + 1 by omega]
  · simp [h1, show ¬i < s + 1 by omega]

theorem sideB_succ_eq (m : MachineData) (t s : Nat) : sideB m t (s + 1) s = oldB m t s ++ newB m t s := by
  simp [sideB]

end

/-! ## A block read at another place -/

/-- **A `Block` moved**: its ten words read at `p'` in `d'` as at `p` in `d`, its arrays' bytes kept. -/
theorem BlockAt.move {d d' : DataMem} {Y Y' : BitVec 64 → Prop} {p p' : BitVec 64} {b : BlockM}
    (h : BlockAt d Y p b)
    (hw : ∀ o < 10, word d' (p' + BitVec.ofNat 64 (8 * o)) = word d (p + BitVec.ofNat 64 (8 * o)))
    (hY : ∀ a, Y a → d'.get? a = d.get? a) (hYY : ∀ a, Y a → Y' a) : BlockAt d' Y' p' b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hf : SameOutside d d' (fun a => d'.get? a ≠ d.get? a) := fun a ha => Classical.byContradiction ha
  have wk : ∀ o, o < 10 → ∀ q, q = 8 * o → word d' (p' + BitVec.ofNat 64 q) = word d (p + BitVec.ofNat 64 q) :=
    fun o ho q hq => by subst hq; exact hw o ho
  have w0 : word d' p' = word d p := by
    have := wk 0 (by omega) 0 rfl; rwa [BitVec.add_zero, BitVec.add_zero] at this
  have p16 : ptrAt d' (p' + 16#64) = ptrAt d (p + 16#64) := by
    unfold PushKit.ptrAt; rw [off2, off2]; exact wk 3 (by omega) _ rfl
  have l16 : lenAt d' (p' + 16#64) = lenAt d (p + 16#64) := by
    unfold lenAt; rw [off2, off2, wk 4 (by omega) _ rfl]
  have p40 : ptrAt d' (p' + 40#64) = ptrAt d (p + 40#64) := by
    unfold PushKit.ptrAt; rw [off2, off2]; exact wk 6 (by omega) _ rfl
  have l40 : lenAt d' (p' + 40#64) = lenAt d (p + 40#64) := by
    unfold lenAt; rw [off2, off2, wk 7 (by omega) _ rfl]
  have hyw : ∀ a, (∀ j < 8, Y (a + BitVec.ofNat 64 j)) → word d' a = word d a := fun a ha =>
    hf.word fun j hj hx => hx (hY _ (ha j hj))
  refine ⟨w0.trans h1, fun o ho => (wk 1 (by omega) 8 rfl).trans (h2 o ho), l16.trans h3, fun j hj => ?_,
    fun j hj => ?_, l40.trans h6, fun j hj => ?_, fun j hj => ?_, (wk 8 (by omega) 64 rfl).trans h9,
    (wk 9 (by omega) 72 rfl).trans h10⟩
  · rw [p16]
    refine CoordAt.mono hYY (CoordAt.congr hf (fun a ha _ hx => hx (hY a ha)) (h4 j hj) fun i hi hx => ?_)
    rw [off2] at hx
    exact hx (hY _ (h5 _ (by omega)))
  · rw [p16]; exact hYY _ (h5 j hj)
  · rw [p40, hyw _ fun i hi => by rw [off2]; exact h8 _ (by omega)]
    exact h7 j hj
  · rw [p40]; exact hYY _ (h8 j hj)

end

end X86.Pilot.LayoutOf
