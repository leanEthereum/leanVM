module

public import ProverAsm.Model.Witness.Columns.Model
import Mathlib.Tactic.SplitIfs

/-!
# Writes through windows

A buffer's slot as `Bufs.get` reads it (`none` while unwritten or out of bounds) after a write
(`get_write`) and a run of writes (`get_writeRun`); writes keep the buffers' lengths (`len_write`)
and every written slot written (`isSome_write`). `Good T b`: every written slot holds the target
`T`. `Stage T b b'`: a step that keeps all of that. `fold_inv`: an invariant indexed by the loop
counter of a `Nat.fold`.
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Columns

open LeanVM LeanVM.Parameters

/-- An invariant of `Nat.fold`, indexed by the iterations done. -/
theorem fold_inv {α : Type} (P : Nat → α → Prop) :
    ∀ (n : Nat) (f : (i : Nat) → i < n → α → α) (init : α), P 0 init →
      (∀ i (hi : i < n) a, P i a → P (i + 1) (f i hi a)) → P n (Nat.fold n f init)
  | 0, _, _, h0, _ => by simpa using h0
  | n + 1, f, init, h0, hs => by
    rw [Nat.fold_succ]
    exact hs n (by omega) _ (fold_inv P n (fun i h ↦ f i (by omega)) init h0
      fun i hi a ha ↦ hs i (by omega) a ha)

namespace Bufs

/-- The length of a buffer, `0` for a word buffer that is not there. -/
def len (b : Bufs) : Buf → Nat
  | .stack => b.q.size
  | .word k => (b.words.getD k #[]).size
  | .input k => (b.inputs.getD k #[]).size

/-- Slot `p` of a buffer, `none` while unwritten or out of bounds. -/
def get (b : Bufs) : Buf → Nat → Option K
  | .stack, p => b.q.getD p none
  | .word k, p => (b.words.getD k #[]).getD p none
  | .input k, p => (b.inputs.getD k #[]).getD p none

private theorem getD_setIfInBounds (a : Array (Option K)) (i p : Nat) (v : Option K) :
    (a.setIfInBounds i v).getD p none = if p = i ∧ p < a.size then v else a.getD p none := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  grind

private theorem getD_modify (a : Array (Array (Option K))) (k k' : Nat)
    (f : Array (Option K) → Array (Option K)) :
    (a.modify k f).getD k' #[] = if k' = k ∧ k < a.size then f (a.getD k #[]) else a.getD k' #[] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  grind

theorem len_write (b : Bufs) (w : Win) (j : Nat) (v : K) (buf : Buf) :
    (b.write w j v).len buf = b.len buf := by
  cases buf <;> cases hw : w.buf <;>
    simp only [write, len, hw, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, getD_modify] <;>
    grind [Array.size_setIfInBounds]

/-- **A write**: slot `w.off + j` of `w`'s buffer, if it is in bounds, holds `v`. -/
theorem get_write (b : Bufs) (w : Win) (j : Nat) (v : K) (buf : Buf) (p : Nat) :
    (b.write w j v).get buf p =
      if buf = w.buf ∧ p = w.off + j ∧ p < b.len buf then some v else b.get buf p := by
  cases buf <;> cases hw : w.buf <;>
    simp only [write, get, len, hw, Array.set!_eq_setIfInBounds, getD_setIfInBounds, getD_modify] <;>
    grind [getD_setIfInBounds]

theorem len_writeRun (b : Bufs) (w : Win) (n : Nat) (val : Nat → K) (buf : Buf) :
    (b.writeRun w n val).len buf = b.len buf := by
  unfold writeRun
  exact fold_inv (fun _ b' ↦ b'.len buf = b.len buf) n _ b rfl
    fun _ _ a ha ↦ (len_write a _ _ _ buf).trans ha

/-- **A run of writes**: slots `w.off` to `w.off + n` of `w`'s buffer, those in bounds, hold `val`. -/
theorem get_writeRun (b : Bufs) (w : Win) (n : Nat) (val : Nat → K) (buf : Buf) (p : Nat) :
    (b.writeRun w n val).get buf p =
      if buf = w.buf ∧ w.off ≤ p ∧ p < w.off + n ∧ p < b.len buf then some (val (p - w.off))
      else b.get buf p := by
  unfold writeRun
  refine fold_inv (fun i b' ↦ b'.len buf = b.len buf ∧ b'.get buf p =
      if buf = w.buf ∧ w.off ≤ p ∧ p < w.off + i ∧ p < b.len buf then some (val (p - w.off))
      else b.get buf p) n _ b ⟨rfl, by simp; omega⟩ (fun i _ a ⟨hl, ha⟩ ↦ ⟨?_, ?_⟩) |>.2
  · rw [len_write, hl]
  · rw [get_write, ha, hl]
    by_cases h1 : buf = w.buf <;> by_cases h2 : p = w.off + i <;> simp only [h1, h2] <;>
      split_ifs <;> simp_all <;> omega

/-- A written slot stays written. -/
theorem isSome_write {b : Bufs} {buf : Buf} {p : Nat} (h : (b.get buf p).isSome) (w : Win) (j : Nat)
    (v : K) : ((b.write w j v).get buf p).isSome := by
  rw [get_write]; split <;> simp_all

/-- Every written slot of `b` holds the target `T`. -/
def Good (T : Buf → Nat → K) (b : Bufs) : Prop := ∀ buf p v, b.get buf p = some v → v = T buf p

theorem Good.write {T : Buf → Nat → K} {b : Bufs} (h : b.Good T) {w : Win} {j : Nat} {v : K}
    (hv : w.off + j < b.len w.buf → v = T w.buf (w.off + j)) : (b.write w j v).Good T := by
  intro buf p v' hp
  rw [get_write] at hp
  split_ifs at hp with hc
  · obtain ⟨rfl, rfl, hlt⟩ := hc
    cases hp; exact hv hlt
  · exact h buf p v' hp

theorem Good.writeRun {T : Buf → Nat → K} {b : Bufs} (h : b.Good T) {w : Win} {n : Nat}
    {val : Nat → K} (hv : ∀ j < n, w.off + j < b.len w.buf → val j = T w.buf (w.off + j)) :
    (b.writeRun w n val).Good T := by
  intro buf p v' hp
  rw [get_writeRun] at hp
  split_ifs at hp with hc
  · obtain ⟨rfl, h1, h2, h3⟩ := hc
    cases hp
    have := hv (p - w.off) (by omega) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · exact h buf p v' hp

theorem sizes_write (b : Bufs) (w : Win) (j : Nat) (v : K) :
    (b.write w j v).words.size = b.words.size ∧ (b.write w j v).inputs.size = b.inputs.size := by
  unfold write
  split <;> simp

/-- **A stage of writes**: it keeps every buffer's length and every written slot written, and,
from buffers whose written slots hold the target `T`, leaves buffers whose written slots do. -/
structure Stage (T : Buf → Nat → K) (b b' : Bufs) : Prop where
  len : ∀ buf, b'.len buf = b.len buf
  sizes : b'.words.size = b.words.size ∧ b'.inputs.size = b.inputs.size
  mono : ∀ buf p, (b.get buf p).isSome → (b'.get buf p).isSome
  good : b.Good T → b'.Good T

theorem Stage.refl (T : Buf → Nat → K) (b : Bufs) : Stage T b b :=
  ⟨fun _ ↦ rfl, ⟨rfl, rfl⟩, fun _ _ h ↦ h, id⟩

theorem Stage.trans {T : Buf → Nat → K} {b b' b'' : Bufs} (h : Stage T b b') (h' : Stage T b' b'') :
    Stage T b b'' :=
  ⟨fun buf ↦ (h'.len buf).trans (h.len buf), ⟨h'.sizes.1.trans h.sizes.1, h'.sizes.2.trans h.sizes.2⟩,
    fun buf p hp ↦ h'.mono buf p (h.mono buf p hp),
    fun hg ↦ h'.good (h.good hg)⟩

theorem Stage.write {T : Buf → Nat → K} (b : Bufs) {w : Win} {j : Nat} {v : K}
    (hv : w.off + j < b.len w.buf → v = T w.buf (w.off + j)) : Stage T b (b.write w j v) :=
  ⟨len_write b w j v, sizes_write b w j v, fun _ _ hp ↦ isSome_write hp w j v, fun hg ↦ hg.write hv⟩

theorem Stage.writeRun {T : Buf → Nat → K} (b : Bufs) {w : Win} {n : Nat} {val : Nat → K}
    (hv : ∀ j < n, w.off + j < b.len w.buf → val j = T w.buf (w.off + j)) :
    Stage T b (b.writeRun w n val) := by
  refine ⟨len_writeRun b w n val, fold_inv (fun _ a ↦ a.words.size = b.words.size ∧
    a.inputs.size = b.inputs.size) n _ b ⟨rfl, rfl⟩ fun _ _ a ha ↦
      ⟨(sizes_write a w _ _).1.trans ha.1, (sizes_write a w _ _).2.trans ha.2⟩,
    fun buf p hp ↦ ?_, fun hg ↦ hg.writeRun hv⟩
  rw [get_writeRun]; split <;> simp_all

end Bufs

end ProverAsm.Model.Witness.Columns

end
