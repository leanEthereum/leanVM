module

public import ProverAsm.Layout.X64.Build.S3
public import ProverAsm.Model.Witness.Columns.Stages
public import ProverAsm.Layout.FillJob.Block.Buf

/-!
# The tables' loop (S4): the buffers the fills write

The model's buffers after the fills of tables `0` to `t - 1` (`fillsTo`), `fillTables`' at `t = 6`; what a slot
holds after table `t`'s fill (`fillTable_get`: a slot a window of the table writes, its column's value, else its
value before); and the buffers in memory (`BufsAt`) slot by slot (`bufsAt_iff`), after table `t`'s fill
(`bufsAt_fillTable`), a window's column read slot by slot (`ksAt_window`).
-/

namespace ProverAsm.Layout.X64.Build

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Statement.Commit
open ProverAsm.Model.Witness.Columns
open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- The model's buffers after the fills of tables `0` to `t - 1`. -/
def fillsTo (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) : Bufs :=
  Nat.fold t (fun t' _ b ↦ fillTable wins fill t' b) b

theorem fillsTo_succ (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    fillsTo b wins fill (t + 1) = fillTable wins fill t (fillsTo b wins fill t) :=
  Nat.fold_succ _ _ _

theorem fillsTo_six (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) :
    fillsTo b wins fill 6 = fillTables b wins fill := rfl

/-- Slot `j` of `buf` lies in window `w`, within the buffer of `b`. -/
def Covers (b : Bufs) (w : Win) (buf : Buf) (j : Nat) : Prop :=
  buf = w.buf ∧ w.off ≤ j ∧ j < w.off + w.len ∧ j < b.len buf

/-- **Table `t`'s fill, slot by slot**: a slot written after `fill_table(t)` holds what `Q` says, if `Q` holds of
each slot a window of the table writes, with its column's value, and of each written slot no window of the table
covers, with its value before. -/
theorem fillTable_get (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat)
    (Q : Buf → Nat → K → Prop)
    (hnew : ∀ i < tableWidths.getD t 0, ∀ jj < (tableWin wins t i).len,
      (tableWin wins t i).off + jj < b.len (tableWin wins t i).buf →
      Q (tableWin wins t i).buf ((tableWin wins t i).off + jj) ((fill t i).getD jj 0))
    (hold : ∀ buf j v, b.get buf j = some v → (∀ i < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i) buf j) →
      Q buf j v) :
    ∀ buf j v, (fillTable wins fill t b).get buf j = some v → Q buf j v := by
  classical
  have key := fold_inv (fun i (b' : Bufs) ↦ (∀ bf, b'.len bf = b.len bf) ∧ ∀ buf j v, b'.get buf j = some v →
      Q buf j v ∨ (∃ i', i ≤ i' ∧ i' < tableWidths.getD t 0 ∧ Covers b (tableWin wins t i') buf j) ∨
      (b.get buf j = some v ∧ ∀ i' < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i') buf j))
    (tableWidths.getD t 0) (fun i _ b' ↦ fillColumn wins fill t i b') b
    ⟨fun _ ↦ rfl, fun buf j v h ↦ by
      by_cases hc : ∃ i' < tableWidths.getD t 0, Covers b (tableWin wins t i') buf j
      · obtain ⟨i', hi', hc⟩ := hc
        exact .inr (.inl ⟨i', Nat.zero_le _, hi', hc⟩)
      · exact .inr (.inr ⟨h, fun i' hi' hc' ↦ hc ⟨i', hi', hc'⟩⟩)⟩
    fun i hi b' ⟨hl, ih⟩ ↦ ⟨fun bf ↦ (Bufs.len_writeRun _ _ _ _ bf).trans (hl bf), fun buf j v h ↦ by
      simp only [fillColumn] at h
      rw [Bufs.get_writeRun, hl] at h
      split_ifs at h with hw
      · obtain ⟨rfl, h1, h2, h3⟩ := hw
        cases h
        refine .inl ?_
        have := hnew i hi (j - (wins.getD (globalColumnBases.getD t 0 + i) Win.empty).off)
          (by simp only [tableWin]; omega) (by simp only [tableWin]; omega)
        rwa [Nat.add_sub_cancel' h1] at this
      · rcases ih buf j v h with hq | ⟨i', hi1, hi2, hc⟩ | hr
        · exact .inl hq
        · refine .inr (.inl ⟨i', ?_, hi2, hc⟩)
          rcases Nat.lt_or_ge i i' with h' | h'
          · exact h'
          · obtain rfl : i' = i := by omega
            exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩ hw
        · exact .inr (.inr hr)⟩
  intro buf j v h
  rcases key.2 buf j v h with hq | ⟨i', hi1, hi2, -⟩ | ⟨hb, hn⟩
  · exact hq
  · omega
  · exact hold buf j v hb hn

/-- **A slot no nonempty window covers** holds after the fills of tables `0` to `t - 1` what it held before. -/
theorem fillsTo_get_apart {b : Bufs} {wins : Array Win} {fill : Nat → Nat → Array K} {buf : Buf} {p : Nat}
    (hap : ∀ c (hc : c < wins.size), wins[c].len ≠ 0 → wins[c].buf = buf →
      ¬ (wins[c].off ≤ p ∧ p < wins[c].off + wins[c].len)) :
    ∀ t, (fillsTo b wins fill t).get buf p = b.get buf p := by
  intro t
  induction t with
  | zero => simp [fillsTo]
  | succ t ih =>
    rw [fillsTo_succ, ← ih]
    exact fold_inv (fun _ (b' : Bufs) ↦ b'.get buf p = (fillsTo b wins fill t).get buf p) (tableWidths.getD t 0)
      (fun i _ b' ↦ fillColumn wins fill t i b') _ rfl fun i _ b' hb' ↦ by
      simp only [fillColumn]
      rw [Bufs.get_writeRun, hb']
      split_ifs with hw
      swap
      · rfl
      exfalso
      obtain ⟨hb, h1, h2, -⟩ := hw
      by_cases hc : globalColumnBases.getD t 0 + i < wins.size
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some] at hb h1 h2
        exact hap _ hc (by omega) hb.symm ⟨h1, h2⟩
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at h1 h2
        simp only [Win.empty] at h1 h2
        omega

theorem getD_none_eq {a : Array (Option K)} {j : Nat} {v : K} : a.getD j none = some v ↔ a[j]? = some (some v) := by
  rw [Array.getD_eq_getD_getElem?]
  cases a[j]? <;> simp

/-- **Word `k` of the words at `a`** is a word at `8 k` on. -/
theorem KsAt.slot {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {k : Nat} (hk : k < xs.length) :
    KsAt d (off a (8 * k)) [xs[k]] := by
  have hnw : NoWrap a (8 * xs.length) := h.1
  rw [ProverAsm.Layout.FillJob.Block.ksAt_iff hnw] at h
  refine (ProverAsm.Layout.FillJob.Block.ksAt_iff ?_).2 fun j hj u hu => ?_
  · unfold NoWrap at hnw ⊢
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [List.length_singleton]
    omega
  · obtain rfl : j = 0 := by simpa using hj
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa using h k hk u hu

/-- **The words at `a`** from each word at its slot. -/
theorem ksAt_of_slots {d : DataMem} {a : BitVec 64} {xs : List K} (hnw : NoWrap a (8 * xs.length))
    (h : ∀ k (hk : k < xs.length), KsAt d (off a (8 * k)) [xs[k]]) : KsAt d a xs := by
  refine (ProverAsm.Layout.FillJob.Block.ksAt_iff hnw).2 fun k hk u hu => ?_
  have hs := (ProverAsm.Layout.FillJob.Block.ksAt_iff (h k hk).1).1 (h k hk) 0 (by simp) u hu
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hs
  simpa using hs

/-- **A window's column in memory, slot by slot**: the column `col` at the window's address, of at least its length,
holds its word `jj` at the window's slot `jj`. -/
theorem ksAt_window {d : DataMem} {ba : BufAddrs} {w : Win} {col : Array K}
    (h : KsAt d (ba.at w.buf + BitVec.ofNat 64 (8 * w.off)) col.toList) (hl : w.len ≤ col.size) {jj : Nat}
    (hj : jj < w.len) : KsAt d (off (ba.at w.buf) (8 * (w.off + jj))) [col.getD jj 0] := by
  have hs := KsAt.slot h (k := jj) (by simpa using (show jj < col.size by omega))
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at hs
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show jj < col.size by omega)] using hs

/-- **The buffers in memory, slot by slot**: each written slot's word at its address. -/
theorem bufsAt_iff {d : DataMem} {ba : BufAddrs} {b : Bufs} :
    BufsAt d ba b ↔ ∀ buf j v, b.get buf j = some v → KsAt d (off (ba.at buf) (8 * j)) [v] := by
  constructor
  · rintro ⟨hq, hw, hi⟩ buf j v h
    cases buf with
    | stack => exact hq j v (getD_none_eq.mp h)
    | word w => exact hw w j v (getD_none_eq.mp h)
    | input i => exact hi i j v (getD_none_eq.mp h)
  · intro h
    exact ⟨fun j v hj => h .stack j v (getD_none_eq.mpr hj), fun w j v hj => h (.word w) j v (getD_none_eq.mpr hj),
      fun i j v hj => h (.input i) j v (getD_none_eq.mpr hj)⟩

/-- **Table `t`'s fill in memory**: the buffers at `ba` hold `fillTable`'s from `d'` on if each slot a window of the
table writes holds its column's word (`hnew`) and each other written slot keeps its word (`hold`). -/
theorem bufsAt_fillTable {d d' : DataMem} {ba : BufAddrs} {b : Bufs} {wins : Array Win}
    {fill : Nat → Nat → Array K} {t : Nat} (hb : BufsAt d ba b)
    (hnew : ∀ i < tableWidths.getD t 0, ∀ jj < (tableWin wins t i).len,
      (tableWin wins t i).off + jj < b.len (tableWin wins t i).buf →
      KsAt d' (off (ba.at (tableWin wins t i).buf) (8 * ((tableWin wins t i).off + jj))) [(fill t i).getD jj 0])
    (hold : ∀ buf j v, b.get buf j = some v → (∀ i < tableWidths.getD t 0, ¬ Covers b (tableWin wins t i) buf j) →
      KsAt d (off (ba.at buf) (8 * j)) [v] → KsAt d' (off (ba.at buf) (8 * j)) [v]) :
    BufsAt d' ba (fillTable wins fill t b) :=
  bufsAt_iff.2 (fillTable_get b wins fill t _ hnew fun buf j v h hn => hold buf j v h hn (bufsAt_iff.1 hb buf j v h))

end

end ProverAsm.Layout.X64.Build
