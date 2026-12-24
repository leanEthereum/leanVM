module

public import ProverAsm.Layout.FillJob.Tramp.Window
public import ProverAsm.Layout.FillJob.Keccak.Windows
public import ProverAsm.Layout.FillJob.Tramp.Col

/-!
# `Table::fill`: the windows after the claims

A fill's claims (`fillEff`) write disjoint rows of the windows of the height, so any order of a tiling's claims is
the run in index order (`fill_runClaims_perm`), and the run of a tiling of every task leaves each window of the
height holding its column of the model's `TableKind.fill` (`ksAt_of_run`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open LeanVM.Parameters (K)
open ProverAsm.Statement.Commit (KsAt)

@[expose] public section

variable {kind : TableKind} {a : FillArgs}

/-- **Claims on ranges apart commute**: their rows are disjoint, and they read nothing. -/
theorem fillEff_comm (hl : FillLayout kind a) {c c' : Claim} (hc : RangesApart c c') (d : DataMem) :
    fillEff kind a c' (fillEff kind a c d) = fillEff kind a c (fillEff kind a c' d) := by
  have hw : ∀ c d, SameOutside d (fillEff kind a c d) (fillW kind a c) := fun c d p hp ↦
    get?_wordsEff_not hl.noWrap c d fun k hk ↦ hp ⟨k, hk⟩
  have hr : ∀ c d d', (∀ p, False ∨ fillW kind a c p → d.get? p = d'.get? p) →
      ∀ p, fillW kind a c p → (fillEff kind a c d).get? p = (fillEff kind a c d').get? p := fun c d d' _ p ⟨k, hk⟩ ↦ by
    rw [fillEff_eq, get?_wordsEff_of hl.noWrap hl.apart c d hk, get?_wordsEff_of hl.noWrap hl.apart c d' hk]
  have hx : ∀ {x y : Claim}, RangesApart x y → ∀ p, fillW kind a x p → ¬ (False ∨ fillW kind a y p) := by
    rintro x y hxy p ⟨k, hk⟩ (h | ⟨k', hk'⟩)
    · exact h
    · obtain rfl := col_unique hl.noWrap hl.apart hk.1 hk'.1
        (Nat.lt_of_lt_of_le hk.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
        (Nat.lt_of_lt_of_le hk'.2.2 (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _)))
      obtain ⟨-, h1, h2⟩ := hk
      obtain ⟨-, h1', h2'⟩ := hk'
      rcases hxy with h | h
      · have := Nat.mul_le_mul_right runRows h
        omega
      · have := Nat.mul_le_mul_right runRows h
        omega
  exact commute_of_footprints _ _ (fun _ _ ↦ False) hw hr (hx hc) (hx (hc.elim .inr .inl)) d

/-- **Any order of a tiling's claims is the run in index order.** -/
theorem fill_runClaims_perm (hl : FillLayout kind a) {cs π : List Claim} (hp : π.Perm cs)
    (hpw : cs.Pairwise RangesApart) (d : DataMem) :
    runClaims (fillEff kind a) π d = runClaims (fillEff kind a) cs d := by
  induction hp generalizing d with
  | nil => rfl
  | cons x _ ih => exact ih (List.pairwise_cons.mp hpw).2 _
  | swap x y l =>
    have hxy : RangesApart x y := (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
    show runClaims _ l (fillEff kind a x (fillEff kind a y d)) = runClaims _ l (fillEff kind a y (fillEff kind a x d))
    rw [fillEff_comm hl hxy]
  | trans h1 h2 ih1 ih2 =>
    have hsymm : ∀ {x y : Claim}, RangesApart x y → RangesApart y x := fun h ↦ h.elim .inr .inl
    exact (ih1 (hpw.perm h2.symm hsymm) d).trans (ih2 hpw d)

/-- **A run of a tiling of every task writes every window of the height**: byte `o` of window `i` is byte `o % 8`
of row `o / 8` of its column of the model's fill. -/
theorem get?_run (hl : FillLayout kind a) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((a.height + runRows - 1) / runRows) cs) (hp : π.Perm cs) (d : DataMem) {i : Nat}
    (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0) {o : Nat} (ho : o < 8 * a.height) :
    (runClaims (fillEff kind a) π d).get? (a.windows[i].1 + BitVec.ofNat 64 o) =
      some ((K.toBytes (((kind.fill (a.ctx kind) a.out).getD i #[]).getD (o / 8) 0)).getD (o % 8) 0) := by
  have hr : runRows = 32 := rfl
  rw [fill_runClaims_perm hl hp ht.pairwise, fillEff_eq, wordsEff, ht.runClaims_loop, Nat.sub_zero]
  obtain ⟨hk, e⟩ := fillCols_getD (kind := kind) hi hne
  have hk' : colIdx kind a i < (fillAddrs kind a).length := by simpa [fillAddrs] using hk
  have hcol : colOff (fillAddrs kind a) (colIdx kind a i) (a.windows[i].1 + BitVec.ofNat 64 o) = o := by
    unfold colOff
    rw [fillAddrs_getD hi hne]
    exact sub_add_toNat (hl.noWrap _ (mem_fillAddrs hi hne)) ho
  rw [get?_wordsLoop_of hl.noWrap hl.apart 0 _ d ⟨hk', by rw [hcol]; omega, by
      rw [hcol, Nat.zero_add, hr]; omega⟩, wordsByte_eq, hcol]
  congr 1
  have hj : o / 8 < a.height := by omega
  rw [fillVal_colIdx hi hne hj, toBytes_getD _ (Nat.mod_lt _ (by decide))]
  have hf := fill_getD kind a (out_getD_size hi hne) hj
  rw [hf]
  rfl

/-- The model's column of a window of the height has the height's rows. -/
theorem size_col {i : Nat} (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0) :
    ((kind.fill (a.ctx kind) a.out).getD i #[]).size = a.height := by
  rw [← out_getD_size hi hne]
  cases kind <;> exact (ProverAsm.Contract.Layout.runs_inv _ _ _ _ _ _ i).1

/-- **A window of the height holds its column** in memory that agrees with a run of a tiling of every task on the
window's bytes. -/
theorem ksAt_of_run (hl : FillLayout kind a) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((a.height + runRows - 1) / runRows) cs) (hp : π.Perm cs) (d : DataMem) {d' : DataMem}
    {i : Nat} (hi : i < a.windows.length) (hne : a.windows[i].2 ≠ 0)
    (hag : ∀ o < 8 * a.height, d'.get? (a.windows[i].1 + BitVec.ofNat 64 o) =
      (runClaims (fillEff kind a) π d).get? (a.windows[i].1 + BitVec.ofNat 64 o)) :
    KsAt d' a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList := by
  have hs := size_col (kind := kind) hi hne
  refine ⟨by rw [Array.length_toList, hs]; exact hl.noWrap _ (mem_fillAddrs hi hne), fun o ho ↦ ?_⟩
  have ho' : o < 8 * a.height := by
    rw [ProverAsm.Contract.Layout.length_ksBytes, Array.length_toList, hs] at ho
    exact ho
  have e := FillTramp.flatMap_toBytes_getElem? ((kind.fill (a.ctx kind) a.out).getD i #[]).toList (i := o)
    (by rw [Array.length_toList, hs]; exact ho')
  rw [List.getElem?_eq_getElem ho] at e
  rw [hag o ho', get?_run hl ht hp d hi hne ho', e]
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end

end ProverAsm.Layout.TableFill
