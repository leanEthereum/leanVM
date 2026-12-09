/-
  LeanVM.Guest.B1.Opening.Level0Keccak

  `level0_row`'s and `level0_rows`' `KECCAK`s are exact: their leaf hashes.
-/

module

public import LeanVM.Guest.B1.Opening.LeafKeccak
public import LeanVM.Guest.B1.Opening.Level0Fns

/-!
# The level-0 rows' leaf hashes

`level0_row__L6_L{z}` (`l0RowT z`) and `level0_rows__L6_L{z}` (`l0RowsT z`) are runs of atoms then a
`ret`; their only `KECCAK`s are their leaf hashes' (`l0_keccaksIn`, one kernel evaluation over the
32 templates of each). A row's leaf cells are its packed words (`l0Prep_sound`), so its leaf hash
is `oqLeaf_keccakExact` on `l0Cells` of the row.

`level0_row_keccakExact`, `level0_rows_keccakExact`: on a node whose path holds on a reader `rdm` of
the memory, whose leaf digests are the rows' (`digestHalves (merkleLeafDigest row)`, what
`l0Leaf_sound` gives) and whose leaf hashes' tokens name the states after each block of the rows'
cells (`leafState`), the `KECCAK`s are exact on `rd`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A level-0 row's leaf cells: its words packed in pairs. -/
def l0Cells (row : List K) : List E :=
  (List.range 32).map fun c ↦ E.ofLimbs (row.getD (2 * c) 0) (row.getD (2 * c + 1) 0)

/-- **The rows' only `KECCAK`s are their leaf hashes'**, at every count of zero lanes. -/
theorem l0_keccaksIn : (List.range 32).all (fun z ↦
    keccaksIn (stmtAtoms (oqLeafT l0Oq (l0Pk z 2) (l0K1 z 2))) (l0RowT z) &&
      keccaksIn (stmtAtoms (oqLeafT l0Oq (l0Pk z 3) (l0K1 z 3) ++ oqLeafT l0Oq (l0Pk z (l0B1 z)) (l0K1 z (l0B1 z))))
        (l0RowsT z)) = true := by
  decide +kernel

/-- **A row's leaf hash is exact**: its preparation and leaf hash holding, its digest the row's, its
tokens naming the states of the row's cells. -/
theorem l0Leaf_keccakExact {rdm rd : Reader} {σ : Val} {z b kL : ℕ} (hz : z < 32)
    (hP : ∀ a, Stmt.atom a ∈ l0PrepT z b → a.Holds rdm σ)
    (hA : ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Pk z b) kL → a.Holds rdm σ)
    (htok : ∀ k, k + 1 < l0Oq.B →
      rd.TokenOf (σ (.n (kL + k + 2))) (leafState 32 (l0Cells (l0Row z b σ)) (k + 1)))
    (hdig : (σ (.n (l0Dig kL)), σ (.n (l0Dig kL + 1))) = digestHalves (merkleLeafDigest (l0Row z b σ))) :
    ∀ a, Stmt.atom a ∈ oqLeafT l0Oq (l0Pk z b) kL → KeccakExact rd σ a := by
  have hn : l0Oq.ncells = 32 := rfl
  have hcells := (l0Prep_sound (rd := rdm) hz hP).2
  refine oqLeaf_keccakExact (cs := l0Cells (l0Row z b σ)) l0Oq_rowShape hA (by simp [l0Cells, hn])
    (fun j hj ↦ ?_) (by rwa [hn]) ?_
  · rw [hn] at hj
    rw [hcells j hj]
    simp [l0Cells, List.getD_eq_getElem?_getD, hj]
  · rw [l0Cells, cellsBytes_packed (l0Row z b σ) 32 (by rw [length_l0Row (by omega)])]
    exact hdig

/-- **`level0_row`'s `KECCAK`s are exact**, at every count `z < 32` of zero lanes. -/
theorem level0_row_keccakExact {z : ℕ} (hz : z < 32) {fn : Fn}
    (hf : coreProgram.find? (level0RowFns.getD z 1) = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (htok : ∀ k, k + 1 < l0Oq.B →
      rd.TokenOf (σ (.n (l0K1 z 2 + k + 2))) (leafState 32 (l0Cells (l0Row z 2 σ)) (k + 1)))
    (hdig : (σ (.n (l0Dig (l0K1 z 2))), σ (.n (l0Dig (l0K1 z 2) + 1))) =
      digestHalves (merkleLeafDigest (l0Row z 2 σ))) :
    KeccakExactAt coreProgram rd (level0RowFns.getD z 1) σ := by
  obtain ⟨fr, -, hfr, -, hb, -⟩ := l0Fns_all z hz
  rw [hf] at hfr
  obtain rfl := Option.some.inj hfr
  have hok := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp l0_keccaksIn z (List.mem_range.mpr hz))
  rw [← hb] at hok
  have hw' := hw
  rw [hb, l0RowT] at hw'
  have hat : ∀ a, Stmt.atom a ∈ l0RowA z → a.Holds rdm σ := fun a ha ↦ holds_of_allAtoms (l0RowA_atoms z) hw' hes ha
  refine keccakExactAt_of_keccaksIn hf hw hok.1 (l0Leaf_keccakExact hz (fun a ha ↦ hat a ?_) (fun a ha ↦ hat a ?_)
    htok hdig)
  · simp only [l0RowA, List.mem_append]; tauto
  · simp only [l0RowA, List.mem_append]; tauto

/-- **`level0_rows`' `KECCAK`s are exact**, at every count `z < 32` of zero lanes: its two leaf
hashes, of the rows from `3` and from `l0B1 z`. -/
theorem level0_rows_keccakExact {z : ℕ} (hz : z < 32) {fn : Fn}
    (hf : coreProgram.find? (level0RowsFns.getD z 1) = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (htok0 : ∀ k, k + 1 < l0Oq.B →
      rd.TokenOf (σ (.n (l0K1 z 3 + k + 2))) (leafState 32 (l0Cells (l0Row z 3 σ)) (k + 1)))
    (hdig0 : (σ (.n (l0Dig (l0K1 z 3))), σ (.n (l0Dig (l0K1 z 3) + 1))) =
      digestHalves (merkleLeafDigest (l0Row z 3 σ)))
    (htok1 : ∀ k, k + 1 < l0Oq.B →
      rd.TokenOf (σ (.n (l0K1 z (l0B1 z) + k + 2))) (leafState 32 (l0Cells (l0Row z (l0B1 z) σ)) (k + 1)))
    (hdig1 : (σ (.n (l0Dig (l0K1 z (l0B1 z)))), σ (.n (l0Dig (l0K1 z (l0B1 z)) + 1))) =
      digestHalves (merkleLeafDigest (l0Row z (l0B1 z) σ))) :
    KeccakExactAt coreProgram rd (level0RowsFns.getD z 1) σ := by
  obtain ⟨-, frs, -, -, -, hfr, -, hb⟩ := l0Fns_all z hz
  rw [hf] at hfr
  obtain rfl := Option.some.inj hfr
  have hok := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp l0_keccaksIn z (List.mem_range.mpr hz))
  rw [← hb] at hok
  have hw' := hw
  rw [hb, l0RowsT] at hw'
  have hat : ∀ a, Stmt.atom a ∈ l0RowsA z → a.Holds rdm σ := fun a ha ↦
    holds_of_allAtoms (l0RowsA_atoms z) hw' hes ha
  refine keccakExactAt_of_keccaksIn hf hw hok.2 fun a ha ↦ ?_
  rcases List.mem_append.mp ha with ha | ha
  · exact l0Leaf_keccakExact hz (fun a ha ↦ hat a (by simp only [l0RowsA, List.mem_append]; tauto))
      (fun a ha ↦ hat a (by simp only [l0RowsA, List.mem_append]; tauto)) htok0 hdig0 a ha
  · exact l0Leaf_keccakExact hz (fun a ha ↦ hat a (by simp only [l0RowsA, List.mem_append]; tauto))
      (fun a ha ↦ hat a (by simp only [l0RowsA, List.mem_append]; tauto)) htok1 hdig1 a ha

end
end LeanVM.Guest.B1
