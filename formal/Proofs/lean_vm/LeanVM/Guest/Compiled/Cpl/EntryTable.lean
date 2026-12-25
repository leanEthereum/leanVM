/-
  LeanVM.Guest.Compiled.Cpl.EntryTable

  Every entry's pc and frame size from two tables the kernel checks once.
-/

module

public import LeanVM.Compiler.Kernel.Seq
public import LeanVM.Guest.Compiled.Cpl.HintsAt

/-!
# The entries' pcs and frame sizes

`pcOf j` sums the sizes of the entries before `j`, and `frameOf j` lists every frame to read one. `pcsOf` gives all the
pcs in one pass: with it and the frames written out, once each, an entry's are a lookup (`pcOf_of`, `frameOf_of`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- The pcs of entries of these sizes, one after the other from `s`. -/
def pcsOf : ℕ → List ℕ → List ℕ
  | _, [] => []
  | s, n :: ns => s :: natSeqK (Nat.add s n) fun s => pcsOf s ns

theorem pcsOf_get : ∀ (ns : List ℕ) (s j pc : ℕ), (pcsOf s ns)[j]? = some pc → s + (ns.take j).sum = pc
  | [], _, _, _, h => by simp [pcsOf] at h
  | n :: ns, s, 0, pc, h => by simpa [pcsOf] using h
  | n :: ns, s, j + 1, pc, h => by
      rw [pcsOf, natSeqK_eq, List.getElem?_cons_succ] at h
      rw [List.take_succ_cons, List.sum_cons, ← Nat.add_assoc]
      exact pcsOf_get ns _ j pc h

theorem pcOf_of {T : List ℕ} {j pc : ℕ} (h : pcsOf (tablesEnd outsG).len (outsG.map (·.size)) = T)
    (hj : T[j]? = some pc) : pcOf j = pc := by
  subst h
  rw [← pcsOf_get _ _ _ _ hj, pcOf, List.map_take]

theorem frameOf_of {T : List ℕ} {j fs : ℕ} (h : framesOf (tablesEnd outsG).len outsG = T) (hj : T[j]? = some fs) :
    frameOf j = fs := by
  subst h
  rw [frameOf, List.getD_eq_getElem?_getD, hj]
  rfl

end
end LeanVM.Guest.Compiled.Cpl
