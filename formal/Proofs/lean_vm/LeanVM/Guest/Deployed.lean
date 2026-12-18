/-
  LeanVM.Guest.Deployed

  The deployed guest's frame sizes and instruction counts, read from the back end's own tables
  (`Deployed.Data`): what the completeness budget is stated over.
-/

module

public import LeanVM.Guest.Deployed.Data
public import LeanVM.Guest.CoreData
public import LeanVM.Core.Memory.Alloc
public import LeanVM.Compiler.Complete.Count
public import LeanVM.Guest.Data.NameStrings
public import Mathlib.Algebra.Group.Pi.Basic
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.CheckSound
import LeanVM.Guest.CoreIds
import Mathlib.Tactic.NormNum

/-!
# The deployed guest's frames and counts

The back end places the guest (`placeProgram guestTraced`) and `lake exe guest-tables` writes its
numbers by compiled function index `j` (`Deployed.Data`), function `j ≥ 1` the core function of
index `j` (`coreOf j`, `Fn.id`). From them:

* `fs f`: function `f`'s frame size, at least the header; `main`'s holds the jump table after its
  own cells (`mainFrame`); at the tail key of a function (`Memory.tailKey`, a skipped call's
  phantom), the words the back end's skipped call reserves (`tailN`: header, arguments, a loop
  helper's own pointer), which every function's frame holds (`tailN_le_all`, by the kernel).
  `fsN j` is `fs` by index.
* `pathMax f op`: the most instructions of opcode `op` one path through `f`'s placed code runs
  (`pmaxOf`, the back end's `Complete.pmaxP`), `main_loop2`'s separately counted arms
  (`Data.arms`) excluded. `cnt T op` counts, per instance of `T` that runs, its path's count
  (`pathCount`: `pathMax` and the counted arms its valuation picks), plus the jump table's `SET`s
  (`jtSets`).

The counted arms (`Deployed/ArmBound.lean`), the counts as weights (`Deployed/CntWeight.lean`), the
counts off the temporaries (`Deployed/KRetemp.lean`), a path's atoms (`Deployed/Atoms.lean`) and
`main`'s jump table (`Deployed/TableCells.lean`) are the modules below.
-/

-- One kernel check at a time: `tailN_le_all`'s ranges would otherwise run at once.
set_option Elab.async false

namespace LeanVM.Guest.Deployed

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Compiler.Complete (opIx armRaw)

@[expose] public section

/-! ## Functions by index -/

/-- The compiled index of a core function: its own, if it is one. -/
def idxOf (f : FnId) : Option ℕ := if 1 ≤ f ∧ f < nFns then some f else none

theorem coreProgram_length_succ : coreProgram.length + 1 = nFns := by rw [coreProgram_length]; rfl

theorem idxOf_eq_some {f : FnId} {j : ℕ} (h : idxOf f = some j) : j = f ∧ 1 ≤ f ∧ f < nFns := by
  unfold idxOf at h
  split at h
  · exact ⟨(Option.some.inj h).symm, ‹_›⟩
  · cases h

theorem idxOf_eq_none {f : FnId} (h : idxOf f = none) : f = 0 ∨ nFns ≤ f := by
  unfold idxOf at h
  split at h
  · cases h
  · omega

theorem idxOf_of_lt {f : FnId} (h1 : 1 ≤ f) (h2 : f < nFns) : idxOf f = some f := by
  simp only [idxOf, h1, h2, and_self, ↓reduceIte]

/-- The back end's frame size of compiled function `j` (`main`'s without the jump table). -/
def fsAt (j : ℕ) : ℕ := Data.frameSizes.getD j 0

theorem frameSizes_length : Data.frameSizes.length = fn_count% := by decide +kernel

/-- `main`'s frame: its cells and the jump table after them. -/
def mainFrame : ℕ := Data.mainCells + Data.jtSlots

/-- The frame size of compiled function `j`, `fs` by index. -/
def fsN (j : ℕ) : ℕ := bif Nat.beq j 1 then mainFrame else max 2 (fsAt j)

/-- **The words a skipped call of compiled function `j` reserves**: the back end's
(`Compiler.World.tailB`, `emitCall`'s `allocLoopFrames` tail), its header, its arguments and a
loop helper's own pointer. -/
noncomputable def tailN (j : ℕ) : ℕ := 2 + (coreOf j).params.length + 1

/-- A phantom's frame size, at its tail key (`Memory.tailKey`). -/
noncomputable def tailFs (f : FnId) : ℕ :=
  match idxOf (f - 2048) with
  | some j => tailN j
  | none => 2

/-- **The frame sizes**: the back end's, `main`'s holding the jump table, at least the header; a
phantom's at its tail key. -/
noncomputable def fs (f : FnId) : ℕ :=
  match idxOf f with
  | some j => fsN j
  | none => tailFs f

/-- The entry pc of a function. -/
noncomputable def entryOf (f : FnId) : ℕ :=
  match idxOf f with
  | some j => (fnOf j).entryPc
  | none => 0

/-! ## Instruction counts -/

/-- The path maxima of compiled function `j`, by `opIx`. -/
def pmaxOf (j : ℕ) : List ℕ := Data.pmax.getD j []

/-- The most instructions of opcode `op` one path through function `f`'s code runs (the back
end's, `Complete.pmaxP`). -/
noncomputable def pathMax (f : FnId) (op : Opcode) : ℕ :=
  match idxOf f with
  | some j => (pmaxOf j).getD (opIx op) 0
  | none => 0

/-! ## The counts of a path

A `match` whose arms are counted separately (`Data.arms`) adds the count of the arm its
selector picks; the rest of a path is counted by the most any path runs (`pathMax`). -/

mutual
/-- The separately counted arms a statement's path passes, under `σ`. -/
noncomputable def cost1 (acs : List (ℕ × List (List ℕ))) (σ : Val) : Stmt → Opcode → ℕ
  | .ite c z n => if σ c = 0 then costW acs σ z else costW acs σ n
  | .match_ x arms => costArms acs σ x (armRaw acs x.idx) 0 arms
  | _ => 0

/-- The separately counted arms a block's path passes, under `σ`. -/
noncomputable def costW (acs : List (ℕ × List (List ℕ))) (σ : Val) : List Stmt → Opcode → ℕ
  | [] => 0
  | s :: ss => cost1 acs σ s + costW acs σ ss

/-- The arm `σ` picks, from arm `k` on (`walkArms`), its count if counted separately. -/
noncomputable def costArms (acs : List (ℕ × List (List ℕ))) (σ : Val) (x : V)
    (key : Option (List (List ℕ))) : ℕ → List (List Stmt) → Opcode → ℕ
  | _, [] => 0
  | k, a :: as => if σ x = ofK (addressOfIndex k) then
      (fun op ↦ match key with
        | some cs => (listElementOrDefault cs k []).getD (opIx op) 0
        | none => 0) + costW acs σ a
    else costArms acs σ x key (k + 1) as
end

/-- The separately counted arms of compiled function `j` (`Data.arms`). -/
def armsOf (j : ℕ) : List (ℕ × List (List ℕ)) := listElementOrDefault Data.arms j []

/-- **The count of function `j`'s path under `σ`**: the most a path runs, and the separately
counted arms it passes. -/
noncomputable def pathCount (j : ℕ) (σ : Val) (op : Opcode) : ℕ :=
  (pmaxOf j).getD (opIx op) 0 + costW (armsOf j) σ (coreOf j).body op

/-- `pathCount`, by function. -/
noncomputable def pathCountN (f : FnId) (σ : Val) (op : Opcode) : ℕ :=
  match idxOf f with
  | some j => pathCount j σ op
  | none => 0

mutual
/-- The weight of a call tree, each instance weighing `ω f σ` by its function and valuation. -/
def weightV (ω : FnId → Val → ℕ) : Tree → ℕ
  | .node f σ _ kids => ω f σ + weightVKids ω kids
  | .phantom .. => 0

/-- The weight of a list of call trees. -/
def weightVKids (ω : FnId → Val → ℕ) : List Tree → ℕ
  | [] => 0
  | k :: ks => weightV ω k + weightVKids ω ks
end

/-- The jump table's `SET`s, run before `main`. -/
def jtSets (op : Opcode) : ℕ := if op = .setConstant then Data.jtSlots else 0

/-- **The instructions of opcode `op` a run on the honest memory of `T` executes at most**: its
path's count, per instance that runs, and the jump table. -/
noncomputable def cnt (T : Tree) (op : Opcode) : ℕ := weightV (fun f σ ↦ pathCountN f σ op) T + jtSets op

/-! ## Functions by index, their frames -/

section Lookup

/-- A function the core program finds has an index. -/
theorem idxOf_of_find {f : FnId} {fn : Fn} (h : coreProgram.find? f = some fn) : ∃ j, idxOf f = some j := by
  have h' : List.find? (fun g ↦ g.id == f) coreProgram = some fn := h
  have hid : fn.id = f := by simpa using List.find?_some h'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some h')
  rw [coreProgram_getElem_id hi] at hid
  have := coreProgram_length_succ
  exact ⟨f, idxOf_of_lt (by omega) (by omega)⟩

theorem find?_none {f : FnId} (h : idxOf f = none) : coreProgram.find? f = none := by
  unfold Program.find?
  rw [List.find?_eq_none]
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  rw [coreProgram_getElem_id hi]
  have := coreProgram_length_succ
  have := idxOf_eq_none h
  simp only [beq_iff_eq]; omega

/-- What the index of core function `i` gives: its compiled function `i + 1` and its frame size. -/
theorem fn_of_idx {f : FnId} {j : ℕ} (h : idxOf f = some j) :
    ∃ i, j = i + 1 ∧ ∃ hi : i < coreProgram.length, coreProgram[i].id = f ∧
      coreProgram.find? f = some coreProgram[i] ∧ coreOf j = coreProgram[i] ∧ fs f = fsN j ∧
      1 ≤ j ∧ j < nFns := by
  obtain ⟨hjf, h1, h2⟩ := idxOf_eq_some h
  rw [hjf] at h ⊢
  have hlt : f - 1 < coreProgram.length := by have := coreProgram_length_succ; omega
  have hf : f - 1 + 1 = f := by omega
  refine ⟨f - 1, hf.symm, hlt, by rw [coreProgram_getElem_id hlt, hf], ?_, ?_, by unfold fs; rw [h],
    h1, h2⟩
  · rw [← coreProgram_find_succ hlt, hf]
  · unfold coreOf; exact Check.nth_eq hlt

theorem functions_length : Data.functions.length = nFns := by decide +kernel

theorem fnOf_mem {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [Check.nth_eq (functions_length ▸ h)]
  exact List.getElem_mem _

theorem idxOf_coreOf {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : idxOf (coreOf j).id = some j := by
  have hl : j - 1 < coreProgram.length := by have := coreProgram_length_succ; omega
  have hc : coreOf j = coreProgram[j - 1] := by unfold coreOf; exact Check.nth_eq hl
  rw [hc, coreProgram_getElem_id hl, Nat.sub_add_cancel h1]
  exact idxOf_of_lt h1 h2

theorem tailKey_sub (f : FnId) : Memory.tailKey f - 2048 = f := by unfold Memory.tailKey; omega

/-- No function's index is a tail key. -/
theorem idxOf_tailKey (f : FnId) : idxOf (Memory.tailKey f) = none := by
  have : nFns ≤ 2048 := by decide
  have : 2048 ≤ Memory.tailKey f := by unfold Memory.tailKey; omega
  unfold idxOf
  split
  · omega
  · rfl

/-- **A phantom's frame size** is the words its function's skipped call reserves. -/
theorem fs_tailKey {f : FnId} {j : ℕ} (hj : idxOf f = some j) : fs (Memory.tailKey f) = tailN j := by
  unfold fs
  rw [idxOf_tailKey]
  unfold tailFs
  rw [tailKey_sub, hj]

theorem two_le_mainFrame : 2 ≤ mainFrame := by decide

theorem two_le_fsN (j : ℕ) : 2 ≤ fsN j := by
  unfold fsN
  cases Nat.beq j 1
  · exact le_max_left _ _
  · exact two_le_mainFrame

/-- A check over the indices `[a, a + n + m)`, by `[a, a + n)` and `[a + n, a + n + m)`. -/
theorem all_range'_add {p : ℕ → Bool} {a n m : ℕ} (h₁ : (List.range' a n).all p = true)
    (h₂ : (List.range' (a + n) m).all p = true) : (List.range' a (n + m)).all p = true := by
  rw [← List.range'_append_1, List.all_append, h₁, h₂]
  rfl

/-- `tailN j ≤ fsN j` over the indices `[a, a + n)`: each declaration reads at most `100` functions, whose
lookups (`coreOf`, `fsAt`) walk the lists from their heads. -/
noncomputable def tailNLe (a n : ℕ) : Bool := (List.range' a n).all fun j => decide (tailN j ≤ fsN j)

theorem tailN_le_1 : tailNLe 1 100 = true := by decide +kernel
theorem tailN_le_101 : tailNLe 101 100 = true := by decide +kernel
theorem tailN_le_201 : tailNLe 201 100 = true := by decide +kernel
theorem tailN_le_301 : tailNLe 301 100 = true := by decide +kernel
theorem tailN_le_401 : tailNLe 401 100 = true := by decide +kernel
theorem tailN_le_501 : tailNLe 501 100 = true := by decide +kernel
theorem tailN_le_601 : tailNLe 601 100 = true := by decide +kernel
theorem tailN_le_701 : tailNLe 701 100 = true := by decide +kernel
theorem tailN_le_801 : tailNLe 801 100 = true := by decide +kernel
theorem tailN_le_901 : tailNLe 901 (coreProgram.length - 900) = true := by decide +kernel

/-- **Every function's skipped call reserves at most its frame**, by the kernel, `100` functions a declaration. -/
theorem tailN_le_all :
    (List.range' 1 coreProgram.length).all (fun j => decide (tailN j ≤ fsN j)) = true := by
  have h := all_range'_add tailN_le_1 <| all_range'_add tailN_le_101 <| all_range'_add tailN_le_201 <|
    all_range'_add tailN_le_301 <| all_range'_add tailN_le_401 <| all_range'_add tailN_le_501 <|
    all_range'_add tailN_le_601 <| all_range'_add tailN_le_701 <| all_range'_add tailN_le_801 tailN_le_901
  rwa [show 100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (100 + (coreProgram.length - 900))))))))) =
    coreProgram.length by rw [coreProgram_length]] at h

theorem tailN_le {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : tailN j ≤ fsN j := by
  have := coreProgram_length_succ
  exact of_decide_eq_true (List.all_eq_true.mp tailN_le_all j (List.mem_range'_1.mpr ⟨h1, by omega⟩))

/-- Every compiled frame is below `2^30`, by the kernel. -/
theorem fsAt_lt (j : ℕ) : fsAt j < 2 ^ 30 := by
  have hall : Data.frameSizes.all (fun x ↦ decide (x < 2 ^ 30)) = true := by decide +kernel
  unfold fsAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : Data.frameSizes[j]? with
  | none => simp
  | some x => simpa using of_decide_eq_true (List.all_eq_true.mp hall x (List.mem_of_getElem? hj))

theorem fsN_lt (j : ℕ) : fsN j < 2 ^ 30 := by
  unfold fsN
  cases Nat.beq j 1
  · exact max_lt (by norm_num) (fsAt_lt j)
  · show mainFrame < 2 ^ 30
    unfold mainFrame; decide +kernel

theorem tailFs_le_fsN {f : FnId} {j : ℕ} (hj : idxOf (f - 2048) = some j) : tailFs f ≤ fsN j := by
  obtain ⟨hjf, h1, h2⟩ := idxOf_eq_some hj
  unfold tailFs
  rw [hj, hjf]
  exact tailN_le h1 h2

theorem fs_lt (f : FnId) : fs f < 2 ^ 30 := by
  unfold fs
  split
  · exact fsN_lt _
  · cases hj : idxOf (f - 2048) with
    | some j => exact lt_of_le_of_lt (tailFs_le_fsN hj) (fsN_lt j)
    | none => unfold tailFs; rw [hj]; norm_num

theorem two_le_tailN (j : ℕ) : 2 ≤ tailN j := by
  unfold tailN
  omega

theorem two_le_tailFs (f : FnId) : 2 ≤ tailFs f := by
  unfold tailFs
  split
  · exact two_le_tailN _
  · exact le_rfl

theorem two_le_fs (f : FnId) : 2 ≤ fs f := by
  unfold fs
  split
  · exact two_le_fsN _
  · exact two_le_tailFs f

/-- **A phantom's frame is at most its function's.** -/
theorem fs_tailKey_le (f : FnId) : fs (Memory.tailKey f) ≤ fs f := by
  rcases hj : idxOf f with _ | j
  · have h2 : fs (Memory.tailKey f) = 2 := by
      unfold fs tailFs
      rw [idxOf_tailKey, tailKey_sub, hj]
    rw [h2]
    exact two_le_fs f
  · rw [fs_tailKey hj]
    obtain ⟨i, rfl, -, -, -, -, hfs, h1, h2⟩ := fn_of_idx hj
    rw [hfs]
    exact tailN_le h1 h2

theorem two_le_fsz (t : Tree) : 2 ≤ t.fsz fs := by
  cases t with
  | node f _ _ _ => simp only [Tree.fsz]; exact two_le_fs f
  | phantom f _ => simp only [Tree.fsz]; exact two_le_fs (Memory.tailKey f)

theorem main_idx : idxOf fn_idx% «main» = some 1 := by decide +kernel

theorem fs_main : fs fn_idx% «main» = mainFrame := by decide +kernel

theorem find_main : coreProgram.find? fn_idx% «main» = some Data.core0 := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp (rfl : coreProgram[0]? = some Data.core0)
  exact (coreProgram_find_succ hl).trans (by rw [he])

end Lookup

end
end LeanVM.Guest.Deployed
