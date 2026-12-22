/-
  LeanVM.Guest.SoundBase

  The certificate facts B2's soundness reads off the deployed bytecode and the certificates' data,
  before the kernel's checks: the functions' indices and their windows' hand-overs.
-/

module

public import LeanVM.Guest.CheckWinC
public import LeanVM.Guest.CheckSound
public import LeanVM.Guest.Glob
import LeanVM.Guest.CoreIds
public import LeanVM.Guest.JumpTable
public import LeanVM.Guest.VsAt
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl
import LeanVM.Guest.Data.ValNames.main
public import LeanVM.Guest.Data.NameStrings
import Mathlib.Tactic.Conv
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic

/-!
# The certificates' facts, unchecked

What `Sound.lean` reads off the program and the certificates that does not need the kernel's
checks of the windows (`SoundFacts`, which imports `Checked`): so a module that needs only these,
such as the core route's glue, builds beside the checks. The windows hand nothing on but in `main`
(after `exponent_tables` and at its call of the raw leanPCS loop, `main_cut`), `verify_sub` (from its calls of `verify_tables`, `vs_cut1`,
and `check_opening_terminal`, `vs_cut`) and the walks (`Checked.oblFns`), and `main`'s certificate
(`main_facts`).
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

theorem certOf_pows (j : ℕ) : (certOf j).facts.pows = Data.powTree := by
  unfold certOf
  split
  rfl

theorem functions_length : Data.functions.length = nFns := by decide +kernel

theorem coreProgram_length' : coreProgram.length + 1 = nFns := by
  rw [coreProgram_length]; rfl

theorem fnOf_mem {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [nth_eq (functions_length ▸ h)]
  exact List.getElem_mem _

/-- Function `j`'s index is `j`. -/
theorem coreOf_id {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : (coreOf j).id = j := by
  have h : j - 1 < coreProgram.length := by have := coreProgram_length'; omega
  unfold coreOf
  rw [nth_eq h, coreProgram_getElem_id h]
  exact Nat.sub_add_cancel h1

theorem coreOf_find {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    coreProgram.find? (coreOf j).id = some (coreOf j) := by
  have h : j - 1 < coreProgram.length := by have := coreProgram_length'; omega
  unfold coreOf
  rw [nth_eq h]
  exact coreProgram_find_getElem h

/-- A function's cuts hand nothing on (`Checked.Plain`): every cut's memory bounds, conditional
memory bounds and semantic tuples hold, vacuously. -/
theorem known_of_plain {j : ℕ} (hp : Checked.Plain j) {κ : ℕ} {L : MemoryImage κ} {fp : K} {i : ℕ}
    (hi : i ≤ (certOf j).cuts.length) (h0 : 0 < i) :
    MemKnown L fp ((certOf j).cutAt i).known ∧ MemIf L fp ((certOf j).cutAt i).knownIf ∧
      SemHolds glob L fp ((certOf j).cutAt i).sems := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hall := List.all_eq_true.mp hp ((certOf j).cuts[i]'(by omega)) (List.getElem_mem _)
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hall
  have hc : (certOf j).cutAt (i + 1) = (certOf j).cuts[i]'(by omega) := by
    simp only [Cert.cutAt]
    exact nth_eq _
  rw [hc, hall.1.1, hall.1.2, hall.2]
  exact ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- **The exponent table's tag**: tag `0` of `glob` on one word is `B1.ExpTables` with its
window section. -/
theorem semRel_exp (rd : Reader) (ws : List E) :
    SemRel glob 0 rd ws ↔ B1.ExpTables rd (ws.getD 0 0) ∧ B1.ExpWinTab rd (ws.getD 0 0) := by
  simp [SemRel, SemRel0, tagNe, glob, globSem]

/-- **`open_stacked`'s window table's tag**: tag `tagTabs` of `glob` on one word is `B1.WinTabs`. -/
theorem semRel_tabs (rd : Reader) (ws : List E) :
    SemRel glob tagTabs rd ws ↔ B1.WinTabs rd (ws.getD 0 0) := by
  simp [SemRel, SemRel0, tagNe, glob, globSem, tagTabs]

/-- Every function's semantic tuples are on its argument cells `2 ..< 2 + nargs`, decided over the
certificates and the core functions side by side (`coreOf 0` is `coreOf 1`, `main`): indexing
each function apart costs the kernel a walk of the lists per function. -/
noncomputable def sigSemArgsB : Bool :=
  (Data.certs.zip (coreOf 0 :: coreProgram)).all fun p ↦ p.1.sem.all fun s ↦ s.2.all fun o ↦
    Nat.ble 2 o && Nat.blt o (2 + p.2.params.length)

theorem sigSemArgsB_eq : sigSemArgsB = true := by decide +kernel

theorem certs_length : Data.certs.length = nFns := by decide +kernel

theorem certOf_sem (j : ℕ) : (certOf j).sem = (listElementOrDefault Data.certs j default).sem := by
  unfold certOf
  split
  next h => rw [h]

private theorem getElem_cons_nth {α : Type} {d e : α} {l : List α} {i : ℕ} (h : i + 1 < (d :: l).length) :
    (d :: l)[i + 1] = listElementOrDefault l i e := by
  rw [List.getElem_cons_succ, nth_eq]

/-- **Every function's semantic tuples read only its argument words**: their cells are argument
cells (and a tuple's relation, `SemRel glob t rd ws`, reads only the memory and the words). -/
theorem sigSem_args {j : ℕ} (hj : j < nFns) :
    ∀ s ∈ (glob.sig j).sem, ∀ o ∈ s.2, 2 ≤ o ∧ o < 2 + (glob.sig j).nargs := by
  intro s hs o ho
  have hc : j < Data.certs.length := certs_length ▸ hj
  have hp : j < (coreOf 0 :: coreProgram).length := by
    rw [List.length_cons, coreProgram_length']; exact hj
  have hcore : (coreOf 0 :: coreProgram)[j] = coreOf j := by
    cases j with
    | zero => rfl
    | succ i => exact getElem_cons_nth hp
  have hz : j < (Data.certs.zip (coreOf 0 :: coreProgram)).length := by
    rw [List.length_zip]; exact lt_min hc hp
  have h := List.all_eq_true.mp sigSemArgsB_eq _ (List.getElem_mem hz)
  rw [List.getElem_zip, hcore] at h
  have hs' : s ∈ (listElementOrDefault Data.certs j default).sem := by
    rw [← certOf_sem]; exact hs
  rw [nth_eq hc] at hs'
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h s hs') o ho
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
  exact h'

/-! ## `verify_sub`'s window -/

theorem vs_cuts : (certOf (fn_idx% «verify_sub»)).cuts.length = 3 := by decide +kernel

/-- The bound of entry `c` of `kappa_base` (`lean_ethereum.py`): `kb[0] = g^0`, the
memory's log and the tables' heights `kb[1..6]` below `g^31`, and `kb[7]`, keccak's `τ`, below
`g^25` (`τ + 6` is a column's log, at most `30`). -/
def vsKbBound (c : ℕ) : ℕ := [1, 31, 31, 31, 31, 31, 31, 25].getD c 0

/-- `verify_sub`'s bound of the memory's log: entry `0` of `dims_g` (the value `vsDims`) among `g^e`,
`e < 34`, which `verify_tables` dispatches on (the tables' logs, entries `1` to `6`, are range
checked in `verify_tables` itself, `lean_ethereum.py`). -/
def vsDimsKnown (c : ℕ) : List (ℕ × ℕ × ℕ) := [(c, 0, 34)]

/-- `verify_sub`'s second window starts at its call of `verify_tables` (statement `vsDimsAt`) and
takes the bound of entry `0` of `dims_g` (the value `vsDims`). -/
theorem vs_cut1 : ((certOf (fn_idx% «verify_sub»)).cutAt 1).start = vsDimsAt ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 1).known = vsDimsKnown ((certOf (fn_idx% «verify_sub»)).locs.getD vsDims 0) ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 1).knownIf = [] ∧ ((certOf (fn_idx% «verify_sub»)).cutAt 1).sems = [] := by decide +kernel

/-- `verify_sub`'s third window starts at its dispatch to `open_stacked` (statement `vsTabsAt`) and
takes, beside `dims_g`'s bound, the window table at `tabs` (the value `vsTabs`, `tagTabs`). -/
theorem vs_cutT : ((certOf (fn_idx% «verify_sub»)).cutAt 2).start = vsTabsAt ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 2).known = vsDimsKnown ((certOf (fn_idx% «verify_sub»)).locs.getD vsDims 0) ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 2).knownIf = [] ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 2).sems = [(tagTabs, [(certOf (fn_idx% «verify_sub»)).locs.getD vsTabs 0])] := by decide +kernel

/-- `verify_sub`'s fourth window starts at its call of `check_opening_terminal` (statement
`vsKbAt`) and takes, beside `dims_g`'s and the window table, the bound of each of the `8` entries of
`kappa_base` (the value `vsKb`). -/
theorem vs_cut : ((certOf (fn_idx% «verify_sub»)).cutAt 3).start = vsKbAt ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 3).known = vsDimsKnown ((certOf (fn_idx% «verify_sub»)).locs.getD vsDims 0) ++
      (List.range 8).map (fun c ↦ ((certOf (fn_idx% «verify_sub»)).locs.getD vsKb 0, c, vsKbBound c)) ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 3).knownIf = [] ∧
    ((certOf (fn_idx% «verify_sub»)).cutAt 3).sems = [(tagTabs, [(certOf (fn_idx% «verify_sub»)).locs.getD vsTabs 0])] := by decide +kernel

theorem vs_cells : (certOf (fn_idx% «verify_sub»)).locs.getD 4 0 = 6 := by decide +kernel

theorem vs_sem : (certOf (fn_idx% «verify_sub»)).sem = [(0, [6])] := by decide +kernel

theorem coreOf_verify_sub : coreOf (fn_idx% «verify_sub») = fn% «verify_sub» := by kernel_rfl

/-! ## `main`'s windows -/

/-- `main`'s two cuts take tuples alone. The first, after its call of `exponent_tables`
(`main_call`), takes the exponent table's relation (tag `0`) on that call's return cell. The
second, at its call of the raw leanPCS loop, takes also the window table's (`tagTabs`) on that
call's `tabs` (the value `mainTabs`). -/
theorem main_cut : (certOf 1).cuts.length = 2 ∧
    (((certOf 1).cutAt 1).known = [] ∧ ((certOf 1).cutAt 1).knownIf = [] ∧
      ((certOf 1).cutAt 1).sems = [(0, [(certOf 1).locs.getD (val% «main» "g_squares") 0])]) ∧
    ((certOf 1).cutAt 2).known = [] ∧ ((certOf 1).cutAt 2).knownIf = [] ∧
    ((certOf 1).cutAt 2).sems = [(0, [(certOf 1).locs.getD (val% «main» "g_squares") 0]),
      (tagTabs, [(certOf 1).locs.getD mainTabs 0])] := by
  decide +kernel

/-- `main`'s statement `g_squares` is its call of `exponent_tables`, before its cut, after no `ret`. -/
theorem main_exp : (coreOf 1).body[pos% «main» "g_squares"]? = some (.call fn_idx% «exponent_tables» [] [.n (val% «main» "g_squares")]) := rfl

theorem main_exp_lt : pos% «main» "g_squares" < ((certOf 1).cutAt 1).start := by decide +kernel

/-- `main`'s second cut is at or after its call of the raw leanPCS loop (statement `mainTabsAt`),
which is after its call of `exponent_tables`. -/
theorem main_tabs_le : pos% «main» "g_squares" < mainTabsAt ∧ mainTabsAt ≤ ((certOf 1).cutAt 2).start := by
  decide +kernel

theorem main_exp_noRet : Stmt.noRetList ((coreOf 1).body.take (pos% «main» "g_squares")) = true := by decide +kernel

/-- `main`'s statements before statement `n`, past its call of `exponent_tables`, at that call. -/
theorem main_call {n : ℕ} (h2 : pos% «main» "g_squares" < n) : (coreOf 1).body.take n =
    (coreOf 1).body.take (pos% «main» "g_squares") ++ .call fn_idx% «exponent_tables» [] [.n (val% «main» "g_squares")] ::
      ((coreOf 1).body.take n).drop (pos% «main» "g_squares" + 1) := by
  have h1 := main_exp
  generalize (coreOf 1).body = l at h1 ⊢
  have h : (l.take n)[pos% «main» "g_squares"]? = some (.call fn_idx% «exponent_tables» [] [.n (val% «main» "g_squares")]) := by
    rw [List.getElem?_take_of_lt h2, h1]
  have hl : pos% «main» "g_squares" < (l.take n).length := (List.getElem?_eq_some_iff.mp h).1
  conv_lhs => rw [← List.take_append_drop (pos% «main» "g_squares") (l.take n)]
  rw [List.take_take, Nat.min_eq_left h2.le, List.drop_eq_getElem_cons hl]
  congr 2
  exact (List.getElem?_eq_some_iff.mp h).2

theorem main_facts : (certOf 1).facts.env = [] ∧ (certOf 1).pre = [] ∧ (certOf 1).mem = [] ∧
    (certOf 1).sem = [] ∧ (certOf 1).nret = 0 ∧ (coreOf 1).params = [] ∧ (coreOf 1).id = fn_idx% «main» := by
  decide +kernel

theorem fnOf_1 : (fnOf 1).entryPc = mainEntry := by rfl

end
end LeanVM.Guest.End
