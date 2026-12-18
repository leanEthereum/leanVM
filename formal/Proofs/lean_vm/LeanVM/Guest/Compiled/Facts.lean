/-
  LeanVM.Guest.Compiled.Facts

  The guest's world by function index: halting runs along a reach, function `j` of the bytecode as
  the back end lays it out, the back end's input by index, and its loop table.
-/

module

public import LeanVM.Core.Logic
public import LeanVM.Guest.Compiled.World
public import Mathlib.Data.List.GetD
import all LeanVM.Guest.Data.Functions
import LeanVM.Guest.CheckSound
import LeanVM.Guest.CoreIds
import LeanVM.Semantics.Lemmas

/-!
# The guest's world, by function index

Function `j` of the bytecode (`fnOf j`, `Data.functions`) is the back end's function of index `j`
(`FnId`): `__jump_tables` at `0`, then `coreOf j`, of index `j` (`coreOf_id`), for `1 ≤ j < nFns`.

* `safe_of_reach`, `safe_of_reach_back`: the run is deterministic, so a state reached from one
  where the run halts halts, and so does one that reaches it.
* `ent_eq`: given `GuestCompiles`, the back end's entry of function `j` is the entry pc of `fnOf j`:
  the back end lays out the jump tables' function and then its input's, in order, of indices
  `0, 1, …` (`layout_ids`).
* `guestTraced_getElem`, `mem_guestTraced`: entry `j - 1` of the back end's input is `coreOf j`
  with `infoOf j` (`tfOf j`, `tf_eq`).
* `registered_iff`: a function is a registered loop helper exactly when its name is a loop
  helper's and its loop entry (`TracedFn.loop`) says so.

The names live in `LeanVM.Guest`, beside `fnOf` and `coreOf`: `LeanVM.Compiler.infoOf` is the
placement's (`Compiler/Piece.lean`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled

@[expose] public section

/-- What the back end's input holds of function `j ≥ 1` besides its core function: its front end's
name, trace, return cells, loop entry and constant parameters. -/
noncomputable def infoOf (j : ℕ) :
    String × Array Event × Nat × (Bool × Option Nat) × List (Nat × E) :=
  GuestData.guestInfo.getD (j - 1) default

/-! ## Halting runs -/

section Run

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}

/-- **A state reached from one where the run halts halts.** -/
theorem safe_of_reach {k : ℕ} {s t : Registers K} (hs : Safe prog L k s) (hr : Reach prog L s t) :
    ∃ k', Safe prog L k' t := by
  obtain ⟨n, hn⟩ := hr
  unfold Safe at hs ⊢
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
    rw [run_add, hs] at hn
    simp [run_succ_of_eq rfl] at hn
  · obtain ⟨m, rfl⟩ : ∃ m, k = n + m := ⟨k - n, by omega⟩
    rw [run_add, hn] at hs
    exact ⟨m, hs⟩

/-- **A state that reaches one where the run halts halts.** -/
theorem safe_of_reach_back {k : ℕ} {s t : Registers K} (hr : Reach prog L s t) (hs : Safe prog L k t) :
    ∃ k', Safe prog L k' s := by
  obtain ⟨n, hn⟩ := hr
  refine ⟨n + k, ?_⟩
  unfold Safe at hs ⊢
  rw [run_add, hn]
  exact hs

end Run

/-! ## Function `j` -/

theorem functions_length : Data.functions.length = nFns := by decide +kernel

theorem coreProgram_length_succ : coreProgram.length + 1 = nFns := by
  rw [coreProgram_length]; rfl

theorem fnOf_mem {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [Check.nth_eq (functions_length ▸ h)]
  exact List.getElem_mem _

theorem coreOf_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    coreOf j = coreProgram[j - 1]'(by have := coreProgram_length_succ; omega) := by
  unfold coreOf
  exact Check.nth_eq _

/-- **Function `j`'s index is `j`.** -/
theorem coreOf_id {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : (coreOf j).id = j := by
  have hl : j - 1 < coreProgram.length := by have := coreProgram_length_succ; omega
  rw [coreOf_eq h1 h2, coreProgram_getElem_id hl]
  omega

theorem coreOf_find {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    coreProgram.find? (coreOf j).id = some (coreOf j) := by
  rw [coreOf_eq h1 h2]
  exact coreProgram_find_getElem _

/-- Two functions of one index are one. -/
theorem coreOf_id_inj {j j' : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) (h1' : 1 ≤ j') (h2' : j' < nFns)
    (h : (coreOf j).id = (coreOf j').id) : j = j' := by
  rw [← coreOf_id h1 h2, ← coreOf_id h1' h2', h]

theorem coreOf_one : coreOf 1 = Data.core0 := rfl

theorem core0_main : Data.core0.id = 1 ∧ Data.core0.params = [] := by decide +kernel

/-- No function but `main` has index `1`. -/
theorem id_ne_main {j : ℕ} (h2 : 2 ≤ j) (hj : j < nFns) : (coreOf j).id ≠ 1 := by
  rw [coreOf_id (by omega) hj]
  omega

/-! ## The back end's input -/

theorem zip_map_getElem {α β γ : Type} (F : α × β → γ) (l : List α) (m : List β) {i : ℕ}
    (h1 : i < l.length) (h2 : i < m.length) (h : i < ((l.zip m).map F).length) :
    ((l.zip m).map F)[i] = F (l[i], m[i]) := by
  simp

theorem zip_map_length {α β γ : Type} (F : α × β → γ) (l : List α) (m : List β)
    (h : l.length = m.length) : ((l.zip m).map F).length = l.length := by
  simp [h]

theorem guestTraced_length : guestTraced.length = coreProgram.length := by
  unfold guestTraced
  exact zip_map_length _ _ _ (by rw [coreProgram_length, GuestData.guestInfo_length])

/-- Function `j` as the back end's input holds it. -/
noncomputable abbrev tfOf (j : ℕ) : TracedFn :=
  ⟨coreOf j, (infoOf j).2.1, (infoOf j).2.2.1, (infoOf j).2.2.2.1, (infoOf j).2.2.2.2, (infoOf j).1⟩

/-- **Entry `j - 1` of the back end's input** is `coreOf j` with `infoOf j`. -/
theorem guestTraced_getElem {i : ℕ} (hi : i < guestTraced.length) : guestTraced[i] = tfOf (i + 1) := by
  have hc : i < coreProgram.length := by rw [← guestTraced_length]; exact hi
  have hg : i < GuestData.guestInfo.length := by
    rw [GuestData.guestInfo_length]; rw [coreProgram_length] at hc; exact hc
  have e1 : coreOf (i + 1) = coreProgram[i]'hc := by
    rw [coreOf_eq (by omega) (by have := coreProgram_length_succ; omega)]
    simp only [Nat.add_sub_cancel]
  have e2 : infoOf (i + 1) = GuestData.guestInfo[i]'hg := by
    unfold infoOf
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hg]
  rw [tfOf, e1, e2]
  unfold guestTraced at hi ⊢
  exact zip_map_getElem _ _ _ hc hg hi

/-- **A function of the back end's input** is `tfOf j`, `1 ≤ j < nFns`. -/
theorem mem_guestTraced {tf : TracedFn} (h : tf ∈ guestTraced) :
    ∃ j, 1 ≤ j ∧ j < nFns ∧ tf = tfOf j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨i + 1, by omega, ?_, guestTraced_getElem hi⟩
  have := coreProgram_length_succ
  rw [guestTraced_length] at hi
  omega

theorem getElem_mem_guestTraced {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : tfOf j ∈ guestTraced := by
  have hi : j - 1 < guestTraced.length := by
    rw [guestTraced_length]; have := coreProgram_length_succ; omega
  have := guestTraced_getElem hi
  rw [show j - 1 + 1 = j by omega] at this
  exact this ▸ List.getElem_mem hi

/-- The back end's input has `coreProgram`'s indices. -/
theorem guestTraced_ids : guestTraced.map (·.core.id) = coreProgram.map (·.id) := by
  rw [← guestTraced_core, List.map_map]
  rfl

/-- The guest's function indices are distinct. -/
theorem guestTraced_nodup : (guestTraced.map (·.core.id)).Nodup := by
  rw [guestTraced_ids]
  exact coreProgram_ids_nodup

theorem tf_eq {tf : TracedFn} (htf : tf ∈ guestTraced) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns)
    (hn : tf.core.id = j) : tf = tfOf j :=
  eq_of_name guestTraced_nodup htf (getElem_mem_guestTraced h1 h2) (hn.trans (coreOf_id h1 h2).symm)

/-! ## The loop table -/

theorem loopTable_fold_other {g : FnId} :
    ∀ (l : List TracedFn) (t : Loops), (∀ x ∈ l, x.core.id ≠ g) →
      (l.foldl (fun table tf => if isLoopName tf.name then
        table.insert tf.core.id ⟨tf.loop.1, tf.loop.2, tf.consts⟩ else table) t)[g]? = t[g]?
  | [], _, _ => rfl
  | x :: l, t, h => by
      rw [List.foldl_cons, loopTable_fold_other l _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
      split
      · rw [KMap.getElem?_insert, ite_eq_right (Ne.symm (h x List.mem_cons_self))]
      · rfl

/-- **A function's entry in the loop table**: it is a loop helper's name, with its loop entry
(`TracedFn.loop`) and its constant parameters. -/
theorem loopTable_get {p : List TracedFn} (hnd : (p.map (·.core.id)).Nodup) {tf : TracedFn}
    (htf : tf ∈ p) :
    (loopTable p)[tf.core.id]? =
      if isLoopName tf.name then some ⟨tf.loop.1, tf.loop.2, tf.consts⟩ else none := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem htf
  have hnd' := hnd
  simp only [List.map_append, List.map_cons] at hnd'
  have hs : ∀ x ∈ s, x.core.id ≠ tf.core.id := fun x hx he =>
    (List.nodup_append.mp hnd').2.2 _ (List.mem_map_of_mem hx) _ List.mem_cons_self he
  have ht : ∀ x ∈ t, x.core.id ≠ tf.core.id := fun x hx he =>
    (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1 (he ▸ List.mem_map_of_mem hx)
  unfold loopTable
  rw [List.foldl_append, List.foldl_cons, loopTable_fold_other t _ ht]
  split
  · rw [KMap.getElem?_insert, ite_eq_left rfl]
  · rw [loopTable_fold_other s _ hs]
    rfl

/-- **A registered loop helper** is one whose name is a loop helper's and whose loop entry
(`TracedFn.loop`) says its frames are reserved in one run. -/
theorem registered_iff {p : List TracedFn} (hnd : (p.map (·.core.id)).Nodup) {tf : TracedFn}
    (htf : tf ∈ p) :
    ((loopTable p)[tf.core.id]?).any (·.registered) = (isLoopName tf.name && tf.loop.1) := by
  rw [loopTable_get hnd htf]
  split <;> simp [*]

/-! ## Entries -/

theorem rangesFrom_getElem? : ∀ (fs : List Lowered) (pc i : ℕ) (hi : i < fs.length),
    (rangesFrom fs pc)[i]? = some (fs[i].id, pc + totalSize (fs.take i), fs[i].code.size)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | f :: fs, pc, 0, _ => by simp [rangesFrom, totalSize]
  | f :: fs, pc, i + 1, hi => by
      rw [rangesFrom, List.getElem?_cons_succ,
        rangesFrom_getElem? fs (pc + f.code.size) i (by simpa using hi)]
      simp [totalSize, Nat.add_assoc]

theorem rangesFrom_length : ∀ (fs : List Lowered) (pc : ℕ), (rangesFrom fs pc).length = fs.length
  | [], _ => rfl
  | f :: fs, pc => by simp [rangesFrom, rangesFrom_length fs]

/-- With no jump table slot, the functions are laid out as they are. -/
theorem withTables_empty (fns : List Lowered) {slots : Array KVal} (hs : slots.isEmpty = true) :
    (withTables fns slots).1 = fns := by
  cases fns <;> simp [withTables, hs]

/-- With jump table slots, the jump tables' function, of index `0`, is laid out first. -/
theorem withTables_ids {fns : List Lowered} {slots : Array KVal} (hne : fns ≠ [])
    (hs : slots.isEmpty = false) :
    (withTables fns slots).1.map (·.id) = 0 :: fns.map (·.id) := by
  cases fns with
  | nil => exact absurd rfl hne
  | cons m rest => simp [withTables, hs]

variable {κ : ℕ} {fns : List Lowered} {slots : Array KVal} {L : MemoryImage κ}
  {U : FnId → List E → Prop}

/-- The back end's output has the guest's indices. -/
theorem fns_ids (h : GuestCompiles fns slots) : fns.map (·.id) = coreProgram.map (·.id) := by
  have := (World.names (guestWorld_compiled (κ := 0) (L := fun _ => 0) (U := fun _ _ => True) h)).1
  rw [← guestTraced_ids]
  exact this

/-- The assembled program's functions are the bytecode's. -/
theorem functions_ranges (h : GuestCompiles fns slots) :
    Data.functions = (rangesFrom (withTables fns slots).1 0).map (Compiler.assemble fns slots).fnOf := by
  rw [← h.2.1, toFunctions_eq, assemble_def, assembleAt_fns]

/-- **The functions the back end lays out have the indices `0, …, nFns - 1`**, in order. -/
theorem layout_ids (h : GuestCompiles fns slots) :
    (withTables fns slots).1.map (·.id) = List.range nFns := by
  have hlen : (withTables fns slots).1.length = nFns := by
    have := congrArg List.length (functions_ranges h)
    rw [List.length_map, rangesFrom_length, functions_length] at this
    exact this.symm
  have hf := fns_ids h
  have hfl : fns.length + 1 = nFns := by
    have := congrArg List.length hf
    simp only [List.length_map] at this
    rw [this]
    exact coreProgram_length_succ
  cases hs : slots.isEmpty
  · have hne : fns ≠ [] := by
      rintro rfl
      simp [nFns] at hfl
    rw [withTables_ids hne hs, hf, coreProgram_ids, List.range_eq_range', ← coreProgram_length_succ,
      coreProgram_length]
    conv_rhs => rw [List.range'_succ]
  · rw [withTables_empty fns hs] at hlen
    omega

/-- **The back end's entry of function `j` is `fnOf j`'s entry pc**, `j < nFns`. -/
theorem ent_fnOf (h : GuestCompiles fns slots) {j : ℕ} (hj : j < nFns) :
    (guestWorld fns slots L U).ent j = (fnOf j).entryPc := by
  have hW := guestWorld_compiled (L := L) (U := U) h
  have hnd := World.nodup hW
  have hids := layout_ids h
  have hfun := functions_ranges h
  simp only [guestWorld] at hnd
  generalize hwt : (withTables fns slots).1 = wt at hnd hids hfun
  have hlen : j < wt.length := by
    have := congrArg List.length hids
    rw [List.length_map, List.length_range] at this
    omega
  have hid : wt[j].id = j := by
    have := congrArg (·[j]?) hids
    simpa [List.getElem?_eq_getElem hlen, hj] using this
  have hf : fnOf j = (Compiler.assemble fns slots).fnOf
      (wt[j].id, 0 + totalSize (wt.take j), wt[j].code.size) := by
    unfold fnOf
    rw [Check.nth_eq (functions_length ▸ hj)]
    simp only [hfun, List.getElem_map]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (rangesFrom_getElem? wt 0 j hlen))
  have hsplit : wt = wt.take j ++ wt[j] :: wt.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have he := layout_entry (withTables fns slots).2 hnd hsplit
  rw [hid] at he
  rw [hf]
  show (layoutOf fns slots).entry.getD j 0 = 0 + totalSize (wt.take j)
  rw [KMap.getD_eq_getD_getElem?, layoutOf, hwt, he, Nat.zero_add]
  rfl

/-- **The back end's entry of `coreOf j` is `fnOf j`'s entry pc**, `1 ≤ j < nFns`. -/
theorem ent_eq (h : GuestCompiles fns slots) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    (guestWorld fns slots L U).ent (coreOf j).id = (fnOf j).entryPc := by
  rw [coreOf_id h1 h2]
  exact ent_fnOf h h2

end
end LeanVM.Guest
