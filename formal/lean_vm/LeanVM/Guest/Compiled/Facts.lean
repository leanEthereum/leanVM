/-
  LeanVM.Guest.Compiled.Facts

  The guest's world by function index: function `j` of the bytecode as the back end lays it out,
  the back end's input by index, and its loop table.
-/

module

public import LeanVM.Core.Logic
public import LeanVM.Guest.CoreIds
public import LeanVM.Guest.Compiled.World
public import Mathlib.Data.List.GetD
import all LeanVM.Guest.Data.Functions

/-!
# The guest's world, by function index

Function `j ≥ 1` of the bytecode is `coreProgram`'s function of index `j` (`coreOf_id`), so the
back end's tables, keyed by `FnId`, read it at `j`:

* `ent_eq`: given `GuestCompiles`, the back end's entry of function `j` is the entry pc of
  `fnOf j` (`Data.functions`);
* `guestTraced_getElem`, `mem_guestTraced`: entry `j - 1` of the back end's input is `coreOf j`
  with `infoOf j` (`tfOf j`, `tf_eq`);
* `registered_iff`: a function is a registered loop helper exactly when it is a loop helper and its
  loop entry (`TracedFn.loop`) says so.

The names live in `LeanVM.Guest`, beside `fnOf` and `coreOf`: `LeanVM.Compiler.infoOf` is the
placement's (`Compiler/Piece.lean`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled

@[expose] public section

/-- What the back end's input holds of function `j ≥ 1` besides its core function. -/
noncomputable def infoOf (j : ℕ) : String × Array Event × Nat × (Bool × Option Nat) × List (Nat × E) :=
  GuestData.guestInfo.getD (j - 1) default

/-- Function `j` as the back end's input holds it. -/
noncomputable abbrev tfOf (j : ℕ) : TracedFn :=
  ⟨coreOf j, (infoOf j).1, (infoOf j).2.1, (infoOf j).2.2.1, (infoOf j).2.2.2.1, (infoOf j).2.2.2.2⟩

/-! ## Function `j` -/

theorem functions_length : Data.functions.length = nFns := by decide +kernel

theorem coreProgram_length_succ : coreProgram.length + 1 = nFns := by
  rw [coreProgram_length]; rfl

theorem fnOf_mem {j : ℕ} (h : j < nFns) : fnOf j ∈ Data.functions := by
  unfold fnOf
  rw [nth_eq (functions_length ▸ h)]
  exact List.getElem_mem _

theorem coreOf_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    coreOf j = coreProgram[j - 1]'(by have := coreProgram_length_succ; omega) := by
  unfold coreOf
  exact nth_eq _

/-- **Function `j` has the index `j`.** -/
theorem coreOf_id {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : (coreOf j).id = j := by
  rw [coreOf_eq h1 h2, coreProgram_getElem_id]
  omega

theorem coreOf_find {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) : coreProgram.find? j = some (coreOf j) := by
  have := coreProgram_find_getElem (j := j - 1) (by have := coreProgram_length_succ; omega)
  rwa [coreProgram_getElem_id, Nat.sub_add_cancel h1, ← coreOf_eq h1 h2] at this

theorem coreOf_one : coreOf 1 = Data.core0 := rfl

theorem core0_main : Data.core0.id = 1 ∧ Data.core0.params = [] := by decide +kernel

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

/-- **Entry `j - 1` of the back end's input** is `coreOf j` with `infoOf j`. -/
theorem guestTraced_getElem {i : ℕ} (hi : i < guestTraced.length) :
    guestTraced[i] = tfOf (i + 1) := by
  have hc : i < coreProgram.length := by rw [← guestTraced_length]; exact hi
  have hg : i < GuestData.guestInfo.length := by
    rw [GuestData.guestInfo_length]; rw [coreProgram_length] at hc; exact hc
  have e1 : coreOf (i + 1) = coreProgram[i]'hc := by
    rw [coreOf_eq (by omega) (by have := coreProgram_length_succ; omega)]
    simp only [Nat.add_sub_cancel]
  have e2 : infoOf (i + 1) = GuestData.guestInfo[i]'hg := by
    unfold infoOf
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hg]
  unfold tfOf
  rw [e1, e2]
  unfold guestTraced at hi ⊢
  exact zip_map_getElem _ _ _ hc hg hi

/-- **A function of the back end's input** is `coreOf j` with `infoOf j`, `1 ≤ j < nFns`. -/
theorem mem_guestTraced {tf : TracedFn} (h : tf ∈ guestTraced) :
    ∃ j, 1 ≤ j ∧ j < nFns ∧
      tf = tfOf j := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  refine ⟨i + 1, by omega, ?_, guestTraced_getElem hi⟩
  have := coreProgram_length_succ
  rw [guestTraced_length] at hi
  omega

theorem getElem_mem_guestTraced {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    tfOf j ∈ guestTraced := by
  have hi : j - 1 < guestTraced.length := by
    rw [guestTraced_length]; have := coreProgram_length_succ; omega
  have := guestTraced_getElem hi
  rw [show j - 1 + 1 = j by omega] at this
  exact this ▸ List.getElem_mem hi

/-! ## The loop table -/

/-- **A registered loop helper** is a loop helper whose loop entry (`TracedFn.loop`) says its frames
are reserved in one run. -/
theorem registered_iff {p : List TracedFn} (hnd : (p.map (·.core.id)).Nodup) {tf : TracedFn}
    (htf : tf ∈ p) :
    ((loopTable p)[tf.core.id]?).any (·.registered) = (tf.core.loop && tf.loop.1) := by
  rw [loopTable_get hnd, find?_of_nodup (fun x : TracedFn => x.core.id) p tf hnd htf, Option.bind_some]
  cases h : tf.core.loop <;> simp

/-! ## Entries -/

theorem rangesFrom_getElem? : ∀ (fs : List Lowered) (pc i : ℕ) (hi : i < fs.length),
    (rangesFrom fs pc)[i]? = some (fs[i].name, pc + totalSize (fs.take i), fs[i].code.size)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | f :: fs, pc, 0, _ => by simp [rangesFrom, totalSize]
  | f :: fs, pc, i + 1, hi => by
      rw [rangesFrom, List.getElem?_cons_succ,
        rangesFrom_getElem? fs (pc + f.code.size) i (by simpa using hi)]
      simp [totalSize, Nat.add_assoc]

theorem rangesFrom_length : ∀ (fs : List Lowered) (pc : ℕ), (rangesFrom fs pc).length = fs.length
  | [], _ => rfl
  | f :: fs, pc => by simp [rangesFrom, rangesFrom_length fs]

variable {κ : ℕ} {fns : List Lowered} {slots : Array KVal} {L : MemoryImage κ}
  {U : FnId → List E → Prop}

/-- The back end's input has `coreProgram`'s indices. -/
theorem guestTraced_ids : guestTraced.map (·.core.id) = List.range' 1 core_count% := by
  rw [← coreProgram_ids, ← guestTraced_core, List.map_map]
  rfl

/-- The guest's functions have distinct indices. -/
theorem guestTraced_nodup : (guestTraced.map (·.core.id)).Nodup := by
  rw [guestTraced_ids]
  exact List.nodup_range' (s := 1) (n := core_count%) (step := 1) (by decide)

/-- The bytecode's functions, `__jump_tables` first, have the indices `0, 1, …`. -/
theorem withTables_ids (h : GuestCompiles fns slots) :
    (withTables fns slots).1.map (·.id) = List.range nFns := by
  have hn : fns.map (·.id) = List.range' 1 core_count% := by
    have := (World.names (guestWorld_compiled (L := (fun _ => 0 : MemoryImage 0)) (U := fun _ _ => True) h)).1
    rw [guestWorld_p, guestTraced_ids] at this
    exact this
  have hlen : (withTables fns slots).1.length = nFns := by
    have := congrArg List.length h.2.1
    rw [toFunctions_eq, List.length_map, assemble_def, assembleAt_fns, rangesFrom_length,
      functions_length] at this
    exact this
  have hc : nFns = core_count% + 1 := by rw [← coreProgram_length_succ, coreProgram_length]
  have hl := congrArg List.length hn
  rw [List.length_map, List.length_range'] at hl
  rw [hc, List.range_eq_range', List.range'_succ]
  cases fns with
  | nil => simp only [List.length_nil] at hl; rw [← hl] at hc; simp [withTables] at hlen; omega
  | cons m rest =>
    simp only [withTables] at hlen ⊢
    split at hlen
    · rename_i he
      simp only [List.length_cons] at hlen hl
      omega
    · rename_i he
      simp only [he, Bool.false_eq_true, ite_false, List.map_cons] at hn ⊢
      rw [hn]

/-- **The back end's entry of function `j` is `fnOf j`'s entry pc.** -/
theorem ent_eq (h : GuestCompiles fns slots) {j : ℕ} (hj : j < nFns) :
    (guestWorld fns slots L U).ent j = (fnOf j).entryPc := by
  have hW := guestWorld_compiled (L := L) (U := U) h
  have hnd : ((withTables fns slots).1.map (·.id)).Nodup := World.nodup hW
  have hids := withTables_ids h
  generalize hwt : (withTables fns slots).1 = wt at hnd hids
  have hr : (Compiler.assemble fns slots).fns.toList = rangesFrom wt 0 := by
    rw [← hwt, assemble_def, assembleAt_fns]
  have hfun : Data.functions = (rangesFrom wt 0).map (Compiler.assemble fns slots).fnOf := by
    rw [← h.2.1, toFunctions_eq, hr]
  have hlen : j < wt.length := by
    have := congrArg List.length hids
    rw [List.length_map, List.length_range] at this
    omega
  have hid : wt[j].id = j := by
    have := congrArg (·[j]?) hids
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_range hj,
      Option.map_some, Option.some.injEq] at this
    exact this
  have hf : fnOf j = (Compiler.assemble fns slots).fnOf
      (wt[j].name, 0 + totalSize (wt.take j), wt[j].code.size) := by
    unfold fnOf
    rw [nth_eq (functions_length ▸ hj)]
    simp only [hfun, List.getElem_map]
    congr 1
    exact Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (rangesFrom_getElem? wt 0 j hlen))
  have hsplit : wt = wt.take j ++ wt[j] :: wt.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hlen, List.take_append_drop]
  have he := layout_entry (withTables fns slots).2 hnd hsplit
  rw [hf, hid] at *
  show (layoutOf fns slots).entry.getD j 0 = 0 + totalSize (wt.take j)
  rw [KMap.getD_eq_getD_getElem?, layoutOf, hwt, he, Nat.zero_add]
  rfl

/-! ## The functions of the back end's input -/

theorem tf_eq {tf : TracedFn} (htf : tf ∈ guestTraced) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns)
    (hn : tf.core.id = j) : tf = tfOf j :=
  eq_of_name guestTraced_nodup htf (getElem_mem_guestTraced h1 h2) (hn.trans (coreOf_id h1 h2).symm)

end
end LeanVM.Guest
