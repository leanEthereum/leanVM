/-
  Guest.Functions.Tables.VerifyTablesComplete.Lift

  `verify_tables` as a flat function (`FlatFn`).
-/

module

public import Guest.Functions.Tables.FlatLift
public import Guest.Functions.Tables.VerifyTablesComplete.RcReads
public import Guest.Functions.Tables.VerifyTablesComplete.Kids
public import Guest.Functions.Tables.VerifyTablesComplete.Hon
public import Guest.Data.NameStrings

/-!
# `verify_tables`, placed

`vtFlat`: `verify_tables`' kernel facts as a flat function (`FlatFn`): its evaluation list
`vtEvL`, its range checks' reads `vtAux`, its callees `vtKidS`.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Kernel facts of the body -/

theorem vt_flat : vtPre.all Stmt.flat = true := by decide +kernel

theorem vt_addrs : vtPre.filterMap Main.Stmt.addrS = [] := by decide +kernel

theorem vt_not_loop : coreProgram.loop fn_idx% «verify_tables» = false := by decide +kernel

theorem vt_callOk : vtPre.all (callOk vtKidS) = true := by decide +kernel

theorem vt_noLoadIte : vtPre.all noLoadIte = true := by decide +kernel

/-- A load of the evaluation list is a statement of the body. -/
theorem vtEvL_load_mem {d p : V} {off : ℕ} (h : Stmt.atom (.load d p off) ∈ vtEvL) :
    Stmt.atom (.load d p off) ∈ vtPre := by
  obtain ⟨s, hs, hfs⟩ := List.mem_map.mp h
  have hs' : s = .atom (.load d p off) := by
    cases s with
    | atom a => cases a <;> simp_all [fixNe]
    | _ => simp_all [fixNe]
  subst hs'
  have key : ∀ ss : List Stmt, ss.all noLoadIte = true →
      Stmt.atom (.load d p off) ∈ flatIte ss → Stmt.atom (.load d p off) ∈ ss := by
    intro ss
    induction ss with
    | nil => simp [flatIte]
    | cons t ts ih =>
      intro hok hm
      simp only [List.all_cons, Bool.and_eq_true] at hok
      cases t with
      | ite c z n =>
        simp only [flatIte, List.mem_append] at hm
        rcases hm with (hm | hm) | hm
        · have := List.all_eq_true.mp hok.1 _ (List.mem_append_left _ hm)
          simp at this
        · have := List.all_eq_true.mp hok.1 _ (List.mem_append_right _ hm)
          simp at this
        · exact List.mem_cons_of_mem _ (ih hok.2 hm)
      | _ =>
        simp only [flatIte, List.mem_cons] at hm
        rcases hm with hm | hm
        · rw [hm]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hok.2 hm)
  exact key vtPre vt_noLoadIte hs

/-- **`verify_tables` as a flat function.** -/
noncomputable def vtFlat : FlatFn where
  name := fn_idx% «verify_tables»
  fn := vtFound.choose
  k := 21
  pre := vtPre
  rets := vtRets
  evL := vtEvL
  aux := vtAux
  kids := vtKidS
  hf := vtFound.choose_spec.1
  hloop := vt_not_loop
  hp := vtFound.choose_spec.2.1
  hb := vtFound.choose_spec.2.2
  hevL := rfl
  hchk := ⟨_, vt_chk⟩
  hdead := vt_dead
  haux := vt_aux
  hflat := vt_flat
  haddrs := vt_addrs
  hiteOk := vt_iteOk
  hcall := vt_callOk
  hpure := vt_kids_pure

/-- The layout of the caller's words and `verify_tables`' buffers at `fp`. -/
abbrev vtL (Lin : Layout) (sizes : List ℕ) (own : ℕ → List (List E)) (fs : FnId → ℕ) (fp : ℕ) :
    Layout :=
  flatL fn_idx% «verify_tables» Lin sizes own fs fp

end
end LeanVM.Guest.Functions.Tables
