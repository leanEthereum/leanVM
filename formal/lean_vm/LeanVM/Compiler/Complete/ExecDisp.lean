/-
  LeanVM.Compiler.Complete.ExecDisp

  The jump tables at an instance in its run (`Env.tables`, by the checked back end's `tablesB`),
  and a chain of matches there tracked (`ts_chain_env`).
-/

module

public import LeanVM.Compiler.Complete.ExecCallTS

/-!
# The jump tables at an instance in its run

`Env.tables`: every jump table the function reads is within the slots, a fused dispatch's slots
its callees' entries. `ts_chain_env`: CtlStmt's chain clause, `ts_chain` with its stages' tables
so bounded.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW} {ck : List (Opcode → ℕ)}

/-- **A jump table a function reads is within the slots**, a dispatch's slots its callees'
entries (the checked back end's `tablesB`). -/
theorem Env.tables (hE : X.Env ck) {t : ℕ × List (Option String)} (ht : t ∈ tablesOf X.pf.fn.body) :
    t.1 + t.2.length ≤ X.W.slots.size ∧
      ∀ i f, t.2[i]? = some (some f) → X.W.slots[t.1 + i]? = some (.entry f) := by
  obtain ⟨p, a, hp, hWp, hW, hs, -⟩ := hE.comp
  obtain ⟨htf, -, hpa, -⟩ := fnOf_spec hE.fnOf
  have hb := List.all_eq_true.mp (compileChecked_slots hW X.W rfl X.tf htf X.pf hpa) t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  refine ⟨hb.1, fun i f hi => ?_⟩
  have hm : (some f, i) ∈ t.2.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
  simpa using hb.2 _ hm

/-- **A chain of `match`es at an instance in its run runs tracked**, given its arms' blocks: its
stages' tables are within the slots. -/
theorem ts_chain_env (hX : X.Ok) (hE : X.Env ck) (hH : HeadTrackedStmt) {kret khalt : Prop}
    {h : List LHint} {join x entry one sfp : Cell} {firsts : List ℕ} {stages : List (List (List PStmt))}
    (hm : ∀ t ∈ tablesOf [.chain h join x entry one sfp firsts stages], t ∈ tablesOf X.pf.fn.body)
    (hT : ∀ st ∈ stages, ∀ pa ∈ st, X.TL ck X.Fin kret khalt pa) :
    X.TS ck X.Fin kret khalt (.chain h join x entry one sfp firsts stages) :=
  ts_chain hX hH hT fun i hi => by
    have := (hE.tables (hm _ (by simpa [tablesOf] using tablesStages_get firsts stages i hi))).1
    simpa using this

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.IW.ts_chain_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.ts_chain_env
