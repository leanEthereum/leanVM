module

public import ProverAsm.Model.End.Keccak
public import ProverAsm.Model.Execute.Count

/-!
# The run's Keccak lanes, one per `KECCAK` row

`KeccakBuildEnds.size`: the lanes `execute_with` returns (`blocksOf`), one per `KECCAK` step of
the run, are as many as the specification's `KECCAK` table has rows.

* `rows_keccak_of_witness`: the specification's `KECCAK` row count is the count of `KECCAK` steps
  in its replay of the trace (`runSteps`, `rowsOf`, `opCount`);
* `lanes_length_of`: the lanes are as many, from the executor's count of the lanes it pushes
  (`ExecOrch.segExecutesAs_ok`, through the segments from `Execute.executeOnce_keccaks`:
  `execKeccaks`, the `KECCAK` steps of the statement's loop) and
  the replay's count against the loop's (`ReplayKeccaks`, proved in `Proofs/lean_vm`);
* `keccakBuildEnds_of`: `KeccakBuildEnds` from lane A's part (`KeccakBuildA`) and the count.
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch

@[expose] public section

/-! ## The specification's `KECCAK` rows -/

theorem size_stepRows_tabs (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (acc : Rows) (st : Step) : (stepRows memIdx img acc st).tabs.size = acc.tabs.size := by
  obtain ⟨tabs, mem, bc⟩ := acc
  simp [stepRows]

theorem size_getD_stepRows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (acc : Rows) (st : Step) {i : Nat} (hi : i < acc.tabs.size) :
    ((stepRows memIdx img acc st).tabs.getD i #[]).size =
      (acc.tabs.getD i #[]).size + if opTableIdx st.ins.opcode = i then 1 else 0 := by
  obtain ⟨tabs, mem, bc⟩ := acc
  simp only at hi
  simp only [stepRows, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    Array.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  split <;> simp

theorem size_getD_foldl_stepRows (memIdx : Std.HashMap UInt64 Nat) {κ : Nat}
    (img : MemoryImage κ) {i : Nat} :
    ∀ (L : List Step) (acc : Rows), i < acc.tabs.size →
      ((L.foldl (stepRows memIdx img) acc).tabs.getD i #[]).size =
        (acc.tabs.getD i #[]).size + L.countP fun st ↦ opTableIdx st.ins.opcode = i
  | [], _, _ => by simp
  | st :: L, acc, hi => by
    rw [List.foldl_cons, size_getD_foldl_stepRows memIdx img L _
      (by rw [size_stepRows_tabs]; exact hi), size_getD_stepRows memIdx img acc st hi,
      List.countP_cons]
    split <;> simp_all; omega

theorem opTableIdx_eq_five (op : Opcode) : opTableIdx op = 5 ↔ op = .keccak := by
  cases op <;> decide

/-- **The specification's `KECCAK` rows are its replay's `KECCAK` steps.** -/
theorem rows_keccak_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    (h : witness? prog input t = some W) :
    ∃ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps ∧
      W.rows.getD opKeccak 0 = opCount steps .keccak := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i steps hs
      split at h
      · obtain ⟨layout, -, rfl⟩ := Option.map_eq_some_iff.1 h
        refine ⟨steps, hs, ?_⟩
        show (List.map (·.size) (rowsOf _ t.memory prog.logSize steps).tabs.toList).getD 5 0 = _
        have hsz : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.size = 6 := by
          unfold rowsOf
          rw [← Array.foldl_toList]
          generalize steps.toList = L
          have : ∀ (L : List Step) (acc : Rows), acc.tabs.size = 6 →
              (L.foldl (stepRows (powIndex t.logMemorySize) t.memory) acc).tabs.size = 6 := by
            intro L
            induction L with
            | nil => exact fun _ h ↦ h
            | cons st L ih => exact fun acc h ↦ ih _ (by rw [size_stepRows_tabs]; exact h)
          exact this L _ (by simp)
        have hget : ((rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.getD 5
            #[]).size = opCount steps .keccak := by
          rw [rowsOf, ← Array.foldl_toList, size_getD_foldl_stepRows _ _ _ _ (by simp), opCount,
            ← Array.countP_toList]
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
          simp only [show 5 < 6 by decide, ite_true, Option.getD_some, Array.size_empty, zero_add]
          exact List.countP_congr fun st _ ↦ by simp [opTableIdx_eq_five]
        rw [← hget, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsz]; decide),
          Option.map_some, Option.getD_some, Option.getD_some]
      · cases h
    · cases h
  · cases h

/-! ## The open work -/

/-- **The replay's `KECCAK` steps are the statement's loop's** (proved in `Proofs/lean_vm` as
`LeanVM.Prover.opCount_keccak_eq_execKeccaks`, `LeanVM/Prover/ReplayFacts.lean`, branch
`prover-fv/b-replay-facts`, on a copy of `execKeccaks`; owner: the integration, which has
`lean_prover_asm` reach it): on the execution `t` that `Exec.execute prog input adv` gives, the
specification's replay of `t` has `execKeccaks prog input adv` `KECCAK` steps. -/
def ReplayKeccaks (prog : LeanIsaProgram) (input : PublicInput) (adv : Exec.Advice)
    (t : LeanVM.Semantics.Execution prog) : Prop :=
  ∀ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps →
    opCount steps .keccak = Execute.execKeccaks prog input adv

/-- **`cpu::build`'s Keccak data, lane A's part** (owner: lane A, `cpu::build`): `KeccakBuildEnds`
but the lanes' count. -/
structure KeccakBuildA {T : Types} (C : Callees T) (w : Orch.Witness T) (blocks : Blocks)
    (W : LeanVM.Prover.Witness) (steps : Nat) : Prop where
  steps_eq : steps = W.rows.getD opKeccak 0
  reduction : w.keccakReduction = ⟨shape steps, steps⟩
  column : qKeccakOf w = (Blocks.place C blocks steps).1
  qKeccak : qKeccakOf w = W.cols.getD qkeccak #[]

/-! ## The lanes -/

variable {Program Trace Block KeccakWitness : Type}

/-- **The run's lanes are as many as the `KECCAK` rows**: on a valid input whose `execute_with` is
the run with segments, under the merge's claim, the lanes it returns, one per `KECCAK` step, are as
many as the specification's `KECCAK` table has rows. -/
theorem lanes_length_of (C : Callees (ExecTypes Program Trace Block KeccakWitness))
    {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G] [Segments.SharedGPowTable G]
    {prog : LeanIsaProgram} {input : PublicInput} (hlog : prog.logSize < 30) {adv : Exec.Advice}
    {Cx : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok Cx) {names : Array String}
    {plan : Execute.Plan} (hP : Execute.PlanRel names plan Cx)
    (hstr : Execute.StreamRel names Cx plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {hints : List (String × List (List E))} (hw : (hints.map (·.1)).Nodup) {program : Program}
    {t : LeanVM.Semantics.Execution prog} {W : LeanVM.Prover.Witness}
    {segThreads : Nat}
    (hD : Segments.DispatchSoundRel names Cx plan (Segments.segMachine (T := G) plan) segThreads)
    (hex : SegExecutesAs C G plan segThreads program hints (input.word0, input.word1))
    (he : Exec.execute prog input adv = .ok t) (hW : witness? prog input t = some W)
    (hkec : ReplayKeccaks prog input adv t) :
    (C.executeWith program hints (input.word0, input.word1)).2.lanes.length =
      W.rows.getD opKeccak 0 := by
  obtain ⟨x, tr, htr, -, -, -, -, hk⟩ := segExecutesAs_ok C hlog hC hP hstr hmf hw hD hex he
  obtain ⟨steps, hs, hr⟩ := rows_keccak_of_witness hW
  rw [htr, hr, hkec steps hs, ← hk]
  simp [blocksOf]

/-- **`cpu::build`'s Keccak data**, from lane A's part and the lanes' count. -/
theorem keccakBuildEnds_of {T : Types} {C : Callees T} {w : Orch.Witness T} {blocks : Blocks}
    {W : LeanVM.Prover.Witness} {steps : Nat} (h : KeccakBuildA C w blocks W steps)
    (hsize : blocks.lanes.length = W.rows.getD opKeccak 0) : KeccakBuildEnds C w blocks W steps :=
  ⟨h.steps_eq, h.steps_eq ▸ hsize, h.reduction, h.column, h.qKeccak⟩

end

end ProverAsm.Model.End
