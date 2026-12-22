/-
  LeanVM.Guest.Compiled.Cpl.RunW0

  The guest's world `W0` is a `Budget.GuestWorld` at its own cells, and its cost of each function is
  the deployed count of its path: so the guest's honest core run has the executor's run hypotheses
  at `W0`, and its budget is the deployed count.
-/

module

public import LeanVM.Guest.Budget.RunHyps
public import LeanVM.Guest.Compiled.Cpl.Whole
public import LeanVM.Guest.Compiled.Cpl.Tables
import LeanVM.Guest.CoreIds

/-!
# The guest's world

From what is checked of every entry (`factsG`, `run_placed`):

* `cellB_eq`: the cell of a value of function `i` is its place in the placed function `placedG i`;
* `runsFitW0`, `runsConsecW0`, `runsInjW0`: every frame run's cells fit its frame, consecutively (the
  cells `checkC` finds, `run_placed`), one value a cell (`ConventionCells.runsFun`), at `W0.cellB`: `deployedRunsW0`;
* `W0_agree`: `W0`'s layout agrees with the deployed frame sizes `Deployed.fs`, tail keys included
  (`Complete.fsB_tailKey`, `Deployed.fs_tailKey`), so `guest_world : GuestWorld W0 W0.cellB`;
* `fnCost_eq`: with `main_loop2`'s arms counted apart (`keyedG`), each function costs the deployed
  count of its path (`Deployed.pathCountN`), the per-function test's `pmax` and `arms`.

So `guest_run_hyps_W0` (`Budget.guest_run_hyps`), `progCost_reT_W0` and `steps_le_maxSteps_W0`.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Memory LeanVM.Core.Memory
open LeanVM.Guest.Deployed (fsN tailN)
open LeanVM.Node
open LeanVM.Guest.End (bytecode work hdrOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Budget (GuestWorld deployedBudget)

@[expose] public section

set_option linter.concreteInstances false

/-! ## The cost of a list of statements -/

/-- `main_loop2`, whose arms are counted apart (`Deployed.Data.armFn`). -/
def keyedG (f : FnId) : Bool := f == Deployed.Data.armFn

mutual
theorem cost1_eq (acs : List (ℕ × List (List ℕ))) (σ : Val) :
    ∀ s : Stmt, Complete.cost1 acs σ s = Deployed.cost1 acs σ s
  | .atom _ => rfl
  | .ite _ z n => by rw [Complete.cost1, Deployed.cost1, armsCost_eq acs σ z, armsCost_eq acs σ n]
  | .match_ x arms => by rw [Complete.cost1, Deployed.cost1, costArms_eq acs σ x _ 0 arms]
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem armsCost_eq (acs : List (ℕ × List (List ℕ))) (σ : Val) :
    ∀ ss : List Stmt, Complete.armsCost acs σ ss = Deployed.costW acs σ ss
  | [] => rfl
  | s :: ss => by rw [Complete.armsCost, Deployed.costW, cost1_eq acs σ s, armsCost_eq acs σ ss]

theorem costArms_eq (acs : List (ℕ × List (List ℕ))) (σ : Val) (x : V)
    (key : Option (List (List ℕ))) : ∀ (k : ℕ) (arms : List (List Stmt)),
      Complete.costArms acs σ x key k arms = Deployed.costArms acs σ x key k arms
  | _, [] => rfl
  | k, a :: as => by
    rw [Complete.costArms, Deployed.costArms, armsCost_eq acs σ a, costArms_eq acs σ x key (k + 1) as]
    by_cases hx : σ x = ofK (addressOfIndex k)
    · simp only [hx, ↓reduceIte]
      congr 1
    · simp only [hx, ↓reduceIte]
end

theorem getD_ofCnt (c : Opcode → ℕ) (op : Opcode) :
    (Complete.ofCnt c).getD (Complete.opIx op) 0 = c op := by
  cases op <;> rfl

/-- `keyedG` asks exactly entry `Deployed.Data.armFn - 1`'s arms counted apart. -/
theorem keyedG_eq {i : ℕ} (hi : i < coreProgram.length) : keyedG coreProgram[i].id = keyedOf i := by
  unfold keyedG keyedOf
  rw [coreProgram_getElem_id hi]

/-! ## The atoms of a body -/

mutual
theorem atomsOfS_eq : ∀ s : Stmt, atomsOfS s = Lift.stmtAtoms s
  | .atom _ => rfl
  | .ite _ z n => by rw [atomsOfS, Lift.stmtAtoms, atomsOfL_eq z, atomsOfL_eq n]
  | .match_ _ arms => by rw [atomsOfS, Lift.stmtAtoms, atomsOfA_eq arms]
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

theorem atomsOfL_eq : ∀ ss : List Stmt, atomsOfL ss = Lift.blockAtoms ss
  | [] => rfl
  | s :: ss => by rw [atomsOfL, Lift.blockAtoms, atomsOfS_eq s, atomsOfL_eq ss]

theorem atomsOfA_eq : ∀ as : List (List Stmt), atomsOfA as = Lift.armsAtoms as
  | [] => rfl
  | a :: as => by rw [atomsOfA, Lift.armsAtoms, atomsOfL_eq a, atomsOfA_eq as]
end

/-! ## The world -/

variable [GuestChecks]

omit [GuestChecks] in
theorem W0_core : W0.core = coreProgram := guestWorld_core

omit [GuestChecks] in
/-- Entry `i` of the back end's input is a function of `W0`, its core core function `i`. -/
theorem tf_core {i : ℕ} (hi : i < coreProgram.length) :
    (guestTraced.getD i default).core = coreProgram[i] := traced_core hi

omit [GuestChecks] in
/-- A function of the guest is entry `i` for its index `i + 1`. -/
theorem idx_of_find {f : FnId} {fn : Fn} (h : coreProgram.find? f = some fn) :
    ∃ i, ∃ hi : i < coreProgram.length, Deployed.idxOf f = some (i + 1) ∧ coreProgram[i].id = f ∧
      fn = coreProgram[i] := by
  obtain ⟨j, hj⟩ := Deployed.idxOf_of_find h
  obtain ⟨i, rfl, hi, hid, hf, -⟩ := Deployed.fn_of_idx hj
  rw [hf] at h
  exact ⟨i, hi, hj, hid, (Option.some.inj h).symm⟩

/-- **The cell of a value of function `i`** is its place in the placed function. -/
theorem cellB_eq {i : ℕ} (hi : i < coreProgram.length) (v : V) :
    W0.cellB coreProgram[i].id v = (Complete.cellP (placedG i).locs v).getD 0 := by
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  have hpa := guest_placed hi'
  obtain ⟨pf, hfo, hpa'⟩ := Complete.fnOf_of_mem W0_compiled (tf_mem hi')
  obtain rfl := placedAs_unique W0_compiled hpa' hpa
  rw [← tf_core hi]
  unfold World.cellB
  rw [(Complete.fnOf_spec hfo).2.2.2]

omit [GuestChecks] in
/-- The arms counted apart have distinct selectors. -/
theorem arms_nodup : ((Deployed.Data.arms.getD Deployed.Data.armFn []).map (·.1)).Nodup := by decide

omit [GuestChecks] in
theorem armsOf_eq (i : ℕ) : armsOf i = Deployed.Data.arms.getD (i + 1) [] := by rw [armsOf, led_getD]

/-- **A frame run of entry `i`, placed**: `checkC` finds its cells consecutive, within the frame. -/
theorem run_placed {i : ℕ} (hi : i < guestTraced.length) {p r : V} {rs : List V}
    (ha : Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms (guestTraced.getD i default).core.body) :
    ∃ c, Complete.cellP (placedG i).locs r = some c ∧ c + (rs.length + 1) ≤ fsWant i ∧
      ∀ k (hk : k < (r :: rs).length), Complete.cellP (placedG i).locs (r :: rs)[k] = some (c + k) := by
  obtain ⟨-, G, hG, hck⟩ := GuestChecks.complete i (lt_of_lt_of_eq hi GuestPiece.guestTraced_length)
  obtain ⟨b, -, -, hrun, -⟩ := CheckC.addrL_ok hG.places _ hck.addr (atomsOfL_eq _ ▸ ha)
  have hc : ∀ k (hk : k < (r :: rs).length), Complete.cellP (placedG i).locs (r :: rs)[k] = some (b + k) :=
    fun k hk => by rw [Complete.cellP, (hrun k hk).1]
  have hl : b + rs.length < (placedG i).fn.frameSize := (hrun rs.length (by simp)).2
  rw [frame_placed hi] at hl
  exact ⟨b, hc 0 (by simp), Nat.succ_le_of_lt hl, hc⟩

/-- **A frame run's cells**: consecutive from its first, within the frame. -/
theorem run_cellsW0 {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {p r : V} {rs : List V}
    (ha : Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body) :
    W0.cellB f r + (rs.length + 1) ≤ Deployed.fs f ∧
      ∀ (k : ℕ) (hk : k < (r :: rs).length), W0.cellB f (r :: rs)[k] = W0.cellB f r + k := by
  obtain ⟨i, hi, hix, hn, rfl⟩ := idx_of_find hf
  obtain ⟨c, hc, hle, hrun⟩ := run_placed (lt_of_lt_of_eq hi traced_length.symm) (by rw [tf_core hi]; exact ha)
  have hcr : W0.cellB f r = c := by rw [← hn, cellB_eq hi, hc]; rfl
  have hfs : Deployed.fs f = fsN (i + 1) := by
    obtain ⟨i', he, -, -, -, -, hfs, -⟩ := Deployed.fn_of_idx hix
    obtain rfl : i = i' := by omega
    exact hfs
  refine ⟨?_, fun k hk => ?_⟩
  · rw [hcr, hfs]
    refine hle.trans ?_
    rcases i with _ | i
    · show Deployed.Data.mainCells ≤ Deployed.mainFrame
      unfold Deployed.mainFrame; omega
    · show max 2 (Deployed.fsAt (i + 1 + 1)) ≤
        (bif Nat.beq (i + 1 + 1) 1 then Deployed.mainFrame else max 2 (Deployed.fsAt (i + 1 + 1)))
      simp
  · rw [hcr, ← hn, cellB_eq hi, hrun k hk]
    rfl

/-- **Every frame run fits its frame** at `W0`'s cells. -/
theorem runsFitW0 : Lift.RunsFit Deployed.fs W0.cellB :=
  fun _ _ hf _ _ _ ha => (run_cellsW0 hf ha).1

/-- **Every frame run's cells are consecutive** at `W0`'s cells. -/
theorem runsConsecW0 : B1.RunsConsec W0.cellB :=
  fun _ _ hf _ _ _ ha k hk => (run_cellsW0 hf ha).2 k hk

/-- **Every frame run's cell holds one value** at `W0`'s cells: `ConventionCells.runsFun`. -/
theorem runsInjW0 : B1.RunsInj W0.cellB := by
  intro f fn hf p r rs p' r' rs' ha ha' k hk k' hk' hc
  obtain ⟨i, hi, -, hn, rfl⟩ := idx_of_find hf
  have hi' := lt_of_lt_of_eq hi traced_length.symm
  rw [← tf_core hi] at ha ha'
  obtain ⟨c, hcr, -, hrun⟩ := run_placed hi' ha
  obtain ⟨c', hcr', -, hrun'⟩ := run_placed hi' ha'
  have e : W0.cellB f r = c := by rw [← hn, cellB_eq hi, hcr]; rfl
  have e' : W0.cellB f r' = c' := by rw [← hn, cellB_eq hi, hcr']; rfl
  rw [e, e'] at hc
  exact (factsG hi).convention.runsFun _ (mem_runVals ha (List.getElem_mem hk)) _
    (mem_runVals ha' (List.getElem_mem hk'))
    (c + k) (hrun k hk) (by rw [hrun' k' hk', hc])

/-- **The back end's placement is as the deployed instance reads it**, at `W0`'s cells. -/
theorem deployedRunsW0 : B1.VerifySub.DeployedRuns W0.cellB :=
  ⟨runsFitW0, runsConsecW0, runsInjW0⟩

/-- **`W0`'s layout agrees with the deployed frame sizes** on every function, its phantom's frame
included. -/
theorem W0_agree : Complete.AgreeOn coreProgram Deployed.fs W0.fsB W0.cellB W0.cellB := by
  intro g fn hf
  obtain ⟨i, hi, hix, rfl, -⟩ := idx_of_find hf
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  refine ⟨fs_eq i hi, ?_, rfl⟩
  have hnd := (Complete.placed_names W0_compiled).2
  have ht := Complete.fsB_tailKey hnd (fun _ htf => guest_id_short htf) (tf_mem hi')
  rw [tf_core hi] at ht
  rw [Deployed.fs_tailKey hix, ht, World.tailB, tf_core hi, tailN, coreProgram_getElem hi]

/-- `main`'s frame is below `2^23` words. -/
theorem fsB_main_lt : W0.fsB fn_idx% «main» < 2 ^ 23 := by
  have h0 : (0 : ℕ) < coreProgram.length := by rw [coreProgram_length]; decide
  have hn : coreProgram[0].id = fn_idx% «main» := by rw [coreProgram_getElem_id h0]
  rw [← hn, ← fs_eq 0 h0, hn, Deployed.fs_main]
  decide +kernel

/-- **The guest's world at its own cells.** -/
theorem guest_world : GuestWorld W0 W0.cellB :=
  ⟨W0_core, W0_agree, deployedRunsW0, fsB_main_lt⟩

/-! ## The cost of a function -/

/-- **Each function of `W0` costs the deployed count of its path.** -/
theorem fnCost_eq (f : FnId) (σ : Val) (op : Opcode) :
    W0.fnCost keyedG f σ op = Deployed.pathCountN f σ op := by
  unfold World.fnCost
  cases hfo : W0.fnOf f with
  | none =>
    unfold Deployed.pathCountN
    cases hj : Deployed.idxOf f with
    | none => rfl
    | some j =>
      obtain ⟨i, rfl, hi, hn, -⟩ := Deployed.fn_of_idx hj
      have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
      obtain ⟨pf, hfo', -⟩ := Complete.fnOf_of_mem W0_compiled (tf_mem hi')
      rw [tf_core hi, hn, hfo] at hfo'
      cases hfo'
  | some q =>
    obtain ⟨tf, pf⟩ := q
    obtain ⟨htf, hn, hpa, -⟩ := Complete.fnOf_spec hfo
    rw [W0_p] at htf
    obtain ⟨i, hi', hget⟩ := List.getElem_of_mem htf
    have hge : guestTraced.getD i default = tf := by rw [List.getD_eq_getElem _ _ hi']; exact hget
    subst hge
    have hi : i < coreProgram.length := lt_of_lt_of_eq hi' traced_length
    have hpa' := guest_placed hi'
    obtain rfl := placedAs_unique W0_compiled hpa hpa'
    have F := factsG hi
    have hname : coreProgram[i].id = f := by rw [← tf_core hi]; exact hn
    have hj : Deployed.idxOf f = some (i + 1) := by
      rw [← hname, coreProgram_getElem_id hi]
      exact Deployed.idxOf_of_lt (by omega) (by have := Deployed.coreProgram_length_succ; omega)
    have hk : World.keyedB keyedG (guestTraced.getD i default) (placedG i) = keyedOf i := by
      unfold World.keyedB
      rw [tf_core hi, keyedG_eq hi]
      cases hko : keyedOf i
      · rfl
      · have hnd := arms_nodup
        rw [← show i + 1 = Deployed.Data.armFn from beq_iff_eq.mp hko, ← armsOf_eq, ← F.arms, hko] at hnd
        simp only [Bool.true_and, decide_eq_true_eq]
        exact hnd
    have hal : Complete.alL (placedG i).fn.body (guestTraced.getD i default).core.body = true := F.aligned
    dsimp only
    rw [hk]
    simp only [hal, ↓reduceIte, Deployed.pathCountN, hj]
    rw [Deployed.pathCount, Deployed.pmaxOf, ← F.pmax,
      getD_ofCnt, F.arms, armsCost_eq, armsOf, tf_core hi, coreProgram_getElem hi]
    rfl

omit [GuestChecks] in
/-- The guest's jump tables have `Deployed.Data.jtSlots` slots. -/
theorem slots_size : W0.slots.size = Deployed.Data.jtSlots := slotsG_size_deployed

/-! ## The run -/

/-- **The guest's honest core run at `W0`** (`Budget.guest_run_hyps`). -/
theorem guest_run_hyps_W0 :
    ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
      (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ (T : Tree) (M : MemoryImage (logMem (T.total W0.fsB))),
        Complete.RunHyps W0 (hdrOf (statementDigest seed s)) T M ∧
        T.total W0.fsB ≤ (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) ∧
        (∀ op, Deployed.cnt T op ≤
          ((deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w)) ∧
        SameStreams (T.pops coreProgram M.read) (Hints.honestPushes bytecode seed s w) ∧
        T.Every (ExactAt coreProgram M.read) ∧
        T.HintsIn W0.core W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB W0.core.loop) ∧
        T.Every (Memory.DeadSlot Memory.deadList) :=
  Budget.guest_run_hyps guest_world

/-- **`W0`'s budget of the re-chosen run is the deployed count of the run.** -/
theorem progCost_reT_W0 (T : Tree) (ν : ℕ → FnId → Val → V → E) (op : Opcode) :
    W0.progCost keyedG (Complete.reT W0 T ν) op + Complete.prologueOps W0 op = Deployed.cnt T op :=
  Budget.progCost_reT W0_core fnCost_eq slots_size T ν op

/-- **`W0`'s budget of the re-chosen run is within `maxSteps`**, within a committed size of `2^30`. -/
theorem steps_le_maxSteps_W0 {b : End.Budget} {u : End.Work} {T : Tree} (hb : b.size u ≤ 2 ^ 30)
    (hc : ∀ op, Deployed.cnt T op ≤ (b.instrs op).eval u) (ν : ℕ → FnId → Val → V → E) :
    W0.progCost keyedG (Complete.reT W0 T ν) .xor + W0.progCost keyedG (Complete.reT W0 T ν) .mulNative +
      W0.progCost keyedG (Complete.reT W0 T ν) .setConstant +
      W0.progCost keyedG (Complete.reT W0 T ν) .deref + W0.progCost keyedG (Complete.reT W0 T ν) .jump +
      W0.progCost keyedG (Complete.reT W0 T ν) .keccak + W0.slots.size ≤ LeanVM.Prover.Exec.maxSteps :=
  Budget.steps_le_maxSteps W0_core fnCost_eq slots_size hb hc ν

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.guest_run_hyps_W0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.guest_run_hyps_W0

/-- info: 'LeanVM.Guest.Compiled.Cpl.steps_le_maxSteps_W0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.steps_le_maxSteps_W0
