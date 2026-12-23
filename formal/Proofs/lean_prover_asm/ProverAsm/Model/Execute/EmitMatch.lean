module

public import ProverAsm.Model.Execute.Emit

/-!
# The steps `walk` hands the trace match the statement's run

`walkEmits_matches`: on a run the statement's loop completes, the steps `walk` hands the trace
(`walkEmits`) match the statement's steps one to one (`Trace.Matches`), which `Trace.rowsOf_eq`
turns into the statement's rows.

The statement's steps are those of its ISA re-run on the final memory image (`runSteps`,
`Spec/Prover/Witness.lean`); that they are the executor's states, and that the cells the executor
wrote keep their values in the image, is `lean_vm`'s soundness of the executor. It enters here as
the hypothesis `PartFacts`, per step, of exactly that: the step is `⟨g^pc, g^fp, pc, ins⟩` of the
state its instruction runs from, and the cells written before and after the instruction hold their
values in the image. `lean_vm` proves it (`LeanVM.Prover.Exec.execute_sound`: `step_spec`,
`loop_spec`, `final_image`, `Final.get`; `runSteps_eq`, `traceSteps`); the end theorem, which
imports `lean_vm` for `leanVmCompleteness`, discharges it.

The statement's loop is split at each step's hints (`stepSplit`, `loopParts`): the state the
instruction runs from and the one it gives. Each arm's match is a hypothesis here (`EmitArms`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## The statement's loop, split at the hints -/

/-- A step of the statement's loop (`Exec.step`) split at its hints: the state its instruction
runs from and the state the instruction gives. -/
def stepSplit (C : Exec.Ctx) (s : Exec.St) : Except (Nat × Exec.Fault) (Exec.St × Exec.St) := do
  let pc := s.pc
  let s1 ← ((C.hints[pc]?.getD []).foldlM (Exec.runHint C) s).mapError (pc, ·)
  let some op := C.ops[pc]? | throw (pc, .badInstruction)
  let s2 ← (Exec.runOp C s1 op).mapError (pc, ·)
  pure (s1, s2)

theorem step_eq_split (C : Exec.Ctx) (s : Exec.St) :
    Exec.step C s = (stepSplit C s).map fun p ↦ { p.2 with steps := p.2.steps + 1 } := by
  unfold Exec.step stepSplit
  simp only [bind, Except.bind, Except.map]
  rcases h1 : Except.mapError (fun x ↦ (s.pc, x))
      ((C.hints[s.pc]?.getD []).foldlM (Exec.runHint C) s) with e | s1
  · rfl
  · rcases h2 : C.ops[s.pc]? with _ | op
    · rfl
    · simp only
      rcases h3 : Except.mapError (fun x ↦ (s.pc, x)) (Exec.runOp C s1 op) with e | s2 <;> rfl

/-- The statement's loop (`Exec.loop`), its steps split at their hints: the pairs of states each
instruction runs from and gives, until the halting state. -/
def loopParts (C : Exec.Ctx) : Nat → Exec.St → Except (Nat × Exec.Fault) (List (Exec.St × Exec.St))
  | n, s =>
    let ending := C.ops.size - 1
    if s.pc = ending ∧ s.fp = 0 then pure []
    else if ending < s.pc then throw (ending, .haltOutsideMain s.fp)
    else match n with
      | 0 => throw (s.pc, .stepLimit)
      | n + 1 => do
        let p ← stepSplit C s
        let rest ← loopParts C n { p.2 with steps := p.2.steps + 1 }
        pure (p :: rest)

/-- The loop completes exactly when its split does. -/
theorem loopParts_of_loop (C : Exec.Ctx) :
    ∀ (n : Nat) (s : Exec.St) {sf : Exec.St}, Exec.loop C n s = .ok sf →
      ∃ parts, loopParts C n s = .ok parts
  | n, s, sf, h => by
    unfold Exec.loop at h
    unfold loopParts
    dsimp only at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ⟨[], rfl⟩
    · cases n with
      | zero => cases h
      | succ n =>
        simp only [bind, Except.bind] at h ⊢
        rw [step_eq_split] at h
        cases hs : stepSplit C s with
        | error e => rw [hs] at h; cases h
        | ok p =>
          rw [hs] at h
          simp only [Except.map] at h
          obtain ⟨rest, hr⟩ := loopParts_of_loop C n _ h
          refine ⟨p :: rest, ?_⟩
          simp only
          rw [hr]
          rfl

/-! ## What `lean_vm` gives of each step -/

/-- An instruction against the statement's decoded one (`lean_vm`'s `Exec.OpOf`, which `decode`
gives): each offset `o` the operand `g^o`, a `KECCAK`'s read cells its operands' offsets. -/
def InsOf : LeanIsaInstruction → Exec.Op → Prop
  | .xor oA oB oC, .xor a b c => g ^ a = oA ∧ g ^ b = oB ∧ g ^ c = oC
  | .mulNative oA oB oC, .mul a b c => g ^ a = oA ∧ g ^ b = oB ∧ g ^ c = oC
  | .setConstant o k, .set a k' => g ^ a = o ∧ k' = k
  | .deref o1 o2 o3 mode, .deref a1 a2 a3 mode' =>
    g ^ a1 = o1 ∧ g ^ a2 = o2 ∧ g ^ a3 = o3 ∧ mode' = mode
  | .jump oc od of, .jump c d f => g ^ c = oc ∧ g ^ d = od ∧ g ^ f = of
  | .keccak om otail ob8 ocap oout ox flags, .keccak ins out flags' =>
    flags' = flags ∧ g ^ out = oout ∧
      ∃ l : List Nat, ins = l.toArray ∧
        List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c) (List.finRange 17) l
  | _, _ => False

/-- **What `lean_vm`'s soundness of the executor gives of a step**, from the state `u` its
instruction runs from and the state `v` it gives, against the statement's step `st` of the re-run on the final image `img`
(`2^κ` cells, indexed by `memIdx`) of the program `prog` decoded as `C`:

* `step`: `st` is `⟨g^pc, g^fp, pc, ins⟩` of `u` (`traceSteps`, `runSteps_eq`);
* `pcLt`: `pc` lies in the program;
* `ins`: the instruction at `pc` decodes to `C`'s (`decode_ok`, `ctx_of_spec`);
* `readU`, `readV`: the image holds the value a cell of `u` or of `v` holds (`Final.get`, the memories growing to
  the final one, `loop_spec`'s `le`);
* `exec`: the instruction runs on the image from `⟨g^pc, g^fp⟩` (`step_spec`'s `exec` on the
  final image, `final_image`);
* `idxSound`, `κle`: `memIdx` indexes a word at `i` only if it is `g^i`, and the image has at most
  `2^28` cells (`powIndex`, `image_log`). -/
structure PartFacts (prog : LeanIsaProgram) (C : Exec.Ctx) (memIdx : Std.HashMap UInt64 Nat)
    {κ : Nat} (img : MemoryImage κ) (u v : Exec.St) (st : Step) : Prop where
  step : st = ⟨g ^ u.pc, g ^ u.fp, u.pc, Trace.insAt prog u.pc⟩
  pcLt : u.pc < 2 ^ prog.logSize
  ins : ∀ op, C.ops[u.pc]? = some op → InsOf (Trace.insAt prog u.pc) op
  readU : ∀ c x, u.mem.get c = some x → ∃ h : c < 2 ^ κ, img ⟨c, h⟩ = x
  readV : ∀ c x, v.mem.get c = some x → ∃ h : c < 2 ^ κ, img ⟨c, h⟩ = x
  exec : (executeWith (readIn memIdx img) ⟨g ^ u.pc, g ^ u.fp⟩ (Trace.insAt prog u.pc)).isSome
  idxSound : ∀ x i, Extraction.gLogIn memIdx κ x = some i → g ^ i.val = x
  κle : κ ≤ 28

/-! ## The arms -/

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- The decoded program the trace's fill reads: each instruction's offsets. -/
def Op.toTables : Op → Witness.Tables.Op
  | .xor a b c => .xor a b c
  | .mul a b c => .mul a b c
  | .set o k => .set o k
  | .deref o1 o2 o3 mode => .deref o1 o2 o3 mode
  | .jump oc od of => .jump oc od of
  | .keccak mo tail b8 cap out x flags => .keccak (fun i ↦ mo[i]) tail b8 cap out (fun i ↦ x[i]) flags

/-- **Each arm hands the trace the statement's step**: from a state related to the statement's
`u`, an instruction the Rust runs (`runOp` succeeds) and the statement runs to `v`, with what
`lean_vm` gives of the step (`PartFacts`), `emitOf` matches the statement's step. -/
structure EmitArms (T : Type) [GPowTable T] [LawfulGPowTable T] : Prop where
  emit : ∀ {names : Array String} {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState} {m : Mem T}
    {r : Run} {u v : Exec.St} {op : Op} {op' : Exec.Op} {x : Mem T × Run × Array KeccakState}
    {prog : LeanIsaProgram} {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {st : Step}, plan.prog.size ≤ 2 ^ 29 → plan.prog[r.pc]? = some op → C.ops[u.pc]? = some op' →
    OpRel op op' → StRelG names C m r u →
    Exec.runOp C u op' = .ok v → runOp plan ks m r op = .ok x → PartFacts prog C memIdx img u v st →
    Trace.Matches memIdx img prog (plan.prog.map Op.toTables) st (emitOf prog m r op)

/-! ## The loop -/

omit [LawfulGPowTable T] in
/-- `walkEmits` past its head test and its stop test: the pass's step and the rest. -/
theorem walkEmits_eq_step {plan : Plan} {prog : LeanIsaProgram} {stop : Stop}
    {ks : Array KeccakState} {m : Mem T} {r : Run} (hh : walkHead plan r = .ok false)
    (hs : plan.reached stop r = false) {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (hw : walkStep plan ks m r = .ok (m', r', ks')) :
    walkEmits plan prog stop ks m r = stepEmit plan prog m r :: walkEmits plan prog stop ks' m' r' := by
  rw [walkEmits]
  simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i e he; rw [hw] at he; cases he
  · rename_i x hx; rw [hw] at hx; cases hx; rfl

/-- **A pass of `walk` against the statement's split step**: the state the Rust's instruction runs
from is related to the statement's, the instruction is the plan's at `pc`, related to the
statement's, both run, and the pass's step is `emitOf` there. -/
theorem walkStep_split (hg : GInj) (A : Arms T) {names : Array String} {C : Exec.Ctx} {plan : Plan}
    (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29) {prog : LeanIsaProgram}
    {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St} (h : StRelG names C m r s)
    (hpc : r.pc < plan.prog.size) {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (hw : walkStep plan ks m r = .ok (m', r', ks')) {u v : Exec.St}
    (hsp : stepSplit C s = .ok (u, v)) :
    ∃ (m1 : Mem T) (r1 : Run) (op : Op) (op' : Exec.Op) (x : Mem T × Run × Array KeccakState),
      plan.prog[r1.pc]? = some op ∧ C.ops[u.pc]? = some op' ∧ OpRel op op' ∧ StRelG names C m1 r1 u ∧
      Exec.runOp C u op' = .ok v ∧ runOp plan ks m1 r1 op = .ok x ∧
      stepEmit plan prog m r = emitOf prog m1 r1 op := by
  have hpcs : r.pc = s.pc := h.1.pc
  have hF := hintsFold_sim (C := C) hg hP.names (hP.hints r.pc hpc) h
  unfold stepSplit at hsp
  simp only [bind, Except.bind] at hsp
  rcases hs1 : (C.hints[s.pc]?.getD []).foldlM (Exec.runHint C) s with e | s1
  · rw [hs1] at hsp; cases hsp
  rw [hs1] at hsp
  have hs1' : (C.hints[r.pc]?.getD []).foldlM (Exec.runHint C) s = .ok s1 := by rw [hpcs]; exact hs1
  rw [hs1'] at hF
  obtain ⟨⟨m1, r1⟩, he1, h1⟩ := hF
  obtain ⟨f1, f2, f3, _⟩ := hintsFold_frame A he1
  have hopS : C.ops[s.pc]? = some (C.ops[s.pc]'(hP.size ▸ hpcs ▸ hpc)) :=
    Array.getElem?_eq_getElem _
  simp only [Except.mapError] at hsp
  rw [hopS] at hsp
  simp only at hsp
  rcases hs2 : Exec.runOp C s1 (C.ops[s.pc]'(hP.size ▸ hpcs ▸ hpc)) with e | s2
  · rw [hs2] at hsp; cases hsp
  rw [hs2] at hsp
  cases hsp
  have hrel := hP.ops r.pc hpc
  have hfp1 : r1.fp < maxCells := by
    have h5 := h1.1.fpLt
    have e : r1.fp = u.fp := h1.1.fp
    omega
  have hk : max (r1.pc + 2) r1.fp < maxIndex := by
    rw [f1]; unfold maxIndex; unfold maxCells at hfp1; omega
  let r2 : Run := { r1 with bytecodeCount := fun i ↦
    (if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i) }
  have h2 : StRelG names C (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 u :=
    let g := h1.gGrow hk
    ⟨⟨g.1.mem, g.1.dl, g.1.pc, g.1.fp, g.1.nextFree, g.1.steps, g.1.streams, g.1.fpLt,
      g.1.nextFreeLe⟩, g.2⟩
  have hfrom : stepFrom plan m r = some (m1.gGrow (max (r1.pc + 2) r1.fp), r2) := by
    unfold stepFrom; rw [he1]
  have hop : plan.prog[r2.pc]? = some plan.prog[r.pc] := by
    show plan.prog[r1.pc]? = _; rw [f1]; exact Array.getElem?_eq_getElem _
  have hopR : plan.prog[r2.pc]! = plan.prog[r.pc] := by
    show plan.prog[r1.pc]! = _; rw [f1]; exact getElem!_pos plan.prog r.pc hpc
  -- the Rust's instruction runs: `walkStep` succeeded past the same hints
  have hstep : stepAt plan ks m r =
      runOp plan ks (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 plan.prog[r.pc] := by
    rw [stepAt_eq]; simp only [bind, Except.bind, he1]; rw [← hopR]
  have hrun : ∃ x, runOp plan ks (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 plan.prog[r.pc] = .ok x := by
    unfold walkStep at hw
    split at hw
    · cases hw
    · rw [hstep] at hw
      rcases hx : runOp plan ks (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 plan.prog[r.pc] with e | x
      · rw [hx] at hw; cases hw
      · exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hrun
  have hu : u.pc = s.pc := by rw [← h1.1.pc, f1, hpcs]
  refine ⟨_, r2, plan.prog[r.pc], C.ops[s.pc]'(hP.size ▸ hpcs ▸ hpc), x, hop, ?_, ?_, h2, hs2, hx, ?_⟩
  · rw [hu]; exact Array.getElem?_eq_getElem _
  · have e : C.ops[r.pc]'(hP.size ▸ hpc) = C.ops[s.pc]'(hP.size ▸ hpcs ▸ hpc) := by simp only [hpcs]
    rw [← e]; exact hrel
  · unfold stepEmit; rw [hfrom]; dsimp only; rw [hopR]

/-- **The steps `walk` hands the trace match the statement's.** From related states, on a run the
statement's loop completes (`loopParts`), with what `lean_vm` gives of each step (`PartFacts`)
against the statement's steps `steps`, the steps `walk` hands the trace match `steps` one to one. -/
theorem walkEmits_matches (hg : GInj) (A : Arms T) (EA : EmitArms T) {names : Array String}
    {C : Exec.Ctx} {plan : Plan} (hP : PlanRel names plan C) (hsz : plan.prog.size ≤ 2 ^ 29)
    (hpos : 0 < plan.prog.size) {prog : LeanIsaProgram} {memIdx : Std.HashMap UInt64 Nat} {κ : Nat}
    {img : MemoryImage κ} :
    ∀ (n : Nat) {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St},
      StRelG names C m r s → s.steps + n = maxSteps →
      ∀ {parts : List (Exec.St × Exec.St)}, loopParts C n s = .ok parts →
      ∀ {steps : List Step}, List.Forall₂ (fun p st ↦ PartFacts prog C memIdx img p.1 p.2 st)
        parts steps →
      List.Forall₂ (Trace.Matches memIdx img prog (plan.prog.map Op.toTables)) steps
        (walkEmits plan prog .never ks m r)
  | n, ks, m, r, s, h, hn, parts, hparts, steps, hfacts => by
    have hpc : r.pc = s.pc := h.1.pc
    have hfp : r.fp = s.fp := h.1.fp
    have hsize := hP.size
    have hreach : plan.reached .never r = false := by
      unfold Plan.reached; split <;> rfl
    unfold loopParts at hparts
    dsimp only at hparts
    by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
    · rw [ite_eq_left hhalt] at hparts
      cases hparts
      cases hfacts
      have hR : walkEmits plan prog .never ks m r = [] := by
        rw [walkEmits]; unfold walkHead
        simp only [hsize, hpc, hfp, hhalt, and_self, ↓reduceIte]; rfl
      rw [hR]; exact .nil
    rw [ite_eq_right hhalt] at hparts
    by_cases hout : C.ops.size - 1 < s.pc
    · rw [ite_eq_left hout] at hparts; cases hparts
    rw [ite_eq_right hout] at hparts
    have hH : walkHead plan r = .ok false := by
      unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    have hpc' : r.pc < plan.prog.size := by rw [hsize, hpc]; omega
    cases n with
    | zero => cases hparts
    | succ n =>
      simp only [bind, Except.bind] at hparts
      rcases hsp : stepSplit C s with e | ⟨u, v⟩
      · rw [hsp] at hparts; cases hparts
      rw [hsp] at hparts
      simp only at hparts
      rcases hrest : loopParts C n { v with steps := v.steps + 1 } with e | rest
      · rw [hrest] at hparts; cases hparts
      rw [hrest] at hparts
      cases hparts
      obtain _ | ⟨hfact, hfacts⟩ := hfacts
      have hst : r.steps < maxSteps := by rw [h.1.steps]; omega
      have hS := walkStep_sim hg A hP hsz (ks := ks) h hpc' hst
      rw [step_eq_split, hsp] at hS
      simp only [Except.map] at hS
      obtain ⟨⟨m', r', ks'⟩, hw, hrel⟩ := hS
      obtain ⟨m1, r1, op, op', x, hop, hC, hor, h1, hu, hx, he⟩ :=
        walkStep_split (prog := prog) hg A hP hsz h hpc' hw hsp
      rw [walkEmits_eq_step hH hreach hw, he]
      have hs' : v.steps + 1 = (s.steps + 1) := by
        have e0 := (walkStep_steps hw).1
        have e1 : r'.steps = v.steps + 1 := hrel.1.steps
        have e2 : r.steps = s.steps := h.1.steps
        omega
      exact .cons (EA.emit hsz hop hC hor h1 hu hx hfact)
        (walkEmits_matches hg A EA hP hsz hpos n hrel (by simp only at hs' ⊢; omega) hrest hfacts)

end

end ProverAsm.Model.Execute
