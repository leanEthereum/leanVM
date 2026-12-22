module

public import ProverAsm.Model.Execute.Hints
public import ProverAsm.Model.Execute.Link

/-!
# The serial run is the statement's executor

`walk` (`walkStep` per pass) against `Exec.loop` (`Exec.step` per step), then `executeOnce` with
`segments = false` against `Exec.execute` (`executeOnce_eq`): when the statement's run halts, the
Rust's halts with the same memory image and step count and no unwritten read; when the
statement's run fails, the Rust's fails or reads an unwritten cell.

The instruction arms are a hypothesis here (`Arms`): their equivalences (`Ops.lean`, `OpKeccak.lean`)
and the frame facts of the model's hints and instructions (the registers they keep, the
unwritten reads they only extend).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-- The facts on the instruction arms and the model's frame that the run uses. -/
structure Arms (T : Type) [GPowTable T] [LawfulGPowTable T] : Prop where
  op : ∀ {names : Array String} {C : Exec.Ctx} {plan : Plan} {ks : Array KeccakState} {m : Mem T}
    {r : Run} {s : Exec.St} {op : Op} {op' : Exec.Op}, plan.prog.size = C.ops.size →
    plan.prog.size ≤ maxIndex → r.pc + 2 < maxIndex → OpRel op op' → StRelG names C m r s →
    Sim (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2.1 s') (runOp plan ks m r op)
      (Exec.runOp C s op')
  opFrame : ∀ {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op} {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState}, runOp plan ks m r op = .ok (m', r', ks') →
    r'.steps = r.steps ∧ r'.nextFree = r.nextFree ∧ ∃ l, m'.unwrittenReads = m.unwrittenReads ++ l
  hintFrame : ∀ {m : Mem T} {r : Run} {h : RHint} {sid : Nat} {m' : Mem T} {r' : Run},
    runHint m r h sid = .ok (m', r') →
    r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps ∧ r.nextFree ≤ r'.nextFree ∧
      m'.unwrittenReads = m.unwrittenReads

section SimHelpers

variable {ε ε' α β : Type} {bad : α → Prop} {R : α → β → Prop} {re : Except ε α} {se : Except ε' β}

theorem sim_ok_of {x : α} {y : β} (h1 : re = .ok x) (h2 : se = .ok y) (h : R x y) :
    Sim bad R re se := by subst h1 h2; exact ⟨x, rfl, h⟩

theorem sim_err_of {e : ε} {e' : ε'} (h1 : re = .error e) (h2 : se = .error e') :
    Sim bad R re se := by subst h1 h2; exact .inl ⟨e, rfl⟩

theorem sim_bad_of {x : α} {e' : ε'} (h1 : re = .ok x) (hb : bad x) (h2 : se = .error e') :
    Sim bad R re se := by subst h1 h2; exact .inr ⟨x, rfl, hb⟩

end SimHelpers

/-- One hint of the fold in `stepAt`. -/
def hintStep (mr : Mem T × Run) (hs : RHint × Nat) : Except Fault (Mem T × Run) :=
  runHint mr.1 mr.2 hs.1 hs.2

omit [LawfulGPowTable T] in
theorem stepAt_eq (plan : Plan) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    stepAt plan ks m r = (do
      let (m, r) ← (plan.hintsAt r.pc).foldlM hintStep (m, r)
      let m := m.gGrow (max (r.pc + 2) r.fp)
      let r := { r with bytecodeCount := fun i ↦
        if i = r.pc then r.bytecodeCount i + 1 else r.bytecodeCount i }
      runOp plan ks m r plan.prog[r.pc]!) := rfl

section Fold

variable {names : Array String} {C : Exec.Ctx}

/-- The hints of a `pc`, folded, fail together or keep `StRelG`. -/
theorem hintsFold_sim (hg : GInj) (hn : names.toList.Nodup) :
    ∀ {hs : List (RHint × Nat)} {hs' : List Exec.Hint},
    List.Forall₂ (fun (x : RHint × Nat) h' ↦ HintRel names x.1 x.2 h') hs hs' →
    ∀ {m : Mem T} {r : Run} {s : Exec.St}, StRelG names C m r s →
    Sim' (fun x s' ↦ StRelG names C x.1 x.2 s') (hs.foldlM hintStep (m, r))
      (hs'.foldlM (Exec.runHint C) s)
  | [], [], .nil, m, r, s, h => sim_pure h
  | x :: xs, x' :: xs', .cons hx hxs, m, r, s, h => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact sim_bind (runHint_sim' hg (memFacts T) hn hx h) fun a b hab ↦
      hintsFold_sim hg hn hxs hab

/-- The hints' fold keeps the registers and the unwritten reads. -/
theorem hintsFold_frame (A : Arms T) : ∀ {hs : List (RHint × Nat)} {m : Mem T} {r : Run}
    {m' : Mem T} {r' : Run}, hs.foldlM hintStep (m, r) = .ok (m', r') →
    r'.pc = r.pc ∧ r'.fp = r.fp ∧ r'.steps = r.steps ∧ r.nextFree ≤ r'.nextFree ∧
      m'.unwrittenReads = m.unwrittenReads
  | [], m, r, m', r', h => by cases h; exact ⟨rfl, rfl, rfl, le_rfl, rfl⟩
  | x :: xs, m, r, m', r', h => by
    rw [List.foldlM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i p hp
      obtain ⟨a1, a2, a3, a5, a4⟩ := A.hintFrame (m' := p.1) (r' := p.2) hp
      obtain ⟨b1, b2, b3, b5, b4⟩ := hintsFold_frame A (m := p.1) (r := p.2) h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, le_trans a5 b5, b4.trans a4⟩

end Fold

/-! ## One step -/

section Step

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

theorem StRelG.gGrow {m : Mem T} {r : Run} {s : Exec.St} (h : StRelG names C m r s) {k : Nat}
    (hk : k < maxIndex) : StRelG names C (m.gGrow k) r s :=
  ⟨⟨h.1.mem.setG _, h.1.dl, h.1.pc, h.1.fp, h.1.nextFree, h.1.steps, h.1.streams, h.1.fpLt,
    h.1.nextFreeLe⟩, LawfulGPowTable.inv_growTo h.2 hk⟩

/-- A pass of `walk`'s loop against the statement's step. -/
theorem walkStep_sim (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St}
    (h : StRelG names C m r s) (hpc : r.pc < plan.prog.size) (hst : r.steps < maxSteps) :
    Sim (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2.1 s') (walkStep plan ks m r)
      (Exec.step C s) := by
  have hpcs : r.pc = s.pc := h.1.pc
  have hF := hintsFold_sim (C := C) hg hP.names (hP.hints r.pc hpc) h
  have hW : walkStep plan ks m r = (match stepAt plan ks m r with
      | .error f => throw ⟨r.pc, f⟩
      | .ok (m', r', ks') => pure (m', { r' with steps := r.steps + 1 }, ks')) := by
    unfold walkStep; split_ifs with hh
    · omega
    · rfl
  rcases hs1 : (C.hints[r.pc]?.getD []).foldlM (Exec.runHint C) s with e | s1
  · -- the hints fail
    rw [hs1] at hF
    obtain ⟨e', he'⟩ | ⟨_, _, ⟨⟩⟩ := hF
    refine sim_err_of (e := ⟨r.pc, e'⟩) (e' := (r.pc, e)) ?_ ?_
    · rw [hW, stepAt_eq]; simp only [bind, Except.bind, he']; rfl
    · unfold Exec.step; rw [← hpcs]; simp only [bind, Except.bind, Except.mapError, hs1]
  · rw [hs1] at hF
    obtain ⟨⟨m1, r1⟩, he1, h1⟩ := hF
    obtain ⟨f1, f2, f3, _, _⟩ := hintsFold_frame A he1
    have hopS : C.ops[r.pc]? = some (C.ops[r.pc]'(hP.size ▸ hpc)) :=
      Array.getElem?_eq_getElem _
    have hopR : plan.prog[r1.pc]! = plan.prog[r.pc] := by
      rw [f1]; exact getElem!_pos plan.prog r.pc hpc
    have hrel := hP.ops r.pc hpc
    have hfp1 : r1.fp < maxCells := by
      have h5 := h1.1.fpLt
      have e : r1.fp = s1.fp := h1.1.fp
      omega
    have hk : max (r1.pc + 2) r1.fp < maxIndex := by
      rw [f1]
      unfold maxIndex; unfold maxCells at hfp1
      omega
    let r2 : Run := { r1 with bytecodeCount := fun i ↦
          if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i }
    have h2 : StRelG names C (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 s1 :=
      let g := h1.gGrow hk
      ⟨⟨g.1.mem, g.1.dl, g.1.pc, g.1.fp, g.1.nextFree, g.1.steps, g.1.streams, g.1.fpLt,
        g.1.nextFreeLe⟩, g.2⟩
    have hOp := A.op (ks := ks) hP.size (le_trans hsz (by unfold maxIndex; decide))
      (show r2.pc + 2 < maxIndex by
        show r1.pc + 2 < maxIndex
        rw [f1]; unfold maxIndex; omega) hrel h2
    have hstep : stepAt plan ks m r = runOp plan ks (m1.gGrow (max (r1.pc + 2) r1.fp)) r2
        plan.prog[r.pc] := by
      rw [stepAt_eq]; simp only [bind, Except.bind, he1, hopR]; rfl
    have hspec : Exec.step C s = (do
        let s ← (Exec.runOp C s1 (C.ops[r.pc]'(hP.size ▸ hpc))).mapError (r.pc, ·)
        pure { s with steps := s.steps + 1 }) := by
      unfold Exec.step; rw [← hpcs]; simp only [bind, Except.bind, Except.mapError, hs1, hopS]
    rw [hW, hstep, hspec]
    rcases hs2 : Exec.runOp C s1 (C.ops[r.pc]'(hP.size ▸ hpc)) with e | s2
    · rw [hs2] at hOp
      rcases hOp with ⟨e', he'⟩ | ⟨⟨m', r', ks'⟩, he', hbad⟩
      · exact sim_err_of (by rw [he']; rfl) rfl
      · exact sim_bad_of (x := (m', { r' with steps := r.steps + 1 }, ks')) (by rw [he']; rfl)
          hbad rfl
    · rw [hs2] at hOp
      obtain ⟨⟨m', r', ks'⟩, he', h3⟩ := hOp
      have hsteps := (A.opFrame he').1
      refine sim_ok_of (x := (m', { r' with steps := r.steps + 1 }, ks')) (by rw [he']; rfl) rfl ?_
      exact ⟨⟨h3.1.mem, h3.1.dl, h3.1.pc, h3.1.fp, h3.1.nextFree,
        by dsimp only; rw [← h3.1.steps, hsteps]; show r.steps + 1 = r1.steps + 1; rw [f3],
        h3.1.streams, h3.1.fpLt, h3.1.nextFreeLe⟩, h3.2⟩

/-- A pass of `walk`'s loop never lowers `next_free`. -/
theorem walkStep_nextFree (A : Arms T) {ks : Array KeccakState} {m : Mem T} {r : Run} {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState} (h : walkStep plan ks m r = .ok (m', r', ks')) :
    r.nextFree ≤ r'.nextFree := by
  unfold walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i m1 r1 ks1 hp
      cases h
      rw [stepAt_eq] at hp
      simp only [bind, Except.bind] at hp
      split at hp
      · cases hp
      · rename_i q hq
        have h1 := (hintsFold_frame A hq).2.2.2.1
        have h2 := (A.opFrame hp).2.1
        show r.nextFree ≤ r1.nextFree
        rw [h2]; exact h1

/-- A pass of `walk`'s loop only extends the unwritten reads. -/
theorem walkStep_reads (A : Arms T) {ks : Array KeccakState} {m : Mem T} {r : Run} {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState} (h : walkStep plan ks m r = .ok (m', r', ks')) :
    ∃ l, m'.unwrittenReads = m.unwrittenReads ++ l := by
  unfold walkStep at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i p hp
      cases h
      rw [stepAt_eq] at hp
      simp only [bind, Except.bind] at hp
      split at hp
      · cases hp
      · rename_i q hq
        have := (hintsFold_frame A hq).2.2.2.2
        obtain ⟨l, hl⟩ := (A.opFrame hp).2.2
        exact ⟨l, by rw [hl]; simp [Mem.gGrow, this]⟩

end Step

/-! ## The loop -/

section Loop

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

omit [GPowTable T] [LawfulGPowTable T] in
theorem Mem.bad_of_reads {m m' : Mem T} (h : Mem.Bad m) {l : Array Nat}
    (hl : m'.unwrittenReads = m.unwrittenReads ++ l) : Mem.Bad m' := by
  unfold Mem.Bad at *; intro he
  rw [he] at hl
  have h2 := congrArg Array.size hl
  rw [Array.size_append, Array.size_empty] at h2
  exact h (Array.eq_empty_of_size_eq_zero (by omega))

/-- A run past an unwritten read stays past it. -/
theorem walk_bad (A : Arms T) (stop : Stop) : ∀ (n : Nat) {ks : Array KeccakState} {m : Mem T}
    {r : Run}, maxSteps - r.steps ≤ n → Mem.Bad m → ∀ {b m' r' ks'},
    walk plan stop ks m r = .ok (b, m', r', ks') → Mem.Bad m'
  | n, ks, m, r, hn, hb, b, m', r', ks', h => by
    rw [walk] at h
    split at h
    · cases h
    · cases h; exact hb
    · split at h
      · cases h; exact hb
      · split at h
        · cases h
        · rename_i m1 r1 ks1 hs
          have hst := walkStep_steps hs
          obtain ⟨l, hl⟩ := walkStep_reads A hs
          cases n with
          | zero => omega
          | succ n => exact walk_bad A stop n (by omega) (Mem.bad_of_reads hb hl) h

omit [LawfulGPowTable T] in
/-- `walk` past its head test and its stop test is a pass and the rest. -/
theorem walk_eq_step {stop : Stop} {ks : Array KeccakState} {m : Mem T} {r : Run}
    (hh : walkHead plan r = .ok false) (hs : plan.reached stop r = false) :
    walk plan stop ks m r = (walkStep plan ks m r).bind fun x ↦ walk plan stop x.2.2 x.1 x.2.1 := by
  rw [walk]
  simp only [hh, hs, Bool.false_eq_true, ↓reduceIte]
  split
  · simp_all [Except.bind]; rfl
  · simp_all [Except.bind]

/-- **The serial run is the statement's loop.** -/
theorem walk_sim (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) : ∀ (n : Nat)
    {ks : Array KeccakState} {m : Mem T} {r : Run}
    {s : Exec.St}, StRelG names C m r s → s.steps + n = maxSteps →
    Sim (fun x ↦ Mem.Bad x.2.1) (fun x s' ↦ StRelG names C x.2.1 x.2.2.1 s')
      (walk plan .never ks m r) (Exec.loop C n s)
  | n, ks, m, r, s, h, hn => by
    have hpc : r.pc = s.pc := h.1.pc
    have hfp : r.fp = s.fp := h.1.fp
    have hsize := hP.size
    have hreach : plan.reached .never r = false := by
      unfold Plan.reached; split <;> rfl
    by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
    · have hR : walk plan .never ks m r = .ok (false, m, r, ks) := by
        rw [walk]; unfold walkHead; simp only [hsize, hpc, hfp, hhalt, and_self, ↓reduceIte]; rfl
      have hS : Exec.loop C n s = .ok s := by
        unfold Exec.loop; simp only [hhalt, and_self, ↓reduceIte]; rfl
      rw [hR, hS]; exact ⟨_, rfl, h⟩
    by_cases hout : C.ops.size - 1 < s.pc
    · refine sim_err_of (e := ⟨C.ops.size - 1, .haltOutsideMain s.fp⟩)
        (e' := (C.ops.size - 1, .haltOutsideMain s.fp)) ?_ ?_
      · rw [walk]; unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
      · unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
    have hH : walkHead plan r = .ok false := by
      unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    have hpc' : r.pc < plan.prog.size := by rw [hsize, hpc]; omega
    rw [walk_eq_step hH hreach]
    cases n with
    | zero =>
      have hst : maxSteps ≤ r.steps := by rw [h.1.steps]; omega
      refine sim_err_of (e := ⟨r.pc, .stepLimit⟩) (e' := (s.pc, .stepLimit)) ?_ ?_
      · unfold walkStep; rw [ite_eq_left hst]; rfl
      · unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
    | succ n =>
      have hst : r.steps < maxSteps := by rw [h.1.steps]; omega
      have hS := walkStep_sim hg A hP hsz (ks := ks) h hpc' hst
      have hL : Exec.loop C (n + 1) s = (Exec.step C s).bind (Exec.loop C n) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hL]
      rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩ <;> rw [hw] at hS
      · rcases hstep : Exec.step C s with e' | s'
        · exact sim_err_of rfl rfl
        · rw [hstep] at hS; obtain ⟨_, h', _⟩ := hS; cases h'
      · have hsteps := (walkStep_steps hw).1
        rcases hstep : Exec.step C s with e' | s'
        · rw [hstep] at hS
          rcases hS with ⟨_, h'⟩ | ⟨_, h', hbad⟩
          · cases h'
          · cases h'
            simp only [Except.bind]
            rcases hw2 : walk plan .never ks1 m1 r1 with e2 | ⟨b, m2, r2, ks2⟩
            · exact sim_err_of rfl rfl
            · exact sim_bad_of rfl (walk_bad A .never _ le_rfl hbad hw2) rfl
        · rw [hstep] at hS
          obtain ⟨_, h', hrel⟩ := hS
          cases h'
          have hs' : s'.steps = s.steps + 1 := by
            rw [← hrel.1.steps, hsteps, h.1.steps]
          simp only [Except.bind]
          exact walk_sim hg A hP hsz hpos n hrel (by omega)

end Loop

end

end ProverAsm.Model.Execute
