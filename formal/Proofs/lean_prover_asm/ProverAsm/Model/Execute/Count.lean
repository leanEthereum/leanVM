module

public import ProverAsm.Model.Execute.Arms

/-!
# `keccak_steps`: one lane state per `KECCAK` step

`execute_once` pushes the lanes each `KECCAK` reads on `keccak_steps` (`runOp`'s `KECCAK` arm). The
statement's state does not count its steps by opcode, so the count is a function of its loop
(`loopKeccaks`, `execKeccaks`).

* `runOp_ks`, `walkStep_ks`: an instruction pushes one lane state if it is a `KECCAK`, none
  otherwise;
* `walk_keccaks`: the serial run's lanes, against the statement's loop, are its `KECCAK` steps;
* `executeOnce_keccaks`: when both `execute_once` and `Exec.execute` halt, `keccak_steps` has
  `execKeccaks` lane states.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## The counts -/

/-- Whether an instruction is a `KECCAK`. -/
def Op.isKeccak : Op → Bool
  | .keccak .. => true
  | _ => false

/-- Whether a statement's instruction is a `KECCAK`. -/
def execIsKeccak : Exec.Op → Bool
  | .keccak .. => true
  | _ => false

theorem OpRel.isKeccak {op : Op} {op' : Exec.Op} (h : OpRel op op') :
    op.isKeccak = execIsKeccak op' := by
  cases h <;> rfl

/-- **The `KECCAK` steps of the statement's loop** `Exec.loop C n s`: the steps it takes whose
instruction is a `KECCAK`, up to its halt or its first failure. -/
def loopKeccaks (C : Exec.Ctx) : Nat → Exec.St → Nat
  | n, s =>
    if s.pc = C.ops.size - 1 ∧ s.fp = 0 then 0
    else if C.ops.size - 1 < s.pc then 0
    else match n with
      | 0 => 0
      | n + 1 =>
        match Exec.step C s with
        | .ok s' => (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + loopKeccaks C n s'
        | .error _ => 0

/-- **The `KECCAK` steps of `Exec.execute prog pi adv`**: its loop's (`loopKeccaks`), from the state
`Exec.execute` starts it in. -/
def execKeccaks (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice) : Nat :=
  match Exec.Ctx.of prog adv with
  | .error _ => 0
  | .ok C =>
    match (Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1) with
    | .error _ => 0
    | .ok mem => loopKeccaks C Exec.maxSteps
        ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩

/-! ## A step's lanes -/

variable {T : Type} [GPowTable T]

/-- Step through an instruction's binds to its result. -/
local macro "ks_auto" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | ((with_reducible refine okP_pure ?_); simp [Op.isKeccak])
  | split))

/-- An instruction pushes one lane state if it is a `KECCAK`, none otherwise. -/
theorem runOp_ks {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {op : Op}
    {m' : Mem T} {r' : Run} {ks' : Array KeccakState} (h : runOp plan ks m r op = .ok (m', r', ks')) :
    ks'.size = ks.size + if op.isKeccak then 1 else 0 := by
  revert h
  suffices OkP (fun y : Mem T × Run × Array KeccakState ↦
      y.2.2.size = ks.size + if op.isKeccak then 1 else 0) (runOp plan ks m r op) from
    this (m', r', ks')
  cases op with
  | xor a b c =>
    rw [runOp_xor]
    exact okP_bind (okP_any _) fun _ _ ↦ okP_pure (by simp [Op.isKeccak])
  | mul a b c =>
    rw [runOp_mul]
    exact okP_bind (okP_any _) fun _ _ ↦ okP_pure (by simp [Op.isKeccak])
  | set o k =>
    simp only [runOp, Op.isKeccak, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    ks_auto
  | deref o1 o2 o3 mode =>
    rw [runOp_deref]
    simp only [Op.isKeccak, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    ks_auto
  | jump c d f =>
    simp only [runOp, Op.isKeccak, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    ks_auto
  | keccak mo tail b8 cap out x flags =>
    simp only [runOp, Op.isKeccak, ↓reduceIte]
    ks_auto

variable [LawfulGPowTable T]

/-- A pass of `walk`'s loop pushes one lane state if its instruction is a `KECCAK`. -/
theorem walkStep_ks (A : Arms T) {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {m' : Mem T} {r' : Run} {ks' : Array KeccakState} (h : walkStep plan ks m r = .ok (m', r', ks')) :
    ks'.size = ks.size + if (plan.prog[r.pc]!).isKeccak then 1 else 0 := by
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
        have h1 := (hintsFold_frame A hq).1
        rw [runOp_ks hp, ← h1]

/-! ## The run's lanes -/

section Loop

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

/-- **The serial run's lanes are the statement's loop's `KECCAK` steps.** -/
theorem walk_keccaks (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) : ∀ (n : Nat) {ks : Array KeccakState} {m : Mem T} {r : Run}
    {s : Exec.St}, StRelG names C m r s → s.steps + n = maxSteps →
    ∀ {b : Bool} {m' : Mem T} {r' : Run} {ks' : Array KeccakState} {s' : Exec.St},
      walk plan .never ks m r = .ok (b, m', r', ks') → Exec.loop C n s = .ok s' →
      ks'.size = ks.size + loopKeccaks C n s
  | n, ks, m, r, s, h, hn, b, m', r', ks', s', hw, hl => by
    have hpc : r.pc = s.pc := h.1.pc
    have hfp : r.fp = s.fp := h.1.fp
    have hsize := hP.size
    have hreach : plan.reached .never r = false := by
      unfold Plan.reached; split <;> rfl
    by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
    · have hR : walk plan .never ks m r = .ok (false, m, r, ks) := by
        rw [walk]; unfold walkHead; simp only [hsize, hpc, hfp, hhalt, and_self, ↓reduceIte]; rfl
      rw [hR] at hw
      cases hw
      unfold loopKeccaks
      simp only [hhalt, and_self, ↓reduceIte, Nat.add_zero]
    by_cases hout : C.ops.size - 1 < s.pc
    · exfalso
      unfold Exec.loop at hl
      simp only [hhalt, hout, ↓reduceIte] at hl
      cases hl
    have hH : walkHead plan r = .ok false := by
      unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    have hpc' : r.pc < plan.prog.size := by rw [hsize, hpc]; omega
    rw [walk_eq_step hH hreach] at hw
    cases n with
    | zero =>
      exfalso
      unfold Exec.loop at hl
      simp only [hhalt, hout, ↓reduceIte] at hl
      cases hl
    | succ n =>
      have hst : r.steps < maxSteps := by rw [h.1.steps]; omega
      have hS := walkStep_sim hg A hP hsz (ks := ks) h hpc' hst
      have hL : Exec.loop C (n + 1) s = (Exec.step C s).bind (Exec.loop C n) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hL] at hl
      rcases hstep : Exec.step C s with e' | s1
      · rw [hstep] at hl; cases hl
      rw [hstep] at hl hS
      obtain ⟨⟨m1, r1, ks1⟩, hw1, hrel⟩ := hS
      rw [hw1] at hw
      change walk plan .never ks1 m1 r1 = _ at hw
      change Exec.loop C n s1 = _ at hl
      have hK : loopKeccaks C (n + 1) s =
          (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + loopKeccaks C n s1 := by
        conv_lhs => unfold loopKeccaks
        simp only [hhalt, hout, ↓reduceIte, hstep]
      have hsteps1 : s1.steps + n = maxSteps := by
        rw [← hrel.1.steps, (walkStep_steps hw1).1, h.1.steps]; omega
      have hop : (plan.prog[r.pc]!).isKeccak = execIsKeccak (C.ops[s.pc]?.getD default) := by
        rw [getElem!_pos plan.prog r.pc hpc', ← hpc,
          Array.getElem?_eq_getElem (hsize ▸ hpc'), Option.getD_some]
        exact (hP.ops r.pc hpc').isKeccak
      rw [walk_keccaks hg A hP hsz hpos n hrel hsteps1 hw hl, walkStep_ks A hw1, hK, hop]
      omega

end Loop

/-! ## `execute_once`'s lanes -/

theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {e : Except ε α} {a : α}
    (h : e.mapError f = .ok a) : e = .ok a := by
  cases e <;> simp_all [Except.mapError]

/-- **`execute_once`'s `keccak_steps` are `Exec.execute`'s `KECCAK` steps**: on a program of fewer
than `2^30` instructions whose witness streams have distinct names, from a plan of its tabulated
program, when both halt. -/
theorem executeOnce_keccaks {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) {x : Execution} {t : LeanVM.Semantics.Execution prog}
    (hx : executeOnce T plan witness (pi.word0, pi.word1) = .ok x)
    (he : Exec.execute prog pi adv = .ok t) :
    x.keccakSteps.size = execKeccaks prog pi adv := by
  have hsize := hP.size
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hm : Exec.maxCells ≤ adv.mainFrame
  · have hS : Exec.execute prog pi adv = .error (0, .outOfMemory) := by
      unfold Exec.execute; simp only [hC, bind, Except.bind, hm, ↓reduceIte]; rfl
    rw [hS] at he
    cases he
  have hm' : ¬ maxCells ≤ adv.mainFrame := hm
  have hN : max (plan.prog.size + 2) adv.mainFrame < maxIndex := by
    unfold maxIndex; unfold maxCells at hm'; omega
  have h0 := MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  rw [executeOnce_bind (T := T) hmf hm' (givenTwice_eq_false hw)] at hx
  rw [execute_bind hC hm] at he
  simp only [bind, Except.bind] at hx he
  -- the statement's start
  split at he
  · cases he
  rename_i mem hmem
  have hmem' := mapError_eq_ok hmem
  split at he
  · cases he
  rename_i sf hsf
  -- the model's start
  split at hx
  · cases hx
  rename_i rm1 hrm1
  split at hx
  · cases hx
  rename_i rm2 hrm2
  split at hx
  · cases hx
  rename_i q hq
  obtain ⟨b, m, r, ks⟩ := q
  cases hx
  -- the starting states are related
  rcases hsm1 : Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0 with e1 | sm1
  · rw [hsm1] at hmem'; cases hmem'
  rw [hsm1] at hmem'
  change sm1.put 1 pi.word1 = .ok mem at hmem'
  have hp1 := put_rel h0 0 pi.word0
  rw [hsm1] at hp1
  obtain ⟨rm1', hrm1', h1, hg1⟩ := hp1
  rw [mapError_eq_ok hrm1] at hrm1'
  cases hrm1'
  have hp2 := put_rel h1 1 pi.word1
  rw [hmem'] at hp2
  obtain ⟨rm2', hrm2', h2, hg2⟩ := hp2
  rw [mapError_eq_ok hrm2] at hrm2'
  cases hrm2'
  have hInv : LawfulGPowTable.Inv rm2.g := by
    rw [hg2, hg1, Mem.g_ensure]; exact LawfulGPowTable.inv_new hN
  have hdl : Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Dlog.good_grow Dlog.good_empty (by unfold maxCells at hm'; omega)
  have hst : StRelG names C rm2 ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
      ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ :=
    ⟨⟨h2, hdl, rfl, rfl, rfl, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by omega⟩, hInv⟩
  have hk := walk_keccaks gInj (arms T) hP hsz (by rw [hs]; exact Nat.two_pow_pos _) Exec.maxSteps hst
    (by rw [Nat.zero_add, maxSteps_eq]) hq hsf
  show ks.size = _
  rw [hk, Array.size_empty, Nat.zero_add]
  unfold execKeccaks
  rw [hC]
  dsimp only
  rw [hsm1]
  change _ = match sm1.put 1 pi.word1 with
    | .error _ => 0
    | .ok mem => loopKeccaks C Exec.maxSteps
        ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩
  rw [hmem']

end

end ProverAsm.Model.Execute
