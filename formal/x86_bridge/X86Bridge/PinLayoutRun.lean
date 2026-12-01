module

public import X86Bridge.PinLayout
public import X86Bridge.PinAnnRet
public import X86Bridge.PinSeed
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Protocol.Extraction.Run

/-!
# P2: `ProvePhases.run`, and the sizes P5 and P7 read

The layout callees are the model (`Callees.layoutOf` is `Layout.layoutOf`). Where the executor's sizes are
`formal/`'s run's (`ExecSizes`, P1's obligation), `run_of` is `ProvePhases.run`: the model's checks pass and its `mu`
exceeds `30` exactly where `witness?` fails, by the committed size (`mu_gt_iff`). On a node's run (`Env`): `logMem_env`
(`E.logMem = E.W.layout.logMemory`), `rows_env` (the layout's six row counts are `E.W.rows`), so `annV_env` is
`ProvePhases.annV`; `mu_env` is `OodFacts.mu`.

`formal/` side: an execution `Exec.execute` returns is valid (`execute_sound`), takes at most `maxSteps` steps
(`execute_steps`), and its run through the indices returns its steps (`runSteps_some`); `witness?` is then the
committed-size check (`witness_none_iff`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Extraction
open LeanVM.Guest LeanVM.Node
open X86.Pilot.NodeAggModel (Guest)
open X86.Pilot.Prove2Model (rowCounts IsPow2)
open X86.Model.LeanVmCore.Prover (Deps piPair)
open X86.Model.LeanVmCore.Layout (layoutOf)
open X86.Pilot.Prove2Model.Callees (mu_layoutOf rows_layoutOf)
open X86Bridge.Wit (Honest)

/-! ## `formal/`: the executor's step count -/

section Loop

open LeanVM.Prover.Exec

theorem loop_steps {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : St), s.Good → s.fp < maxCells → s.pc ≤ C.ops.size → loop C n s = .ok sf →
      sf.steps ≤ s.steps + n := by
  induction n with
  | zero =>
    intro s sf hs hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh
    · simp only [pure_ok] at e; subst e; omega
  | succ n ih =>
    intro s sf hs hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh hout
    · simp only [pure_ok] at e; subst e; omega
    rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    have hpc' : s.pc < C.ops.size := by
      have : 1 ≤ C.ops.size := hsize ▸ Nat.one_le_two_pow
      omega
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc'
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hfp hpc' (fun op hop ↦ by
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h) h1
    have := ih s1 sf sp.good sp.fp sp.pc e
    rw [sp.steps] at this
    omega

/-- **An execution the executor returns takes at most `maxSteps` steps.** -/
theorem execute_steps {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {t : Execution prog}
    (h : Exec.execute prog input adv = .ok t) : t.stepCount ≤ maxSteps := by
  simp only [Exec.execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  split_ifs at h with hmf
  · simp [bind_ok] at h
  simp only [bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [pure_ok] at h; subst h
  rw [mapError_ok, exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : LeanVM.Prover.Exec.Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Mem.cellOf] at h, fun c h ↦ by simp [Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Mem.get] at h, fun c d k h ↦ by simp [Mem.cellOf] at h,
      fun c k h ↦ by simp [Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ maxCells by unfold maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold maxCells; norm_num) hmem
  have := loop_steps hsize hdec maxSteps _ s ⟨hS2.wf, Dlog.ok_empty.grow _⟩ (by unfold maxCells; norm_num)
    (Nat.zero_le _) hloop
  simpa using this

end Loop

/-! ## `formal/`: the run through the indices -/

section Steps

variable {prog : LeanIsaProgram} {κ : ℕ}

/-- A run of `n` steps through the indices returns `n` more steps. -/
theorem stepsFrom_some (hκ : κ < 64) (img : MemoryImage κ) :
    ∀ (n : ℕ) (r rf : Registers K) (acc : Array Step), run prog img n r = some rf →
      ∃ acc', stepsFrom (powIndex κ) (powIndex prog.logSize) prog (Vector.ofFn prog.instructions) img n r acc =
        some (acc', rf) ∧ acc'.size = acc.size + n
  | 0, r, rf, acc, h => by
    have e : r = rf := Option.some.inj h
    subst e
    exact ⟨acc, by simp [stepsFrom], rfl⟩
  | n + 1, r, rf, acc, h => by
    by_cases hr : r = Registers.final prog
    · rw [run_succ_of_eq hr] at h; cases h
    · rw [run_succ_of_ne_final hr] at h
      rw [stepsFrom, ite_eq_right hr, LeanVM.Protocol.Halting.gLogIn_powIndex (LeanVM.Protocol.Halting.logSize_lt prog)]
      have hread : readIn (powIndex κ) img = img.read := by
        funext a
        unfold readIn MemoryImage.read
        rw [LeanVM.Protocol.Halting.gLogIn_powIndex hκ]
      cases hg : addressIndex? prog.logSize r.pc with
      | none => simp [step, LeanIsaProgram.fetch, hg] at h
      | some i =>
        have hstep : step prog img r = execute img r (prog.instructions i) := by
          simp [step, LeanIsaProgram.fetch, hg]
        rw [hstep] at h
        have hci : (Vector.ofFn prog.instructions)[i] = prog.instructions i := by simp
        simp only [hread, hci]
        cases he : execute img r (prog.instructions i) with
        | none => rw [he] at h; cases h
        | some r' =>
          rw [he] at h
          have he' : executeWith img.read r (prog.instructions i) = some r' := he
          simp only [he']
          obtain ⟨acc', h1, h2⟩ := stepsFrom_some hκ img n r' rf _ h
          refine ⟨acc', h1, ?_⟩
          rw [h2, Array.size_push]
          omega

/-- **A valid run's steps** through the indices, as many as the execution's. -/
theorem runSteps_some {t : Execution prog} (hκ : t.logMemorySize < 64)
    (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    ∃ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps ∧
      steps.size = t.stepCount := by
  obtain ⟨acc', h1, h2⟩ := stepsFrom_some hκ t.memory t.stepCount _ _ #[] hv
  refine ⟨acc', ?_, by simpa using h2⟩
  unfold runSteps
  rw [h1]
  simp

end Steps

/-! ## `formal/`: `witness?` -/

/-- The six tables' row counts of a run's steps. -/
def opRows (steps : Array Step) : List ℕ :=
  [opCount steps .xor, opCount steps .mulNative, opCount steps .setConstant, opCount steps .deref,
    opCount steps .jump, opCount steps .keccak]

theorem opRows_le {steps : Array Step} (hs : steps.size ≤ Exec.maxSteps) : ∀ r ∈ opRows steps, r ≤ 2 ^ 30 := by
  have h : ∀ op, opCount steps op ≤ 2 ^ 30 := fun op =>
    le_trans (Array.countP_le_size) (le_trans hs (by unfold Exec.maxSteps; omega))
  intro r hr
  simp only [opRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _

/-- `committedSizeOf` is the model's committed size. -/
theorem committedSizeOf_sizeS (lb κ : ℕ) (steps : Array Step) :
    committedSizeOf lb κ (opCount steps) = sizeS lb κ (opCount steps .xor) (opCount steps .mulNative)
      (opCount steps .setConstant) (opCount steps .deref) (opCount steps .jump) (opCount steps .keccak) := by
  simp only [committedSizeOf, sizeS, pow_add]
  ring

/-- **What `witness?` returning gives**: the run's steps, `build_layout`'s layout on their row counts. -/
theorem witness_some {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {W : Witness}
    (h : witness? prog input t = some W) :
    ∃ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps ∧
      buildLayout (bytecodeWords prog) t.logMemorySize (opRows steps) = some W.layout ∧ W.rows = opRows steps := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i steps hr
      split at h
      · generalize hacc : rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps = acc at h
        have hrows : acc.tabs.toList.map (·.size) = opRows steps := by rw [← hacc]; exact rows_counts _ _ _ _
        rw [hrows] at h
        cases hb : buildLayout (bytecodeWords prog) t.logMemorySize (opRows steps) with
        | none => rw [hb] at h; simp at h
        | some L =>
          rw [hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          exact ⟨steps, hr, hb, hrows⟩
      · simp at h
    · simp at h
  · simp at h

theorem buildLayout_isSome {bytecode : List K} {lm lb : ℕ} {rows : List ℕ}
    (hlen : log2Strict bytecode.length = some (lb + 4)) (hlb : lb ≤ 30) (hlm : 1 ≤ lm ∧ lm ≤ 30)
    (hr : ∀ r ∈ rows, r ≤ 2 ^ 30) (h6 : rows.length = 6) : (buildLayout bytecode lm rows).isSome := by
  unfold buildLayout
  rw [hlen]
  dsimp only
  split
  · rfl
  · rename_i hc
    refine absurd ⟨by simp [busBits], hlm.1, hlm.2, List.all_eq_true.mpr fun r h => decide_eq_true (hr r h),
      by simp only [busBits]; omega, by rw [h6]; rfl⟩ hc

/-- **`witness?` fails exactly on a committed size over `2^30`**, for a run with the public boundary. -/
theorem witness_none_iff {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {steps : Array Step}
    (hb : boundaryOK input t = true)
    (hr : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps)
    (hlen : log2Strict (bytecodeWords prog).length = some (prog.logSize + 4)) (hlb : prog.logSize ≤ 30)
    (hκ : 1 ≤ t.logMemorySize ∧ t.logMemorySize ≤ 30) (hrows : ∀ r ∈ opRows steps, r ≤ 2 ^ 30) :
    witness? prog input t = none ↔ maxCommitted < committedSizeOf prog.logSize t.logMemorySize (opCount steps) := by
  have hrc := rows_counts (powIndex t.logMemorySize) t.memory prog.logSize steps
  unfold witness?
  simp only [hb, hr, ↓reduceIte]
  by_cases hc : committedSizeOf prog.logSize t.logMemorySize (opCount steps) ≤ maxCommitted
  · simp only [hc, ↓reduceIte]
    rw [hrc]
    have hs := buildLayout_isSome hlen hlb hκ hrows rfl
    unfold opRows at hs
    constructor
    · intro h
      rw [Option.map_eq_none_iff] at h
      rw [h] at hs
      cases hs
    · intro h; omega
  · simp only [hc, ↓reduceIte, true_iff]
    omega

/-! ## The executor's sizes (P1's obligation) -/

/-- **What P2 takes of the executor (P1)**: on an execution `formal/` makes, `execute_scalars` runs and refuses no
read, its memory has `2^κ` cells, and its six tables' row counts are the run's opcode counts. -/
def ExecSizes (D : Deps) (G : Guest) : Prop :=
  ∀ hints pi s w t, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
    ∃ e, D.C.exec (D.inV G hints) (piPair pi) = some e ∧ D.C.unread e = [] ∧ D.C.memLen e = 2 ^ t.logMemorySize ∧
      ∀ steps, runSteps (powIndex t.logMemorySize) (powIndex guestProgram.logSize) guestProgram t = some steps →
        rowCounts (D.C.rowLens e) = opRows steps

/-- The guest's execution on a node is valid. -/
theorem guest_valid {s : NodeStatement} {w : NodeWitness} {t : Execution guestProgram}
    (hx : guestExecution guestProgram s w = .ok t) :
    ValidExecution guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t :=
  Exec.execute_sound hx

theorem guest_logSize : guestProgram.logSize = 19 := rfl

theorem isPow2_two_pow (n : ℕ) : IsPow2 (2 ^ n) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos n), by rw [Nat.log2_two_pow]⟩

/-- The deployed guest has `2^logSize` instructions as `prove` reads it. -/
theorem ops_guest :
    (X86.Pilot.FvPModel.guestOfC (X86Bridge.GuestProgram.cvOf X86Bridge.Decode.guestW)).ops.length =
      2 ^ guestProgram.logSize := by
  have e2 : X86Bridge.Decode.guestProg.length = 2 ^ 19 := by
    simp only [X86Bridge.Decode.guestProg, List.length_map, List.length_range]
  have hn : X86Bridge.Decode.guestW.prog.length = 2 ^ 19 :=
    (congrArg List.length X86Bridge.Decode.guestW_prog).trans e2
  unfold X86.Pilot.FvPModel.guestOfC
  rw [List.length_map, X86Bridge.GuestProgram.cvOf_ops_length, hn, guest_logSize]

/-- **P2: `ProvePhases.run`.** -/
theorem run_of {D : Deps} {G : Guest} (hX : ExecSizes D G)
    (hG : G.ops.length = 2 ^ guestProgram.logSize) :
    ∀ hints pi rate s w t, Honest hints pi s w → guestExecution guestProgram s w = .ok t →
      1 ≤ rate ∧ rate ≤ 4 → ∃ e, D.C.exec (D.inV G hints) (piPair pi) = some e ∧ D.C.unread e = [] ∧
        IsPow2 (D.C.memLen e) ∧ IsPow2 G.ops.length ∧
        (witness? guestProgram (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t = none ↔
          30 < D.C.mu (D.C.layoutOf (Nat.log2 G.ops.length) (Nat.log2 (D.C.memLen e))
            (rowCounts (D.C.rowLens e)))) := by
  intro hints pi rate s w t hH hx _
  obtain ⟨e, hex, hun, hmem, hrows⟩ := hX hints pi s w t hH hx
  have hv := guest_valid hx
  have hκ : 1 ≤ t.logMemorySize ∧ t.logMemorySize ≤ 30 := ⟨hv.1.1, hv.1.2.1⟩
  obtain ⟨steps, hr, hsz⟩ := runSteps_some (by omega) hv.2
  have hle := opRows_le (hsz ▸ execute_steps hx)
  have hb : boundaryOK (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) s)) t = true :=
    (LeanVM.Protocol.Halting.boundaryOK_iff _ t).mpr hv.1
  have hlb : guestProgram.logSize ≤ 30 := by rw [guest_logSize]; decide
  refine ⟨e, hex, hun, hmem ▸ isPow2_two_pow _, hG ▸ isPow2_two_pow _, ?_⟩
  rw [witness_none_iff hb hr guest_bytecode_len hlb hκ hle, mu_layoutOf, hmem, Nat.log2_two_pow, hG,
    Nat.log2_two_pow, hrows steps hr]
  unfold opRows at hle ⊢
  rw [mu_gt_iff hlb hκ.2 hle, committedSizeOf_sizeS]
  rfl

/-! ## On a node's run -/

/-- The executor's sizes and the witness's on a node's run. -/
theorem env_sizes {D : Deps} {G : Guest} (hX : ExecSizes D G) (E : Env D G) :
    ∃ steps, D.C.memLen E.e = 2 ^ E.t.logMemorySize ∧ rowCounts (D.C.rowLens E.e) = opRows steps ∧
      buildLayout (bytecodeWords guestProgram) E.t.logMemorySize (opRows steps) = some E.W.layout ∧
      E.W.rows = opRows steps := by
  obtain ⟨steps, hr, hb, hw⟩ := witness_some E.wit
  obtain ⟨e, hex, -, hmem, hrows⟩ := hX E.hints E.pi E.s E.w E.t E.honest E.exec
  have he : e = E.e := Option.some.inj (hex.symm.trans E.ex)
  subst he
  exact ⟨steps, hmem, hrows steps hr, hb, hw⟩

/-- **The memory's log-size** the model announces is the witness's. -/
theorem logMem_env {D : Deps} {G : Guest} (hX : ExecSizes D G) (E : Env D G) :
    E.logMem = E.W.layout.logMemory := by
  obtain ⟨steps, hmem, -, hb, -⟩ := env_sizes hX E
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlm, -⟩ := buildLayout_some guest_bytecode_len hb
  show Nat.log2 (D.C.memLen E.e) = _
  rw [hmem, Nat.log2_two_pow, hlm]

/-- **The layout's six row counts** are the witness's. -/
theorem rows_env {D : Deps} {G : Guest} (hX : ExecSizes D G) (E : Env D G) :
    (List.range 6).map (fun t => (D.C.rows E.la).getD t 0) = E.W.rows := by
  obtain ⟨steps, -, hrows, -, hw⟩ := env_sizes hX E
  unfold Env.la
  rw [rows_layoutOf, hw]
  show (List.range 6).map (fun t => ((List.range 6).map ((rowCounts (D.C.rowLens E.e)).getD · 0)).getD t 0) = _
  rw [hrows]
  rfl

/-- **The layout's `mu`** is the witness's stack log-size (`OodFacts.mu`). -/
theorem mu_env {D : Deps} {G : Guest} (hX : ExecSizes D G)
    (hG : G.ops.length = 2 ^ guestProgram.logSize) (E : Env D G) : D.C.mu E.la = E.W.layout.stackLog := by
  obtain ⟨steps, hmem, hrows, hb, -⟩ := env_sizes hX E
  have hlog : E.logMem = E.t.logMemorySize := by
    show Nat.log2 (D.C.memLen E.e) = _
    rw [hmem, Nat.log2_two_pow]
  unfold Env.la
  rw [mu_layoutOf, hG, Nat.log2_two_pow, hlog, hrows]
  exact (layoutOf_pin guest_bytecode_len hb).1

/-- **P5: `ProvePhases.annV`**, from the executor's sizes and the model's layout. -/
theorem annV_env {D : Deps} {G : Guest} (hX : ExecSizes D G) (E : Env D G) :
    (X86.Pilot.Prove2Model.announce E.logMem (D.C.rows E.la) E.rate).map X86Bridge.BatchAD.vE =
      E.W.announce E.rate :=
  annV_of E (logMem_env hX E) (rows_env hX E)

end X86Bridge.Pin

end
