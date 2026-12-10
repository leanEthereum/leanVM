/-
  LeanVM.Guest.EndExecX

  `ExecGaps` with the tracks' invariant `X` concrete: each state at its step of the reference run,
  the cells it touched within the reference's memory, and the hint tracks' invariant.
-/

module

public import LeanVM.Guest.EndExecXOp
public import LeanVM.Guest.EndExecXTrace
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.RefOk
public import LeanVM.Guest.EndExecPro
public import LeanVM.Guest.EndExecDefs
public import LeanVM.Guest.EndExecFree
import LeanVM.Guest.Mode.InvStep
import LeanVM.Prover.ExecuteSound
import LeanVM.Guest.Bytecode
import LeanVM.Semantics.Lemmas
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The tracks' invariant

`XOf Y r s`: the state `s` is at its step of `r`'s reference run (`PosAt`: in the prologue at pc
`steps` of `__jump_tables` in frame `0`, past it at the registers the run from `main`'s entry
reaches in `steps - proLen` steps), the cells it touched are within the reference's `2^κ`, and the
hint tracks' invariant `Y` (the witness streams' cursor, the bump pointer) holds.

Discharged from it: `init`'s part (`init_X`), `used`, `usedOp` (`used_X`: the reference step
executes the instruction and reads every cell it touches, `runOp_used`), `keepOp` (`keep_X`: the
executor's moded step goes to the reference step's registers, `runOp_complete`), the
taken `JUMP`'s part of `ref` (`ptrPow_X`: the next state's frame is a frame of the tree track,
an honest instance, below `maxCells`), and a frame of the track at a function's entry is an
instance of it (`trackAt_X`: the track's state at a state's own pc and frame).

What is left, besides the fields left to other tracks: the program's
alignments (`ProgAl`, `AlLayout`), the jumps' cells on the track (`JumpCellsAt`), no certificate at
pc `0`, a `KECCAK`'s output run below `maxCells` (`OutLt`, what the reference step reads of a `KECCAK` that writes:
`outLt_all`), the hinted values' track (`YFree`, `free_X`), the
hints' cells within the reference (`HintsUsed`), and `Y` initially and kept (`InitY`, `KeepY`; trivial for `Y` true).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Mode
open LeanVM.Guest.Bridge (FnAl ProgAl JumpCells entOf alOf)
open LeanVM.Guest.End (mainEntry)
open LeanVM.Prover.Exec

@[expose] public section

/-! ## The invariant -/

/-- **A state at its step of the reference run**: in the prologue, at pc `steps` of
`__jump_tables` in frame `0`; past it, at the registers the run from `main`'s entry reaches in
`steps - proLen` steps. -/
def PosAt (r : Ref) (s : St) : Prop :=
  (s.steps < proLen ∧ s.pc = s.steps ∧ s.fp = 0) ∨
    (proLen ≤ s.steps ∧
      run guestProgram r.img r.free (s.steps - proLen) (Bridge.regs mainEntry 0) =
        some ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩)

/-- **The tracks' invariant**: the state at its step of the reference run, the cells it touched
within the reference's `2^κ`, and the hint tracks' invariant `Y`. -/
def XOf (Y : Ref → St → Prop) (r : Ref) (s : St) : Prop :=
  PosAt r s ∧ s.mem.used ≤ 2 ^ r.κ ∧ Y r s

/-! ## What is left open -/

/-- **What each frame's jumps read**, on every node's reference run. -/
def JumpCellsAt (A : FnId → FnAl) : Prop :=
  ∀ r : Ref, r.Ok → ∀ pc fp done e st, RefTrack A r pc fp (done, e :: st) → JumpCells r.img A e pc

/-- **A `KECCAK`'s output run starts below `maxCells`** on the reference, at each state of the tracks. -/
def OutLt (Y : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s ins out imm f, OnRun (XOf Y) r s →
    C.ops[s.pc]? = some (.keccak ins out imm f) → s.fp + out < maxCells

/-- **Every `KECCAK` of the guest writes a cell of its output run**: under `st`, `w0` or `w1` (a stream write sets
both), so the reference step reads it. -/
def KeccakOutWritten : Prop :=
  ∀ adv C, Ctx.of guestProgram adv = .ok C → ∀ pc ins out imm f, C.ops[pc]? = some (.keccak ins out imm f) →
    (f.st || f.w0 || f.w1) = true

/-- **The hinted values' track**: the executor's cursors and pending entry are the machine's after the reference
run's pcs so far (`FreeRef`). -/
def YFree (r : Ref) (s : St) : Prop :=
  ∀ C, Ctx.of guestProgram r.adv = .ok C → FreeRef guestProgram r.img r.free C s

/-- **The hints keep the cells used within the reference's `2^κ`**, from each state of the tracks. -/
def HintsUsed (Y : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s s1, OnRun (XOf Y) r s →
    ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 → Moves (refMem r.img) s s1 →
      s1.mem.used ≤ 2 ^ r.κ

/-- **Each step keeps the hint tracks' invariant**, its instruction moded. -/
def KeepY (Y : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op s1 s', OnRun (XOf Y) r s →
    C.ops[s.pc]? = some op → ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → OpModed (refMem r.img) s1 op → runOp C s1 op = .ok s' →
      Y r { s' with steps := s'.steps + 1 }

/-- **The hint tracks' invariant at the executor's initial state.** -/
def InitY (Y : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C m, Ctx.of guestProgram r.adv = .ok C → initMem r.adv r.input = .ok m →
    Y r (initSt C r.adv m)

/-! ## The reference step -/

/-- The reference run through a state's registers takes a step from them. -/
theorem onRef_step {prog : LeanIsaProgram} {κ n : ℕ} {img : MemoryImage κ} {free : Registers K → Vector UInt8 18}
    {s : St} (hon : OnRef prog img free n s) :
    ∃ r1 k, n - s.steps = k + 1 ∧ (⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ : Registers K) ≠ Registers.final prog ∧
      step prog img free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ = some r1 ∧
        run prog img free k r1 = some (Registers.final prog) := by
  obtain ⟨hlt, hrun, -⟩ := hon
  obtain ⟨k, hk⟩ : ∃ k, n - s.steps = k + 1 := ⟨n - s.steps - 1, by omega⟩
  rw [hk] at hrun
  have hne : (⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := fun h ↦ by
    rw [run_succ, ite_eq_left h] at hrun; cases hrun
  rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
  obtain ⟨r1, hstep, hrun1⟩ := hrun
  exact ⟨r1, k, hk, hne, hstep, hrun1⟩

/-- A taken `JUMP`'s next frame is its frame cell's word. -/
theorem jump_fp {prog : LeanIsaProgram} {adv : Advice} {κ : ℕ} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {C : Ctx}
    (hκ : κ ≤ 28) (hC : Ctx.of prog adv = .ok C) {s : St} (hs : Fine (refMem img) s) {c d f : ℕ}
    (hop : C.ops[s.pc]? = some (.jump c d f)) {r1 : Registers K}
    (hstep : step prog img free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ = some r1)
    (hnz : refMem img (s.fp + c) ≠ 0) :
    r1.fp = (refMem img (s.fp + f)).limb 0 := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hsm := ctx_small hC s.pc hpc
  rw [hop'] at hsm
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hdec := hdecC s.pc hpc2 hpc
  rw [hop'] at hdec
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
  generalize prog.instructions ⟨s.pc, hpc2⟩ = ins at hstep hdec
  have hrd := refRd_img hκ img
  cases ins <;> simp only [OpOf] at hdec
  obtain ⟨rfl, rfl, rfl⟩ := hdec
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
  obtain ⟨vc, hc, vd, -, vf, hf, -, -, e⟩ := hstep
  have hcM := (hrd.at hs.fp hsm.1 hc).2
  have hfM := (hrd.at hs.fp hsm.2.2 hf).2
  rw [hcM] at hnz
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at e
  obtain rfl : (⟨vd.limb 0, vf.limb 0⟩ : Registers K) = r1 := Option.some.inj e
  rw [hfM]

/-- Past the prologue, the run from `main`'s entry reaches the final registers. -/
theorem run_main {Y : Ref → St → Prop} {r : Ref} {s : St} (hon : OnRun (XOf Y) r s)
    (hrun : run guestProgram r.img r.free (s.steps - proLen) (Bridge.regs mainEntry 0) =
      some ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩) :
    run guestProgram r.img r.free (s.steps - proLen + (r.n - s.steps)) (Bridge.regs mainEntry 0) =
      some (Registers.final guestProgram) := by
  rw [run_add, hrun, Option.bind_eq_bind, Option.bind_some]
  exact hon.2.2.2

/-- **An instruction along the reference**: moded, from a state on the reference run, it goes to
the reference step's registers. -/
theorem step_ref {prog : LeanIsaProgram} {adv : Advice} {κ n : ℕ} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {C : Ctx}
    (hκ : κ ≤ 28) (hC : Ctx.of prog adv = .ok C) {s s' : St} {op : Op} (hs : Fine (refMem img) s)
    (hon : OnRef prog img free n s) (hop : C.ops[s.pc]? = some op) (hmo : OpModed (refMem img) s op)
    (e : runOp C s op = .ok s') :
    s'.steps = s.steps ∧ (⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ : Registers K) ≠ Registers.final prog ∧
      step prog img free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩ =
        some ⟨Parameters.g ^ s'.pc, Parameters.g ^ s'.fp⟩ := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hdec := hdecC s.pc hpc2 hpc
  rw [hop'] at hdec
  have hsm := ctx_small hC s.pc hpc
  rw [hop'] at hsm
  obtain ⟨r1, k, -, hne, hstep, hrun1⟩ := onRef_step hon
  have hex := hstep
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hex
  obtain ⟨s2, e2, d2⟩ := runOp_complete hs (refRd_img hκ img) hdec hsm hpc hsz (nextOk_of_run hsize hrun1) hex hmo
  rw [e] at e2
  cases e2
  exact ⟨d2.steps, hne, by rw [hstep, d2.regs]⟩

/-- **An instruction along the reference keeps the cells used within its image**: from a state on
the reference run, the reference step executes it, which reads every cell it touches. -/
theorem used_ref {prog : LeanIsaProgram} {adv : Advice} {κ n : ℕ} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {C : Ctx}
    (hκ : κ ≤ 28) (hC : Ctx.of prog adv = .ok C) {s s' : St} {op : Op} (hs : Fine (refMem img) s)
    (hon : OnRef prog img free n s) (hop : C.ops[s.pc]? = some op) (e : runOp C s op = .ok s')
    (hu : s.mem.used ≤ 2 ^ κ) : s'.mem.used ≤ 2 ^ κ := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hdec := hdecC s.pc hpc2 hpc
  rw [hop'] at hdec
  obtain ⟨r1, -, -, -, hstep, -⟩ := onRef_step hon
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
  exact runOp_used hκ hs hdec e hstep hu

/-! ## The pointers -/

/-- **A taken `JUMP`'s frame is a power**, at each state of the tracks: the next frame of the tree
track, an honest instance's. -/
theorem ptrPow_X {Y : Ref → St → Prop} {A : FnId → FnAl} (hP : ProgAl guestProgram coreProgram A)
    (hmain : entOf A fn_idx% «main» = mainEntry) (hJ : JumpCellsAt A) (hO : OutLt Y) {r : Ref} (hr : r.Ok)
    {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {s : St} {op : Op} (hon : OnRun (XOf Y) r s)
    (hop : C.ops[s.pc]? = some op) : PtrPow (refMem r.img) s op := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  cases op with
  | jump c d f =>
    intro hnz
    rcases hon.1.1 with ⟨hlt, hpc, -⟩ | ⟨hge, hrun⟩
    · obtain ⟨k0, t, hset, -⟩ := op_pro hC (show s.pc < proLen by omega)
      rw [hop] at hset
      cases hset
    obtain ⟨r1, k, hk, hne, hstep, hrun1⟩ := onRef_step hon.2.2
    have hfp1 := jump_fp hκ hC hon.2.1 hop hstep hnz
    cases k with
    | zero =>
      have h1 : r1.fp = fpFinal := congrArg Registers.fp (Option.some.inj hrun1)
      exact ⟨0, by norm_num, by rw [← hfp1, h1, pow_zero]⟩
    | succ k =>
      obtain ⟨tr, htr⟩ := traceRef hP hmain hr (hJ r hr) (run_main hon hrun)
      obtain ⟨h1, h2⟩ := htr (s.steps - proLen + 1) (by omega)
      rw [Bridge.run_of_step hrun hne hstep, Option.some.injEq] at h1
      obtain ⟨e, st', hst, hE, hfp, -⟩ := h2.top
      have := inst_fp_lt hr hE.mem
      refine ⟨(tr (s.steps - proLen + 1)).2.1, by unfold maxCells at this; omega, ?_⟩
      rw [← hfp1, h1]
  | keccak ins out imm f => exact hO r hr C hC s ins out imm f hon hop
  | _ => trivial

/-- **A `KECCAK` taking a hinted value takes the reference's**, after its pc's hints: the pending entry is the
machine's (`YFree`, `freeAt_ref`), whose value the reference run's hinted values give at the step's registers
(`Ref.Ok.free`). -/
theorem free_X {Y : Ref → St → Prop} {r : Ref} (hr : r.Ok) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    {s s1 : St} (hon : OnRun (XOf Y) r s) (hYs : YFree r s) {ins : Array ℕ} {out : ℕ} {imm : K} {f : KeccakFlags}
    (hop : C.ops[s.pc]? = some (.keccak ins out imm f)) (hf : f.free = true)
    (e1 : ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1) :
    kHint f s1.free = some (r.free ⟨Parameters.g ^ s.pc, Parameters.g ^ s.fp⟩) := by
  obtain ⟨hsome, hfr⟩ :=
    freeAt_ref hC hon.2.2.lt hon.2.2.fromInitial (hYs C hC) (hr.free C hC).1 hop hf e1
  obtain ⟨fp', hrun', hval⟩ := (hr.free C hC).2 s.steps s.pc ins out imm f
    (refPcs_getElem? hC hop hon.2.2.lt hon.2.2.fromInitial) hop hf
  rw [hon.2.2.fromInitial] at hrun'
  rw [Option.some.inj hrun', hval, ← hfr]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  simp [kFree, hf, hv]

/-- **`RefOk` at each state of the tracks**, after the pc's hints, the stream-write cells written. -/
theorem refOk_X {Y : Ref → St → Prop} {A : FnId → FnAl} (hP : ProgAl guestProgram coreProgram A)
    (hmain : entOf A fn_idx% «main» = mainEntry) (hJ : JumpCellsAt A) (hO : OutLt Y)
    (hYF : ∀ r s, Y r s → YFree r s) {r : Ref} (hr : r.Ok) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    {s s1 : St} {op : Op} (hon : OnRun (XOf Y) r s) (hop : C.ops[s.pc]? = some op)
    (e1 : ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1) (hm : Moves (refMem r.img) s s1)
    (hsw : SwW s1 op) : RefOk (refMem r.img) s1 op :=
  refOk_of_pow (logMemorySize_le_28 (e := r.exec) hr.size) hC hon.2.1 hon.2.2 hop
    (ptrPow_X hP hmain hJ hO hr hC hon hop) hm hsw
    fun _ _ _ _ he hf ↦ by subst he; exact free_X hr hC hon (hYF r s hon.1.2.2) hop hf e1

/-- **A `KECCAK` that writes reads its output run's first cells on the reference**, so the run starts below
`maxCells`. -/
theorem outLt_ref {prog : LeanIsaProgram} {adv : Advice} {κ n : ℕ} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {C : Ctx} (hκ : κ ≤ 28) (hC : Ctx.of prog adv = .ok C) {s : St}
    (hs : Fine (refMem img) s) (hon : OnRef prog img free n s) {ins : Array ℕ} {out : ℕ} {imm : K}
    {f : KeccakFlags} (hop : C.ops[s.pc]? = some (.keccak ins out imm f)) (hW : (f.st || f.w0 || f.w1) = true) :
    s.fp + out < maxCells := by
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  obtain ⟨r1, -, -, -, hstep, -⟩ := onRef_step hon
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hsm := ctx_small hC s.pc hpc
  rw [hop'] at hsm
  have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
  have hdec := hdecC s.pc hpc2 hpc
  rw [hop'] at hdec
  rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
  generalize prog.instructions ⟨s.pc, hpc2⟩ = i at hstep hdec
  cases i <;> simp only [OpOf] at hdec
  obtain ⟨rfl, rfl, hout, -⟩ := hdec
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hstep
  obtain ⟨cells, -, input, -, hw⟩ := hstep
  have hrd := refRd_img hκ img
  have hrdx : ∀ j < 13, ∀ v, img.read (Parameters.g ^ (s.fp + (out + j))) = some v →
      s.fp + (out + j) < maxCells := fun j hj v hv ↦
    (hrd _ _ (by have := hs.fp; have := hsm.2; unfold maxCells at *; omega) hv).1
  have hfo0 : Parameters.g ^ s.fp * (Parameters.g ^ out) = Parameters.g ^ (s.fp + (out + 0)) := by
    rw [← pow_add, Nat.add_zero]
  have hfo1 : Parameters.g ^ s.fp * (Parameters.g * Parameters.g ^ out) =
      Parameters.g ^ (s.fp + (out + 1)) := by
    rw [← pow_succ', ← pow_add]
  have hfoj : ∀ j : ℕ, Parameters.g ^ s.fp * (Parameters.g ^ j * Parameters.g ^ out) =
      Parameters.g ^ (s.fp + (out + j)) := fun j ↦ by rw [← pow_add, ← pow_add, Nat.add_comm j out]
  rw [← hout] at hw
  cases hst : f.st
  · simp only [hst, Bool.false_eq_true, ↓reduceIte] at hw
    rcases hsw' : f.sw with _ | c
    · simp only [hsw'] at hw
      cases hw0 : f.w0
      · have hw1 : f.w1 = true := by simpa [hst, hw0] using hW
        have h : img.read (Parameters.g ^ s.fp * (Parameters.g * Parameters.g ^ out)) =
            some (secondOutputCell f.trunc (keccakF1600 input)) := by
          by_contra hn; simp [hw0, hw1, guard, hn] at hw
        rw [hfo1] at h
        have := hrdx 1 (by norm_num) _ h
        omega
      · have h : img.read (Parameters.g ^ s.fp * Parameters.g ^ out) =
            some (firstOutputCell (keccakF1600 input)) := by
          by_contra hn; simp [hw0, guard, hn] at hw
        rw [show Parameters.g ^ s.fp * Parameters.g ^ out = Parameters.g ^ (s.fp + (out + 0)) from hfo0] at h
        have := hrdx 0 (by norm_num) _ h
        omega
    · simp only [hsw', Option.bind_eq_some_iff] at hw
      obtain ⟨a, ha, -⟩ := hw
      rw [hfo0] at ha
      have := hrdx 0 (by norm_num) _ ha
      omega
  · simp only [hst, ↓reduceIte] at hw
    have hg : ∀ c : Fin 13, img.read (Parameters.g ^ s.fp * (Parameters.g ^ c.val * Parameters.g ^ out)) =
        some (cellsOfState (keccakF1600 input) f.outOdd c) := by
      by_contra hn; simp [guard, hn] at hw
    have h := hg 0
    rw [hfoj] at h
    have := hrdx 0 (by norm_num) _ h
    omega

/-- **Every `KECCAK`'s output run starts below `maxCells`**, at each state of the tracks, every guest `KECCAK`
writing a cell of it (`KeccakOutWritten`). -/
theorem outLt_all (hW : KeccakOutWritten) (Y : Ref → St → Prop) : OutLt Y :=
  fun r hr C hC s ins out imm f hon hop ↦
    outLt_ref (logMemorySize_le_28 (e := r.exec) hr.size) hC hon.2.1 hon.2.2 hop
      (hW r.adv C hC s.pc ins out imm f hop)

/-- **Each step keeps the cells used within the reference's `2^κ`**, at each state of the tracks. -/
theorem used_X {Y : Ref → St → Prop} (hU : HintsUsed Y) {r : Ref} (hr : r.Ok) {C : Ctx}
    (hC : Ctx.of guestProgram r.adv = .ok C) {s : St} {op : Op} {s1 s' : St} (hon : OnRun (XOf Y) r s)
    (hop : C.ops[s.pc]? = some op) (e1 : ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1)
    (hm : Moves (refMem r.img) s s1) (e : runOp C s1 op = .ok s') : s'.mem.used ≤ 2 ^ r.κ :=
  used_ref (logMemorySize_le_28 (e := r.exec) hr.size) hC hm.fine (onRef_moves hm hon.2.2)
    (by rw [hm.pc]; exact hop) e (hU r hr C hC s s1 hon e1 hm)

/-! ## The step -/

/-- **Each step keeps the tracks' invariant**, its instruction moded: the executor's instruction
goes to the reference step's registers and touches only cells it reads. -/
theorem keep_X {Y : Ref → St → Prop} (hU : HintsUsed Y) (hY : KeepY Y) {r : Ref} (hr : r.Ok)
    {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {s : St} {op : Op}
    {s1 s' : St} (hon : OnRun (XOf Y) r s) (hop : C.ops[s.pc]? = some op)
    (e1 : ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1) (hm : Moves (refMem r.img) s s1)
    (hmo : OpModed (refMem r.img) s1 op) (e : runOp C s1 op = .ok s') : XOf Y r { s' with steps := s'.steps + 1 } := by
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨hst1, hne, hstep⟩ := step_ref hκ hC hm.fine (onRef_moves hm hon.2.2) (by rw [hm.pc]; exact hop) hmo e
  refine ⟨?_, used_X (s' := s') hU hr hC hon hop e1 hm e, hY r hr C hC s op s1 s' hon hop e1 hm hmo e⟩
  have hst : s'.steps = s.steps := hst1.trans hm.steps
  rcases hon.1.1 with ⟨hlt, hpc, hfp⟩ | ⟨hge, hrun⟩
  · obtain ⟨k0, t, hset, -⟩ := op_pro hC (show s.pc < proLen by omega)
    rw [hop] at hset
    cases hset
    obtain ⟨hpc', hfp'⟩ := runOp_set e
    rw [hm.pc] at hpc'
    rw [hm.fp] at hfp'
    by_cases hlast : s.steps + 1 < proLen
    · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · refine Or.inr ⟨by dsimp only; omega, ?_⟩
      have h1 : s'.steps + 1 - proLen = 0 := by omega
      have h2 : s'.pc = mainEntry := by show s'.pc = proLen; omega
      dsimp only
      rw [h1, run_zero, h2, hfp', hfp]
  · refine Or.inr ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [show s'.steps + 1 - proLen = s.steps - proLen + 1 by omega]
    rw [hm.pc, hm.fp] at hstep hne
    exact Bridge.run_of_step hrun hne hstep

/-! ## The rest -/

/-- **The tracks' invariant at the executor's initial state.** -/
theorem init_X {Y : Ref → St → Prop} (hY : InitY Y) {r : Ref} (hr : r.Ok) {C : Ctx} {m : Mem}
    (hC : Ctx.of guestProgram r.adv = .ok C) (hm : initMem r.adv r.input = .ok m) : XOf Y r (initSt C r.adv m) := by
  refine ⟨Or.inl ⟨proLen_pos, rfl, rfl⟩, ?_, hY r hr C m hC hm⟩
  show m.used ≤ _
  unfold initMem at hm
  obtain ⟨m0, h0, h1⟩ := bind_ok.mp hm
  rw [put_used h1, put_used h0]
  have h23 : 2 ^ 23 ≤ 2 ^ r.κ := Nat.pow_le_pow_right (by norm_num) (Memory.twentyThree_le_logMem _)
  have hmf : r.adv.mainFrame < 2 ^ 23 := (by decide : Data.adviceMainFrame < 2 ^ 23)
  norm_num at h23 hmf ⊢
  omega

/-- **The tree track at a state of the tracks**, past the prologue: a state of the track at the
state's own pc and frame. -/
theorem trackAt_X {Y : Ref → St → Prop} {A : FnId → FnAl} (hP : ProgAl guestProgram coreProgram A)
    (hmain : entOf A fn_idx% «main» = mainEntry) (hJ : JumpCellsAt A) (hL : AlLayout A) {r : Ref} (hr : r.Ok) {s : St}
    (hon : OnRun (XOf Y) r s) (hge : proLen ≤ s.steps) (hpc : s.pc < 2 ^ guestProgram.logSize) :
    ∃ done e st, RefTrack A r s.pc s.fp (done, e :: st) := by
  rcases hon.1.1 with ⟨hlt, -, -⟩ | ⟨-, hrun⟩
  · omega
  obtain ⟨tr, htr⟩ := traceRef hP hmain hr (hJ r hr) (run_main hon hrun)
  obtain ⟨h1, h2⟩ := htr (s.steps - proLen) (by have := hon.2.2.1; omega)
  rw [hrun, Option.some.injEq] at h1
  obtain ⟨e, st', hst, hE, hfp, hat⟩ := h2.top
  have hlt := (entry_of_atPc hP hL hE hat).1
  have hfpe := inst_fp_lt hr hE.mem
  have hpcE : s.pc = (tr (s.steps - proLen)).1 :=
    gpow_inj (by rw [guest_logSize] at hpc; omega) (by rw [guest_logSize] at hlt; omega)
      (congrArg Registers.pc h1)
  have hfpE : s.fp = (tr (s.steps - proLen)).2.1 := by
    have := hon.2.1.fp
    unfold maxCells at this hfpe
    exact gpow_inj (by omega) (by omega) (congrArg Registers.fp h1)
  refine ⟨(tr (s.steps - proLen)).2.2.1, e, st', ?_⟩
  rw [hpcE, hfpE, ← hst]
  exact h2

/-! ## The assembly -/

end

end LeanVM.Guest.EndExec
