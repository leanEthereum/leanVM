module

import LeanVM.Prover.ExecuteCompleteKeccak
import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteOp
import LeanVM.Prover.ExecuteKeccak
import LeanVM.Semantics.Lemmas
import Mathlib.Tactic.NormNum
import Common.FieldLaws
public import Statement.LeanIsa

/-!
# Two runs that step alike

`SameSteps prog M fM rd fR n r`: along `n` steps of the run on `M` with the hinted values `fM`
from `r`, each step steps alike on `rd` with the hinted values `fR`. Two runs that step alike count
the same instructions (`opcodeCountInRun_congr`).
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- Along `n` steps of the run on `M` with the hinted values `fM` from `r`, each step steps alike
on `rd` with the hinted values `fR`. -/
def SameSteps {κ : ℕ} (prog : LeanIsaProgram) (M : MemoryImage κ)
    (fM : Registers K → Vector UInt8 18) (rd : K → Option E) (fR : Registers K → Vector UInt8 18) :
    ℕ → Registers K → Prop
  | 0, _ => True
  | n + 1, r => ∃ r', LeanVM.Semantics.step prog M fM r = some r' ∧
      (prog.fetch r.pc >>= executeWith rd fR r) = some r' ∧ SameSteps prog M fM rd fR n r'

/-- Runs that step alike count the same instructions. -/
theorem opcodeCountInRun_congr {κ κ' : ℕ} {prog : LeanIsaProgram} {M : MemoryImage κ}
    {M' : MemoryImage κ'} {fM fR : Registers K → Vector UInt8 18} (op : Opcode) :
    ∀ (n : ℕ) (r : Registers K), SameSteps prog M fM M'.read fR n r →
      opcodeCountInRun prog M' fR op n r = opcodeCountInRun prog M fM op n r
  | 0, _, _ => rfl
  | n + 1, r, ⟨r', h1, h2, h3⟩ => by
    have hs : LeanVM.Semantics.step prog M' fR r = some r' := h2
    rw [opcodeCountInRun, opcodeCountInRun, hs, h1]
    cases prog.fetch r.pc with
    | none => rfl
    | some ins => exact congrArg _ (opcodeCountInRun_congr op n r' h3)

end

end LeanVM.Prover.Exec

/-!
# The executor is complete

`execute_complete`: given a valid execution of `n ≤ maxSteps` steps on `2^κ ≤ 2^28` words, operands
that are powers below `2^28`, and an invariant `Inv` of the executor's states that holds initially
and satisfies `InvRule` (along each step, every hint's needs `HintOk` and the instruction's
modedness `OpModed` hold, and `Inv` holds after it), the executor returns an execution of `n` steps
whose memory is the reference's wherever it is not zero. The run follows the reference
(`loop_complete`), each step its hints (`hints_complete`) and then its instruction
(`runOp_complete`).
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A decoded instruction completes. -/
theorem runOp_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E}
    {fr : Registers K → Vector UInt8 18} {r' : Registers K}
    {ins : LeanIsaInstruction} {op : Op} (hs : Fine M s) (hrd : RefRd rd M) (hop : OpOf ins op)
    (hsm : OpSmall op) (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd fr ⟨g ^ s.pc, g ^ s.fp⟩ ins = some r') (hmo : OpModed M s op) :
    ∃ s', runOp C s op = .ok s' ∧ OpDone C M s s' r' := by
  cases op <;> cases ins <;> simp only [OpOf] at hop
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact xor_complete hs hrd hsm hpc hsz hnext hex hmo
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact mul_complete hs hrd hsm hpc hsz hnext hex hmo
  · obtain ⟨rfl, rfl⟩ := hop; exact set_complete hs hrd hsm hpc hsz hnext hex
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop; exact deref_complete hs hrd hsm hpc hsz hnext hex hmo
  · obtain ⟨rfl, rfl, rfl⟩ := hop; exact jump_complete hs hrd hsm hpc hsz hnext hex hmo
  · obtain ⟨rfl, rfl, rfl, -⟩ := hop
    exact keccak_complete hs hpc hsz hnext hex hmo

/-! ## The invariant rule -/

/-- A step's obligations from state `s` on: each hint's needs at the state it runs from, then the
instruction's modedness, and `Inv` after the step. -/
def StepOk (C : Ctx) (M : ℕ → E) (Inv : St → Prop) (op : Op) : List Hint → St → Prop
  | [], s => OpModed M s op ∧
    ∀ s', runOp C s op = .ok s' → Fine M s' → s.mem ≤ s'.mem → Inv { s' with steps := s'.steps + 1 }
  | h :: hs, s => HintOk C M s h ∧
    ∀ s', runHint C s h = .ok s' → Moves M s s' → StepOk C M Inv op hs s'

/-- The reference run of `n` steps on `img` with the hinted values `free` passes through `s`'s
registers before its end: it reaches them in `s.steps` steps from the initial registers, and the
final registers from them. -/
structure OnRef {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ)
    (free : Registers K → Vector UInt8 18) (n : ℕ) (s : St) : Prop where
  lt : s.steps < n
  toFinal : run prog img free (n - s.steps) ⟨g ^ s.pc, g ^ s.fp⟩ = some (Registers.final prog)
  fromInitial : run prog img free s.steps Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩

/-- A step from registers the run reaches extends the run. -/
theorem run_succ_of_step {κ : ℕ} {prog : LeanIsaProgram} {img : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {m : ℕ} {r r1 : Registers K}
    (hpre : run prog img free m Registers.initial = some r) (hne : r ≠ Registers.final prog)
    (hs : LeanVM.Semantics.step prog img free r = some r1) :
    run prog img free (m + 1) Registers.initial = some r1 := by
  rw [run_add, hpre]
  show run prog img free 1 r = some r1
  rw [run_succ_of_ne_final hne, hs]
  rfl

/-- **The invariant rule**: from every state in `Inv`, fine and on the reference run, the step's
obligations hold, `Inv` after the step among them. -/
def InvRule {κ : ℕ} (prog : LeanIsaProgram) (img : MemoryImage κ)
    (free : Registers K → Vector UInt8 18) (n : ℕ) (C : Ctx) (M : ℕ → E) (Inv : St → Prop) : Prop :=
  ∀ s op, Inv s → Fine M s → OnRef prog img free n s → C.ops[s.pc]? = some op →
    StepOk C M Inv op (C.hints[s.pc]?.getD []) s

theorem hints_complete {C : Ctx} {M : ℕ → E} {Inv : St → Prop} {op : Op} :
    ∀ (l : List Hint) (s : St), Fine M s → StepOk C M Inv op l s →
      ∃ s1, l.foldlM (runHint C) s = .ok s1 ∧ Moves M s s1 ∧ StepOk C M Inv op [] s1
  | [], s, hs, h => ⟨s, rfl, ⟨hs, Mem.le_refl _, rfl, rfl, rfl, rfl⟩, h⟩
  | x :: l, s, hs, h => by
    obtain ⟨hx, hk⟩ := h
    obtain ⟨s1, e1, m1⟩ := runHint_complete hs hx
    obtain ⟨s2, e2, m2, h2⟩ := hints_complete l s1 m1.fine (hk s1 e1 m1)
    exact ⟨s2, by rw [List.foldlM_cons, e1, ok_bind]; exact e2, m1.trans m2, h2⟩

/-! ## The loop -/

theorem mapError_eq {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} (h : x = .ok a) :
    x.mapError f = .ok a := by
  rw [h]; rfl

theorem final_eq {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    {pc fp : ℕ} (hpc : pc < C.ops.size) (hfp : fp < maxCells)
    (h : (⟨g ^ pc, g ^ fp⟩ : Registers K) = Registers.final prog) :
    pc = C.ops.size - 1 ∧ fp = 0 := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at h
  refine ⟨?_, ?_⟩
  · rw [hsize]; rw [hsize] at hpc
    exact gpow_inj (by omega) (by omega) h.1
  · unfold maxCells at hfp
    exact gpow_inj (by omega) (by omega) (h.2.trans (pow_zero g).symm)

theorem nextOk_of_run {prog : LeanIsaProgram} {κ : ℕ} {img : MemoryImage κ} {C : Ctx}
    (hsize : C.ops.size = 2 ^ prog.logSize) {free : Registers K → Vector UInt8 18} {j : ℕ}
    {r : Registers K} (h : run prog img free j r = some (Registers.final prog)) : NextOk C r := by
  cases j with
  | zero =>
    rw [run_zero] at h
    cases h
    refine ⟨C.ops.size - 1, by rw [hsize]; exact Nat.sub_lt Nat.one_le_two_pow one_pos, ?_⟩
    rw [hsize]; rfl
  | succ j =>
    rw [run_succ] at h
    split_ifs at h
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, -⟩ := h
    unfold LeanVM.Semantics.step at h1
    rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
    obtain ⟨ins, h2, -⟩ := h1
    obtain ⟨i, hi, -⟩ := (LeanIsaProgram.fetch_eq_some_iff prog).mp h2
    exact ⟨i.val, by rw [hsize]; exact i.isLt, hi⟩

/-- The loop runs along the reference to its end: on every final memory extending its last state,
with hinted values giving every one it took, it steps as the reference does. -/
theorem loop_complete {prog : LeanIsaProgram} {κ n : ℕ} {img : MemoryImage κ} {C : Ctx}
    {fM : Registers K → Vector UInt8 18} {M : ℕ → E} {Inv : St → Prop}
    (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i])
    (hsmall : ∀ (i : ℕ) (hi : i < C.ops.size), OpSmall C.ops[i]) (hrd : RefRd img.read M)
    (hrule : InvRule prog img fM n C M Inv) :
    ∀ (j fuel : ℕ) (s : St), Fine M s → Inv s → s.pc < C.ops.size → s.steps + j = n → j ≤ fuel →
      run prog img fM s.steps Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩ →
      run prog img fM j ⟨g ^ s.pc, g ^ s.fp⟩ = some (Registers.final prog) →
      ∃ sf, loop C fuel s = .ok sf ∧ Fine M sf ∧ sf.steps = n ∧ Inv sf ∧ s.mem ≤ sf.mem ∧
        s.keccakFree.toList <+: sf.keccakFree.toList ∧
        ∀ M' rd (fR : Registers K → Vector UInt8 18), sf.mem ≤ M' → Final M' rd →
          (∀ x ∈ sf.keccakFree.toList, fR ⟨g ^ x.1, g ^ x.2.1⟩ = x.2.2) →
          SameSteps prog img fM rd fR j ⟨g ^ s.pc, g ^ s.fp⟩ := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  intro j
  induction j with
  | zero =>
    intro fuel s hs hinv hpc hn _ _ hrun
    rw [run_zero, Option.some.injEq] at hrun
    obtain ⟨h1, h2⟩ := final_eq hsize hpc hs.fp hrun
    refine ⟨s, ?_, hs, by omega, hinv, Mem.le_refl _, List.prefix_rfl, fun _ _ _ _ _ _ ↦ trivial⟩
    rw [loop.eq_def]
    dsimp only
    rw [ite_eq_left ⟨h1, h2⟩]
    rfl
  | succ j ih =>
    intro fuel s hs hinv hpc hn hj hpre hrun
    have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := fun h ↦ by
      rw [run_succ, ite_eq_left h] at hrun; cases hrun
    rw [run_succ_of_ne_final hne, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
    obtain ⟨r1, hstep, hrun1⟩ := hrun
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc
    have hstepR : LeanVM.Semantics.step prog img fM ⟨g ^ s.pc, g ^ s.fp⟩ = some r1 := hstep
    rw [step_of_fetch_eq_some (prog.fetch_gpow ⟨s.pc, hpc2⟩), LeanVM.Semantics.execute] at hstep
    have hop : C.ops[s.pc]? = some C.ops[s.pc] := Array.getElem?_eq_getElem hpc
    have hon : OnRef prog img fM n s := by
      refine ⟨by omega, ?_, hpre⟩
      rw [show n - s.steps = j + 1 by omega, run_succ_of_ne_final hne, hstepR]
      exact hrun1
    have hso := hrule s _ hinv hs hon hop
    obtain ⟨s1, e1, m1, ⟨hmo, hinv'⟩⟩ := hints_complete _ s hs hso
    have hex : executeWith img.read fM ⟨g ^ s1.pc, g ^ s1.fp⟩ (prog.instructions ⟨s.pc, hpc2⟩) =
        some r1 := by rw [m1.pc, m1.fp]; exact hstep
    obtain ⟨s2, e2, d2⟩ := runOp_complete m1.fine hrd (hdec s.pc hpc2 hpc) (hsmall s.pc hpc)
      (by rw [m1.pc]; exact hpc) hsz (nextOk_of_run hsize hrun1) hex hmo
    have hstepC : step C s = .ok { s2 with steps := s2.steps + 1 } := by
      unfold step
      dsimp only
      rw [mapError_eq e1, ok_bind, hop]
      dsimp only
      rw [mapError_eq e2, ok_bind]
      rfl
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨sf, ef, hf, hsf, hinvf, hlef, hpref, hsame⟩ := ih fuel { s2 with steps := s2.steps + 1 }
      (let h := d2.fine; ⟨h.agree, h.dl, h.small, h.fp⟩) (hinv' s2 e2 d2.fine d2.le) d2.pc
      (by dsimp only; rw [d2.steps, m1.steps]; omega) (by omega)
      (by dsimp only; rw [d2.steps, m1.steps, d2.regs]; exact run_succ_of_step hpre hne hstepR)
      (by dsimp only; rw [d2.regs]; exact hrun1)
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) ⟨hs.agree.wf, hs.dl⟩ hs.fp hpc
      (fun op hop ↦ by
        obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
        exact hdec s.pc hpc2 h) hstepC
    have hpre1 : s.keccakFree.toList <+:
        ({ s2 with steps := s2.steps + 1 } : St).keccakFree.toList := by
      rcases sp.keccakFree with h | ⟨v, h⟩
      · rw [h]
      · rw [h, Array.toList_push]
        exact List.prefix_append _ _
    refine ⟨sf, ?_, hf, hsf, hinvf, Mem.le_trans m1.le (Mem.le_trans d2.le hlef),
      hpre1.trans hpref, fun M' rd fR hM' hF hfR ↦ ⟨r1, hstepR, ?_, ?_⟩⟩
    · rw [loop.eq_def]
      dsimp only
      rw [ite_eq_right (fun h ↦ hne (by rw [h.1, h.2, hsize]; rfl)), ite_eq_right (by omega), hstepC,
        ok_bind]
      exact ef
    · change prog.fetch (g ^ s.pc) >>= executeWith rd fR ⟨g ^ s.pc, g ^ s.fp⟩ = _
      rw [show g ^ s.pc = addressOfIndex (⟨s.pc, hpc2⟩ : Fin (2 ^ prog.logSize)) from rfl,
        prog.fetch_gpow ⟨s.pc, hpc2⟩]
      refine (sp.exec M' rd fR (Mem.le_trans hlef hM') hF fun v hv ↦ ?_).trans
        (congrArg some d2.regs)
      refine hfR (s.pc, s.fp, v) (hpref.subset ?_)
      rw [hv, Array.toList_push]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [← d2.regs]
      exact hsame M' rd fR hM' hF hfR

/-! ## The run -/

/-- The reference memory by cell: `img`'s word, zero past it. -/
def refMem {κ : ℕ} (img : MemoryImage κ) (c : ℕ) : E := if h : c < 2 ^ κ then img ⟨c, h⟩ else 0

/-- The executor's initial memory: the public input in cells `0` and `1`. -/
def initMem (adv : Advice) (input : PublicInput) : Except Fault Mem :=
  ((⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ : Mem).put 0 input.word0).bind (·.put 1 input.word1)

/-- The executor's initial state on the memory `m`. -/
def initSt (C : Ctx) (adv : Advice) (m : Mem) : St :=
  ⟨m, Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0, #[], none⟩

theorem refRd_img {κ : ℕ} (hκ : κ ≤ 28) (img : MemoryImage κ) : RefRd img.read (refMem img) := by
  intro c v hc h
  obtain ⟨i, hi, hv⟩ := (MemoryImage.read_eq_some_iff (by omega) img).mp h
  have hi' : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hκ)
  have hci : c = i := gpow_inj (by omega) (by omega) hi
  subst hci
  refine ⟨by unfold maxCells; omega, ?_⟩
  unfold refMem
  rw [dite_eq_left i.isLt, ← hv]

theorem ctx_of_complete {prog : LeanIsaProgram} {adv : Advice}
    (hdec : ∀ i, Decodable (prog.instructions i)) : ∃ C, Ctx.of prog adv = .ok C := by
  have hops : (List.finRange (2 ^ prog.logSize)).mapM (fun i ↦ (decode (prog.instructions i)).elim
      (throw (i.val, Fault.badInstruction) : Except (ℕ × Fault) Op) pure) =
      .ok ((List.finRange (2 ^ prog.logSize)).map fun i ↦ (decode_complete (hdec i)).choose) :=
    exMapM_eq _ fun i _ ↦ by
      have h := (decode_complete (hdec i)).choose_spec
      generalize (decode_complete (hdec i)).choose = op at h ⊢
      rw [h]; rfl
  exact ⟨_, by unfold Ctx.of; rw [hops, ok_bind]; rfl⟩

theorem ctx_small {prog : LeanIsaProgram} {adv : Advice} {C : Ctx} (h : Ctx.of prog adv = .ok C) :
    ∀ (i : ℕ) (hi : i < C.ops.size), OpSmall C.ops[i] := by
  simp only [Ctx.of, bind_ok, pure_ok] at h
  obtain ⟨ops, hops, rfl⟩ := h
  have hf := exMapM_ok _ _ _ hops
  have hlen : ops.length = 2 ^ prog.logSize := by rw [← hf.length_eq, List.length_finRange]
  intro i hi
  have hi' : i < ops.length := by simpa using hi
  have h1 := forall₂_getElem hf (i := i) (by rw [List.length_finRange]; omega) hi'
  simp only [List.getElem_finRange, Fin.cast_mk] at h1
  cases hd : decode (prog.instructions ⟨i, by omega⟩) with
  | none => rw [hd] at h1; simp at h1
  | some op' =>
    rw [hd] at h1
    simp only [Option.elim, pure_ok] at h1
    simpa [← h1] using decode_small hd

/-- **The executor is complete** against a valid execution, given an invariant satisfying the
invariant rule: it runs the reference's instructions, and its memory is the least power of two
covering `used` at a state of the invariant. -/
theorem execute_complete_inv {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {κ n : ℕ}
    {img : MemoryImage κ} {rows : List (Registers K × Vector UInt8 18)} {Inv : St → Prop}
    (hκ : κ ≤ 28) (hn : n ≤ maxSteps) (hval : ValidExecution prog input ⟨κ, img, n, rows⟩)
    (hdec : ∀ i, Decodable (prog.instructions i)) (hmain : adv.mainFrame < maxCells)
    (hinit : ∀ C m, Ctx.of prog adv = .ok C → initMem adv input = .ok m → Inv (initSt C adv m))
    (hrule : ∀ C, Ctx.of prog adv = .ok C → InvRule prog img
      (⟨κ, img, n, rows⟩ : Execution prog).keccakFreeAt n C (refMem img) Inv) :
    ∃ t, execute prog input adv = .ok t ∧ t.stepCount = n ∧
      (∀ i, t.memory i = 0 ∨ t.memory i = refMem img i.val) ∧
      (∀ op, t.opcodeCount op = (⟨κ, img, n, rows⟩ : Execution prog).opcodeCount op) ∧
      ∃ s, Inv s ∧ t.logMemorySize = Nat.log2 s.mem.used.nextPowerOfTwo := by
  obtain ⟨C, hC⟩ := ctx_of_complete (adv := adv) hdec
  obtain ⟨hsize, hdecC⟩ := ctx_of_spec hC
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have hrd := refRd_img hκ img
  obtain ⟨⟨-, -, h0, h1⟩, hrun, -⟩ := hval
  have hM0 : refMem img 0 = input.word0 := (hrd 0 _ (by norm_num) h0).2
  have hM1 : refMem img 1 = input.word1 := (hrd 1 _ (by norm_num) h1).2
  have hA0 : Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (refMem img) :=
    ⟨⟨⟨fun c k h ↦ by simp [Mem.cellOf] at h, fun c h ↦ by simp [Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Mem.get] at h, fun c d k h ↦ by simp [Mem.cellOf] at h,
      fun c k h ↦ by simp [Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ maxCells by unfold maxCells at hmain ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  obtain ⟨m1, e1, a1, le1, -⟩ := hA0.put hM0 (by unfold maxCells; norm_num)
  obtain ⟨m2, e2, a2, le2, -⟩ := a1.put hM1 (by unfold maxCells; norm_num)
  have hinitm : initMem adv input = .ok m2 := by
    unfold initMem; rw [e1]; exact e2
  have hs0 : Fine (refMem img) (initSt C adv m2) :=
    ⟨a2, Dlog.ok_empty.grow _, Dlog.small_empty.grow (by unfold maxCells at hmain; omega),
      show 0 < maxCells by unfold maxCells; norm_num⟩
  have hinit0 : (⟨g ^ 0, g ^ 0⟩ : Registers K) = Registers.initial := by rw [pow_zero]; rfl
  obtain ⟨sf, ef, hf, hsf, hinvf, hlef, -, hsame⟩ := loop_complete hsize hdecC (ctx_small hC) hrd
    (hrule C hC) n maxSteps (initSt C adv m2) hs0 (hinit C m2 hC hinitm)
    (by rw [hsize]; exact Nat.one_le_two_pow) (Nat.zero_add n) hn
    (by show run _ _ _ 0 _ = some ⟨g ^ 0, g ^ 0⟩; rw [hinit0]; rfl)
    (by show run _ _ _ n ⟨g ^ 0, g ^ 0⟩ = _; rw [hinit0]; exact hrun)
  have hlinks : ∀ p ∈ sf.mem.links, sf.mem.peek p.1 = sf.mem.peek p.2 := fun p hp ↦ by
    unfold Mem.peek
    rw [((hf.agree.links p hp).2).get_eq]
  have ef' : loop C maxSteps ⟨m2, Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0,
      adv.mainFrame, ∅, 0, #[], none⟩ = .ok sf := ef
  have hex : execute prog input adv = .ok ⟨sf.mem.image.1, sf.mem.image.2, sf.steps,
      sf.keccakFree.toList.map fun (pc, fp, v) ↦ (⟨g ^ pc, g ^ fp⟩, v)⟩ := by
    unfold execute executeIn
    rw [hC, ok_bind]
    dsimp only
    rw [ite_eq_right (not_le.mpr hmain), e1]
    change (Except.mapError _ (m1.put 1 input.word1) >>= _) = _
    rw [mapError_eq e2, ok_bind, ef', ok_bind]
    rfl
  refine ⟨_, hex, hsf, fun i ↦ ?_, fun op ↦ ?_, sf, hinvf, rfl⟩
  · show sf.mem.peek i.val = 0 ∨ sf.mem.peek i.val = refMem img i.val
    unfold Mem.peek
    cases h : sf.mem.get i.val with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (hf.agree.get _ _ h).symm
  · have hu2 : 2 ≤ sf.mem.used :=
      le_trans (le_max_right _ _) (le_trans le1.used (le_trans le2.used hlef.used))
    have hF := final_image hf.agree.wf hu2 hf.agree.used hlinks
    have hkf := execute_keccakFreeAt hex
    show opcodeCountInRun prog sf.mem.image.snd (Execution.keccakFreeAt ⟨_, _, _, _⟩) op sf.steps
      Registers.initial = opcodeCountInRun prog img (Execution.keccakFreeAt ⟨_, _, _, _⟩) op n
      Registers.initial
    rw [hsf, ← hinit0]
    exact opcodeCountInRun_congr op n _ (hsame _ _ _ (Mem.le_refl _) hF fun x hx ↦
      hkf _ (List.mem_map_of_mem (f := fun (x : ℕ × ℕ × Vector UInt8 18) ↦
        ((⟨g ^ x.1, g ^ x.2.1⟩ : Registers K), x.2.2)) hx))

/-- **The executor is complete** against a valid execution, given an invariant satisfying the
invariant rule. -/
theorem execute_complete {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice} {κ n : ℕ}
    {img : MemoryImage κ} {rows : List (Registers K × Vector UInt8 18)} {Inv : St → Prop}
    (hκ : κ ≤ 28) (hn : n ≤ maxSteps) (hval : ValidExecution prog input ⟨κ, img, n, rows⟩)
    (hdec : ∀ i, Decodable (prog.instructions i)) (hmain : adv.mainFrame < maxCells)
    (hinit : ∀ C m, Ctx.of prog adv = .ok C → initMem adv input = .ok m → Inv (initSt C adv m))
    (hrule : ∀ C, Ctx.of prog adv = .ok C → InvRule prog img
      (⟨κ, img, n, rows⟩ : Execution prog).keccakFreeAt n C (refMem img) Inv) :
    ∃ t, execute prog input adv = .ok t ∧ t.stepCount = n ∧
      ∀ i, t.memory i = 0 ∨ t.memory i = refMem img i.val :=
  let ⟨t, he, hn, hm, _⟩ := execute_complete_inv hκ hn hval hdec hmain hinit hrule
  ⟨t, he, hn, hm⟩

end

end LeanVM.Prover.Exec
