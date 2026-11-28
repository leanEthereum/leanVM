/-
  LeanVM.Guest.EndExecDefs

  What the executor's completeness on the guest rests on (`ExecGaps`) and the facts its tracks read
  (`logMemorySize_le_28`, `ModeCerts`, `OnRun`, `CoreHonAll`), apart from the chain (`EndExec.lean`),
  which waits for the reference run's existence and the budget.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.Budget.ClosedDefs
public import LeanVM.Guest.ExecDecodable
public import LeanVM.Guest.Mode.ResRef
public import LeanVM.Guest.CoreMode.Route
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)
open LeanVM.Guest.Mode
open LeanVM.Prover.Exec
open scoped ENNReal

@[expose] public section

/-! ## From the committed size -/

/-- **A run's steps are its instructions**, counted by opcode. -/
theorem steps_le_counts {κ : ℕ} {prog : LeanIsaProgram} {M : MemoryImage κ} :
    ∀ (n : ℕ) (r r' : Registers K), run prog M n r = some r' →
      n ≤ opcodeCountInRun prog M .xor n r + opcodeCountInRun prog M .mulNative n r +
        opcodeCountInRun prog M .setConstant n r + opcodeCountInRun prog M .deref n r +
        opcodeCountInRun prog M .jump n r + opcodeCountInRun prog M .keccak n r
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, r, r', h => by
    rw [run] at h
    split_ifs at h
    cases hs : Semantics.step prog M r with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some r1 =>
      rw [hs] at h
      have ih := steps_le_counts n r1 r' h
      cases hf : prog.fetch r.pc with
      | none => rw [Semantics.step, hf] at hs; exact absurd hs (by simp)
      | some ins =>
        simp only [opcodeCountInRun, hf, hs]
        cases ins <;> simp only [LeanIsaInstruction.opcode] <;> simp <;> omega

/-- **The committed size counts the memory thrice and each instruction at least seven times.** -/
theorem committedSize_ge {prog : LeanIsaProgram} (e : Execution prog) :
    3 * 2 ^ e.logMemorySize + 7 * (e.opcodeCount .xor + e.opcodeCount .mulNative +
      e.opcodeCount .setConstant + e.opcodeCount .deref + e.opcodeCount .jump +
      e.opcodeCount .keccak) ≤ e.committedSize := by
  have hle : ∀ op, e.opcodeCount op ≤ 2 ^ Nat.clog 2 (e.opcodeCount op) := fun op ↦
    Nat.le_pow_clog (by norm_num) _
  have hk : 2 ^ Nat.clog 2 (e.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h1 := hle .xor
  have h2 := hle .mulNative
  have h3 := hle .setConstant
  have h4 := hle .deref
  have h5 := hle .jump
  have h6 := hle .keccak
  simp only [Execution.committedSize]
  generalize 2 ^ e.logMemorySize = a at *
  generalize 2 ^ prog.logSize = b at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .xor) = c at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .mulNative) = d at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .setConstant) = f at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .deref) = i at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .jump) = j at *
  generalize 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 = k at *
  generalize 2 ^ Nat.clog 2 (e.opcodeCount .keccak) = q at *
  omega

/-- **An execution within `2^30` committed cells has at most `maxSteps` steps.** -/
theorem stepCount_le_maxSteps {prog : LeanIsaProgram} {input : PublicInput} {e : Execution prog}
    (hv : ValidExecution prog input e) (hs : e.committedSize ≤ 2 ^ 30) : e.stepCount ≤ maxSteps := by
  have h : e.stepCount ≤ e.opcodeCount .xor + e.opcodeCount .mulNative + e.opcodeCount .setConstant +
      e.opcodeCount .deref + e.opcodeCount .jump + e.opcodeCount .keccak := steps_le_counts _ _ _ hv.2
  have := committedSize_ge e
  unfold maxSteps
  omega

/-- **An execution within `2^30` committed cells has at most `2^28` words.** -/
theorem logMemorySize_le_28 {prog : LeanIsaProgram} {e : Execution prog}
    (hs : e.committedSize ≤ 2 ^ 30) : e.logMemorySize ≤ 28 := by
  by_contra h
  have : 2 ^ 29 ≤ 2 ^ e.logMemorySize := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := committedSize_ge e
  omega

/-! ## The certificates -/

/-- **The certificates, closed**: each is a guest function's (its code and entry), its operands below
`2^28`, its frame meeting its interface (`FnSpec`: the core route's, its core data
among `T`, each the deployed guest's, `CfOk`); and they are tied to each other as `ProgOk` asks. -/
structure ModeCerts (Ks : List Mode.Cert) (Km : Mode.Cert) (E0 : Mode.Env) : Prop where
  fn : ∀ K ∈ Ks, ∃ f ∈ Data.functions, K.code = f.code ∧ K.F.entry = f.entryPc ∧
    K.code.all offSmall = true
  spec : ∃ (tab : List CoreMode.HcEnt) (T : List CoreMode.CFun), (∀ Cf ∈ T, CoreMode.CfOk Cf) ∧
    (∀ K ∈ Ks, FnSpec tab T K) ∧ CoreMode.hcNone tab Km.F.entry = true
  ne : ∀ K ∈ Ks, 0 < K.code.length
  uniq : ∀ K ∈ Ks, ∀ K' ∈ Ks, K.F.entry = K'.F.entry → K = K'
  sigs : ∀ K ∈ Ks, ∀ t G, K.E.sigs.get t = some G →
    ∃ K' ∈ Ks, K'.F.entry = t ∧ K'.F.sig = G ∧ K'.F.main = false
  env : ∀ K ∈ Ks, K.E.pows = E0.pows ∧ K.E.jt = E0.jt ∧ K.E.jtLo = E0.jtLo ∧ K.E.jtHi = E0.jtHi ∧
    K.E.halt = E0.halt
  pows : E0.pows.Ok
  jt : ∀ d e, E0.jt.get d = some e → e < 2 ^ 62
  halt : E0.halt = 2 ^ guestProgram.logSize - 1
  main : Km ∈ Ks
  mainF : Km.F.main = true
  mainRet : ∀ (i c : ℕ), Km.code[i]? ≠ some (OffsetInstruction.jump c 0 1)
  mainTerm : Km.F.sig.term = []
  termFr : ∀ K ∈ Ks, Mode.termFr K.F.sig = true

/-- **The certificates tied to the executor**, run on any advice. -/
theorem progOk_of {Ks : List Mode.Cert} {Km : Mode.Cert} {E0 : Mode.Env} (h : ModeCerts Ks Km E0) {adv : Advice}
    {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) : ProgOk guestProgram C Ks Km E0 where
  ok K hK := by
    obtain ⟨f, hf, hcode, hentry, hs⟩ := h.fn K hK
    exact codeOk_fn hC hf hcode hentry hs
  ne := h.ne
  uniq := h.uniq
  sigs := h.sigs
  env := h.env
  pows := h.pows
  jt := h.jt
  halt := h.halt
  main := h.main
  mainF := h.mainF
  mainRet := h.mainRet
  mainTerm := h.mainTerm

/-! ## What the executor's completeness rests on -/

/-- An allocation hint: a frame's or a buffer's base, or a cell's address. -/
def isAllocHint : Prover.Exec.Hint → Bool
  | .frameAddress .. | .allocFrames .. | .alloc .. | .allocDyn .. | .allocArm .. | .cellAddress .. => true
  | _ => false

/-- A witness hint: an entry popped from a stream. -/
def isWitnessHint : Prover.Exec.Hint → Bool
  | .witnessStack .. | .witnessHeap .. => true
  | _ => false

/-- **A step's premises on the reference**: at a state of the node's run on its reference with `X`,
fine against the reference memory, the executor's tables `C` for the guest's advice. -/
abbrev OnRun (X : Ref → St → Prop) (r : Ref) (s : St) : Prop :=
  X r s ∧ Fine (refMem r.img) s ∧ OnRef guestProgram r.img r.n s

/-- **The termination facts on the reference**: at each function's entry on the reference run, each
termination fact holds of the reference memory at the frame. -/
def TermRef (Ks : List Mode.Cert) (X : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ K ∈ Ks, ∀ s, OnRun X r s → s.pc = K.F.entry → ∀ p ∈ K.F.sig.term,
    RIn (refMem r.img) s.fp (.lt p.1 p.2) → RRes (refMem r.img) s.fp (.lt p.1 p.2)

/-- **A termination fact from the reference**, its cells written. -/
theorem term_of_ref {Ks : List Mode.Cert} {X : Ref → St → Prop} (h : TermRef Ks X) {r : Ref} (hr : r.Ok)
    {K : Mode.Cert} (hK : K ∈ Ks) {s : St} (hon : OnRun X r s) (hpc : s.pc = K.F.entry)
    {p : Mode.Idx × Mode.Idx} (hp : p ∈ K.F.sig.term) (hin : ResIn s (.lt p.1 p.2)) : LTF s p.1 p.2 :=
  resHolds_of_ref hon.2.1.agree hin (h r hr K hK s hon hpc p hp (rin_of hon.2.1.agree hin))

theorem idxIn_fr {es : List ℕ} {s : St} (hw : ∀ o ∈ es, s.mem.written (s.fp + o) = true) :
    ∀ {i : Mode.Idx}, idxFr es i = true → IdxIn s i
  | .num _, _ => trivial
  | .ex (.fr o) _, h => Mem.get_of_written (hw o (of_decide_eq_true h))
  | .ex (.hp _ _) _, h => absurd h (by simp [idxFr])

/-- **The termination facts at an entry from the reference**, read off its written entry cells. -/
theorem term_of_ref_entry {Ks : List Mode.Cert} {X : Ref → St → Prop} (h : TermRef Ks X) {r : Ref}
    (hr : r.Ok) {K : Mode.Cert} (hK : K ∈ Ks) (hfr : termFr K.F.sig = true) {s : St} (hon : OnRun X r s)
    (hpc : s.pc = K.F.entry) (hw : ∀ o ∈ K.F.sig.entry, s.mem.written (s.fp + o) = true) :
    ∀ p ∈ K.F.sig.term, LTF s p.1 p.2 := fun p hp ↦ by
  have := List.all_eq_true.mp hfr p hp
  rw [Bool.and_eq_true] at this
  exact term_of_ref h hr hK hon hpc hp ⟨idxIn_fr hw this.1, idxIn_fr hw this.2⟩

/-- **Each frame of a function on the core route has an honest valuation**: for core data of the
deployed guest at a function's entry, at each state of its run on a reference run. -/
def CoreHonAll (Ks : List Mode.Cert) (X : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ K ∈ Ks, ∀ Cf, CoreMode.CfOk Cf → Cf.frame.entry = K.F.entry →
    CoreMode.CoreHon r.img (OnRun X r) K Cf

/-- **What the executor's completeness on the guest rests on**, every field proved by `execGaps`
(`EndExecFinal.lean`), for the certificates `Ks` (`main`'s `Km`, their program `E0`), the other tracks' invariant `X` and the
prologue's states `Pro`, each read at a node's reference run `r` (`Ref.Ok`) and the executor's
tables `C` for its advice. `X` is read at the states where an instruction starts, before its hints;
a hint's obligation is at the state its predecessors at that pc reach. -/
structure ExecGaps (Ks : List Mode.Cert) (Km : Mode.Cert) (E0 : Mode.Env) (X Pro : Ref → St → Prop) : Prop where
  /-- Every function the run enters meets its frame interface (`FnSpec`: the core route's, its
  checks kernel-checked), its certificate tied to the others (`CoreMode.coreFacts`, `assemble`). -/
  certs : ModeCerts Ks Km E0
  /-- The children's loop, `main_loop2` and `main_loop3` complete by trees exact on the memory
  (the exactness track: `Budget.mainExactHyp_of_l5`, the children's loop's E form). -/
  mainExact : Budget.MainExactHyp
  /-- Each allocation hint's needs once its inputs are written, after the pc's hints before it: a
  reservation at the bump pointer, below `maxCells`, of the size the tree allocates there (the
  allocation track: `YAlloc` in `X`, the compiler's reservation order). -/
  hintAlloc : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun X r s → ∀ pre h post,
    (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → isAllocHint h = true → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each witness hint pops the next entry of its stream, the reference's words at its
  destination, after the pc's hints before it (the hint bridge: the alignment's soundness pairing
  each ISA hint with its core atom on the instance's path, and the tree track's cursor,
  `TrackOk.witness_next`, in `X`). -/
  hintWitness : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun X r s → ∀ pre h post,
    (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → isWitnessHint h = true → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each computed hint's destination holds, on the reference, its formula of its inputs, at any
  state the pc's hints reach (the hint bridge with the tree's exactness, `Ref.Ok.tree`'s `ExactAt`). -/
  hintComputed : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s h, OnRun X r s →
    h ∈ (C.hints[s.pc]?).getD [] → isAllocHint h = false → isWitnessHint h = false → ∀ s1,
    Moves (refMem r.img) s s1 → HintIn s1 h → HintOk C (refMem r.img) s1 h
  /-- Each certificate's residuals hold of the reference at the state's frame (the residuals by
  family: `ResFam`'s obligations from the honest-child hypotheses, `WalkKnown`, `LoadsIn` and
  `BufsOk`). -/
  res : ∀ r, r.Ok → ResRef guestProgram r.img r.n Ks (X r)
  /-- Each function's termination facts at its entry, on the reference (from the loops' instances
  in the honest tree, through the frame-to-instance map in `X`). -/
  term : TermRef Ks X
  /-- A `DEREF`'s pointer and a taken `JUMP`'s frame are powers below `maxCells` on the reference
  (`RefOk`, from the reference step, as `ref_mul` reads a `MUL`). -/
  ref : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op, OnRun X r s →
    C.ops[s.pc]? = some op → RefOk (refMem r.img) s op
  /-- Each step, its hints and its instruction, keeps `X` (the tree track along the reference run,
  `RefTrace`, and the allocation track). -/
  keepOp : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op s1 s', OnRun X r s →
    C.ops[s.pc]? = some op → ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
    Moves (refMem r.img) s s1 → runOp C s1 op = .ok s' → X r { s' with steps := s'.steps + 1 }
  /-- `__jump_tables`' straight-line `SET`s write the jump table and fall into `main`'s entry
  (the prologue). -/
  pro : ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op, OnRun X r s → Pro r s →
    C.ops[s.pc]? = some op →
    StepOk C (refMem r.img) (fun s' ↦ Pro r s' ∨ StartMain Km E0 s') op ((C.hints[s.pc]?).getD []) s
  /-- `X` and the prologue at the executor's initial state. -/
  init : ∀ r, r.Ok → ∀ C m, Ctx.of guestProgram r.adv = .ok C → initMem r.adv r.input = .ok m →
    X r (initSt C r.adv m) ∧ Pro r (initSt C r.adv m)
  /-- `X` keeps the cells the run touches within the reference's `2^κ`. -/
  used : ∀ r, r.Ok → ∀ s, X r s → s.mem.used ≤ 2 ^ r.κ
  /-- Each frame of a function on the core route has an honest valuation, at each state of its
  run (the tree track's frame-to-instance map, `X`, and what the completeness check reads of the
  frame, `FrameHolds`). -/
  core : CoreHonAll Ks X

end

end LeanVM.Guest.EndExec
