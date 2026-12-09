/-
  LeanVM.Guest.EndExecDefs

  The facts the executor's tracks read (`logMemorySize_le_28`, `ModeCerts`, `OnRun`, `CoreHonAll`),
  apart from what the completeness rests on (`ExecGaps`, `EndExecGaps.lean`, which names `main`'s
  exactness) and the chain (`EndExec.lean`), which waits for the reference run's existence and the
  budget.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.Mode.ResRef
public import LeanVM.Guest.CoreMode.Route
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints
public import LeanVM.Guest.Mode.InvCert
import Clean.Circuit.Basic
import LeanVM.Facts.CommittedSize

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (hdrOf bytecode work publicInputOf)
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
  simp only [Execution.committedSize_eq_clog]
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
      e.opcodeCount .deref + e.opcodeCount .jump + e.opcodeCount .keccak :=
    steps_le_counts _ _ _ hv.2.1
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
    (∀ K ∈ Ks, FnSpec tab E0 T K) ∧ CoreMode.hcNone tab Km.F.entry = true ∧
    ∀ Cf ∈ T, Cf.frame.entry = Km.F.entry → Cf.sm Cf.fn.id = none ∧ Cf.frame.tsig.none = true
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

/-- A witness hint: an entry popped from a stream, a `KECCAK`'s hinted value's included. -/
def isWitnessHint : Prover.Exec.Hint → Bool
  | .witnessStack .. | .witnessHeap .. | .keccakFree .. => true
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

/-- **The tokens' part of each instruction of each function on the core route** (`CoreMode.TokAt`), at each
state of its run on the executor's tables. -/
def TokAll (Ks : List Mode.Cert) (X : Ref → St → Prop) : Prop :=
  ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ K ∈ Ks, ∀ Cf, CoreMode.CfOk Cf →
    Cf.frame.entry = K.F.entry → CoreMode.TokAt C r.img (OnRun X r) K Cf

end

end LeanVM.Guest.EndExec
