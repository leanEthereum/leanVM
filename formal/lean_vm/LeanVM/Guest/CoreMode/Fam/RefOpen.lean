/-
  LeanVM.Guest.CoreMode.Fam.RefOpen

  What building a node's reference run (`Ref.Ok`) still has to prove of its tokens and its `KECCAK` table,
  stated: no theorem assumes these.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.LogicKeccakOrder

/-!
# The reference's tokens and table, to be proved

`Ref.Ok.tok`, `Ref.Ok.valid` and `Ref.Ok.validT` are fields of `Ref.Ok` that the construction of a node's
reference run (`ref_exists`) proves. What each takes:

- `Ref.Ok.valid` is `ValidOfTok`: the run's `KECCAK` steps in the order of the chains the token map names
  (`ksRef`, `validExecution_order`), the image holding at each token cell the token of its creator's position in
  that order (`RetokOk`).
- `Ref.Ok.validT` is `ValidTOfValid`: the tree valid on the free reader is valid on the table's, every `KECCAK`
  atom of an instance holding at a row of the table (`KeccakAtomsAt`).
- `Ref.Ok.tok`'s `exact` field asks each `KECCAK` of the run to output the sponge of its message and of the state
  of the step it continues. The tree's exactness (`ExactAt`) says nothing of a `KECCAK` atom (`Atom.Exact` is
  `True` there). It gains `KeccakExact` as `Atom.Exact`'s `KECCAK` arm, on a free reader with a table of chain
  states (`rd0 := ⟨r.img.read, N, out, true⟩`, `out q` the state the token word `g^(q + 1)` names, a part of
  `Ref.Ok.tree`'s witness): a linked atom continues the state its token word names (`Reader.TokenOf`), its output
  words are the sponge's, and under `more` its token word names its output. Token words of distinct creators are
  then distinct, and `exact` follows along each creator chain, the token map `τ` naming at a cell the creator
  of the token word the tree places there.
- `Ref.Ok.tok`'s other fields (`typed`, `hints`, `linear`, `before`, `input`) follow from the frame walks, the
  functions' token signatures (`tsig`), the heap certificates' kinds and one non-aliasing argument (no cell holds
  both a data value and a token value): a token value's creator is the `KECCAK` atom producing it, carried by
  copies, loads, arguments and returns.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Prover.Exec (Ctx KStep kPred ChainOk)

@[expose] public section

/-- The step the `j`-th `KECCAK` of the reference run continues, as the token map `τ` names it. -/
noncomputable def contRef {κ : ℕ} (prog : LeanIsaProgram) (C : Ctx) (img : MemoryImage κ)
    (τ : ℕ → Option ℕ) (j : ℕ) : Option ℕ :=
  open Classical in
  if h : ∃ k w, Mode.ContAt prog C img τ k w ∧ Mode.kIdx prog img k = j then some h.choose_spec.choose
  else none

/-- **The reference run's `KECCAK` steps as chains**: one per step of its first `n`, each continuing the step
`τ` names (`contRef`), taking the hinted value `V` of its index. The order reads only the continuations, so the
registers are left `0`. -/
noncomputable def ksRef {κ : ℕ} (prog : LeanIsaProgram) (C : Ctx) (img : MemoryImage κ) (τ : ℕ → Option ℕ)
    (V : ℕ → Vector UInt8 18) (n : ℕ) : Array KStep :=
  Array.ofFn fun j : Fin (keccakStepsInRun prog img n Registers.initial).length ↦
    ⟨0, 0, contRef prog C img τ j, true, V j⟩

/-- **The image re-tokened**: each cell `τ` gives a token holds the token of its creator's position in the
order of the chains `ks`. -/
def RetokOk (r : Ref) (τ : ℕ → Option ℕ) (ks : Array KStep) : Prop :=
  ∀ c w, τ c = some w → r.img.read (addressOfIndex c) = some (ofK (addressOfIndex (orderPos ks w + 1)))

/-- **`Ref.Ok.valid` from the token map**: on a run that halts, from the public input, its `KECCAK` steps at most
`2^30`, the image re-tokened and the rows the run's steps in the chains' order, the reference execution is valid
and its table exact. -/
def ValidOfTok : Prop :=
  ∀ (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) (S : ℕ → KeccakState) (V : ℕ → Vector UInt8 18),
    Ctx.of guestProgram r.adv = .ok C → Mode.RefTok guestProgram C r.img τ r.n S V →
    HoldsPublicInput r.input (⟨r.κ, r.img, 0, []⟩ : Execution guestProgram) →
    run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram) →
    (keccakStepsInRun guestProgram r.img r.n Registers.initial).length ≤ 2 ^ 30 →
    RetokOk r τ (ksRef guestProgram C r.img τ V r.n) →
    r.rows = orderRows (ksRef guestProgram C r.img τ V r.n)
      (keccakStepsInRun guestProgram r.img r.n Registers.initial) →
    ValidExecution guestProgram r.input r.exec ∧ r.exec.KeccakRowsExact

/-- **Each `KECCAK` atom of an instance holds at a row of the table**, on its values' words. -/
def KeccakAtomsAt (r : Ref) : Prop :=
  ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
    ∀ msgs tok outs imm flags, Ev.atom (.keccak msgs tok outs imm flags) ∈ I.t.events coreProgram →
      ∃ p, p < r.rdT.rows ∧ KeccakAt r.rdT p (msgs.map σ) (σ tok) (outs.map σ) imm flags

/-- **`Ref.Ok.validT` from the valid execution**: the tree valid on the free reader, its `KECCAK` atoms holding at
rows of the table (`KeccakAtomsAt`, from the run reaching each at its instance's frame and the re-tokened
image), is valid on the table's reader. -/
def ValidTOfValid : Prop :=
  ∀ r : Ref, r.T.Valid coreProgram r.rd0 [] [] → ValidExecution guestProgram r.input r.exec → KeccakAtomsAt r →
    r.T.Valid coreProgram r.rdT [] []

/-- **A `KECCAK` atom exact on a reader with a table of chain states**: the state it continues is the one its
token word names (`Reader.TokenOf`), zero for one not linked; its output words are Keccak-f[1600] of its input
(`keccakInput`: its message cells, those its flags skip zero, `imm` added, the state continued and a hinted
value); under `more` its token word names its output. `True` for other atoms. The `KECCAK` arm `Atom.Exact`
gains (format-specific: `KeccakFlags`, the three output words). -/
def KeccakExact (rd : Reader) (σ : Val) : Atom → Prop
  | .keccak msgs tok outs imm flags =>
    ∃ (prev : KeccakState) (v : Vector UInt8 18) (input : KeccakState), (if flags.linked then rd.TokenOf (σ tok) prev else prev = zeroState) ∧
      keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) prev v.toList = some input ∧
      let O := keccakF1600 input
      (match flags.sw with
        | some c => streamWindow c ((outs.map σ).getD 0 0) ((outs.map σ).getD 1 0) = outputValue O
        | none => (flags.w0 = true → (outs.map σ).getD 0 0 = firstOutputCell O) ∧
          (flags.w1 = true → (outs.map σ).getD 1 0 = secondOutputCell flags.trunc O)) ∧
      (flags.more = true → rd.TokenOf ((outs.map σ).getD 2 0) O)
  | _ => True

end

end LeanVM.Guest.EndExec
