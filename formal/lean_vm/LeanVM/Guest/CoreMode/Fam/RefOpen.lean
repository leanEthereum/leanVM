/-
  LeanVM.Guest.CoreMode.Fam.RefOpen

  What building a node's reference run (`Ref.Ok`) still has to prove of its tokens and its `KECCAK` table,
  stated: no theorem assumes these.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.LogicKeccakOrder
public import LeanVM.Guest.EndExecXOp

/-!
# The reference's tokens and table, to be proved

`Ref.Ok.tok`, `Ref.Ok.valid` and `Ref.Ok.validT` are fields of `Ref.Ok` that the construction of a node's
reference run (`ref_exists`) proves. What each takes:

- `Ref.Ok.valid` is `ValidOfTok` (proved, `validOfTok`): the run's `KECCAK` steps in the order of the chains the
  token map names (`ksRef`, `validExecution_order`), each reading words of the image (`KeccakImgRun`), the image
  holding at each token cell the token of its creator's position in that order (`RetokOk`).
- `Ref.Ok.validT` is `ValidTOfValid` (proved, `validTOfValid`): the tree valid on the free reader is valid on the
  table's, every `KECCAK` atom of an instance holding at a row of the table (`KeccakAtomsAt`).
- `Ref.Ok.tok`'s `exact` field asks each `KECCAK` of the run to output the sponge of its message and of the state
  of the step it continues. Validity on `rd0` says nothing of it: `rd0` is free, where a `KECCAK` atom holds of any
  words, and validity on the table reader needs the table, which holds only once `exact` does. The tree's
  exactness (`ExactAt`) is `True` at a `KECCAK` atom, and giving `Atom.Exact` a `KECCAK` arm would ask it of every
  function's exactness proof. It is `KeccakChainExact`: on a free reader with a table of chain states
  (`⟨r.img.read, N, out, true⟩`, `out q` the state the token word `g^(q + 1)` names), each `KECCAK` atom of an
  instance is `KeccakExact`: a linked atom continues the state its token word names (`Reader.TokenOf`), its output
  words are the sponge's, and under `more` its token word names its output.
- `Ref.Ok.tok`'s other fields (`typed`, `hints`, `linear`, `before`, `input`) are facts of the token map `τ`, which
  names at a cell the creator of the token word the tree places there: they follow from the frame walks, the
  functions' token signatures (`tsig`), the heap certificates' kinds and one non-aliasing argument (no cell holds
  both a data value and a token value), a token value's creator being the `KECCAK` atom producing it, carried by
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

/-- **Each `KECCAK` of the reference run reads and writes words of its image**: at a step before `r.n`, its
registers are `(g^pc, g^fp)` and the cells of its instruction at `fp` are words of the image (`KeccakImg`). -/
def KeccakImgRun (r : Ref) (C : Ctx) : Prop :=
  ∀ k < r.n, ∀ rg : Registers K, run guestProgram r.img k Registers.initial = some rg →
    (∃ ins, guestProgram.fetch rg.pc = some ins ∧ ins.opcode = .keccak) →
      ∃ pc fp op, fp < LeanVM.Prover.Exec.maxCells ∧ rg = ⟨g ^ pc, g ^ fp⟩ ∧ C.ops[pc]? = some op ∧
        KeccakImg r.img fp op

/-- **`Ref.Ok.valid` from the token map**: on a run that halts, from the public input, its `KECCAK` steps at most
`2^30` and reading words of the image, the image of at most `2^28` words and re-tokened, and the rows the run's
steps in the chains' order, the reference execution is valid and its table exact. -/
def ValidOfTok : Prop :=
  ∀ (r : Ref) (C : Ctx) (τ : ℕ → Option ℕ) (S : ℕ → KeccakState) (V : ℕ → Vector UInt8 18),
    Ctx.of guestProgram r.adv = .ok C → Mode.RefTok guestProgram C r.img τ r.n S V →
    HoldsPublicInput r.input (⟨r.κ, r.img, 0, []⟩ : Execution guestProgram) →
    run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram) →
    (keccakStepsInRun guestProgram r.img r.n Registers.initial).length ≤ 2 ^ 30 →
    r.κ ≤ 28 → KeccakImgRun r C →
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
value); a stream write's cell `0` has a zero low limb; under `more` its token word names its output. `True` for
other atoms. -/
def KeccakExact (rd : Reader) (σ : Val) : Atom → Prop
  | .keccak msgs tok outs imm flags =>
    ∃ (prev : KeccakState) (v : Vector UInt8 18) (input : KeccakState),
      (if flags.linked then rd.TokenOf (σ tok) prev else prev = zeroState) ∧
      keccakInput flags (cellsOf flags (msgs.map σ)) (K.ofBits imm) prev v.toList = some input ∧
      let O := keccakF1600 input
      (match flags.sw with
        | some c => (cellsOf flags (msgs.map σ) 0).limb 0 = 0 ∧
          streamWindow c ((outs.map σ).getD 0 0) ((outs.map σ).getD 1 0) = outputValue O
        | none => (flags.w0 = true → (outs.map σ).getD 0 0 = firstOutputCell O) ∧
          (flags.w1 = true → (outs.map σ).getD 1 0 = secondOutputCell flags.trunc O)) ∧
      (flags.more = true → rd.TokenOf ((outs.map σ).getD 2 0) O)
  | _ => True

/-- **The reference tree's `KECCAK` atoms are exact on a table of chain states**: for some table `out` of at most
`2^30` rows, each `KECCAK` atom of each node instance is `KeccakExact` on the free reader of the image with that
table. The bound makes a token word name one row (`gpow_injOn`), so the state a linked atom continues is its
producer's. Per-function content (the guest's sponges and hashes, `RefKeccak.lean`), no theorem assumes it. -/
def KeccakChainExact (r : Ref) : Prop :=
  ∃ (N : ℕ) (out : ℕ → KeccakState), N ≤ 2 ^ 30 ∧
    ∀ I ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, ∀ f σ bufs kids,
      I.t = .node f σ bufs kids → ∀ a, Ev.atom a ∈ I.t.events coreProgram →
        KeccakExact ⟨r.img.read, N, out, true⟩ σ a

end

end LeanVM.Guest.EndExec
