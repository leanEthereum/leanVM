/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Contract

  **`verify_stacked_opening`'s contract** (wave W2's freeze, `waves.md` 3.3; the map
  `campaign/faithful/maps/verify_stacked_opening.md`): `verify_stacked_opening(transcript, root, stack_log,
  log_inv_rate, claims) -> Result<(), VerifierError>`, `a0` the transcript, `a1` the caller's 32-byte copy of `root`
  (passed by reference, owned by the callee and overwritten: `current_root = next_root`), `a2 = stack_log`,
  `a3 = log_inv_rate`, `a4`, `a5` the claims' slice `&[(StackWeight, E)]`.

  A `ScopedXTH` (it returns no block and frees every block it allocates): two-sided against
  `Model.verifyStackedOpeningRust` (`Ok` exactly where the Model is `some`, with the transcript the Model's; another
  word and no panic where it is `none`); its stop is no `Room` for `vsoP` or the panic `vsoFail`, the callees' panic
  predicates composed along the Model's run (an `Err` is a Model `none` without a panic).

  The peak `vsoP` follows W1's convention (`Whir/Contracts.lean`): every allocation of the call and its callees'
  peaks, summed along the one path the arguments fix (`Model.deriveConfigRust`'s ladder), so a callee's `HeapStop` at
  `τ + spent` gives the function's at `τ` (`HeapStop.mono`). `PlacedFits` is a precondition: where a placed ring
  weight has more variables than the stack, the Rust panics at `&x[..variables]` and the Model does not.

  ## Main definitions

  * `VsoOut`, `VsoPre`, `vsoFail`, `VsoPost`, `vsoP` (with `growGluedP`, `commonP`, `nonFinalP`, `finalP`,
    `levelsP`), `VsoC`
-/

import Rv64mcFaithful.ProofF.Whir.Callees
import Rv64mcFaithful.ProofF.Whir.StackedOpening.Tails
import Rv64mcFaithful.ProofF.Shared.Contracts.Whir
import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Shared.Contracts.Field

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (powersP multilinearEvalEP)
open Rv64mc.Spec.Transcript (Apart)

/-- **What it writes besides its stack and the heap**: the transcript and the 32 bytes of `root` at `a1`. -/
def VsoOut (regs : Reg → Word) (_m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Transcript.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Digest.byteSize)

/-- **Its arguments**, for the transcript `t` owning `bs`, the root's bytes `d`, the claims `cs` owning `cb`:
the transcript (`TranscPre`, its proof's blocks in use, the transcript and its `Proof` off the free heap); the root
at `a1` (8-aligned, readable, writable, off the free heap, apart from the transcript, its `Proof` and its blocks);
`a5` the claims' count and, where there are any, their 8-aligned slice readable, off the free heap and apart from
the transcript and the root, every claim's blocks in use in the heap and apart from both; every placed ring weight
fitting the stack (`PlacedFits`). -/
def VsoPre (env : EnvH) (t : Model.TState) (bs : List Hole) (d : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (cb : List Hole) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  TranscPre env (regs .x2) (regs .x10) t bs m ∧ (∀ b ∈ bs, b ∈ live) ∧
    OffFree env live (regs .x10) GenF.Layouts.Transcript.byteSize ∧
    OffFree env live (proofAddr m (regs .x10)) GenF.Layouts.Proof.byteSize ∧
    DigestAtH m (regs .x11) d ∧ (regs .x11).toNat % 8 = 0 ∧
    ReadOk env (regs .x2) (regs .x11) GenF.Layouts.Digest.byteSize ∧
    DstOk env (regs .x2) (regs .x11) GenF.Layouts.Digest.byteSize ∧
    OffFree env live (regs .x11) GenF.Layouts.Digest.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Digest.byteSize (regs .x10) GenF.Layouts.Transcript.byteSize ∧
    Apart (regs .x11) GenF.Layouts.Digest.byteSize (proofAddr m (regs .x10)) GenF.Layouts.Proof.byteSize ∧
    (∀ b ∈ bs, Apart (BitVec.ofNat 64 b.addr) b.size (regs .x11) GenF.Layouts.Digest.byteSize) ∧
    regs .x15 = BitVec.ofNat 64 cs.length ∧ StackClaimsSliceH m (regs .x14) cs cb ∧
    (cs = [] ∨ ((regs .x14).toNat % 8 = 0 ∧
      ReadOk env (regs .x2) (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      OffFree env live (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) ∧
      Apart (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) (regs .x10)
        GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x14) (GenF.Layouts.StackClaim.byteSize * cs.length) (regs .x11) GenF.Layouts.Digest.byteSize)) ∧
    (∀ b ∈ cb, b ∈ live ∧ InHeapB env b ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x10) GenF.Layouts.Transcript.byteSize ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (regs .x11) GenF.Layouts.Digest.byteSize) ∧
    PlacedFits (regs .x12).toNat cs

/-- **The Model's run** on the arguments. -/
def vsoRun (t : Model.TState) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) :
    Option (Unit × Model.TState) :=
  (Model.verifyStackedOpeningRust d (regs .x12).toNat (regs .x13).toNat cs).run t

/-! ## The panic

`Model.verifyStackedOpeningRust` is `none` both where the Rust returns an `Err` and where it panics. `vsoFail` is the
panic alone: the callees' own panic predicates (their contracts' stops) along the Model's run, at the first step that
does not return (`Tails.lean`'s `levelsFail` and its fragments). -/

/-- **Its panic** (WFcommon section 3; `BoolVerdict`'s obligation, rule 18): along `Model.verifyStackedOpeningRust`,
`dot`'s (`DotStop`) for the target, or the levels' (`levelsFail`) with closure 1 (`basisRust`) as the basis. -/
def vsoFail (t : Model.TState) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) :
    Prop :=
  cs.length ≤ 512 ∧ ∃ c t₁, Model.TM.sample.run t = some (c, t₁) ∧
    let scales := (Model.powersM (Model.limbs c) cs.length).map Model.ofLimbsW
    match Model.dotRust scales (cs.map (·.2)), Model.deriveConfigRust (regs .x12).toNat (regs .x13).toNat with
    | none, _ => True
    | some _, none => False
    | some target, some cfg => levelsFail (regs .x12).toNat cfg (basisRust cs scales) 0
        (cfg.folds.zip cfg.logInvRates) ⟨target, [], [], d⟩ t₁

/-- **Its result, two-sided**: `Ok` (the niche `2^64 - 1` in `a0`) and the transcript the Model's, its `proof`
reference kept, where the Model is `some`; another word in `a0` and no panic (`vsoFail`) where it is `none`. -/
def VsoPost (env : EnvH) (t : Model.TState) (bs : List Hole) (d : List (BitVec 8))
    (cs : List (Model.StackWeightRust × E)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  match vsoRun t d cs regs with
  | some ((), t') => r' .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧
      TranscriptAtH env m' (regs .x10) t' bs ∧ proofAddr m' (regs .x10) = proofAddr m (regs .x10)
  | none => r' .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ ¬ vsoFail t d cs regs

/-! ## The peak -/

/-- **`glued`'s growth** to `k` claims: `grow_one`'s capacities `4`, `8`, ... (`collectCaps`), `80`-byte claims. -/
def growGluedP (k : Nat) : Nat := ((collectCaps k).map fun c => alignSize (GenF.Layouts.GluedClaim.byteSize * c)).sum

/-- **A level's common part** for `f` folds and `μ` variables left: `rounds`' buffer, the rounds' `next_scalars(4)`,
`Subspace::new(μ)` (roots and inverses). -/
def commonP (f mu : Nat) : Nat :=
  allocP (GenF.Layouts.FoldRound.byteSize * f) + f * collectP 4 + subspaceP mu 0

/-- **The lanes of one opened row** at a level of `f` folds: `lanes_of`'s `Vec<E>` of `2^f` lanes. -/
def lanesBP (f : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * 2 ^ (f % 64))

/-- **The leaf words of a level** (`whirLevelsRust`'s `leafWords`). -/
def leafWordsOf (level f : Nat) : Nat := if level = 0 then 2 ^ (f % 64) else 2 * 2 ^ (f % 64)

/-- **One query of a non-final level**: `Subspace::at`, `novel_eval(&high, &what)`, `lanes_of` (`fold_row` frees it). -/
def queryNFP (f mu : Nat) : Nat :=
  allocP (GenF.Layouts.K.byteSize * rootsLen mu) + novelP f (List.replicate (rootsLen mu) 0) + lanesBP f

/-- **A non-final level's peak**: the common part, `commit`'s `next_scalars(2)`, `high`, `read_ood`, the queries,
their weights (`powers`), `merkle`, and every query. -/
def nonFinalP (level f mu q : Nat) : Nat :=
  commonP f mu + collectP 2 + collectP f + readOodP mu + allocP (8 * q) + powersP q + merkleP (leafWordsOf level f) q +
    q * queryNFP f mu

/-- **One final check**: `lanes_of`, `Subspace::at`, `novel_eval(&folded, &what)`. -/
def queryFP (f mu : Nat) : Nat :=
  lanesBP f + allocP (GenF.Layouts.K.byteSize * rootsLen mu) +
    novelP (2 ^ (mu % 64) + f) (List.replicate (rootsLen mu) 0)

/-- **The final level's peak**, `a` the alphas after its rounds and `prev` the earlier levels' `(μ, q)`: the common
part, `folded`, the queries, `merkle`, the checks, `vec![None; μ]`, `sumcheck`, the point and its rotation
(`concat`s), closure 1, every glued claim's evaluation (an `Ood` none, a `Queries` `subspaceP`), and
`multilinear_eval`. -/
def finalP (cs : List (Model.StackWeightRust × E)) (level f mu q a : Nat) (prev : List (Nat × Nat)) : Nat :=
  commonP f mu + collectP (2 ^ (mu % 64) + f) + allocP (8 * q) + merkleP (leafWordsOf level f) q + q * queryFP f mu +
    allocP (GenF.Layouts.OptionE.byteSize * mu) + sumcheckP 3 mu + 2 * allocP (GenF.Layouts.E.byteSize * (a + mu)) +
    closure1P (a + mu) cs + (prev.map fun p => subspaceP p.1 p.2).sum + multilinearEvalEP (2 ^ (mu % 64)) mu

/-- **The levels' peaks** from `level` on, over the `(fold, rate)` pairs left, `a` the alphas before the level and
`prev` the earlier levels' `(μ, q)`: as `Model.whirLevelsRust` walks them, the final level the last. -/
def levelsP (logN : Nat) (cfg : Model.WhirConfigRust) (cs : List (Model.StackWeightRust × E)) :
    List (Nat × Nat) → Nat → Nat → List (Nat × Nat) → Nat
  | [], _, _, _ => 0
  | (f, _) :: rest, level, a, prev =>
    let mu := logN - (a + f)
    let q := cfg.queries.getD level 0
    if level = cfg.folds.length - 1 then finalP cs level f mu q (a + f) prev
    else nonFinalP level f mu q + levelsP logN cfg cs rest (level + 1) (a + f) (prev ++ [(mu, q)])

/-- **`verify_stacked_opening`'s peak**: `values`, `scales` (`powers`), `derive_config` (W1's `configP`), then from
the ladder `alphas`' growth to every fold's alpha, `glued`'s to two claims per non-final level, and the levels. -/
def vsoP (logN rate : Nat) (cs : List (Model.StackWeightRust × E)) : Nat :=
  allocP (GenF.Layouts.E.byteSize * cs.length) + powersP cs.length + 256 +
    match Model.deriveConfigRust logN rate with
    | none => 0
    | some cfg => collectP cfg.folds.sum + growGluedP (2 * (cfg.folds.length - 1)) +
        levelsP logN cfg cs (cfg.folds.zip cfg.logInvRates) 0 0 []

/-- **`verify_stacked_opening(transcript, root, stack_log, log_inv_rate, claims)`**, for every transcript `t` owning
`bs`, root `d` and claims `cs` owning `cb`: `VsoPost`, two-sided; it stops only without `Room` for `vsoP` or where
it panics (`vsoFail`). It writes its stack, the transcript, the root's 32 bytes, the allocator's static and the heap
outside the blocks in use. -/
def VsoC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (d : List (BitVec 8)) (cs : List (Model.StackWeightRust × E))
    (cb : List Hole), ScopedXTH env p i need (VsoPre env t bs d cs cb)
    (fun _ _ regs m r' m' => VsoPost env t bs d cs regs m r' m') VsoOut
    (fun regs _ => vsoP (regs .x12).toNat (regs .x13).toNat cs) (fun _ _ regs _ => vsoFail t d cs regs)

end Rv64mc.ProofF.Whir.StackedOpening
