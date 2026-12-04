/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck

  **`sumcheck`'s contract** (`waves.md` 2.3, `SumcheckC`, owned by track T, wave T4).

  `verifier::transcript::sumcheck(transcript, claim: E, count: usize, equalities: &[Option<E>])
  -> Result<(Vec<E>, E), VerifierError>` takes the result's slot (`sret`) in `a0`, the transcript in `a1`, the claim's
  limbs in `a2`, `a3`, the count in `a4` and the equalities' pointer and length in `a5`, `a6` (legacy
  `Spec/Transcript/Sumcheck.lean`'s order, the faithful image's code). It is `Model.TM.sumcheck`: a round per
  equality, each `sumcheck_round_poly` (inlined: `next_scalar` inlined too, `next_scalars`, a head `vec!`, the
  `concat`, `grind_check`), the challenge (`sample` inlined), `point.push` and `poly_eval`. It is `alloc`: the point's
  buffer (`Vec::with_capacity`, none for no round) is new and live on return; each round's tail, head and
  concatenation are freed within the round, and on an `Err` the point's buffer too.

  **Its panics.** `Sponge::absorb` asserts that no ground challenge waits; `next_scalar`, `next_scalars` and
  `grind_check` reach it, in some round (`sumcheckFail`, built on `nextScalarFail`, `nextScalarsFail` and
  `grindFail`). There, and only there, the Model is `none` and the call stops with `a0 = 2`; where it is `none`
  otherwise (the stream exhausted, a short proof of work), the call returns an `Err`. `absorb`'s index check cannot
  fire (`SpongeAt` keeps `n_pending ≤ 4`), nor does `point.push` grow (its capacity is the rounds').

  ## Main definitions

  * `roundPolyFail`, `sumcheckFail`, `sumcheckP`, `SumcheckC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap.Llff
open LeanVM.Parameters (E)

/-- `sumcheck_round_poly`'s panic, for the equality `e`: `absorb`'s assertion in `next_scalar` (no equality),
`next_scalars` or `grind_check`, each reached only where the steps before it succeed. -/
def roundPolyFail (count : Nat) : Option E → Model.TState → Prop
  | none, t => nextScalarFail t ∨ ∃ v t₁, Model.TM.nextScalar.run t = some (v, t₁) ∧
      (nextScalarsFail (Model.usizeSub count 2) t₁ ∨
        ∃ vs t₂, (Model.TM.nextScalars (Model.usizeSub count 2)).run t₁ = some (vs, t₂) ∧
          grindFail (Model.grindingBitsRust (BitVec.ofNat 128 (Model.usizeAdd (Model.usizeSub count 1) 0))) t₂)
  | some _, t => nextScalarsFail (Model.usizeSub count 1) t ∨
      ∃ vs t₁, (Model.TM.nextScalars (Model.usizeSub count 1)).run t = some (vs, t₁) ∧
        grindFail (Model.grindingBitsRust (BitVec.ofNat 128 (Model.usizeAdd (Model.usizeSub count 1) 1))) t₁

/-- **`sumcheck`'s panic**: some round's (`roundPolyFail`), every round before it succeeding (`Model.TM.sumcheck`'s
fold, from the accumulator `acc`). -/
def sumcheckFail (count : Nat) : List (Option E) → List E × E → Model.TState → Prop
  | [], _, _ => False
  | e :: es, acc, t => roundPolyFail count e t ∨
      ∃ acc' t', (Model.TM.sumcheckRound count acc e).run t = some (acc', t') ∧ sumcheckFail count es acc' t'

/-- **`sumcheck`'s peak**, for `rounds` rounds of `count` coefficients: the point's buffer, and in a round the tail's
growth (`next_scalars` of at most `count - 1`, `collectP`), the head (`vec!` of one or two `E`s) and the
concatenation (`count` `E`s), all freed before the next round; nothing without a round. -/
def sumcheckP (count rounds : Nat) : Nat :=
  if rounds = 0 then 0
  else allocP (GenF.Layouts.E.byteSize * rounds) + collectP (count - 1) + alignSize (2 * GenF.Layouts.E.byteSize) +
    allocP (GenF.Layouts.E.byteSize * count)

/-- **`sumcheck`** (`Model.TM.sumcheck`; legacy `Spec/Transcript/Sumcheck.lean`, `SumcheckS.lean`'s equalities in the
static data), owning nothing: for every transcript `t` owning `bs`, claim `claim` and equalities `eqs`, where
`Model.TM.sumcheck claim count eqs` gives `((point, c), t')`, `Ok` with a `Vec<E>` of `point` whose buffer (none for
no round) is new and in use and whose capacity is its length, the final claim `c`, and the transcript `t'`; where
it is `none` without a panic, an
`Err` whose payload names a `VerifierError` variant (`ErrWordOk`) and the live set as it was. It stops only without `Room` for `sumcheckP` or at `absorb`'s panic
(`sumcheckFail`). Drift the point's buffer. It writes its stack, the slot, the transcript and the heap outside the
blocks in use.

`Pre`, each conjunct's reason (the capture's call sites: `verify_stacked_opening`, `table_sumcheck`,
`verify_bus_balance` (two), `verify_layer` (two), `verify_keccak` and `keccak::open` pass the slot and the transcript
on their stack, the equalities in a heap block, in the static data, or none; `count` 3, 4 or 5):
* `own = []`: it frees no block it is given.
* `TranscSlotPre`: the transcript and its proof read and written across every round's allocations; the slot (40
  bytes, `GenF.Layouts.ResultVecEE`) written last.
* `a2`, `a3`: the claim's limbs.
* `2 ≤ count`: the rounds' `count - 2` and `count - 1` do not wrap (`Model.Sim.sumcheck`'s hypothesis); a wrapped
  count would ask `next_scalars` for `2^64 - 1` scalars, past the peak.
* `a6 = |eqs|`, `InputOk`, `OptEAtH` of the equalities: an equality read at each round's start, after the previous
  round's allocations and transcript writes; each `Option<E>`'s tag `0` or `1` (the code tests the tag against `1`,
  and adds it to `count - 1` for the grind's numerator). -/
def SumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (claim : E) (eqs : List (Option E)), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecEE.byteSize t m ∧
      regs .x12 = (Model.limbs claim).1 ∧ regs .x13 = (Model.limbs claim).2 ∧ 2 ≤ (regs .x14).toNat ∧
      regs .x16 = BitVec.ofNat 64 eqs.length ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x15) (GenF.Layouts.OptionE.byteSize * eqs.length) ∧
      (eqs = [] ∨ (regs .x15).toNat % 8 = 0) ∧
      ∀ k (h : k < eqs.length),
        OptEAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k)) (eqs[k].map Model.limbs))
    (fun live _ _ regs m _ m' live' => match (Model.TM.sumcheck claim (regs .x14).toNat eqs).run t with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          EVecAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 (GenF.Layouts.VecEE.f0 + GenF.Layouts.Vec.cap)) =
            BitVec.ofNat 64 point.length ∧
          EAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
          ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧
          ¬ sumcheckFail (regs .x14).toNat eqs ([], claim) t)
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => sumcheckP (regs .x14).toNat (regs .x16).toNat)
    (fun regs _ => allocP (GenF.Layouts.E.byteSize * (regs .x16).toNat))
    (fun _ _ _ regs _ => sumcheckFail (regs .x14).toNat eqs ([], claim) t)

end Rv64mc.ProofF.Shared
