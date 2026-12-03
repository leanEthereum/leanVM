/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs

  **The contract of `verify_layer`** on the faithful image (`GenF.Idx.Verifier.Keccak.VerifyLayer`, 1,850
  instructions; `campaign/faithful/maps/verify-layer.md`), wave K2.

  `verify_layer(transcript, shape, step, claim) -> Result<Claim, VerifierError>`: the result's slot (`sret`, 88
  bytes) in `a0`, the transcript in `a1`, `shape.log_steps`, `shape.depth` in `a2`, `a3`, `step` in `a4`, the claim
  (by reference) in `a5`. The post is the Model's, two-sided (`WFcommon.md` section 3) on
  `(Model.verifyLayerRust shape step claim).run t`: where it is `some (c', t')` the slot holds `Ok`'s claim `c'`
  (`KeccakClaimAtH`), whose three buffers are new and in use (the live set a permutation of them and the entry's:
  `mu` by the inlined allocation, `point` by the first `sumcheck`, `weights` by `linear_transpose`), and the
  transcript is at `t'`; where it is `none` the slot's first
  word is `Err`'s niche and the live set is the entry's. The heap shape is `alloc` (`ContractTH`, owning nothing):
  every other block the call or its callees allocate is freed on every path (17 `deallocate` sites).

  **What `Pre` excludes** (the map's section 6): every panic on announced data. `claim.mu` has 16 elements (the
  sixteen `mu[i]` bounds checks), `claim.weights.length = 1600` (`weights[z]`, `z < 64`, and closure 3's
`chunks(64)`, whose short last chunk would stop `dot` at its `assert_eq!`: review of K2 statements, C2),
  `4 ≤ log_steps ≤ claim.point.length + 4` (`point[pack_bits..]`), `step < depth ≤ 24` (the round constant's index
  `depth (seg + 1) - step - 1 < 24`; and the inlined `segments()`, which differs from `Model.KeccakShape.segments`
  above `depth = 24`), `claim.point.length < 2^59` (`24 point.len` does not overflow; `capacity_overflow` at
  label 1192, past `0x0555555555555555`, is excluded by the point's buffer being a block in use below the heap's
  top: `point_len_lt` in `PZ.lean`), and
`claim.point.length - pack_bits < 59` (`eq_kernel`'s bound on its point, M2). The callees' results bound
  the rest (`product`'s 47 scalars, `t`'s 3, `local`'s 11). The stop is then T's exact shape (`ContractXTH`): an
  allocation's failure without room, or a transcript callee's panic at `absorb` (`vlFail`, the Model's failure by
  panic), which needs nothing of the ground challenge from `verify_keccak`.

  **Where `verify_keccak` (K3) gets each conjunct** (its two call sites, labels 509 and 571 of its template, and
  `Model.verifyKeccakRust`): `step < depth ≤ 24` from K3's own precondition `0 < depth ≤ 24` (discharged by track E:
  `walk`'s `keccak_shape` sets `depth = KECCAK_DEPTH = 12`; `verify_keccak`'s `eq_kernel(&segment)[segments() - 1]`
  excludes only `depth > 24`, not `depth = 0`), the loop `for step in 1..shape.depth`, and `step = 0` for the first
  call; at `depth = 0` the code's round-constant index would wrap and panic where the Model's `getD` does not, which
  `0 < depth` excludes;
  `4 ≤ log_steps` from its `require(... shape.log_steps >= PACK_BITS)`; for the first claim `mu = eq_kernel(&instance
  [..4])` (16 elements), `point = instance[4..] ++ segment` (`log_steps - 4 + segment_bits` coordinates), `weights`
  of 1,600; for each later claim the previous call's result: `mu = instance_weights(s)` (16), `point` the first
  sumcheck's (`claim.point.length` coordinates), `weights = linear_transpose(..)` (1,600), so the lengths are
  invariant along the loop (`Model.KeccakSized` plus `|mu| = 16`). `point.length < 2^59` from the instance's slice
  in memory (`ESliceH`: its bytes in a window); `point.length - pack_bits` is `segment_bits`, at most 5. The
  transcript is a local of `verify_execution`, on the caller's stack at both sites (C3).

  ## Main definitions

  * `VlArgs`, `VlPre`, `VlPost`, `VlOut`, `vlP`, `VerifyLayerC`
-/

import Rv64mcFaithful.ProofF.Keccak.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Keccak
import Rv64mcFaithful.ProofF.Keccak.NextWeights.Defs
import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Defs

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Shared (ReadOk DstOk)
open Rv64mc.ProofF.Keccak.NextWeights (StableAt nwP)
open Rv64mc.ProofF.Keccak.LinearTranspose (ltP)

/-- **The scalar arguments and the claim's shape**: `log_steps`, `depth`, `step` in `a2` to `a4`, and the
conditions under which no panic is reachable on the claim (the module docstring). -/
def VlArgs (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim) (regs : Reg → Word) : Prop :=
  regs .x12 = BitVec.ofNat 64 shape.logSteps ∧ regs .x13 = BitVec.ofNat 64 shape.depth ∧
    regs .x14 = BitVec.ofNat 64 step ∧ shape.depth ≤ 24 ∧ step < shape.depth ∧ 4 ≤ shape.logSteps ∧
    shape.logSteps ≤ c.point.length + 4 ∧ c.point.length < 2 ^ 59 ∧ c.point.length - (shape.logSteps - 4) < 59 ∧
    c.mu.length = 16 ∧ c.weights.length = 1600

/-- **`verify_layer`'s precondition**, for the transcript state `t`, the shape, the step and the claim `c` whose
buffers are the blocks `cbs`:
* it owns nothing (`own = []`);
* the result's slot: 8-aligned, on the caller's stack (`linear_transpose` writes its `weights` field through a
  pointer it requires there);
* the transcript `t` at `a1` owning `bs` through its proof, and the slot, as T's heap-using transcript methods ask
  them (`TranscSlotPre`: the transcript writable and off the free heap, its proof's blocks in use, the slot
  8-aligned, writable, off the free heap and apart from the transcript, the `Proof` and its blocks); moreover the
  transcript's 360 bytes on the caller's stack (C3: inside a block in use, the call's own writes to the sponge would
  break every cut's `Heap`, which keeps the entry's blocks);
* the claim's header (88 bytes): 8-aligned, readable, on the caller's stack or inside a block in use (`StableAt`,
  so that no allocation or store of the call reaches it), apart from the slot and the transcript; the claim
  `KeccakClaimAtH`, its blocks in use (so no allocation of the call hands them out), 8-aligned (the code reads
  its buffers by doublewords) and apart from the transcript;
* the scalars and the shape (`VlArgs`). -/
def VlPre (env : EnvH) (t : Model.TState) (bs : List Hole) (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim)
    (cbs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    ((regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + GenF.Layouts.ResultKeccakClaim.byteSize ≤ 0xc0000000) ∧
    TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultKeccakClaim.byteSize t m ∧
    ((regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ 0xc0000000) ∧
    (ReadOk env (regs .x2) (regs .x15) GenF.Layouts.KeccakClaim.byteSize ∧
      StableAt live (regs .x2) (regs .x15) GenF.Layouts.KeccakClaim.byteSize ∧
      Spec.Transcript.Apart (regs .x15) GenF.Layouts.KeccakClaim.byteSize (regs .x10)
        GenF.Layouts.ResultKeccakClaim.byteSize ∧
      Spec.Transcript.Apart (regs .x15) GenF.Layouts.KeccakClaim.byteSize (regs .x11)
        GenF.Layouts.Transcript.byteSize ∧
      KeccakClaimAtH m (regs .x15) c cbs ∧ (∀ b ∈ cbs, b ∈ live) ∧ (∀ b ∈ cbs, b.addr % 8 = 0) ∧
      ∀ b ∈ cbs, Spec.Transcript.Apart (BitVec.ofNat 64 b.addr) b.size (regs .x11) GenF.Layouts.Transcript.byteSize) ∧
    VlArgs shape step c regs

/-- `verify_layer`'s first check (step 1), as `Model.verifyLayerRust` makes it after `next_scalars(47)`. -/
def vlCheck1 (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim) (product : List E) : Model.TM Unit :=
  Model.TM.whenChecked (Model.TM.require
    (Model.projectedRust c.mu product + Model.iotaRust shape step c * Model.sumRust c.mu = c.value))

/-- `verify_layer`'s second check (step 4), as `Model.verifyLayerRust` makes it after `next_scalars(3)`. -/
def vlCheck2 (c : KeccakClaim) (kappa : E) (localPt : List E) (value : E) (ts : List E) : Model.TM Unit :=
  Model.TM.whenChecked (do
    let atLocal ← Model.TM.ofOption (Model.atLocalRust c.weights (Model.eqKernelRust (localPt.take 6))
      (Model.eqKernelRust (localPt.drop 6)))
    Model.TM.require (atLocal * (kappa * ts.getD 0 0 + (kappa + ts.getD 1 0) * ts.getD 2 0) = value))

/-- **`verify_layer`'s panic**: `absorb`'s assertion in one of its transcript calls, every step before it succeeding
(`Model.verifyLayerRust`'s order): `next_scalars(47)` (`nextScalarsFail`), the first `grind_check` (`grindFail`), the
two `sumcheck`s (`sumcheckFail`), `next_scalars(3)`, the second `grind_check`. `sample` cannot panic. -/
def vlFail (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim) (t : Model.TState) : Prop :=
  nextScalarsFail 47 t ∨ ∃ product t₁, (Model.TM.nextScalars 47).run t = some (product, t₁) ∧
    ∃ t₂, (vlCheck1 shape step c product).run t₁ = some ((), t₂) ∧
    (grindFail (Model.grindingBitsRust (BitVec.ofNat 128 46)) t₂ ∨
      ∃ t₃, (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t₂ = some ((), t₃) ∧
      ∃ s t₄, Model.TM.sample.run t₃ = some (s, t₄) ∧
      (sumcheckFail 3 (c.point.map some) ([], Model.polyEvalRust product s) t₄ ∨
        ∃ point v₁ t₅, (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t₄ =
          some ((point, v₁), t₅) ∧
        (sumcheckFail 4 (List.replicate 11 none) ([], v₁) t₅ ∨
          ∃ localPt v₂ t₆, (Model.TM.sumcheck v₁ 4 (List.replicate 11 none)).run t₅ = some ((localPt, v₂), t₆) ∧
          (nextScalarsFail 3 t₆ ∨ ∃ ts t₇, (Model.TM.nextScalars 3).run t₆ = some (ts, t₇) ∧
            ∃ t₈, (vlCheck2 c (Model.sumRust (Model.instanceWeightsRust s)) localPt v₂ ts).run t₇ = some ((), t₈) ∧
            grindFail (Model.grindingBitsRust (BitVec.ofNat 128 2)) t₈))))

/-- **`verify_layer`'s result, two-sided**: where the Model has `some (c', t')`, `Ok`'s claim `c'` in the slot, its
blocks new, in use (the live set a permutation of them and the entry's, T's form) and 8-aligned, the transcript at
`t'` owning the same `bs`, its proof reference unchanged, so that `verify_keccak` can make the next call on the
result and the same transcript; where it has `none` without a panic, `Err`'s niche in the slot's first word, the
live set as it was, and no panic (`¬ vlFail`). -/
def VlPost (env : EnvH) (t : Model.TState) (bs : List Hole) (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim)
    (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.verifyLayerRust shape step c).run t with
  | some (c', t') =>
      m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Err.tag ∧
        (∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          KeccakClaimAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Ok.f0) c' bufs ∧
          ∀ b ∈ bufs, b.addr % 8 = 0) ∧
        TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Err.tag ∧ live'.Perm live ∧
      ¬ vlFail shape step c t

/-- What it writes besides its stack and the heap: the slot, and the transcript (`TrOut`, as T's callees write it). -/
def VlOut (regs : Reg → Word) (_m : MachineState) (w : Word) : Prop :=
  (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.ResultKeccakClaim.byteSize ∨
    TrOut (regs .x11) w

/-- **The peak and the drift**, for `log_steps` and a point of `npt` coordinates: every allocation of the call and of
its callees, `alignSize`-charged (W1's convention: a returned block may end above a freed one, so the drift is the
sum, and so is the peak). In program order: `product` (`next_scalars(47)`), `segments` (`eq_kernel` of the last
`npt - pack_bits` coordinates), `mu` (256 bytes), `equalities` (24 bytes a coordinate), the two `sumcheck`s, `t`
(`next_scalars(3)`), `eq_z` and `eq_lane` (`eq_kernel` of 6 and of 5 coordinates), the next weights (`from_iter`
over `0..1600`) and their transpose. -/
def vlP (logSteps npt : Nat) : Nat :=
  nsP 47 + ekP (npt - (logSteps - 4)) + alignSize 256 + alignSize (24 * npt) + scP 3 npt + scP 4 11 + nsP 3 +
    ekP 6 + ekP 5 + nwP 0 1600 + ltP

/-- `vlP` at the entry's arguments: `log_steps` in `a2`, the claim's point length at `a5 + 40`. -/
def vlPR (regs : Reg → Word) (m : MachineState) : Nat :=
  vlP (regs .x12).toNat
    (m.getMem (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len))).toNat

/-- **The contract of `verify_layer`**, for every transcript state (with its proof's blocks), shape, step and claim
(with its blocks), in T's exact-stop shape: `ContractXTH` owning nothing, peak and drift `vlPR`, stopping
(`a0 = 2`) only without `Room` or at a transcript call's panic (`vlFail`). -/
def VerifyLayerC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t bs shape step c cbs, ContractXTH env p i need (VlPre env t bs shape step c cbs) (VlPost env t bs shape step c)
    VlOut vlPR vlPR fun _ _ _ _ _ => vlFail shape step c t

end Rv64mc.ProofF.Keccak.VerifyLayer
