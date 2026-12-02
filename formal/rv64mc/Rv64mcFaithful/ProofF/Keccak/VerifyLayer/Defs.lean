/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs

  **The contract of `verify_layer`** on the faithful image (`GenF.Idx.Verifier.Keccak.VerifyLayer`, 1,850
  instructions; `campaign/faithful/maps/verify-layer.md`), wave K2.

  `verify_layer(transcript, shape, step, claim) -> Result<Claim, VerifierError>`: the result's slot (`sret`, 88
  bytes) in `a0`, the transcript in `a1`, `shape.log_steps`, `shape.depth` in `a2`, `a3`, `step` in `a4`, the claim
  (by reference) in `a5`. The post is the Model's, two-sided (`WFcommon.md` section 3) on
  `(Model.verifyLayerRust shape step claim).run t`: where it is `some (c', t')` the slot holds `Ok`'s claim `c'`
  (`KeccakClaimAtH`), whose three buffers are fresh (`FreshH`: `mu` by the inlined allocation, `point` by the first
  `sumcheck`, `weights` by `linear_transpose`), and the transcript is at `t'`; where it is `none` the slot's first
  word is `Err`'s niche and the live set is the entry's. The heap shape is `alloc` (`ContractTH`, owning nothing):
  every other block the call or its callees allocate is freed on every path (17 `deallocate` sites).

  **What `Pre` excludes** (the map's section 6): every panic on announced data. `claim.mu` has 16 elements (the
  sixteen `mu[i]` bounds checks), `64 ≤ claim.weights.length` (`weights[z]`, `z < 64`),
  `4 ≤ log_steps ≤ claim.point.length + 4` (`point[pack_bits..]`), `step < depth ≤ 24` (the round constant's index
  `depth (seg + 1) - step - 1 < 24`; and the inlined `segments()`, which differs from `Model.KeccakShape.segments`
  above `depth = 24`), `claim.point.length < 2^59` (`24 point.len` does not overflow). The callees' results bound
  the rest (`product`'s 47 scalars, `t`'s 3, `local`'s 11). The only stop is then `HeapStop` at the peak: an
  allocation's failure without room (`ContractTH`).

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
  in memory (`ESliceH`: its bytes in a window).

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
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)
open Rv64mc.ProofF.Keccak.NextWeights (StableAt nwP)
open Rv64mc.ProofF.Keccak.LinearTranspose (ltP)

/-- **The scalar arguments and the claim's shape**: `log_steps`, `depth`, `step` in `a2` to `a4`, and the
conditions under which no panic is reachable on the claim (the module docstring). -/
def VlArgs (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim) (regs : Reg → Word) : Prop :=
  regs .x12 = BitVec.ofNat 64 shape.logSteps ∧ regs .x13 = BitVec.ofNat 64 shape.depth ∧
    regs .x14 = BitVec.ofNat 64 step ∧ shape.depth ≤ 24 ∧ step < shape.depth ∧ 4 ≤ shape.logSteps ∧
    shape.logSteps ≤ c.point.length + 4 ∧ c.point.length < 2 ^ 59 ∧ c.mu.length = 16 ∧ 64 ≤ c.weights.length

/-- **`verify_layer`'s precondition**, for the transcript state `t`, the shape, the step and the claim `c` whose
buffers are the blocks `cbs`:
* it owns nothing (`own = []`);
* the result's slot: 8-aligned, on the caller's stack (`linear_transpose` writes its `weights` field through a
  pointer it requires there);
* the transcript (`TrArg`: writable, its proof readable), its proof's blocks in use and not owned (`TrLiveH`),
  apart from the slot;
* the claim's header (88 bytes): 8-aligned, readable, on the caller's stack or inside a block in use (`StableAt`,
  so that no allocation or store of the call reaches it), apart from the slot and the transcript; the claim
  `KeccakClaimAtH`, its blocks in use (so no allocation of the call hands them out) and 8-aligned (the code reads
  its buffers by doublewords);
* the scalars and the shape (`VlArgs`). -/
def VlPre (env : EnvH) (t : Model.TState) (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim)
    (cbs : List Hole) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    ((regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + GenF.Layouts.ResultKeccakClaim.byteSize ≤ 0xc0000000) ∧
    (TrArg env (regs .x2) (regs .x11) t m ∧ TrLiveH env live own m (regs .x11) t ∧
      TrHomeH live (regs .x2) (regs .x11) m ∧
      Spec.Transcript.Apart (regs .x10) GenF.Layouts.ResultKeccakClaim.byteSize (regs .x11)
        GenF.Layouts.Transcript.byteSize) ∧
    (ReadOk env (regs .x2) (regs .x15) GenF.Layouts.KeccakClaim.byteSize ∧
      StableAt live (regs .x2) (regs .x15) GenF.Layouts.KeccakClaim.byteSize ∧
      Spec.Transcript.Apart (regs .x15) GenF.Layouts.KeccakClaim.byteSize (regs .x10)
        GenF.Layouts.ResultKeccakClaim.byteSize ∧
      Spec.Transcript.Apart (regs .x15) GenF.Layouts.KeccakClaim.byteSize (regs .x11)
        GenF.Layouts.Transcript.byteSize ∧
      KeccakClaimAtH m (regs .x15) c cbs ∧ (∀ b ∈ cbs, b ∈ live) ∧ ∀ b ∈ cbs, b.addr % 8 = 0) ∧
    VlArgs shape step c regs

/-- **`verify_layer`'s result, two-sided**: where the Model has `some (c', t')`, `Ok`'s claim `c'` in the slot, its
blocks fresh and 8-aligned, the transcript at `t'` (its proof's blocks still in use, its proof reference unchanged,
both regions still where `TrHomeH` puts them), so that `verify_keccak` can make the next call on the result and the
same transcript (the slot's placement and the scalars are the caller's, as at this call); where it has `none`,
`Err`'s niche in the slot's first word and the live set unchanged. -/
def VlPost (env : EnvH) (t : Model.TState) (shape : Model.KeccakShape) (step : Nat) (c : KeccakClaim)
    (live _own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.verifyLayerRust shape step c).run t with
  | some (c', t') =>
      m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Err.tag ∧
        (∃ bufs, FreshH live live' bufs ∧
          KeccakClaimAtH m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Ok.f0) c' bufs ∧
          ∀ b ∈ bufs, b.addr % 8 = 0) ∧
        TranscriptAtH env m' (regs .x11) t' ∧ TrLiveH env live' [] m' (regs .x11) t' ∧
        proofAddrH m' (regs .x11) = proofAddrH m (regs .x11) ∧ TrHomeH live' (regs .x2) (regs .x11) m'
  | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultKeccakClaim.Err.tag ∧ live' = live

/-- What it writes besides its stack and the heap: the slot, and the transcript's sponge and offsets (`TrOut`). -/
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

/-- **The contract of `verify_layer`**, for every transcript state, shape, step and claim (with its blocks):
`ContractTH` owning nothing, peak and drift `vlPR`. -/
def VerifyLayerC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t shape step c cbs, ContractTH env p i need (VlPre env t shape step c cbs) (VlPost env t shape step c) VlOut
    vlPR vlPR

end Rv64mc.ProofF.Keccak.VerifyLayer
