/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs

  **The contract of `verify_keccak`** on the faithful image (`GenF.Idx.Verifier.Keccak.VerifyKeccak`, 1,245
  instructions; `campaign/faithful/maps/verify-keccak.md`), wave K3.

  `verify_keccak(transcript, shape, instance, output) -> Result<KeccakOpenings, VerifierError>`: the result's slot
  (`sret`, 88 bytes, `GenF.Layouts.ResultKeccakOpenings`) in `a0`, the transcript in `a1`, `shape.log_steps`,
  `shape.depth` in `a2`, `a3`, `instance` (`&[E]`) in `a4`, `a5`, `output` (`&[E; 25]`: rustc passes the pointer
  alone, the length being the type's) in `a6`. The post is the Model's, two-sided (`WFcommon.md` section 3) on
  `(Model.verifyKeccakRust ⟨log_steps, depth⟩ instance output).run t`: where it is `some (o, t')` the slot holds
  `Ok`'s openings `o` (`KeccakOpeningsAtH`), whose three buffers are new and in use (the live set a permutation of
  them and the entry's: the inputs' point by the last `concat`, the slices by `next_scalars(64)`, the outputs'
  point by the `concat` of `instance` and the first opening's slot), and the transcript is at `t'`; where it is
  `none` the slot's first word is `Err`'s niche and the live set is the entry's. The heap shape is `alloc`
  (`ContractXTH`, owning nothing): every other block the call or its callees allocate is freed on every path.

  **`depth = 12`** (`Pre`): the image's one caller, `walk`, loads `a3` from its frame (`sp + 0x5a8`, the `depth` field
  of `layout.keccak`, which `build_layout` writes as `KECCAK_DEPTH = 12`); track E discharges it from L's
  `LayoutAtH`'s `keccak` field and `buildLayoutRust_depth`. At `depth = 12` every bound K2's callees ask holds:
  `verify_layer`'s `step < depth ≤ 24` (its `0 < depth` too: at `depth = 0` the code's round-constant index wraps
  where the Model's `getD` does not), `open`'s `depth ≤ 24`, two segments (one segment bit, six slot bits), so the
  outputs' opening is always made. A general `0 < depth ≤ 24` would add the code's seven-way case split on `depth`
  (labels 29 to 49, 341 to 361, 682 to 721) to the proof for no caller.

  **What `Pre` excludes**: no panic is reachable on its states but the transcript callees' (`absorb`'s assertion,
  `vkFail`), and at `depth = 12` not those either (`Fail.not_vkFail`). The `require` on the shapes is an `Err`, not a
  panic, and is not excluded: `instance.len() == log_steps` and `log_steps >= 4` are tested (`output.len() == 25` is
  the type's, `Pre`'s `output.length = 25`). Every bounds check after it (`eq_kernel(&segment)[segments() - 1]`,
  `lanes[j / 64]`, `lanes[..25]`, `dot`'s `assert_eq!`, the inlined `absorb`'s position, `claim.point[..pack_bits]`)
  holds at `depth = 12` on the Model's values; `multilinear_eval`'s and `dot`'s length checks hold on them too.

  **Where it is read and written.** The transcript and the slot as K2's callees ask them (`TranscSlotPre`, both on
  the caller's stack: `verify_layer`'s and `open`'s `Pre`s put the transcript there, C3). `instance` and `output`
  are read across allocations (`concat`, `eq_kernel`, `dot` after allocations of the call), so they are `OffFree`,
  and apart from the transcript and the slot the call writes.

  ## Main definitions

  * `shapeOf`, `VkPre`, `vkWeights`, `vkFirst`, `layersFail`, `vkOpenFail`, `vkInputsFail`, `vkTailFail`,
    `vkBodyFail`, `vkFail`, `VkPost`, `VkOut`, `vkOpenP`, `vkP`, `vkPR`, `VerifyKeccakC`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs
import Rv64mcFaithful.ProofF.Keccak.Open.Defs

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (vlFail vlP)

/-- The shape `verify_keccak` is called with: `log_steps` in `a2`, `depth` in `a3`. -/
def shapeOf (regs : Reg → Word) : Model.KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

/-- **`verify_keccak`'s precondition**, for the transcript state `t` (its proof owning `bs`), `instance` and
`output`, owning nothing:
* the result's slot: 8-aligned, on the caller's stack; the transcript `t` at `a1` and the slot as T's heap-using
  transcript methods ask them (`TranscSlotPre`); the transcript's 360 bytes on the caller's stack (C3);
* `depth = 12` (`a3`);
* `instance` the slice at `(a4, a5)` (`ESliceH`), off the free heap, and apart from the transcript and the slot
  where nonempty;
* `output` 25 `E`s from `a6` (`ESliceH` of length 25), off the free heap, apart from the transcript and the slot. -/
def VkPre (env : EnvH) (t : Model.TState) (bs : List Hole) (inst output : List E) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    ((regs .x10).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
      (regs .x10).toNat + GenF.Layouts.ResultKeccakOpenings.byteSize ≤ 0xc0000000) ∧
    TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultKeccakOpenings.byteSize t m ∧
    ((regs .x2).toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ 0xc0000000) ∧
    regs .x13 = 12#64 ∧
    (ESliceH env (regs .x2) (regs .x14) (regs .x15) inst m ∧
      OffFree env live (regs .x14) (GenF.Layouts.E.byteSize * inst.length) ∧
      (inst = [] ∨ Apart (regs .x14) (GenF.Layouts.E.byteSize * inst.length) (regs .x11)
          GenF.Layouts.Transcript.byteSize ∧
        Apart (regs .x14) (GenF.Layouts.E.byteSize * inst.length) (regs .x10)
          GenF.Layouts.ResultKeccakOpenings.byteSize)) ∧
    (output.length = 25 ∧ ESliceH env (regs .x2) (regs .x16) (BitVec.ofNat 64 output.length) output m ∧
      OffFree env live (regs .x16) (GenF.Layouts.E.byteSize * 25) ∧
      Apart (regs .x16) (GenF.Layouts.E.byteSize * 25) (regs .x11) GenF.Layouts.Transcript.byteSize ∧
      Apart (regs .x16) (GenF.Layouts.E.byteSize * 25) (regs .x10) GenF.Layouts.ResultKeccakOpenings.byteSize)

/-! ## The Model's failure by panic, in its order -/

/-- The first claim's position weights, as `Model.verifyKeccakRust` makes them: `lanes[j / 64] * x^(j % 64)`. -/
def vkWeights (lanes : List E) : List E :=
  (List.range 1600).map fun j ↦ Model.mulKE (lanes.getD (j / 64) 0) (BF64.ofBitVec (1#64 <<< (j % 64)))

/-- The first claim, as `Model.verifyKeccakRust` makes it from the segment's and the lanes' challenges, the
committed value and `dot(lanes[..25], output)`. -/
def vkFirst (shape : Model.KeccakShape) (inst segment lanePt : List E) (committed lastDot : E) : KeccakClaim :=
  ⟨committed + (Model.eqKernelRust segment).getD (shape.segments - 1) 0 * lastDot, Model.eqKernelRust (inst.take 4),
    inst.drop 4 ++ segment, vkWeights (Model.eqKernelRust lanePt)⟩

/-- **The layers' panic**: some `verify_layer` of the steps panics (`vlFail`), the ones before it succeeding. -/
def layersFail (shape : Model.KeccakShape) : List Nat → KeccakClaim → Model.TState → Prop
  | [], _, _ => False
  | s :: ss, c, t => vlFail shape s c t ∨
      ∃ c' t', (Model.verifyLayerRust shape s c).run t = some (c', t') ∧ layersFail shape ss c' t'

/-- **`open`'s panic** at the value `v` (`Open.openFail` at the shape): its `sumcheck`'s. -/
def vkOpenFail (shape : Model.KeccakShape) (v : E) (t : Model.TState) : Prop :=
  sumcheckFail 3 (List.replicate shape.slotBits none) ([], v) t

/-- **The inputs' panic**, from the last claim: the pack's `sumcheck`, the second `open`, `next_scalars(64)`. -/
def vkInputsFail (shape : Model.KeccakShape) (claim : KeccakClaim) (t : Model.TState) : Prop :=
  sumcheckFail 3 (List.replicate 4 none) ([], claim.value) t ∨
    ∃ low v t₁, (Model.TM.sumcheck claim.value 3 (List.replicate 4 none)).run t = some ((low, v), t₁) ∧
      (vkOpenFail shape v t₁ ∨ ∃ r t₂, (Model.openRust shape claim 0 shape.segments v).run t₁ = some (r, t₂) ∧
        nextScalarsFail 64 t₂)

/-- **After the layers**: where there is more than one segment, the outputs' `open` and `next_scalar` (the check
between them an `Err`, not a panic), then the inputs' (`vkInputsFail`). -/
def vkTailFail (shape : Model.KeccakShape) (first claim : KeccakClaim) (committed : E) (t : Model.TState) : Prop :=
  if 1 < shape.segments then
    vkOpenFail shape committed t ∨
      ∃ r t₁, (Model.openRust shape first 1 (shape.segments - 1) committed).run t = some (r, t₁) ∧
        (nextScalarFail t₁ ∨ ∃ w t₂, Model.TM.nextScalar.run t₁ = some (w, t₂) ∧
          ∃ t₃, (Model.TM.whenChecked (Model.TM.require (r.2.1.getD 0 0 * w = r.2.2))).run t₂ = some ((), t₃) ∧
            vkInputsFail shape claim t₃)
  else vkInputsFail shape claim t

/-- **From the first claim on**: the layers `0 :: 1..depth` (`layersFail`), then the tail. -/
def vkBodyFail (shape : Model.KeccakShape) (first : KeccakClaim) (committed : E) (t : Model.TState) : Prop :=
  layersFail shape (0 :: List.range' 1 (shape.depth - 1)) first t ∨
    ∃ claim t', ((0 :: List.range' 1 (shape.depth - 1)).foldlM
        (fun c s ↦ Model.verifyLayerRust shape s c) first).run t = some (claim, t') ∧
      vkTailFail shape first claim committed t'

/-- **`verify_keccak`'s panic**: `absorb`'s assertion in one of its transcript calls, every step before it
succeeding (`Model.verifyKeccakRust`'s order): the shapes' `require` passes; then `grind_check` (`grindFail`), or
past it (the `samples` and `dot` cannot fail on these shapes) the inlined `next_scalar` of the committed value
(`nextScalarFail`, where there is more than one segment), or a layer, an `open`, the outputs' `next_scalar`, the
pack's `sumcheck` or `next_scalars(64)` (`vkBodyFail`). -/
def vkFail (shape : Model.KeccakShape) (inst output : List E) (t : Model.TState) : Prop :=
  (inst.length = shape.logSteps ∧ output.length = 25 ∧ 4 ≤ shape.logSteps) ∧
    (grindFail (Model.grindingBitsRust
        (BitVec.ofNat 128 (Model.log2CeilRust (BitVec.ofNat 64 shape.segments) + 5))) t ∨
      ∃ t₁, (Model.TM.grindCheck (Model.grindingBitsRust
          (BitVec.ofNat 128 (Model.log2CeilRust (BitVec.ofNat 64 shape.segments) + 5)))).run t = some ((), t₁) ∧
        ∃ segment t₂, (Model.TM.samples (Model.log2CeilRust (BitVec.ofNat 64 shape.segments))).run t₁ =
            some (segment, t₂) ∧
          ∃ lanePt t₃, (Model.TM.samples 5).run t₂ = some (lanePt, t₃) ∧
            ∃ d, Model.dotRust ((Model.eqKernelRust lanePt).take 25) output = some d ∧
              if 1 < shape.segments then
                nextScalarFail t₃ ∨ ∃ c t₄, Model.TM.nextScalar.run t₃ = some (c, t₄) ∧
                  vkBodyFail shape (vkFirst shape inst segment lanePt c d) c t₄
              else vkBodyFail shape (vkFirst shape inst segment lanePt 0 d) 0 t₃)

/-! ## The contract -/

/-- **`verify_keccak`'s result, two-sided**: where the Model has `some (o, t')`, `Ok`'s openings `o` in the slot
(its first word not the niche), their blocks new, in use (the live set a permutation of them and the entry's, T's
form) and 8-aligned, the transcript at `t'` owning the same `bs`, its proof reference unchanged (so that `walk`
chains its next transcript call); where it has `none` without a panic, `Err`'s niche in the slot's first word, the
live set as it was, and no panic (`¬ vkFail`). -/
def VkPost (env : EnvH) (t : Model.TState) (bs : List Hole) (inst output : List E) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.verifyKeccakRust (shapeOf regs) inst output).run t with
  | some (o, t') =>
      m'.getMem (regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultKeccakOpenings.Err.tag ∧
        (∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧ KeccakOpeningsAtH m' (regs .x10) o bufs ∧
          ∀ b ∈ bufs, b.addr % 8 = 0) ∧
        TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => m'.getMem (regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultKeccakOpenings.Err.tag ∧ live'.Perm live ∧
      ¬ vkFail (shapeOf regs) inst output t

/-- What it writes besides its stack and the heap: the slot, and the transcript (`TrOut`, as T's callees write it). -/
def VkOut (regs : Reg → Word) (_m : MachineState) (w : Word) : Prop :=
  (regs .x10).toNat ≤ w.toNat ∧ w.toNat < (regs .x10).toNat + GenF.Layouts.ResultKeccakOpenings.byteSize ∨
    TrOut (regs .x11) w

/-- **An `open`'s peak** at `depth = 12` (six slot bits, a point tail of one coordinate): its equalities, its
`sumcheck` (the slot's buffer in it) and its two kernels (`Open.openP` at these shapes). -/
def vkOpenP : Nat := alignSize (24 * 6) + scP 3 6 + ekP 1 + ekP 6

/-- **The peak and the drift**, for `log_steps`: every allocation of the call and of its callees, `alignSize`-charged
(W1's convention, as `vlP`: a returned block may end above a freed one, so the drift is the sum, and so is the
peak). In program order: the segment's sample (one `E`), the first point (`concat`, `log_steps - 3` `E`s), the
lanes' samples (five), their kernel, the 1,600 weights, the segment's kernel, `mu` (`eq_kernel` of four), the twelve
layers (`vlP` at a point of `log_steps - 3`), the outputs' `open`, the outputs' point (`concat`, `log_steps + 6`),
the pack's `sumcheck` (four rounds), the inputs' `open`, the slices (`next_scalars(64)`), `multilinear_eval` of
`mu` at four coordinates, and the inputs' point (`concat`, `4 + (log_steps - 4) + 6`). -/
def vkP (logSteps : Nat) : Nat :=
  allocP 16 + allocP (16 * (logSteps - 3)) + alignSize 80 + ekP 5 + alignSize (16 * 1600) + ekP 1 + ekP 4 +
    12 * vlP logSteps (logSteps - 3) + vkOpenP + allocP (16 * (logSteps + 6)) + scP 3 4 + vkOpenP + nsP 64 +
    mleP 16 4 + allocP (16 * (4 + (logSteps - 4) + 6))

/-- `vkP` at the entry's `log_steps` (`a2`) where the shapes' `require` can pass (`log_steps` the length of
`instance`, at least 4), else nothing: the `Err` of the `require` comes before every allocation, so an unbounded
`a2` does not license a stop. -/
def vkPR (regs : Reg → Word) (_m : MachineState) : Nat :=
  if regs .x12 = regs .x15 ∧ 4 ≤ (regs .x12).toNat then vkP (regs .x12).toNat else 0

/-- **The contract of `verify_keccak`**, for every transcript state (with its proof's blocks), `instance` and
`output`, in T's exact-stop shape: `ContractXTH` owning nothing, peak and drift `vkPR`, stopping (`a0 = 2`) only
without `Room` or at a transcript call's panic (`vkFail`). -/
def VerifyKeccakC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t bs inst output, ContractXTH env p i need (VkPre env t bs inst output) (VkPost env t bs inst output) VkOut
    vkPR vkPR fun _ _ _ regs _ => vkFail (shapeOf regs) inst output t

end Rv64mc.ProofF.Keccak.VerifyKeccak
