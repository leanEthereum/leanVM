/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Defs

  What `verify_keccak`'s no-abort proof (`VerifyKeccakB`) shares: its budget (`vkB n d`, `n` the claims' point length
  `log_steps - 3`, `d` the depth: its allocating calls' budgets in program order) and the running bounds between them
  (`kA` to `kO`), its callees' second contracts with their heap use (the forms the `Table` theorems give), the entry's
  facts with no abort (`CtxB`), what every part carries besides `VerifyKeccakT`'s invariants (`XK`: `NEXT` within a
  running bound and no ground challenge waiting), the invariants at the parts' joins (`EInvB`, `I214B`, `I326B`,
  `I441B`, `I512B`, the epilogue's `FInvB`) and the postcondition with no abort (`PostX`, `PostXL`, `PostB`).

  ## Main definitions

  * `bCc`, `bSa`, `kA` .. `kO`, `vkB`, `vkBudget`, `GbW`, `GcW`, `SasW`, `NxW`, `CcW`, `AlW`, `BmW`, `DtW`, `VlW`,
    `OpW`, `McW`, `MlW`, `CtxB`, `XK`, `PostX`, `PostXL`, `PostB`, `EInvB`, `I214B`, `I326B`, `I441B`, `I512B`, `FInvB`

  ## Main results

  * `k_vals`, `tag_lt`, `tag_notIn`, `tag_store`, `tag_fresh`, `tag_res`, `xk_store`, `xk_mono`, `xk_call`, `sp_at`,
    `postXL_of`, `ret_okB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakT.Entry
import Rv64mc.Proof.Keccak.VerifyKeccakT.Layers
import Rv64mc.Proof.Keccak.VerifyLayerB
import Rv64mc.Proof.Keccak.OpenB
import Rv64mc.Proof.Transcript.SamplesB
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Runtime.ConcatSliceEB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Multilinear.MultilinearEvalEB

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Keccak.VerifyKeccakT (Ctx BaseM PostT Out FInv I214 I326 I441 I512)
open Rv64mc.Proof.Keccak.VerifyLayerB (ClaimOk vlB)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-! ### The budget -/

/-- `concat`'s budget over `c` slices of `S` elements in all (`ConcatSliceEB.csBudget`). -/
def bCc (S c : Nat) : Nat := 16 * S + 7 + c * Runtime.ConcatSliceEB.csQ S c

/-- `samples(k)`'s budget (`SamplesB.samplesBudget`). -/
def bSa (k : Nat) : Nat := 64 * k + 160

/-- The weights' `alloc(0x6400)` (`AllocB.allocBudget`). -/
def bAl : Nat := 25600 + 7

/-- The weights' `reserve(0x640)` on the header `(0x640, block, 0)` (`ReserveB.reserveBudget`). -/
def bRs : Nat := (2 * 1600 + 0 + 1600 + 8) * 16 + 7

/-- `eq_kernel(&instance[..4])`'s budget (`EqKernelB.eqBudget` at four coordinates). -/
def bEq4 : Nat := 64 * 16 + 160 + Field.ScaledNewB.scaledBudget * 4

/-- `keccak::open`'s budget (`OpenB.opBudget`). -/
def bOp : Nat := OpenB.feoB + OpenB.scB + OpenB.eq1B + OpenB.eq6B

/-- The inputs' `sumcheck`: four rounds of count `3` (`SumcheckB.scBudget`). -/
def bSc4 : Nat := 16 * 4 + 7 + 4 * Transcript.SumcheckB.srpS 3

/-- `next_scalars(64)`'s budget (`NextScalarsB.nsBudget`). -/
def bNs64 : Nat := 71 + (48 * 64 + 151) * 64

/-- `multilinear_eval(&mu, &low)`'s budget: `16` values, `4` coordinates (`MultilinearEvalEB.mleBudget`). -/
def bMl : Nat := 64 * 16 + 160 + Field.ScaledNewB.scaledBudget * 4

/-- The running bound after the segment's `samples(1)`. -/
def kA : Nat := bSa 1
/-- After the point's `concat` (`instance[4..]` and the segment: `n` elements). -/
def kB (n : Nat) : Nat := kA + bCc n 2
/-- After the lanes' `samples(5)`. -/
def kC (n : Nat) : Nat := kB n + bSa 5
/-- After the lanes' `eq_kernel` (five coordinates). -/
def kD (n : Nat) : Nat := kC n + VerifyLayerB.bEq5
/-- After the weights' `alloc`. -/
def kE (n : Nat) : Nat := kD n + bAl
/-- After the weights' `reserve`. -/
def kF (n : Nat) : Nat := kE n + bRs
/-- After the segment's `eq_kernel` (one coordinate): the bound at label 214. -/
def kG (n : Nat) : Nat := kF n + OpenB.eq1B
/-- After `mu`'s `eq_kernel` (four coordinates). -/
def kH (n : Nat) : Nat := kG n + bEq4
/-- After the `d` layers. -/
def kI (n d : Nat) : Nat := kH n + d * vlB n
/-- After the committed outputs' `open`. -/
def kJ (n d : Nat) : Nat := kI n d + bOp
/-- After the outputs' `concat` (`instance` and the slot: `n + 9` elements): the bound at label 441. -/
def kK (n d : Nat) : Nat := kJ n d + bCc (n + 9) 2
/-- After the inputs' `sumcheck`. -/
def kL (n d : Nat) : Nat := kK n d + bSc4
/-- After the inputs' `open`. -/
def kM (n d : Nat) : Nat := kL n d + bOp
/-- After `next_scalars(64)`: the bound at label 512. -/
def kN (n d : Nat) : Nat := kM n d + bNs64
/-- After `multilinear_eval`. -/
def kO (n d : Nat) : Nat := kN n d + bMl
/-- **`verify_keccak`'s budget** at claims' points of `n` elements and depth `d`: after the inputs' `concat` (`low`,
    the point's first `n - 1`, the slot: `n + 9` elements). -/
def vkB (n d : Nat) : Nat := kO n d + bCc (n + 9) 3

/-- `vkB` at the entry (`HoldsT.within`'s form): `n = log_steps - 3` (`a2`), `d = depth`. The parts read it as
    `instance.len - 3` (`nK`): the shape's check returns `Err` before any call unless the two are equal. -/
def vkBudget (regs : Reg → Word) (_m : MachineState) : Nat := vkB ((regs .x12).toNat - 3) (regs .x13).toNat

theorem bOp_val : bOp = 649177 := by
  simp only [bOp, OpenB.feoB, OpenB.scB, OpenB.eq1B, OpenB.eq6B, Field.ScaledNewB.scaledBudget,
    VerifyLayerB.srpS3]

/-- The running bounds in closed form (linear in `n` and in `d * vlB n`), for `omega`. -/
theorem k_vals (n d : Nat) : kA = 224 ∧ kB n = 2293 + 272 * n ∧ kC n = 2773 + 272 * n ∧
    kD n = 456341 + 272 * n ∧ kE n = 481948 + 272 * n ∧ kF n = 558883 + 272 * n ∧ kG n = 649443 + 272 * n ∧
    kH n = 1011715 + 272 * n ∧ kI n d = 1011715 + 272 * n + d * vlB n ∧
    kJ n d = 1660892 + 272 * n + d * vlB n ∧ kK n d = 1665409 + 544 * n + d * vlB n ∧
    kL n d = 1673364 + 544 * n + d * vlB n ∧ kM n d = 2322541 + 544 * n + d * vlB n ∧
    kN n d = 2528884 + 544 * n + d * vlB n ∧ kO n d = 2891156 + 544 * n + d * vlB n ∧
    vkB n d = 2904384 + 1328 * n + d * vlB n := by
  simp only [vkB, kO, kN, kM, kL, kK, kJ, kI]
  generalize d * vlB n = W
  simp only [kH, kG, kF, kE, kD, kC, kB, kA, bCc, bSa, bAl, bRs, bEq4, bOp_val, bSc4, bNs64, bMl,
    VerifyLayerB.bEq5, OpenB.eq1B, Field.ScaledNewB.scaledBudget, VerifyLayerB.srpS3, Runtime.ConcatSliceEB.csQ,
    Nat.reducePow, Nat.reduceAdd, Nat.reduceMul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact trivial | omega

/-! ### The callees' second contracts with their heap use (the `Table` theorems' forms) -/

/-- `grinding_bits` with its heap use `0` (`BoolB2b4.gbW`). -/
abbrev GbW := VerifyLayerB.GbW

/-- `grind_check` with no abort (`BoolB1c.grindCheckW`). -/
abbrev GcW := VerifyLayerB.GcW

/-- `samples` with no abort (`BoolB1c.samplesW`). -/
def SasW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SamplesB.PreB env)
    (fun r m r' m' => Transcript.SamplesB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SamplesB.samplesBudget r m)
    (NextScalar.Out Layouts.Vec.byteSize)

/-- `next_scalar` with no abort (`BoolB1c.nextScalarW`). -/
def NxW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarB.PreBP env)
    (fun r m r' m' => Transcript.NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

/-- `concat` of slices with no abort (`BoolB1b3.concatSliceEW`). -/
def CcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.ConcatSliceEB.PreB env)
    (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m) SretVecOut

/-- `alloc` with no abort (`BoolB1a.allocW`). -/
def AlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `base_mul` with its heap use `0` (`BoolB1a.baseMulW`). -/
def BmW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Spec.Field.BaseMul.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `dot` on slices of one length with its heap use `0` (`BoolB1b.dotSafeW`). -/
def DtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.DotSafeT.PreS env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `keccak::verify_layer` with no abort and its heap use (`BoolB2b4.verifyLayerW`). -/
def VlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (VerifyLayerB.PreB env)
    (fun regs m r' m' => VerifyLayerB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + VerifyLayerB.vlBudget regs m) VerifyLayerT.Out

/-- `keccak::open` with no abort and its heap use (`BoolB2b3.openW`). -/
def OpW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (OpenB.PreB env)
    (fun regs m r' m' => OpenB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + OpenB.opBudget regs m) OpenT.Out

/-- `memcpy` with its heap use `0` (`BoolB1a.memcpyN`). -/
def McW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (CopyPreT false env)
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

/-- `multilinear_eval::<E>` with no abort (`BoolB1b2.multilinearEvalEW`). -/
def MlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.MultilinearEvalEB.PreBP env)
    (fun regs m _ m' => True ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalEB.mleBudget regs m)
    (Spec.Whir.SretOut 24)

/-! ### The entry's facts, the carried words, the postcondition -/

/-- The claims' point length at the entry: `instance.len - 3` (`log_steps - 3` once the shape's check passed). -/
def nK (regs : Reg → Word) : Nat := (regs .x15).toNat - 3

/-- **The entry's facts with no abort**: the stream `Placed`, `8 < depth ≤ 12` (`a3`, so two segments), the heap
    holding `vkB`. -/
structure CtxB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  sp : StreamPlaced env m (regs .x11)
  d1 : 8 < (regs .x13).toNat
  d2 : (regs .x13).toNat ≤ 12
  fit : (env.next m).toNat + vkB (nK regs) (regs .x13).toNat ≤ env.heapEnd.toNat

/-- **What every part carries besides `VerifyKeccakT`'s invariants**: `NEXT` at most `c` above the entry's, and no
    ground challenge waiting (the transcript's tag `0`). -/
def XK (env : Env) (regs : Reg → Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + c ∧ M.getMem (regs .x11) = 0#64

/-- **What the parts give at the epilogue**: unless the result holds `Err`, no ground challenge waiting, the
    inputs' point of `instance.len + 6` elements (`low`, the point's first `instance.len - 4`, the slot's `6`), `64`
    slices, and, unless `None`, the outputs' point of `instance.len + 6` elements (`instance`, the slot). -/
def PostX (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x11) = 0#64 ∧ (m'.getMem (regs .x10 + 16#64)).toNat = (regs .x15).toNat + 6 ∧
      (m'.getMem (regs .x10 + 40#64)).toNat = 64 ∧
      (m'.getMem (regs .x10 + 48#64) ≠ 18446744073709551615#64 →
        (m'.getMem (regs .x10 + 64#64)).toNat = (regs .x15).toNat + 6)

/-- **The postcondition's addition with no abort**: `PostX` in `log_steps` (`a2`): unless the result holds `Err`, no
    ground challenge waiting, the inputs' point of `log_steps + 6` elements, `64` slices, and, unless `None`, the
    outputs' point of `log_steps + 6` elements. -/
def PostXL (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x11) = 0#64 ∧ (m'.getMem (regs .x10 + 16#64)).toNat = (regs .x12).toNat + 6 ∧
      (m'.getMem (regs .x10 + 40#64)).toNat = 64 ∧
      (m'.getMem (regs .x10 + 48#64) ≠ 18446744073709551615#64 →
        (m'.getMem (regs .x10 + 64#64)).toNat = (regs .x12).toNat + 6)

/-- `PostX` is `PostXL` once `instance.len = log_steps`. -/
theorem postXL_of {regs : Reg → Word} {m' : MachineState} (hx : regs .x15 = regs .x12) (h : PostX regs m') :
    PostXL regs m' := by
  unfold PostX at h
  rw [hx] at h
  exact h

/-- The postcondition with no abort: `VerifyKeccakT.PostT` and `PostXL`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostXL regs m'

/-- **After the prologue's stores** (label 14): `EInv`, `NEXT` and the tag as at the entry. -/
def EInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  VerifyKeccakT.EInv env ret top regs m R M ∧ XK env regs m 0 M

/-- **After `last`** (label 214): `I214`, `XK` within `kG`, the point (`sp + 0x68`) of `n` elements, the weights'
    `1600` (`s5`). -/
def I214B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I214 env ret top regs m R M ∧ XK env regs m (kG (nK regs)) M ∧
    (M.getMem (top + 18446744073709549192#64)).toNat = nK regs ∧ (R .x21).toNat = 1600

/-- **After the layers** (label 326): `I326`, `XK` within `kI`, both claims (`sp + 0x98`, `sp + 0xf0`) of the shape
    `ClaimOk` with points of `n` elements. -/
def I326B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I326 env ret top regs m R M ∧ XK env regs m (kI (nK regs) (regs .x13).toNat) M ∧
    ClaimOk M (top + 18446744073709549224#64) (nK regs) ∧ ClaimOk M (top + 18446744073709549312#64) (nK regs)

/-- **At the inputs' `sumcheck`** (label 441): `I441`, `XK` within `kK`, the last claim `ClaimOk`, the outputs' point
    (unless `None`) of `n + 9` elements (its length at `sp + 0x158`). -/
def I441B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I441 env ret top regs m R M ∧ XK env regs m (kK (nK regs) (regs .x13).toNat) M ∧
    ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧
    (R .x8 = 18446744073709551615#64 ∨ (M.getMem (top + 18446744073709549416#64)).toNat = nK regs + 9)

/-- **After the slices' `next_scalars`** (label 512): `I512`, `XK` within `kN`, the last claim `ClaimOk`, the outputs'
    point (unless `None`, its capacity at `sp + 0x38`) of `n + 9` elements, `low`'s `4` (`s5`), the slot's `6` (`s8`),
    the scalars' `64` unless `Err` (at `sp + 0x570`). -/
def I512B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  I512 env ret top regs m R M ∧ XK env regs m (kN (nK regs) (regs .x13).toNat) M ∧
    ClaimOk M (top + 18446744073709549312#64) (nK regs) ∧
    (M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64 ∨
      (M.getMem (top + 18446744073709549416#64)).toNat = nK regs + 9) ∧
    (R .x21).toNat = 4 ∧ (R .x24).toNat = 6 ∧
    (M.getMem (top + 18446744073709550448#64) ≠ 18446744073709551615#64 →
      (M.getMem (top + 18446744073709550464#64)).toNat = 64)

/-- **At the epilogue** (label 65): `FInv` and `PostX`. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env ret top regs m R M ∧ PostX regs M

/-! ### Lemmas the parts share -/

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- A word of the frame `top + c` as a number. -/
theorem frame_toNat {c : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hc : 18446744073709549072 ≤ c.toNat) :
    (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
  have := c.isLt
  rw [BitVec.toNat_add]; omega

/-- The transcript lies below `NEXT` or above the frame: a call keeps its tag (`keep<k>_2` or `keep<k>_1`). -/
theorem tag_lt (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    (regs .x11).toNat < (env.next M).toNat ∨ (top + 18446744073709549072#64).toNat ≤ (regs .x11).toNat := by
  have hn0 := hB.1.1.1
  have h1 := hC.tO.1.1
  rw [frame_toNat hlim (by decide)]
  simp only [Layouts.Transcript.byteSize, BitVec.toNat_ofNat] at h1 ⊢
  have hn := hB.1.1.2.1
  omega

/-- The transcript's tag is not in a range of the frame. -/
theorem tag_notIn {c : Word} {n : Nat} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hn : c.toNat + n ≤ 18446744073709551616) : ¬ InRange (top + c) n (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  have := c.isLt
  have e := frame_toNat hlim hc
  simp only [Layouts.Transcript.byteSize] at h1
  unfold InRange
  omega

/-- The transcript's tag through a store into the frame. -/
theorem tag_store {c v : Word} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat) :
    (X.setMem (top + c) v).getMem (regs .x11) = X.getMem (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  have := c.isLt
  have e := frame_toNat hlim hc
  simp only [Layouts.Transcript.byteSize] at h1
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- The transcript's tag through a store at or above `NEXT` at the entry and below the heap's end. -/
theorem tag_fresh {a v : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (h1 : (env.next m).toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ env.heapEnd.toNat) : (X.setMem a v).getMem (regs .x11) = X.getMem (regs .x11) := by
  have hlay := env.layout
  have h := hC.tO.1.1
  simp only [Layouts.Transcript.byteSize] at h
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- The transcript's tag through a store into the result. -/
theorem tag_res {a v : Word} (hC : Ctx env top regs m) (h1 : (regs .x10).toNat ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ (regs .x10).toNat + 88) : (X.setMem a v).getMem (regs .x11) = X.getMem (regs .x11) := by
  have h := hC.apST
  unfold Apart at h
  simp only [Layouts.Transcript.byteSize] at h
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`XK` through a store into the frame.** -/
theorem xk_store {c v : Word} {k : Nat} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat) (h : XK env regs m k X) :
    XK env regs m k (X.setMem (top + c) v) := by
  refine ⟨?_, (tag_store hC hB hlim hc).trans h.2⟩
  rw [VerifyKeccakT.next_slot hlim hc]
  exact h.1

/-- `XK` within a larger bound. -/
theorem xk_mono {k k' : Nat} (h : XK env regs m k M) (hk : k ≤ k') : XK env regs m k' M :=
  ⟨by have := h.1; omega, h.2⟩

/-- **`XK` across a call** using at most `d` bytes of heap and leaving the tag `0`. -/
theorem xk_call {k d : Nat} (h : XK env regs m k M) (hn : (env.next X).toNat ≤ (env.next M).toNat + d)
    (ht : X.getMem (regs .x11) = 0#64) : XK env regs m (k + d) X :=
  ⟨by have := h.1; omega, ht⟩

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame: `verify_keccak`
    writes neither the proof's address nor the stream's words. -/
theorem sp_at (hCB : CtxB env regs m) (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) : StreamPlaced env M (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hC.tO
  have hA := hC.tT.2.2.1
  have hS := hC.apST
  have hSP := hC.apSP
  have ha := hC.tT.2.1.lt
  have hq := hC.tT.2.2.2.2.1.lt
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hS hSP hO1 hO2 hP1 hP2 ha hq
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine Transcript.TranscriptOkB.StreamPlaced.frame hCB.sp hC.tO hB.1.1 hnx (by omega) ?_ fun k hk => ?_
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

set_option rv_sym.heap true in
/-- **The epilogue and the return** (`VerifyKeccakT.ret_ok`) from `FInv` and `PostXL`, `PostXL` given apart (`hk`
    curried, so that the executor does not try it). -/
theorem ret_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' → PostXL regs m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 2544 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M ∧ PostXL regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes⟩, hx⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hc0 := hM.2.1
  rv_introT hR
  rv_symT hp with [hlim]
  obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
  refine hk _ _ ⟨⟨?_, hF, hst, hT, h2 ▸ hO, hP, hRes⟩, hc0⟩ hx
  simp only [AbiRegs, Tactic.rf]
  exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩

end Rv64mc.Proof.Keccak.VerifyKeccakB
