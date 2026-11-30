/-
  Rv64mc.Proof.Keccak.VerifyLayerB.Defs

  What `keccak::verify_layer`'s no-abort proof (`VerifyLayerB`) shares: the shape of a claim it reads and returns
  (`ClaimOk`: `mu` of `16` elements, a point of `n`, `1600` weights), its budget (`vlB n`, `n` the claim's point
  length, the eleven allocating calls' budgets) and the running bounds between them (`cA` to `cJ`), its callees'
  second contracts with their heap use (the forms the `Table` theorems give), the entry's facts with no abort
  (`CtxB`), what every part carries besides `VerifyLayerT`'s invariants (`XB`: `NEXT` within a running bound and no
  ground challenge waiting), the four invariants at the parts' joins (`G1B`, `G3B`, `G6B`, the return's `RetB`) and
  the postcondition with no abort (`PostX`, `PostB`).

  ## Main definitions

  * `nP`, `ClaimOk`, `vlB`, `cA` .. `cJ`, `vlBudget`, `NsW`, `SrW`, `RbW`, `GbW`, `GcW`, `SaW`, `IwW`, `PeW`, `FoW`,
    `SlW`, `TfW`, `FiW`, `LtW`, `CtxB`, `XB`, `PostX`, `PostB`, `RetB`, `G1B`, `G3B`, `G6B`

  ## Main results

  * `tag_lt`, `tag_store`, `xb_store`, `xb_mono`, `xb_call`, `sp_at`, `vec_placed`, `ret_okB`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT
import Rv64mc.Proof.Keccak.OpenB.Defs
import Rv64mc.Proof.Transcript.NextScalarsEB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Field.ESumRangeB
import Rv64mc.Proof.Field.ESumRcBitsB
import Rv64mc.Proof.Field.ESumLaneB
import Rv64mc.Proof.Runtime.FromIterOptB
import Rv64mc.Proof.Runtime.FromIterEB
import Rv64mc.Proof.Keccak.InstanceWeightsB
import Rv64mc.Proof.Keccak.TryFromFnB
import Rv64mc.Proof.Keccak.LinearTransposeB

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx BaseM ClaimT PostT Out G1 G3 G6)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-! ### The claim's shape and the budget -/

/-- The claim's point length (the word at `a5 + 0x28`) at the entry. -/
def nP (regs : Reg → Word) (m : MachineState) : Nat := (m.getMem (regs .x15 + 40#64)).toNat

/-- **A claim's shape** at `c`: `mu` of `16` elements, the point of `n`, the weights of `1600` (the lengths at
    `c + 0x10`, `c + 0x28`, `c + 0x40`). -/
def ClaimOk (m : MachineState) (c : Word) (n : Nat) : Prop :=
  (m.getMem (c + 16#64)).toNat = 16 ∧ (m.getMem (c + 40#64)).toNat = n ∧ (m.getMem (c + 64#64)).toNat = 1600

/-- `next_scalars(47)`'s budget (`NextScalarsB.nsBudget` at `47`). -/
def bNs47 : Nat := 71 + (48 * 47 + 151) * 47

/-- `instance_weights`' budget. -/
def bIw : Nat := InstanceWeightsB.iwBudget

/-- The equalities' `from_iter` over a point of `n` elements (`FromIterOptB.fioBudget`). -/
def bFio (n : Nat) : Nat := 96 * n + 224

/-- The first `sumcheck`'s budget: `n` rounds of count `3` (`SumcheckB.scBudget`). -/
def bSc1 (n : Nat) : Nat := 16 * n + 7 + n * Transcript.SumcheckB.srpS 3

/-- The second `sumcheck`'s budget: `11` rounds of count `4`. -/
def bSc2 : Nat := 16 * 11 + 7 + 11 * Transcript.SumcheckB.srpS 4

/-- `next_scalars(3)`'s budget. -/
def bNs3 : Nat := 71 + (48 * 3 + 151) * 3

/-- `eq_kernel`'s budget at five coordinates (`EqKernelB.eqBudget`). -/
def bEq5 : Nat := 64 * 32 + 160 + Field.ScaledNewB.scaledBudget * 5

/-- The weights' `from_iter` over `0..1600` (`FromIterEB.fieBudget`). -/
def bFie : Nat := 64 * 1600 + 160

/-- `linear_transpose`'s budget. -/
def bLt : Nat := LinearTransposeB.ltBudget

/-- The running bound after `next_scalars(47)`. -/
def cA : Nat := bNs47
/-- After the segments' `eq_kernel` of one coordinate (also the bound at the first grind, either branch). -/
def cB : Nat := cA + OpenB.eq1B
/-- After `instance_weights`. -/
def cC : Nat := cB + bIw
/-- After the equalities' `from_iter`. -/
def cD (n : Nat) : Nat := cC + bFio n
/-- After the first `sumcheck` (the bound at the second). -/
def cE (n : Nat) : Nat := cD n + bSc1 n
/-- After the second `sumcheck`. -/
def cF (n : Nat) : Nat := cE n + bSc2
/-- After `next_scalars(3)`. -/
def cG (n : Nat) : Nat := cF n + bNs3
/-- After `eq_kernel(&local[..6])`. -/
def cH (n : Nat) : Nat := cG n + OpenB.eq6B
/-- After `eq_kernel(&local[6..])` (the bound at the second grind). -/
def cI (n : Nat) : Nat := cH n + bEq5
/-- After the weights' `from_iter`. -/
def cJ (n : Nat) : Nat := cI n + bFie
/-- **`verify_layer`'s budget** at a claim's point of `n` elements: after `linear_transpose`. -/
def vlB (n : Nat) : Nat := cJ n + bLt

/-- `vlB` at the entry's claim (`HoldsT.within`'s form). -/
def vlBudget (regs : Reg → Word) (m : MachineState) : Nat := vlB (nP regs m)

theorem srpS3 : Transcript.SumcheckB.srpS 3 = 1971 := by decide
theorem srpS4 : Transcript.SumcheckB.srpS 4 = 2602 := by decide

/-- The running bounds in closed form (each linear in `n`), for `omega`. -/
theorem c_vals (n : Nat) : cA = 113200 ∧ cB = 203760 ∧ cC = 204926 ∧ cD n = 205150 + 96 * n ∧
    cE n = 205157 + 2083 * n ∧ cF n = 233962 + 2083 * n ∧ cG n = 234918 + 2083 * n ∧
    cH n = 780806 + 2083 * n ∧ cI n = 1234374 + 2083 * n ∧ cJ n = 1336934 + 2083 * n ∧
    vlB n = 1439476 + 2083 * n := by
  simp only [vlB, cJ, cI, cH, cG, cF, cE, cD, cC, cB, cA, bNs47, bIw, bFio, bSc1, bSc2, bNs3, bEq5, bFie, bLt,
    OpenB.eq1B, OpenB.eq6B, InstanceWeightsB.iwBudget, LinearTransposeB.ltBudget, Field.ScaledNewB.scaledBudget,
    srpS3, srpS4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-! ### The callees' second contracts with their heap use (the `Table` theorems' forms) -/

/-- `next_scalars` with no abort, exactly `count` elements, and its heap use (`BoolB2b2.nextScalarsWE`). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- The projected sum with no abort (`BoolB1b3.eSumRangeW`). -/
def SrW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Field.ESumRangeB.SumPreB env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- The round constant's bit sum with no abort (`BoolB1b.eSumRcBitsW`). -/
def RbW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Field.ESumRcBitsB.SumPreB env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `grinding_bits` with its heap use `0` (its total contract through `HoldsT.within`). -/
def GbW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `grind_check` with no abort (`BoolB1c.grindCheckW`). -/
def GcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.GrindCheckB.PreBP env)
    (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Transcript.GrindCheck.Out

/-- `sample` with no abort, leaving no ground challenge waiting (`BoolB1c.sampleW`). -/
def SaW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Transcript.Sample.Out

/-- `instance_weights` with no abort (`BoolB2b.instanceWeightsW`). -/
def IwW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (InstanceWeightsB.PreB env)
    (fun regs m r' m' => InstanceWeightsT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + InstanceWeightsB.iwBudget)
    Spec.Keccak.InstanceWeights.Out

/-- `poly_eval` with its heap use `0` (`BoolB1b.polyEvalW`). -/
def PeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ cs pt, HoldsT env p i need (Multilinear.PolyEvalOwnT.PreT env cs pt)
    (fun r m r' m' => Spec.Multilinear.PolyEval.Post cs pt r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- The equalities' `from_iter` with no abort (`BoolB1a4.fromIterOptionEW`). -/
def FoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromIterOptB.FromIterPreB env)
    (fun regs m r' m' => Runtime.FromIterOptT.FromIterPostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromIterOptB.fioBudget regs m) SretVecOut

/-- The layer check's lane sum with no abort (`BoolB1b3.eSumLaneW`). -/
def SlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Field.ESumLaneB.SumPreB env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- The lane weights' `try_from_fn` with no abort (`BoolB2b.tryFromFnLanesW`). -/
def TfW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (TryFromFnB.PreB env)
    (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) TryFromFnT.OutT

/-- The weights' `from_iter` with no abort (`BoolB1a4.fromIterEW`). -/
def FiW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromIterEB.PreB env)
    (fun regs m r' m' => Runtime.FromIterET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromIterEB.fieBudget regs m) SretVecOut

/-- `linear_transpose` with no abort (`BoolB2b.linearTransposeW`). -/
def LtW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (LinearTransposeB.PreB env ws)
    (fun regs m r' m' => LinearTransposeT.PostT env ws regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + LinearTransposeB.ltBudget)
    Spec.Keccak.LinearTranspose.Out

/-! ### The entry's facts, the carried words, the postcondition -/

/-- **The entry's facts with no abort**: the stream `Placed`, `8 < depth ≤ 12` (`a3`, so two segments), `step <
    depth` (`a4`), `4 ≤ log_steps` (`a2`), the claim (`a5`) of the shape `ClaimOk` with its point `log_steps - 3`
    elements, the heap holding `vlB`. -/
structure CtxB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  sp : StreamPlaced env m (regs .x11)
  d1 : 8 < (regs .x13).toNat
  d2 : (regs .x13).toNat ≤ 12
  st : (regs .x14).toNat < (regs .x13).toNat
  l4 : 4 ≤ (regs .x12).toNat
  mu : (m.getMem (regs .x15 + 16#64)).toNat = 16
  pl : nP regs m + 3 = (regs .x12).toNat
  wl : (m.getMem (regs .x15 + 64#64)).toNat = 1600
  fit : (env.next m).toNat + vlB (nP regs m) ≤ env.heapEnd.toNat

/-- **What every part carries besides `VerifyLayerT`'s invariants**: `NEXT` at most `c` above the entry's, and no
    ground challenge waiting (the transcript's tag `0`). -/
def XB (env : Env) (regs : Reg → Word) (m : MachineState) (c : Nat) (M : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next m).toNat + c ∧ M.getMem (regs .x11) = 0#64

/-- **The postcondition's addition with no abort**: unless the result holds `Err`, the result's shape `ClaimOk` with
    the entry's point length, and no ground challenge waiting. -/
def PostX (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    ClaimOk m' (regs .x10) (nP regs m) ∧ m'.getMem (regs .x11) = 0#64

/-- The postcondition with no abort: `VerifyLayerT.PostT` and `PostX`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostX regs m m'

/-- **The return's continuation** (instruction 433), `PostX` beside `VerifyLayerT`'s. -/
abbrev RetB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ R M, R .x2 = top + 18446744073709550896#64 ∧ BaseM env ret top regs m M ∧
    (M.getMem (regs .x10) ≠ 18446744073709551615#64 → ClaimT env M (regs .x10)) ∧ PostX regs m M →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 866, ret, top⟩ :: rest, R, M⟩

/-- **At the first grind** (instruction 153): `G1`, `XB` within `cB`. -/
def G1B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G1 env ret top regs m R M ∧ XB env regs m cB M

/-- **At the second `sumcheck`** (instruction 215): `G3`, `XB` within `cE n`, the first `sumcheck`'s point of `n`
    elements (`s1`), `mu`'s `16` (its length at `sp + 0x50`). -/
def G3B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G3 env ret top regs m R M ∧ XB env regs m (cE (nP regs m)) M ∧ (R .x9).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16

/-- **At the second grind** (instruction 348): `G6`, `XB` within `cI n`, the point's length `n` (at `sp`), `mu`'s
    `16`, `eq_z`'s `64` (at `sp + 0x80`), `eq_lane`'s `32` (at `sp + 0x98`), `t`'s `3` (`s8`). -/
def G6B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  G6 env ret top regs m R M ∧ XB env regs m (cI (nP regs m)) M ∧
    (M.getMem (top + 18446744073709550896#64)).toNat = nP regs m ∧
    (M.getMem (top + 18446744073709550976#64)).toNat = 16 ∧ (M.getMem (top + 18446744073709551024#64)).toNat = 64 ∧
    (M.getMem (top + 18446744073709551048#64)).toNat = 32 ∧ (R .x24).toNat = 3

/-! ### Lemmas the parts share -/

/-- The transcript lies below `NEXT` or above the frame: a call keeps its tag (`keep1_2`). -/
theorem tag_lt {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (htop : 720 ≤ top.toNat) :
    (regs .x11).toNat < (env.next M).toNat ∨ (top + 18446744073709550896#64).toNat ≤ (regs .x11).toNat := by
  have hn0 := hB.1.1.1
  have h1 := hC.tO.1.1
  rw [VerifyLayerT.frame_toNat htop (by decide)]
  simp only [Layouts.Transcript.byteSize, BitVec.toNat_ofNat] at h1 ⊢
  omega

/-- The transcript is not in a slot of the frame. -/
theorem tag_notIn {env : Env} {ret top c : Word} {regs : Reg → Word} {m M : MachineState} {n : Nat}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hc : 18446744073709550896 ≤ c.toNat) (hn : c.toNat + n ≤ 18446744073709551616) :
    ¬ InRange (top + c) n (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  have := c.isLt
  have := top.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  simp only [Layouts.Transcript.byteSize] at h1
  unfold InRange
  omega

/-- The transcript's tag through a store into the frame. -/
theorem tag_store {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M X : MachineState}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hc : 18446744073709550896 ≤ c.toNat) : (X.setMem (top + c) v).getMem (regs .x11) = X.getMem (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  simp only [Layouts.Transcript.byteSize] at h1
  exact VerifyLayerT.getMem_setMem_frame hc (by omega) (by omega)

/-- **`XB` through a store into the frame.** -/
theorem xb_store {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M X : MachineState} {k : Nat}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hc : 18446744073709550896 ≤ c.toNat) (h : XB env regs m k X) : XB env regs m k (X.setMem (top + c) v) := by
  refine ⟨?_, (tag_store hC hB hlim hc).trans h.2⟩
  rw [VerifyLayerT.next_setMem_frame hc hlim]
  exact h.1

/-- `XB` within a larger bound. -/
theorem xb_mono {env : Env} {regs : Reg → Word} {m M : MachineState} {k k' : Nat} (h : XB env regs m k M)
    (hk : k ≤ k') : XB env regs m k' M :=
  ⟨by have := h.1; omega, h.2⟩

/-- **`XB` across a call** using at most `d` bytes of heap and leaving the tag `0`. -/
theorem xb_call {env : Env} {regs : Reg → Word} {m M X : MachineState} {k d : Nat} (h : XB env regs m k M)
    (hn : (env.next X).toNat ≤ (env.next M).toNat + d) (ht : X.getMem (regs .x11) = 0#64) :
    XB env regs m (k + d) X :=
  ⟨by have := h.1; omega, ht⟩

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame: `verify_layer` writes
    neither the proof's address nor the stream's words. -/
theorem sp_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hCB : CtxB env regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) :
    StreamPlaced env M (regs .x11) := by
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
  · simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [Out, NextScalar.Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

/-- **A vector's buffer `Placed`** at a later memory (`NEXT` no lower): none, or live, so below `NEXT`. -/
theorem vec_placed {env : Env} {M X : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    (M.getMem (a + 16#64)).toNat = 0 ∨
      Runtime.WinB.Placed env X (M.getMem (a + 8#64)) (16 * (M.getMem (a + 16#64)).toNat) := by
  rcases VerifyLayerT.vec_slice h hnx with h0 | ⟨hl, -, -⟩
  · exact .inl h0
  · unfold Env.Live at hl
    exact .inr (.inl (by omega))

set_option rv_sym.heap true in
/-- **The return** (`VerifyLayerT.ret_ok`), `PostX` given apart (`hk` curried, so that the executor does not try
    it). -/
theorem ret_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' → PostX regs m m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 720 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) : RetB env p i Q ret top rest regs m := by
  intro R M ⟨hR, ⟨hM, hT, hO, hP⟩, hc, hx⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine hk _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ hx
  all_goals rv_closeT
  exact hT.1.2.2.2

end Rv64mc.Proof.Keccak.VerifyLayerB
