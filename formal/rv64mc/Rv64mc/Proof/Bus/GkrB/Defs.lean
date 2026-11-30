/-
  Rv64mc.Proof.Bus.GkrB.Defs

  What `verify_gkr_grand_products`' no-abort proof (`GkrB`) shares. The function never aborts when no ground
  challenge waits, the proof's stream is `Placed` and the heap holds `gk depth` (`PreB`); it returns `GkrT.PostT`
  and, unless `Err`, no ground challenge waiting and a point of `depth` elements (`PostX`).

  Every grind is of `0` bits (`grinding_bits(2)` and `grinding_bits(step << last)`, at most `8`: `gb_small`), so the
  transcript's tag stays `0` throughout. The layer `layer` (from `depth` down) works on a point of `depth - layer`
  elements and allocates at most `pL depth` (`c1` to `c6`, then the point's `concat`), so the loop's head holds
  `NEXT + layer * pL depth ≤ heapEnd` (`HInvB`) and a layer's parts `NEXT ≤ N0 + c` from the head's `N0` (`LX`).
  The children's lengths are at most `4` (`ChLen`, from `next_scalars(1 << step)`); the samples' length is the step.

  ## Main definitions

  * `dN`, `bFi`, `bSc`, `bSs`, `bSa`, `bSe`, `bCc`, `c1` .. `c6`, `pL`, `gk`, `gkBudget`
  * `NsW`, `AlW`, `GbW`, `GcW`, `SaW`, `PeW`, `FoW`, `ScW`, `SsW`, `MuW`, `RsW`, `SmW`, `SeW`, `CcW`: the callees'
    second contracts with their heap use, as the `Table` theorems give them
  * `PreB`, `PostX`, `PostB`, `specB`, `CtxB`, `LX`, `ChLen`, `HInvB`, `SInvB`, `DInvB`, `GInvB`, `TInvB`, `FInvB`,
    `OInvB`

  ## Main results

  * `c_vals`, `srpS_le`, `ss_le`, `stepN`, `step_mem`, `gb_small`, `head_fit`, `lx_fit`, `lx_mono`, `lx_next`,
    `tag_slot`, `sp_at`
-/

import Rv64mc.Proof.Bus.GkrT.Total
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Transcript.SamplesB
import Rv64mc.Proof.Transcript.SumcheckB
import Rv64mc.Proof.Runtime.FromIterOptB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ConcatVecEB
import Rv64mc.Proof.Multilinear.ShuntEvalB
import Rv64mc.Proof.Bus.ShuntScalarsBL
import Rv64mc.Proof.Transcript.SumcheckRoundPolyB.Parts

namespace Rv64mc.Proof.Bus.GkrB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM Out PreT PostT ResOk HInv SInv DInv GInv TInv FInv OInv)

/-! ### The budget -/

/-- The depth (`a1`) at the entry. -/
abbrev dN (regs : Reg → Word) : Nat := (regs .x11).toNat

/-- The equalities' `from_iter` over a point of at most `d` elements. -/
def bFi (d : Nat) : Nat := 96 * d + 224
/-- `sumcheck` of at most `d` rounds of count `3` or `5` (`srpS 5 = 3329` the larger round). -/
def bSc (d : Nat) : Nat := 16 * d + 7 + d * 3329
/-- One shunt's `next_scalars(1 << step)`, the count at most `4`. -/
def bSs : Nat := 1443
/-- `samples(step)`, the step at most `2`. -/
def bSa : Nat := 288
/-- One `multilinear_eval` over a child of at most `4` elements at a point of at most `2`. -/
def bSe : Nat := 64 * 4 + 160 + Field.ScaledNewB.scaledBudget * 2
/-- The point's `concat` of the samples (at most `2`) and the challenges (at most `d`). -/
def bCc (d : Nat) : Nat := 144 * (d + 2) + 544

/-- The running bound after the equalities' `from_iter`. -/
def c1 (d : Nat) : Nat := bFi d
/-- After `sumcheck` (`SInvB`). -/
def c2 (d : Nat) : Nat := c1 d + bSc d
/-- After the children (`DInvB`): `alloc(96)` and at most four shunt calls. -/
def c3 (d : Nat) : Nat := c2 d + 103 + 4 * bSs
/-- After the products (`GInvB`): `alloc(16 k)` (`k ≤ 3`) and `reserve(k)`. -/
def c4 (d : Nat) : Nat := c3 d + 55 + 279
/-- After `samples`. -/
def c5 (d : Nat) : Nat := c4 d + bSa
/-- After the values (`TInvB`): `alloc(64)` and at most four `multilinear_eval`s. -/
def c6 (d : Nat) : Nat := c5 d + 71 + 4 * bSe
/-- **One layer's budget** at a depth `d`: after the point's `concat`. -/
def pL (d : Nat) : Nat := c6 d + bCc d

/-- **`verify_gkr_grand_products`' budget** at a depth `d`: the values' `alloc(48)`, then `d` layers at most. -/
def gk (d : Nat) : Nat := 55 + d * pL d

/-- `gk` at the entry's depth (`HoldsT.within`'s form). -/
def gkBudget (regs : Reg → Word) (_m : MachineState) : Nat := gk (dN regs)

/-- The running bounds in closed form (each linear in `d`), for `omega`. -/
theorem bSe_val : bSe = 180960 := by decide

theorem c_vals (d : Nat) : bSe = 180960 ∧ c1 d = 96 * d + 224 ∧ c2 d = 3441 * d + 231 ∧ c3 d = 3441 * d + 6106 ∧
    c4 d = 3441 * d + 6440 ∧ c5 d = 3441 * d + 6728 ∧ c6 d = 3441 * d + 730639 ∧ bCc d = 144 * d + 832 ∧
    pL d = 3585 * d + 731471 := by
  refine ⟨bSe_val, ?_⟩
  simp only [pL, c6, c5, c4, c3, c2, c1, bFi, bSc, bSs, bSa, bCc, bSe_val]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact True.intro | omega

/-- **The budget is satisfiable**: at every depth below `64` it is below `2^30`, so a heap of that size holds it. -/
theorem gk_lt {d : Nat} (h : d < 64) : gk d < 2 ^ 30 := by
  have hp : pL d ≤ 3585 * 63 + 731471 := by rw [(c_vals d).2.2.2.2.2.2.2.2]; omega
  have : d * pL d ≤ 63 * (3585 * 63 + 731471) := Nat.mul_le_mul (by omega) hp
  unfold gk; omega

/-- `sumcheck`'s round budget at the counts it is called with. -/
theorem srpS_le {c : Nat} (h : c = 3 ∨ c = 5) : Transcript.SumcheckB.srpS c ≤ 3329 := by
  rcases h with rfl | rfl <;> decide

/-- `next_scalars`' budget at a count of at most `4`. -/
theorem ss_le {c : Nat} (h : c ≤ 4) : 71 + (48 * c + 151) * c ≤ bSs := by
  have : (48 * c + 151) * c ≤ (48 * 4 + 151) * 4 := Nat.mul_le_mul (by omega) h
  unfold bSs; omega

/-- The step word `2 - layer % 2` as a number. -/
theorem stepN {layer : Word} : (2#64 - (layer &&& 1#64)).toNat = 2 - layer.toNat % 2 := by
  have ha : (layer &&& 1#64).toNat = layer.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.and_one_is_mod]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ha]; simp only [BitVec.toNat_ofNat]; omega), ha]; rfl

/-- The step is `1` or `2`. -/
theorem step_mem {layer : Word} : (2#64 - (layer &&& 1#64)).toNat = 1 ∨ (2#64 - (layer &&& 1#64)).toNat = 2 := by
  rw [stepN]; omega

/-- **A grind of a numerator at most `8` is of `0` bits.** -/
theorem gb_small {x : Word} (h : x.toNat ≤ 8) : Model.grindingBitsRust (0#64 ++ x) = 0 := by
  rw [Model.grindingBitsRust_eq]
  have e : (0#64 ++ x).toNat = x.toNat := by
    rw [BitVec.toNat_append]; simp
  rw [e]
  unfold LeanVM.Protocol.Compile.grindingBits LeanVM.Protocol.Compile.securityBits
  split
  · rfl
  · have h0 : x.toNat - 1 ≠ 0 := by omega
    have : (x.toNat - 1).log2 < 3 := (Nat.log2_lt h0).2 (by omega)
    omega

/-! ### The callees' second contracts with their heap use (the `Table` theorems' forms) -/

/-- `next_scalar` with no abort (`BoolB1c.nextScalarW`). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarB.PreBP env)
    (fun r m r' m' => Transcript.NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

/-- `alloc` under `Fits` with its heap use (`BoolB1a.allocW`). -/
def AlW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => AllocPre regs m ∧ Fits env Runtime.AllocB.allocBudget regs m)
    (fun regs m r' m' => AllocPost env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m)

/-- `grinding_bits` with its heap use `0` (`BoolB2b4.gbW`). -/
def GbW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `grind_check` with no abort (`BoolB1c.grindCheckW`). -/
def GcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.GrindCheckB.PreBP env)
    (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Transcript.GrindCheck.Out

/-- `sample` with no abort (`BoolB1c.sampleW`). -/
def SaW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Transcript.Sample.Out

/-- `poly_eval`'s safety with its heap use `0` (`BoolB1c4.polySafeW`). -/
abbrev PeW := Transcript.SumcheckB.PolyW

/-- The equalities' `from_iter` with no abort (`BoolB1a4.fromIterOptionEW`). -/
def FoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.FromIterOptB.FromIterPreB env)
    (fun regs m r' m' => Runtime.FromIterOptT.FromIterPostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.FromIterOptB.fioBudget regs m) SretVecOut

/-- `sumcheck` with no abort (`BoolB1c4.sumcheckW`, its precondition unfolded). -/
def ScW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => Transcript.SumcheckT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧
      StreamPlaced env m (regs .x11) ∧ 2 ≤ (regs .x14).toNat ∧ Fits env Transcript.SumcheckB.scBudget regs m)
    (fun regs m r' m' => (Transcript.SumcheckT.PostT env regs m r' m' ∧
      (m'.getMem (regs .x10) ≠ 18446744073709551615#64 → m'.getMem (regs .x11) = 0#64)) ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SumcheckB.scBudget regs m)
    Transcript.SumcheckT.Out

/-- `E::mul` with its heap use `0` (`BoolB1c4.eMulW`). -/
abbrev MuW := Transcript.SumcheckRoundPolyB.MulW

/-- The children's shunt with no abort and its vector's length bounded (`BoolB2c2.shuntScalarsWL`). -/
def SsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ShuntScalarsB.PreB env)
    (fun regs m r' m' => ShuntScalarsBL.PostBL env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ShuntScalarsB.shuntBudget regs m)
    ShuntScalarsT.OutT

/-- `reserve` of a `Vec<E>` with no abort and its heap use (`BoolB1a.reserveEW`). -/
abbrev RsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Runtime.ReserveB.ReserveSpecBW env 8 16 p i need

/-- `samples` with no abort (`BoolB1c.samplesW`). -/
def SmW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SamplesB.PreB env)
    (fun r m r' m' => Transcript.SamplesB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SamplesB.samplesBudget r m)
    (NextScalar.Out Layouts.Vec.byteSize)

/-- The values' shunt over `multilinear_eval` with no abort (`BoolB1b3.shuntEvalW`). -/
def SeW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Multilinear.ShuntEvalB.PreB env)
    (fun regs m r' m' => Multilinear.ShuntEvalT.PostT regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Multilinear.ShuntEvalB.shBudget regs m)
    Multilinear.ShuntEvalT.OutT

/-- `concat` of two vectors with no abort (`BoolB1b3.concatVecEW`). -/
def CcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.ConcatVecEB.PreB env)
    (fun regs m r' m' => Runtime.ConcatVecET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatVecEB.cvBudget regs m)
    SretVecOut

/-! ### The contract -/

/-- **The precondition with no abort**: `GkrT.PreT`, no ground challenge waiting, the stream `Placed`, the heap
    holding `gk depth`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Ground m (regs .x12) false ∧ StreamPlaced env m (regs .x12) ∧ Fits env gkBudget regs m

/-- **The postcondition's addition**: unless the result holds `Err`, no ground challenge waiting and the point (the
    result's first vector, its length at `+ 16`) of `depth` elements. -/
def PostX (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    Ground m' (regs .x12) false ∧ (m'.getMem (regs .x10 + 16#64)).toNat = dN regs

/-- The postcondition with no abort: `GkrT.PostT` and `PostX`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ PostX regs m'

/-- **`verify_gkr_grand_products` with no abort**: `PreB` to `PostB`, writing at most `GkrT.Out`. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-- The entry's facts with no abort: the stream `Placed`, the heap holding `gk depth`. -/
structure CtxB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop where
  sp : StreamPlaced env m (regs .x12)
  fit : (env.next m).toNat + gk (dN regs) ≤ env.heapEnd.toNat

/-- **What a layer's parts carry** besides `GkrT`'s invariants, from the head's `NEXT` at `N0`: `NEXT` within
    `N0 + c`, the tag `0`, the combiner's grind bits `0` (at `sp + 0x38`), and the remaining layers' room. -/
def LX (env : Env) (top : Word) (regs : Reg → Word) (N0 : Nat) (layer : Word) (c : Nat) (M : MachineState) :
    Prop :=
  (env.next M).toNat ≤ N0 + c ∧ M.getMem (regs .x12) = 0#64 ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    N0 + layer.toNat * pL (dN regs) ≤ env.heapEnd.toNat

/-- The first `k` children's lengths (their headers at `q`, 24 bytes each) at most `4`. -/
def ChLen (M : MachineState) (q : Word) (k : Nat) : Prop :=
  ∀ j : Nat, j < k → (M.getMem (q + BitVec.ofNat 64 (24 * j + 16))).toNat ≤ 4

/-- **The loop's head** (instruction 81): `HInv`, the combiner's grind bits `0` in `x11` and at `sp + 0x38`, the
    tag `0`, the point (`x20` elements) of `depth - layer`, the room for `layer` layers. -/
def HInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (layer : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  HInv env ret top regs m layer R M ∧ R .x11 = 0#64 ∧ M.getMem (regs .x12) = 0#64 ∧
    M.getMem (top + 18446744073709551256#64) = 0#64 ∧ (R .x20).toNat + layer.toNat = dN regs ∧
    (env.next M).toNat + layer.toNat * pL (dN regs) ≤ env.heapEnd.toNat

/-- **After `sumcheck`** (instruction 123): `SInv`, `LX` within `c2`, the challenges (`x25` elements) of
    `depth - layer`. -/
def SInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  SInv env ret top regs m layer R M ∧ LX env top regs N0 layer (c2 (dN regs)) M ∧
    (R .x25).toNat + layer.toNat = dN regs

/-- **The children collected** (instruction 202): `DInv`, `LX` within `c3`, the challenges' length, the children's
    lengths. -/
def DInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  DInv env ret top regs m layer k R M ∧ LX env top regs N0 layer (c3 (dN regs)) M ∧
    (R .x25).toNat + layer.toNat = dN regs ∧ ChLen M (M.getMem (top + 18446744073709551432#64)) k

/-- **The products checked** (instruction 287): `GInv`, `LX` within `c4`, the challenges' length, the children's
    lengths. -/
def GInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  GInv env ret top regs m layer k R M ∧ LX env top regs N0 layer (c4 (dN regs)) M ∧
    (R .x25).toNat + layer.toNat = dN regs ∧ ChLen M (R .x20) k

/-- **The values collected** (instruction 378): `TInv`, `LX` within `c6`, the challenges' length, the samples (at
    `sp + 0xe0`, length at `sp + 0xf0`) of the step. -/
def TInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (N0 : Nat) (layer : Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  TInv env ret top regs m layer R M ∧ LX env top regs N0 layer (c6 (dN regs)) M ∧
    (R .x25).toNat + layer.toNat = dN regs ∧
    (M.getMem (top + 18446744073709551440#64)).toNat = (2#64 - (layer &&& 1#64)).toNat

/-- **The epilogue** (instruction 39): `FInv` and `PostX`. -/
def FInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  FInv env ret top regs m R M ∧ PostX regs M

/-- **The `Ok`'s stores** (instruction 407): `OInv`, the tag `0`, the point (`x20` elements) of `depth`. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  OInv env ret top regs m R M ∧ M.getMem (regs .x12) = 0#64 ∧ (R .x20).toNat = dN regs

/-! ### Lemmas the parts share -/

/-- **The room for one layer** at the head (`layer ≠ 0`). -/
theorem head_fit {N0 l P hE : Nat} (h : N0 + l * P ≤ hE) (hl : 1 ≤ l) : N0 + P ≤ hE := by
  have : P ≤ l * P := Nat.le_mul_of_pos_left P hl
  omega

/-- `LX`'s room for the layer (`layer ≠ 0`). -/
theorem lx_fit {env : Env} {top : Word} {regs : Reg → Word} {N0 c : Nat} {layer : Word} {M : MachineState}
    (h : LX env top regs N0 layer c M) (hl : layer ≠ 0#64) : N0 + pL (dN regs) ≤ env.heapEnd.toNat :=
  head_fit h.2.2.2 (by
    have : layer.toNat ≠ 0 := fun h' => hl (BitVec.eq_of_toNat_eq (by rw [h']; rfl))
    omega)

/-- `LX` within a larger bound. -/
theorem lx_mono {env : Env} {top : Word} {regs : Reg → Word} {N0 c c' : Nat} {layer : Word} {M : MachineState}
    (h : LX env top regs N0 layer c M) (hc : c ≤ c') : LX env top regs N0 layer c' M :=
  ⟨by have := h.1; omega, h.2⟩

/-- **The next head's room**: after a layer within `pL` from `N0`, the layer less a step of at least one. -/
theorem lx_next {N0 P N l l' hE : Nat} (h : N0 + l * P ≤ hE) (hN : N ≤ N0 + P) (hl : l' + 1 ≤ l) :
    N + l' * P ≤ hE := by
  have : l' * P + P ≤ l * P := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right P hl
  omega

/-- The tag and the combiner's bits through a store into the frame below the slots. -/
theorem tag_slot {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M X : MachineState}
    (hO : OwnedT env m top (regs .x12)) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat)
    (hc2 : c.toNat ≤ 18446744073709551504) :
    (X.setMem (top + c) v).getMem (regs .x12) = X.getMem (regs .x12) := by
  have hw := (GkrT.tr_low hO hB).1
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have hs := GkrT.slot_nat hlim hc1 hc2
  refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
  rcases hw with h | h <;> omega

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame: the function writes
    neither the proof's address nor the stream's words. -/
theorem sp_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hCB : CtxB env regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) :
    StreamPlaced env M (regs .x12) := by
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
  have h336 : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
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

end Rv64mc.Proof.Bus.GkrB
