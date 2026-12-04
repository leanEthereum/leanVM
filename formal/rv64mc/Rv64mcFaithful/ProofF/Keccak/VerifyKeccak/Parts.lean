/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Parts

  **`verify_keccak`'s parts as statements, and their composition** (C1's discipline: each part a `def …Goal : Prop`,
  proved later as a theorem of that type by its own agent; `total_of_parts` proves `VerifyKeccakC` from them). Each
  goal runs from cut predicates of `Cut.lean` to the next, in the continuation form of `Open/Parts.lean`: from the
  cut's state at its pc (`2 N` for label `N`), given a continuation from each state it may reach, the run is total.
  The parts are the map's (`campaign/faithful/maps/verify-keccak.md`, section 5).

  | goal | part | labels | ends |
  | --- | --- | --- | --- |
  | `EntryGoal` | A | 0 to 149 (through `C109`) | `C149`, the `require`'s or `grind_check`'s `Err` return |
  | `PointGoal` | B | 149 to 252 | `C252` |
  | `LanesGoal` | C | 252 to 294 | `C294 0` |
  | `WeightGoal` | D | 294 (one round) | `C294 (j + 1)`, `C336` |
  | `FirstGoal` | E | 336 to 488 | `C488`, `E637` |
  | `Layer0Goal` | F | 488 to 564 | `C564 1`, `E627` |
  | `LayerGoal` | G (head) | 564 to 541 | `C541 (s + 1)`, `E670` |
  | `LatchGoal` | G (latch) | 541 to 564 or 682 | `C564 s`, `C682` |
  | `OutputsGoal` | H | 682 to 823 | `C823`, `E917`, `E925`, `E929` |
  | `InputsGoal` | I | 823 to 1094 or 1174 (through `C892`) | `C1094`, `C1174`, `E902`, `E1034`, `E1042`, `E1051` |
  | `CheckGoal` | J | 1174 to 1096 | `C1096`, `E902` |
  | `SkipGoal` | K (1094) | 1094 to 1096 | `C1096` |
  | `OkGoal` | K | 1096 to the return | `Rets` |
  | `ErrLGoal` | L1 | 627, 637, 670 | `E948`, `E957`, `E1015`, `E1023` |
  | `ErrTGoal` | L2 | 902, 917, 925, 929, 1034, 1042, 1051 | `E948`, `E957`, `E1015`, `E1023` |
  | `DropsGoal` | L3 | 948, 957, 1015, 1023 | `Rets` |

  The `Err` parts L1 to L3 state their entries together: given continuations from their ends, each entry is total.
  L1 and L2 may also reach `E1015` and `E1023` (the map's table lists them for L1 only; L2's ladders join 948 or 957).

  `multilinear_eval::<E>` (label 892) is F's `MultilinearEvalEC`, copied below into `Pending` verbatim from
  `formal/rv64mc-faithful-wf3` commit `f671125ee2`, before F's `Shared.Contracts.MultilinearEvalEC` reached this
  branch. The coordinator replaces it by F's contract as a reviewed statement change.

  ## Main definitions

  * `Pending.MultilinearEvalEPre`, `Pending.MultilinearEvalEPost`, `Pending.MultilinearEvalEC`
  * `Needs`, `Fx`, `AtO`, `Stops`, `Rets`, `Entry`, the goals above

  ## Main results

  * `total_of_parts`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Cut
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs
import Rv64mcFaithful.ProofF.Keccak.Open.Defs
import Rv64mcFaithful.ProofF.Keccak.Segments
import Rv64mcFaithful.ProofF.Drop.DropGlueClaimDefs
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Keccak.VerifyKeccak

/-! ## Track F's `multilinear_eval::<E>` (verbatim, `formal/rv64mc-faithful-wf3` `f671125ee2`) -/

namespace Rv64mc.ProofF.Keccak.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared

/-- **`multilinear_eval::<E>`'s arguments** (F's, `f671125ee2`, verbatim): the result's slot at `a0` (`SlotH`); the
table's and the point's slices at `(a1, a2)` and `(a3, a4)` (`ESliceH`), kept by the call (`KeptH`), each apart from
the slot when nonempty (the code stores the `Result` at the slot on return, and the post restates both slices). -/
def MultilinearEvalEPre (env : EnvH) (mle pt : List E) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * mle.length) ∧
    ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m ∧
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)

/-- **`multilinear_eval::<E>`'s result** (F's, `f671125ee2`, verbatim), two-sided by `ResultEAtH`: `Ok` with
`Model.multilinearEvalRust`'s value where it has one, `Err` exactly where it fails; both slices unchanged. -/
def MultilinearEvalEPost (env : EnvH) (mle pt : List E) (_live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ResultEAtH m' (regs .x10) (Model.multilinearEvalRust mle pt) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m' ∧ ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m'

/-- **`multilinear_eval::<E>(mle, point)`** (F's `MultilinearEvalEC`, `f671125ee2`, verbatim but for its peak's name,
`mleP` for F's `multilinearEvalEP`), total, for every table and point: `ScopedTH`; it writes its stack and the slot,
and stops only without `Room`. To be replaced by F's contract. -/
def MultilinearEvalEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ mle pt, ScopedTH env p i need (MultilinearEvalEPre env mle pt)
    (MultilinearEvalEPost env mle pt)
    (SlotOut GenF.Layouts.ResultE.byteSize) (fun _ _ => mleP mle.length pt.length)

end Rv64mc.ProofF.Keccak.Pending

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **The callees' stack needs**, one per contract with a `need`. -/
structure Needs where
  grind : Nat
  duplex : Nat
  concat : Nat
  eqKernel : Nat
  clmul : Nat
  dot : Nat
  verifyLayer : Nat
  «open» : Nat
  mul : Nat
  sumcheck : Nat
  segments : Nat
  memcpy : Nat
  nextScalars : Nat
  mle : Nat
  claimDrop : Nat

/-- Every callee's need, `deallocate`'s 80 last. -/
def Needs.all (n : Needs) : List Nat :=
  [n.grind, n.duplex, n.concat, n.eqKernel, n.clmul, n.dot, n.verifyLayer, n.open, n.mul, n.sumcheck, n.segments,
    n.memcpy, n.nextScalars, n.mle, n.claimDrop, 80]

/-- **The program and its callees**: `verify_keccak`'s template at `i`, its links, the image's allocator, the
callees' contracts (map section 4) at the needs `n`, the aborts, the static data the code loads (`ALLOCATOR` at
label 109, the pack `sumcheck`'s four `None`s at 825), and room below the frame (`0xa50` bytes) for every callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Needs) (top : Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined frees load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hG : GrindCheckC env p L.grindCheck.idx n.grind
  hA : AffSpecT env p L.allocateFirstFit.idx
  hDx : DuplexC env p L.duplex.idx n.duplex
  hCc : ConcatSliceEC env p L.concat.idx n.concat
  hE : EqKernelC env p L.eqKernel.idx n.eqKernel
  hD : DeallocSpecTC env p L.deallocate.idx 80
  hCl : Rv64mc.ProofF.Shared.Contracts.ClmulC env p L.clmul.idx n.clmul
  hDt : Rv64mc.ProofF.Shared.Contracts.DotC env p L.dot.idx n.dot
  hV : VerifyLayer.VerifyLayerC env p L.verifyLayer.idx n.verifyLayer
  hO : Open.OpenC env p L.open.idx n.open
  hM : Rv64mc.ProofF.Shared.Contracts.EMulC env p L.mul.idx n.mul
  hS : SumcheckC env p L.sumcheck.idx n.sumcheck
  hSg : Segments.SegmentsC env p L.segments.idx n.segments
  hMc : MemcpyGH env p L.memcpy.idx n.memcpy
  hN : NextScalarsC env p L.nextScalars.idx n.nextScalars
  hMl : MultilinearEvalEC env p L.multilinearEvalE.idx n.mle
  hCd : Drop.Claim.ClaimDropC env p L.dropGlueClaim.idx n.claimDrop
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hPF : AbortsH env p L.panicFmt.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hH : HaltH env p L.halt.idx
  hdat : DataWords env L.d_c96_2ea9ab91.addr Rv64mc.GenF.Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words
  /-- The four `None`s end below the stack limit (`sumcheck`'s `ReadOk`, as K2's `Ok.hNB`). -/
  hNB : L.d_c96_2ea9ab91.addr.toNat + 96 ≤ env.stackLimit.toNat
  room : ∀ k ∈ n.all, env.stackLimit.toNat + 0xa50 + k ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtO (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `VerifyKeccakC` gives, T's exact stop: `a0 = 2`, without `Room` at `vkPR` or at a
transcript call's panic (`vkFail`). -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (vkPR X.regs X.m) ∨ vkFail X.shape X.inst X.output X.t) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `VerifyKeccakC` gives: `VkPost` under `HeapPost` at `vkPR`, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ (vkPR regs m)
        (VkPost X.env X.t X.bs X.inst X.output X.live [] X.τ regs m r' m') m')
      (HeapW X.env X.live [] VkOut) ret X.top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `VerifyKeccakC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => VkPre X.env X.t X.bs X.inst X.output X.live [] X.τ regs m ∧
    HeapPre X.env.alloc X.live [] X.τ m) ret X.top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Needs) (need : Nat)

/-- **A**: the prologue, the shapes' `require`, `grind_check` (to `C109`), the segment's buffer and sample; to
`C149`, or the `require`'s or `grind_check`'s `Err` to the epilogue and the return. -/
def EntryGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    Rets X p Q ret rest → (∀ V t2 r M, C149 X V t2 r M → AtO p i Q ret X.top rest 298 r M) →
    AtO p i Q ret X.top rest 0 X.regs X.m

/-- **B**: the first point (`concat`), the five lanes' samples. -/
def PointGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t2 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C149 X V t2 r M → (∀ V' t3 r' M', C252 X V' t3 r' M' → AtO p i Q ret X.top rest 504 r' M') →
    AtO p i Q ret X.top rest 298 r M

/-- **C**: `lanes = eq_kernel(..)`, the samples' buffer freed, the weights' buffer; to the weights loop. -/
def LanesGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t3 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C252 X V t3 r M → (∀ V' t' r' M', C294 X V' t' 0 r' M' → AtO p i Q ret X.top rest 588 r' M') →
    AtO p i Q ret X.top rest 504 r M

/-- **D**: one weight, two `clmul`s and a reduction; to the next or past the 1,600th. -/
def WeightGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t3 j r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C294 X V t3 j r M → (∀ r' M', C294 X V t3 (j + 1) r' M' → AtO p i Q ret X.top rest 588 r' M') →
    (∀ r' M', C336 X V t3 r' M' → AtO p i Q ret X.top rest 672 r' M') → AtO p i Q ret X.top rest 588 r M

/-- **E**: the segment's kernel, `dot`, `committed` (the inlined `next_scalar`), the first value, `mu`; to the first
claim, or `next_scalar`'s `Err`. -/
def FirstGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t3 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C336 X V t3 r M → (∀ V' t4 r' M', C488 X V' t4 r' M' → AtO p i Q ret X.top rest 976 r' M') →
    (∀ r' M', E637 X r' M' → AtO p i Q ret X.top rest 1274 r' M') → AtO p i Q ret X.top rest 672 r M

/-- **F**: the first claim built, `verify_layer` at step 0; to the layer loop's head at step 1, or its `Err`. -/
def Layer0Goal : Prop :=
  ∀ (X : Ctx) Q ret rest V t4 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C488 X V t4 r M → (∀ V' ts r' M', C564 X V' 1 ts r' M' → AtO p i Q ret X.top rest 1128 r' M') →
    (∀ r' M', E627 X r' M' → AtO p i Q ret X.top rest 1254 r' M') → AtO p i Q ret X.top rest 976 r M

/-- **G, the head**: `verify_layer` at step `s`, the old claim's buffers freed, the new one staged; to the latch
with `s + 1` steps done, or the layer's `Err`. -/
def LayerGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V s ts r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C564 X V s ts r M → (∀ V' ts' r' M', C541 X V' (s + 1) ts' r' M' → AtO p i Q ret X.top rest 1082 r' M') →
    (∀ r' M', E670 X r' M' → AtO p i Q ret X.top rest 1340 r' M') → AtO p i Q ret X.top rest 1128 r M

/-- **G, the latch**: the staged claim moved to `0x128`; to the head at step `s` (`s < 12`) or past the layers. -/
def LatchGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V s ts r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C541 X V s ts r M → (∀ r' M', C564 X V s ts r' M' → AtO p i Q ret X.top rest 1128 r' M') →
    (∀ r' M', C682 X V ts r' M' → AtO p i Q ret X.top rest 1364 r' M') → AtO p i Q ret X.top rest 1082 r M

/-- **H**: the outputs' `open`, the word, its check, their point (`concat`), the slot freed; or the three `Err`s. -/
def OutputsGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t5 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C682 X V t5 r M → (∀ V' t7 r' M', C823 X V' t7 r' M' → AtO p i Q ret X.top rest 1646 r' M') →
    (∀ r' M', E917 X r' M' → AtO p i Q ret X.top rest 1834 r' M') →
    (∀ r' M', E925 X r' M' → AtO p i Q ret X.top rest 1850 r' M') →
    (∀ r' M', E929 X r' M' → AtO p i Q ret X.top rest 1858 r' M') → AtO p i Q ret X.top rest 1364 r M

/-- **I**: the pack's `sumcheck`, `segments()`, the inputs' `open`, the row copied, `next_scalars(64)`; unchecked to
1094, checked through `C892` and `multilinear_eval` to 1174 (or its `Err` forwarded to 902); or the three `Err`s. -/
def InputsGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t7 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C823 X V t7 r M → (∀ V' t10 r' M', C1094 X V' t10 r' M' → AtO p i Q ret X.top rest 2188 r' M') →
    (∀ V' t10 r' M', C1174 X V' t10 r' M' → AtO p i Q ret X.top rest 2348 r' M') →
    (∀ r' M', E902 X r' M' → AtO p i Q ret X.top rest 1804 r' M') →
    (∀ r' M', E1034 X r' M' → AtO p i Q ret X.top rest 2068 r' M') →
    (∀ r' M', E1042 X r' M' → AtO p i Q ret X.top rest 2084 r' M') →
    (∀ r' M', E1051 X r' M' → AtO p i Q ret X.top rest 2102 r' M') → AtO p i Q ret X.top rest 1646 r M

/-- **J**: `dot(&weights, &slices)`, `E::mul`, the inputs' check; to the `Ok` join or `KeccakInputOpening`. -/
def CheckGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t10 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C1174 X V t10 r M → (∀ r' M', C1096 X V t10 r' M' → AtO p i Q ret X.top rest 2192 r' M') →
    (∀ r' M', E902 X r' M' → AtO p i Q ret X.top rest 1804 r' M') → AtO p i Q ret X.top rest 2348 r M

/-- **K, the unchecked side**: from 1094 to the `Ok` join (the Model's run from `ContF`). -/
def SkipGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t10 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    C1094 X V t10 r M → (∀ r' M', C1096 X V t10 r' M' → AtO p i Q ret X.top rest 2192 r' M') →
    AtO p i Q ret X.top rest 2188 r M

/-- **K**: the `Ok` openings written (the inputs' point by `concat`), the call's other blocks freed and dropped, the
epilogue, the return. -/
def OkGoal : Prop :=
  ∀ (X : Ctx) Q ret rest V t10 r M, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Stops X p Q →
    Rets X p Q ret rest → C1096 X V t10 r M → AtO p i Q ret X.top rest 2192 r M

/-- The shared drops' entries, total (L1's and L2's ends). -/
def DropsAt (X : Ctx) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret : Word)
    (rest : List Frame) : Prop :=
  (∀ r M, E948 X r M → AtO p i Q ret X.top rest 1896 r M) ∧ (∀ r M, E957 X r M → AtO p i Q ret X.top rest 1914 r M) ∧
    (∀ r M, E1015 X r M → AtO p i Q ret X.top rest 2030 r M) ∧ (∀ r M, E1023 X r M → AtO p i Q ret X.top rest 2046 r M)

/-- **L1**: the layers' and `committed`'s `Err`s (627, 637, 670), stored and their blocks freed, to the drops. -/
def ErrLGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → DropsAt X p i Q ret rest →
    (∀ r M, E627 X r M → AtO p i Q ret X.top rest 1254 r M) ∧ (∀ r M, E637 X r M → AtO p i Q ret X.top rest 1274 r M) ∧
      (∀ r M, E670 X r M → AtO p i Q ret X.top rest 1340 r M)

/-- **L2**: the tail's `Err`s (902, 917, 925, 929, 1034, 1042, 1051), stored and their blocks freed, to the drops. -/
def ErrTGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → DropsAt X p i Q ret rest →
    (∀ r M, E902 X r M → AtO p i Q ret X.top rest 1804 r M) ∧ (∀ r M, E917 X r M → AtO p i Q ret X.top rest 1834 r M) ∧
      (∀ r M, E925 X r M → AtO p i Q ret X.top rest 1850 r M) ∧
      (∀ r M, E929 X r M → AtO p i Q ret X.top rest 1858 r M) ∧
      (∀ r M, E1034 X r M → AtO p i Q ret X.top rest 2068 r M) ∧
      (∀ r M, E1042 X r M → AtO p i Q ret X.top rest 2084 r M) ∧
      (∀ r M, E1051 X r M → AtO p i Q ret X.top rest 2102 r M)

/-- **L3**: the shared drops (the current claim, the first, `lanes`, the segment's samples), the epilogue, the
return with `Err`. -/
def DropsGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L n X.top X.m → Entry X need ret → Rets X p Q ret rest →
    DropsAt X p i Q ret rest

variable {env p i L n need}

/-- **`VerifyKeccakC` from the goals**, at every `need` with room for the frame and the callees (`Fx`'s `room`). -/
theorem total_of_parts (hA : EntryGoal env p i L n need) (hB : PointGoal env p i L n need)
    (hC : LanesGoal env p i L n need) (hD : WeightGoal env p i L n need) (hE : FirstGoal env p i L n need)
    (hF : Layer0Goal env p i L n need) (hG : LayerGoal env p i L n need) (hG' : LatchGoal env p i L n need)
    (hH : OutputsGoal env p i L n need) (hI : InputsGoal env p i L n need) (hJ : CheckGoal env p i L n need)
    (hK0 : SkipGoal env p i L n need) (hK : OkGoal env p i L n need) (hL1 : ErrLGoal env p i L n need)
    (hL2 : ErrTGoal env p i L n need) (hL3 : DropsGoal env p i L n need)
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L n top m) :
    VerifyKeccakC env p i need := by
  intro t bs inst output live own τ Q ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let X : Ctx := ⟨env, regs, m, top, t, bs, inst, output, live, τ⟩
  have hE' : Entry X need ret := hpre
  have F : Fx env p i L n top m := hfx top m hpre.2 hpre.1.2.2.2.2 hpre.1.2.1
  have hst : Stops X p Q := hstop
  have hrt : Rets X p Q ret rest := hk
  -- the `Err` fan-in
  have kd := hL3 X Q ret rest rfl F hE' hrt
  obtain ⟨k627, k637, k670⟩ := hL1 X Q ret rest rfl F hE' kd
  obtain ⟨k902, k917, k925, k929, k1034, k1042, k1051⟩ := hL2 X Q ret rest rfl F hE' kd
  -- the openings, backwards from the return
  have k1096 : ∀ V t10 r M, C1096 X V t10 r M → AtO p i Q ret top rest 2192 r M :=
    fun V t10 r M h => hK X Q ret rest V t10 r M rfl F hE' hst hrt h
  have k1094 : ∀ V t10 r M, C1094 X V t10 r M → AtO p i Q ret top rest 2188 r M :=
    fun V t10 r M h => hK0 X Q ret rest V t10 r M rfl F hE' hst h (k1096 V t10)
  have k1174 : ∀ V t10 r M, C1174 X V t10 r M → AtO p i Q ret top rest 2348 r M :=
    fun V t10 r M h => hJ X Q ret rest V t10 r M rfl F hE' hst h (k1096 V t10) k902
  have k823 : ∀ V t7 r M, C823 X V t7 r M → AtO p i Q ret top rest 1646 r M :=
    fun V t7 r M h => hI X Q ret rest V t7 r M rfl F hE' hst h k1094 k1174 k902 k1034 k1042 k1051
  have k682 : ∀ V t5 r M, C682 X V t5 r M → AtO p i Q ret top rest 1364 r M :=
    fun V t5 r M h => hH X Q ret rest V t5 r M rfl F hE' hst h k823 k917 k925 k929
  -- the layers, by the steps left
  have k564 : ∀ d s V ts r M, 12 - s = d → C564 X V s ts r M → AtO p i Q ret top rest 1128 r M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s V ts r M hd h
      have hs : s < 12 := by obtain ⟨_, _, _, _, _, _, _, hs, -⟩ := h; exact hs
      refine hG X Q ret rest V s ts r M rfl F hE' hst h (fun V' ts' r' M' h' => ?_) k670
      exact hG' X Q ret rest V' (s + 1) ts' r' M' rfl F hE' hst h'
        (fun r'' M'' h'' => ih _ (by omega) (s + 1) V' ts' r'' M'' rfl h'') (k682 V' ts')
  have k488 : ∀ V t4 r M, C488 X V t4 r M → AtO p i Q ret top rest 976 r M :=
    fun V t4 r M h => hF X Q ret rest V t4 r M rfl F hE' hst h (fun V' ts r' M' h' => k564 _ 1 V' ts r' M' rfl h')
      k627
  have k336 : ∀ V t3 r M, C336 X V t3 r M → AtO p i Q ret top rest 672 r M :=
    fun V t3 r M h => hE X Q ret rest V t3 r M rfl F hE' hst h k488 k637
  -- the weights, by the rounds left
  have k294 : ∀ d V t3 j r M, 1600 - j = d → C294 X V t3 j r M → AtO p i Q ret top rest 588 r M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro V t3 j r M hd h
      have hj : j < 1600 := h.2.1
      exact hD X Q ret rest V t3 j r M rfl F hE' hst h
        (fun r' M' h' => ih _ (by omega) V t3 (j + 1) r' M' rfl h') (k336 V t3)
  have k252 : ∀ V t3 r M, C252 X V t3 r M → AtO p i Q ret top rest 504 r M :=
    fun V t3 r M h => hC X Q ret rest V t3 r M rfl F hE' hst h fun V' t' r' M' h' => k294 _ V' t' 0 r' M' rfl h'
  have k149 : ∀ V t2 r M, C149 X V t2 r M → AtO p i Q ret top rest 298 r M :=
    fun V t2 r M h => hB X Q ret rest V t2 r M rfl F hE' hst h k252
  exact hA X Q ret rest rfl F hE' hst hrt k149

end Rv64mc.ProofF.Keccak.VerifyKeccak

/--
info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.total_of_parts
