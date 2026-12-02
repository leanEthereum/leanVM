/-
  Rv64mcFaithful.ProofF.Keccak.Open.Parts

  **`keccak::open`'s parts as statements, and their composition** (C1's discipline: each part a `def …Goal : Prop`,
  proved later as a theorem of that type by its own agent; `total_of_parts` proves `OpenC` from them). Each goal runs
  from one cut predicate of `Open/Cuts.lean` to the next, in the continuation form of the drops' and
  `Bytecode::new`'s proofs: from the cut's state at its pc, given a continuation from each state it may reach, the
  run is total.

  | goal | labels | map's parts | calls |
  | --- | --- | --- | --- |
  | `EntryGoal` | 0 to 65 | O-A | `allocate_first_fit`, `halt` |
  | `FillGoal` | 65 to 65 or 69 | O-fill | |
  | `SumGoal` | 69 to 123 or 1851 | O-B | `sumcheck`, `deallocate`, `eq_kernel` twice, `memset`, `slice_index_fail` |
  | `LoopsGoal` | 123 to 201 or 1811 | O-C (its first half) | |
  | `SegGoal` | 201 to 398 | O-C (its checks), O-D1, O-D2 | `panic_bounds_check` |
  | `LaneGoal` | 398 to 1188 | O-E1 to O-E6 | |
  | `InnerGoal` | 1188 to 1188 or 1802 | O-F1 to O-F5 | |
  | `LatchGoal` | 1802 to 398, 201 or 1811 | O-G's latches, O-E0 | `panic_bounds_check` |
  | `OkGoal` | 1811 to the return | O-G | `memcpy`, `deallocate` twice |
  | `ErrGoal` | 1851 to the return | O12 | `deallocate` |

  `LaneGoal` and `InnerGoal` cover 790 and 614 straight-line instructions: their proofs cut them further at the
  map's labels (540, 683, 808, 932, 1061; 1320, 1458, 1581, 1703), naming the intermediate masked-product sums there.

  ## Main definitions

  * `Fx`, `AtO`, `Stops`, `Rets`, `EntryGoal`, `FillGoal`, `SumGoal`, `LoopsGoal`, `SegGoal`, `LaneGoal`,
    `InnerGoal`, `LatchGoal`, `OkGoal`, `ErrGoal`

  ## Main results

  * `total_of_parts`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Cuts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Keccak.Open
import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Defs

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

/-- **The program and its callees**: `open`'s template at `i`, its links, the image's allocator, the callees'
contracts at the needs given (`sumcheck` `nS`, `eq_kernel` `nE`, `memcpy` `nC`), the class mask `0x8888…` in the
static data (label 154 loads it), and room for the frame and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nS nE nC : Nat) (top : Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocation and frees load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hS : SumcheckC env p L.sumcheck.idx nS
  hE : EqKernelC env p L.eqKernel.idx nE
  hMs : Rv64mc.ProofF.Shared.MemsetGH env p L.memset.idx 0
  hMc : Rv64mc.ProofF.Shared.MemcpyGH env p L.memcpy.idx nC
  hD : DeallocSpecTC env p L.deallocate.idx 80
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hH : HaltH env p L.halt.idx
  hdat : DataWords env L.d_c8_d07a1b83.addr Rv64mc.GenF.Verifier.Keccak.Open.d_c8_d07a1b83_words
  roomS : env.stackLimit.toNat + 0x770 + nS ≤ top.toNat
  roomE : env.stackLimit.toNat + 0x770 + nE ≤ top.toNat
  roomC : env.stackLimit.toNat + 0x770 + nC ≤ top.toNat
  roomD : env.stackLimit.toNat + 0x770 + 80 ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtO (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `OpenC` gives, T's exact stop: `a0 = 2`, without `Room` at `openP` or at
`sumcheck`'s panic (`openFail`). -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (openP X.regs X.m) ∨ openFail X.t X.v X.regs) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `OpenC` gives: `OpenPost` under `HeapPost` at `openD`, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ (openD regs m)
        (OpenPost X.env X.t X.bs X.c X.v X.live [] X.τ regs m r' m') m')
      (HeapW X.env X.live [] OpenOut) ret X.top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `OpenC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => OpenPre X.env X.t X.bs X.c X.bsc X.v X.live [] X.τ regs m ∧
    HeapPre X.env.alloc X.live [] X.τ m) ret X.top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nS nE nC need : Nat)

/-- **O-A**: from the entry to the fill loop's head, the equalities allocated (or `halt` without room). -/
def EntryGoal : Prop :=
  ∀ (X : Ctx) Q ret rest, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret → Stops X p Q →
    (∀ r M, FillAt X 0 r M → AtO p i Q ret X.top rest 130 r M) → AtO p i Q ret X.top rest 0 X.regs X.m

/-- **O-fill**: one tag of the equalities. -/
def FillGoal : Prop :=
  ∀ (X : Ctx) Q ret rest k r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret →
    FillAt X k r M →
    (∀ r' M', FillAt X (k + 1) r' M' → AtO p i Q ret X.top rest 130 r' M') →
    (∀ r' M', SumAt X r' M' → AtO p i Q ret X.top rest 138 r' M') → AtO p i Q ret X.top rest 130 r M

/-- **O-B**: `sumcheck`; on `Err` to label 1851; on `Ok` the equalities freed, the two kernels and the zero row. -/
def SumGoal : Prop :=
  ∀ (X : Ctx) Q ret rest r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret → Stops X p Q →
    SumAt X r M →
    (∀ slot v' t' r' M', LoopsAt X slot v' t' r' M' → AtO p i Q ret X.top rest 246 r' M') →
    (∀ r' M', ErrAt X r' M' → AtO p i Q ret X.top rest 3702 r' M') → AtO p i Q ret X.top rest 138 r M

/-- **O-C's first half**: the masks and the cursors; no segment or no weight to the `Ok` exit. -/
def LoopsGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret →
    LoopsAt X slot v' t' r M →
    (∀ r' M', SegAt X slot v' t' 0 r' M' → AtO p i Q ret X.top rest 402 r' M') →
    (∀ r' M', OkAt X slot v' t' r' M' → AtO p i Q ret X.top rest 3622 r' M') → AtO p i Q ret X.top rest 246 r M

/-- **O-C's checks, O-D1, O-D2**: a segment's weight's pieces, to its first lane. -/
def SegGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' seg r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret →
    SegAt X slot v' t' seg r M →
    (∀ r' M', LaneAt X slot v' t' seg 0 r' M' → AtO p i Q ret X.top rest 796 r' M') →
    AtO p i Q ret X.top rest 402 r M

/-- **O-E1 to O-E6**: a lane's scale and its pieces, to the inner loop. -/
def LaneGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' seg lane r M, X.env = env → Fx env p i L nS nE nC X.top X.m →
    Entry X need ret → LaneAt X slot v' t' seg lane r M →
    (∀ r' M', InnerAt X slot v' t' seg lane 0 r' M' → AtO p i Q ret X.top rest 2376 r' M') →
    AtO p i Q ret X.top rest 796 r M

/-- **O-F1 to O-F5**: one position of the inner loop. -/
def InnerGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' seg lane z r M, X.env = env → Fx env p i L nS nE nC X.top X.m →
    Entry X need ret → InnerAt X slot v' t' seg lane z r M →
    (∀ r' M', InnerAt X slot v' t' seg lane (z + 1) r' M' → AtO p i Q ret X.top rest 2376 r' M') →
    (∀ r' M', LatchAt X slot v' t' seg lane r' M' → AtO p i Q ret X.top rest 3604 r' M') →
    AtO p i Q ret X.top rest 2376 r M

/-- **O-G's latches and O-E0**: the next lane, the next segment, or the `Ok` exit. -/
def LatchGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' seg lane r M, X.env = env → Fx env p i L nS nE nC X.top X.m →
    Entry X need ret → LatchAt X slot v' t' seg lane r M →
    (∀ r' M', LaneAt X slot v' t' seg (lane + 1) r' M' → AtO p i Q ret X.top rest 796 r' M') →
    (∀ r' M', SegAt X slot v' t' (seg + 1) r' M' → AtO p i Q ret X.top rest 402 r' M') →
    (∀ r' M', OkAt X slot v' t' r' M' → AtO p i Q ret X.top rest 3622 r' M') →
    AtO p i Q ret X.top rest 3604 r M

/-- **O-G**: the `Ok` exit: the row copied, the result written, the two kernels freed, the return. -/
def OkGoal : Prop :=
  ∀ (X : Ctx) Q ret rest slot v' t' r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret →
    Rets X p Q ret rest → OkAt X slot v' t' r M → AtO p i Q ret X.top rest 3622 r M

/-- **O12**: the `Err` exit: the error written, the equalities freed, the return. -/
def ErrGoal : Prop :=
  ∀ (X : Ctx) Q ret rest r M, X.env = env → Fx env p i L nS nE nC X.top X.m → Entry X need ret →
    Rets X p Q ret rest → ErrAt X r M → AtO p i Q ret X.top rest 3702 r M

variable {env p i L nS nE nC need}

/-- The loops' measure: segments left, then lanes left. -/
def mu (X : Ctx) (seg lane : Nat) : Nat := (X.count - seg) * (X.nl + 1) + (X.nl - lane)

/-- **The lanes and segments, from the goals**: every lane's body runs to completion (an induction on `mu`, the
inner loop an induction on the positions left). -/
theorem lanes_of_parts (hL : LaneGoal env p i L nS nE nC need) (hI : InnerGoal env p i L nS nE nC need)
    (hT : LatchGoal env p i L nS nE nC need) (hS : SegGoal env p i L nS nE nC need)
    {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {slot : List E} {v' : E}
    {t' : Model.TState} (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hok : ∀ r' M', OkAt X slot v' t' r' M' → AtO p i Q ret X.top rest 3622 r' M') :
    ∀ n seg lane, mu X seg lane = n → ∀ r M, LaneAt X slot v' t' seg lane r M → AtO p i Q ret X.top rest 796 r M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro seg lane hn r M hla
    have hseg := hla.2.1
    have hlane := hla.2.2.1
    refine hL X Q ret rest slot v' t' seg lane r M he F hE hla fun r₁ M₁ hin => ?_
    -- the inner loop, by the positions left
    have inner : ∀ d z r M, (X.chunk lane).length - z = d → InnerAt X slot v' t' seg lane z r M →
        AtO p i Q ret X.top rest 2376 r M := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ihd =>
        intro z r M hd hz
        have hzl := hz.2.2.2.1
        refine hI X Q ret rest slot v' t' seg lane z r M he F hE hz
          (fun r' M' h => ihd _ (by omega) (z + 1) r' M' rfl h) fun r' M' hlat => ?_
        refine hT X Q ret rest slot v' t' seg lane r' M' he F hE hlat
          (fun r₂ M₂ h => ih (mu X seg (lane + 1)) (by unfold mu at hn ⊢; rw [← hn]; omega) seg (lane + 1) rfl r₂ M₂ h)
          (fun r₂ M₂ h => ?_) hok
        refine hS X Q ret rest slot v' t' (seg + 1) r₂ M₂ he F hE h fun r₃ M₃ h' => ?_
        refine ih (mu X (seg + 1) 0) ?_ (seg + 1) 0 rfl r₃ M₃ h'
        have := h.2.1
        rw [← hn]
        unfold mu
        have e : X.count - seg = X.count - (seg + 1) + 1 := by omega
        rw [e, Nat.add_mul, Nat.one_mul]
        generalize (X.count - (seg + 1)) * (X.nl + 1) = P
        omega
    exact inner _ 0 r₁ M₁ rfl hin

/-- **`OpenC` from the goals**, at every `need` with room for the frame and the callees (`Fx`'s `room…`). -/
theorem total_of_parts (hA : EntryGoal env p i L nS nE nC need) (hF : FillGoal env p i L nS nE nC need)
    (hB : SumGoal env p i L nS nE nC need) (hC : LoopsGoal env p i L nS nE nC need)
    (hS : SegGoal env p i L nS nE nC need) (hL : LaneGoal env p i L nS nE nC need)
    (hI : InnerGoal env p i L nS nE nC need) (hT : LatchGoal env p i L nS nE nC need)
    (hO : OkGoal env p i L nS nE nC need) (hR : ErrGoal env p i L nS nE nC need)
    (hfx : ∀ top m, WindowsH env top m → top.toNat % 16 = 0 → env.stackLimit.toNat + need ≤ top.toNat →
      Fx env p i L nS nE nC top m) :
    OpenC env p i need := by
  intro t bs c bsc v live own τ Q ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let X : Ctx := ⟨env, regs, m, top, t, bs, c, bsc, v, live, τ⟩
  have hE : Entry X need ret := hpre
  have F : Fx env p i L nS nE nC top m := hfx top m hpre.2 hpre.1.2.2.2.2 hpre.1.2.1
  have hst : Stops X p Q := hstop
  have hrt : Rets X p Q ret rest := hk
  have hok : ∀ slot v' t' r M, OkAt X slot v' t' r M → AtO p i Q ret top rest 3622 r M :=
    fun slot v' t' r M h => hO X Q ret rest slot v' t' r M rfl F hE hrt h
  refine hA X Q ret rest rfl F hE hst fun r M hf => ?_
  -- the fill loop, by the tags left
  have fill : ∀ d k r M, X.sb - k = d → FillAt X k r M → AtO p i Q ret top rest 130 r M := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k r M hd hk'
      have := hk'.2.2.2.2.2.2.1
      refine hF X Q ret rest k r M rfl F hE hk' (fun r' M' h => ih _ (by omega) (k + 1) r' M' rfl h)
        fun r' M' hs => ?_
      refine hB X Q ret rest r' M' rfl F hE hst hs (fun slot v' t' r₁ M₁ hl => ?_)
        fun r₁ M₁ he => hR X Q ret rest r₁ M₁ rfl F hE hrt he
      refine hC X Q ret rest slot v' t' r₁ M₁ rfl F hE hl (fun r₂ M₂ h0 => ?_) (hok slot v' t')
      exact hS X Q ret rest slot v' t' 0 r₂ M₂ rfl F hE h0 fun r₃ M₃ h' =>
        lanes_of_parts hL hI hT hS rfl F hE (hok slot v' t') _ 0 0 rfl r₃ M₃ h'
  exact fill _ 0 r M rfl hf

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.total_of_parts
