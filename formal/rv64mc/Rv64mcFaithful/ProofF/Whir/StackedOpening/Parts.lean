/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Parts

  **`verify_stacked_opening`'s parts as statements** (C1's discipline, as `Keccak/Open/Parts.lean`: each part a
  `def …Goal : Prop`, proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate
  of `Cuts.lean` to the next, in continuation form: from the cut's state at its pc, given a continuation from each
  cut it may reach, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `A1Goal` | C0 (0) | C2 at level 0 (147), `XS` (1446), `XC` (1427) |
  | `A2Goal` | C2 (147) | C3 at round 0 (304) |
  | `A3Goal` | C3 (304) | C3a (368), `M` (1326, through 1311, 1313 and R21) |
  | `A4Goal` | C3a (368) | C3b (525) |
  | `A5Goal` | C3b (525) | C3c (546) |
  | `A6Goal` | C3c (546) | C3 at round `j + 1` (304), C4 (181) |
  | `A7Goal` | C4 (181) | C5 (620), C11 (1466) |
  | `A8Goal` | C5 (620) | C6 (734), `D0` (1556), `D3` (1571), `M` (1326), through R19 |
  | `A9Goal` | C6 (734); C7 (799) | C7 at query 0 (799), C8 (919); C7a (885) |
  | `A10Goal` | C7a (885) | C7 at query `k + 1` (799), C8 (919) |
  | `A11Goal` | C8 (919) | C9 (976) |
  | `A12Goal` | C9 (976) | C10 (1072) |
  | `A13Goal` | C10 (1072) | C10a (1194) |
  | `A14Goal` | C10a (1194) | C2 at level `ℓ + 1` (147) |
  | `A15Goal` | C11 (1466) | C12 (1719), `D3` (1571), `D1` (1561), `D2` (1569) |
  | `A16Goal` | C12 (1719); C13 (1736) | C13 at check 0, C14 (1804); C13 at check `k + 1`, C14, `D1`, `D2` |
  | `A17Goal` | C14 (1804) | C15 (1899), `D1`, `D2` |
  | `A18Goal` | C15 (1899) | C16 (1929), `D1`, `D2` |
  | `A19MleGoal` | C16 (1929) | `multilinear_eval`'s call (1937) under `MultilinearEvalEPre` |
  | `A19Goal` | C16 (1929) | `D1` (1561), `D2` (1569) |
  | `A21Goal` | `D0`, `D1`, `D2`, `D3` | `M` (1326) |
  | `A22Goal` | `M` (1326), `XC` (1427), `XS` (1446) | `X` (1449) |

  The map's A20 (R21 and R19, entered at 1311, 1313 and 1488 to 1508) and the joins into A19 (1485, 1944, 1961,
  1964, 1996, 2039, 2049, 2050) have no cut: each is reached only from one part's error path, so that part's run
  goes on through the shared code to the next cut (`M`, `D0` to `D3`). A20 is no goal of its own; the parts that
  share its code may share a proof-help lemma.

  ## Main definitions

  * `MerkleEC`, `SumcheckEC`, `DeriveConfigEC`, `SampleQueriesEC` (named hypotheses)
  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `A1Goal` to `A19Goal`, `A19MleGoal`, `A21Goal`, `A22Goal`
-/

import Rv64mcFaithful.ProofF.Whir.StackedOpening.Cuts
import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.GenF.Tmpl.Verifier.VerifyStackedOpening

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The callees' `Err` payloads (named hypotheses)

Where `verify_stacked_opening` forwards a callee's `Err` as its own result, the word it returns is the callee's
`Err.f0` payload, which must not be `Ok`'s niche. `NextScalarsC` (track T, `wt4`), `ReadOodC` and `GluedEvalC` pin
it (`ErrWordOk`); `MerkleC`, `SumcheckC` (track T) and `DeriveConfigC`, `SampleQueriesC` (W1) do not yet. Until
their owners add the conjunct, the goals take each as the contract with it (`…EC`, `Fx`'s `e…` fields): the contract
verbatim, its `none` arm strengthened by `ErrWordOk` at the slot's `Err.f0`. -/

/-- **`merkle`'s contract with its `Err` payload pinned** (`MerkleC` and `ErrWordOk`). -/
def MerkleEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word), ContractXTH env p i need
    (fun live own _ regs m => own = [] ∧
      TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m ∧
      DigestAtH m (regs .x12) root ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x12) GenF.Layouts.Digest.byteSize ∧
      regs .x15 = BitVec.ofNat 64 qs.length ∧ WordsAt m (regs .x14) qs ∧ (qs = [] ∨ (regs .x14).toNat % 8 = 0) ∧
      InputOk env live (regs .x2) (regs .x11) (regs .x14) (GenF.Layouts.K.byteSize * qs.length) ∧
      regs .x13 ≠ 0#64)
    (fun live _ _ regs m _ m' live' => match (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t with
      | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
          PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH bs) m' (regs .x10) rows bufs ∧
          TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
      | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
          ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0))
    (fun regs _ a =>
      ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
        ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize))
    (fun regs _ => merkleP (regs .x16).toNat (regs .x15).toNat) (fun regs _ => merkleD (regs .x15).toNat)
    (fun _ _ _ _ _ => False)

/-- **`sumcheck`'s contract with its `Err` payload pinned** (`SumcheckC` and `ErrWordOk`). -/
def SumcheckEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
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

/-- **`derive_config`'s contract with its `Err` payload pinned** (`DeriveConfigC` and `ErrWordOk`). -/
def DeriveConfigEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ContractTH env p i need ConfigPre
    (fun live own τ regs m r' m' live' => ConfigPost env live own τ regs m r' m' live' ∧
      (Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = none →
        ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultWhirConfig.Err.f0)))
    (SretOut GenF.Layouts.ResultWhirConfig.byteSize) configP configP

/-- **`sample_queries`' contract with its `Err` payload pinned** (`SampleQueriesC` and `ErrWordOk`). -/
def SampleQueriesEC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, ContractTH env p i need (QueriesPre env t)
    (fun live own τ regs m r' m' live' => QueriesPost t live own τ regs m r' m' live' ∧
      ((Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = none →
        ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecU64.Err.f0)))
    QueriesOut queriesP queriesP

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x380` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocations and frees load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hD : DeallocSpecTC env p L.deallocate.idx n
  hGE : GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx n
  hGF : GrowOneSpecT env 8 32 p L.rawVecFoldRound_GrowOne.idx n
  hGG : GrowOneSpecT env 8 80 p L.rawVecGluedClaim_GrowOne.idx n
  hDx : DuplexC env p L.duplex.idx n
  hPw : PowersC env p L.powers.idx n
  hDot : DotC env p L.dot.idx n
  hCfg : DeriveConfigC env p L.deriveConfig.idx n
  hRoots : SubspaceRootsC env p L.subspaceRoots.idx n
  hInv : KInvC env p L.inv.idx n
  hNs : NextScalarsC env p L.nextScalars.idx n
  hGr : GrindCheckC env p L.grindCheck.idx n
  hCl : ClmulC env p L.clmul.idx n
  hOod : ReadOodC env p L.readOod.idx n
  hSq : SampleQueriesC env p L.sampleQueries.idx n
  hMk : MerkleC env p L.merkle.idx n
  hAt : SubspaceAtC env p L.«at».idx n
  hNv : NovelEvalC env p L.novelEval.idx n
  hLn : LanesOfC env p L.closure0.idx n
  hFr : FoldRowC env p L.foldRow.idx n
  hFe : FromElemOptEC env p L.fromElemGlobal.idx n
  hSc : SumcheckC env p L.sumcheck.idx n
  hCc : ConcatSliceEC env p L.concat.idx n
  hC1 : Closure1C env p L.closure1.idx n
  hGl : GluedEvalC env p L.evaluate.idx n
  hMul : EMulC env p L.mul.idx n
  hMle : MultilinearEvalEC env p L.multilinearEvalE.idx n
  hCO : AbortsH env p L.capacityOverflow.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hH : HaltH env p L.halt.idx
  /-- Named hypotheses (the `Err` payloads), until `MerkleC`, `SumcheckC`, `DeriveConfigC`, `SampleQueriesC` pin
  them. -/
  eMk : MerkleEC env p L.merkle.idx n
  eSc : SumcheckEC env p L.sumcheck.idx n
  eCfg : DeriveConfigEC env p L.deriveConfig.idx n
  eSq : SampleQueriesEC env p L.sampleQueries.idx n
  room : env.stackLimit.toNat + 0x380 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `VsoC` gives, its exact stop: `a0 = 2`, without `Room` at `vsoP` or at the panic
(`vsoFail`). Its disjunct is `BoolVerdict`-only work (WFcommon rule 18): a part discharges it at each stop
site by a named lemma (a callee's stop condition to `¬ Room` at `vsoP` or `vsoFail`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (vsoP X.logN X.rate X.cs) ∨ vsoFail X.t X.d X.cs X.regs) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `VsoC` gives: `VsoPost` with the blocks in use the entry's, under `HeapPost` at no
debt, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs m r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ VsoPost X.env X.t X.bs X.d X.cs regs m r' m') m')
      (HeapW X.env X.live [] VsoOut) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `VsoC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **A1** (labels 0 to 146): `values`, `scales`, the claims' check, `derive_config`, the level loop's set-up. -/
def A1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ cfg sc s t' r M, C2At X cfg sc 0 s t' r M → AtV p i Q ret top rest 294 r M) →
    (∀ r M, XSAt X r M → AtV p i Q ret top rest 2892 r M) →
    (∀ r M, XCAt X r M → AtV p i Q ret top rest 2854 r M) →
    ∀ r M, C0At X r M → AtV p i Q ret top rest 0 r M

/-- **A2** (147 to 177): a level's `rounds` allocated, to its first round. -/
def A2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3At X cfg sc ℓ s 0 s.claim s.alphas [] t' r M → AtV p i Q ret top rest 608 r M) →
    ∀ t' r M, C2At X cfg sc ℓ s t' r M → AtV p i Q ret top rest 294 r M

/-- **A3** (304 to 367): round `j`'s table read, `alpha` and `beta` sampled; on `next_scalars`' `Err` through 1311
or 1313 and R21 to `M`. -/
def A3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs, Hyp env p i L n need X Q ret top →
    (∀ table alpha beta t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M →
      AtV p i Q ret top rest 736 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    ∀ t' r M, C3At X cfg sc ℓ s j c al rs t' r M → AtV p i Q ret top rest 608 r M

/-- **A4** (368 to 524): the round's inner sum. -/
def A4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1050 r M) →
    ∀ t' r M, C3aAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 736 r M

/-- **A5** (525 to 545): `alpha` times the inner sum's pieces, `alpha` pushed. -/
def A5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1092 r M) →
    ∀ t' r M, C3bAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1050 r M

/-- **A6** (546 to 593, 220 to 303): the round pushed and the claim reduced, to the next round or the rounds'
exit. -/
def A6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s j c al rs table alpha beta, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C3At X cfg sc ℓ s (j + 1) (roundClaim c table alpha beta) (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩])
      t' r M → AtV p i Q ret top rest 608 r M) →
    (∀ t' r M, C4At X cfg sc ℓ s (roundClaim c table alpha beta) (al ++ [alpha]) (rs ++ [⟨alpha, beta⟩]) t' r M →
      AtV p i Q ret top rest 362 r M) →
    ∀ t' r M, C3cAt X cfg sc ℓ s j c al rs table alpha beta t' r M → AtV p i Q ret top rest 1092 r M

/-- **A7** (178 to 219, 594 to 619): `μ`, `Subspace::new`, the branch on the final level. -/
def A7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs, Hyp env p i L n need X Q ret top →
    (∀ sub t' r M, C5At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 1240 r M) →
    (∀ sub t' r M, C11At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 2932 r M) →
    ∀ t' r M, C4At X cfg sc ℓ s c al rs t' r M → AtV p i Q ret top rest 362 r M

/-- **A8** (620 to 733): a non-final level's reads; on a read's `Err` through R19 to `D0`, `D3` or `M`. -/
def A8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub, Hyp env p i L n need X Q ret top →
    (∀ R t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M) →
    (∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) →
    (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    ∀ t' r M, C5At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 1240 r M

/-- **A9** (734 to 744, 799 to 884): from C6 to the batched loop's head (or, without queries, its exit); from the
head at query `k` to its middle. -/
def A9Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R, Hyp env p i L n need X Q ret top →
    ((∀ t' r M, C7At X cfg sc ℓ s c al rs sub R 0 0 t' r M → AtV p i Q ret top rest 1598 r M) →
      (∀ t' r M, C8At X cfg sc ℓ s c al rs sub R 0 t' r M → AtV p i Q ret top rest 1838 r M) →
      ∀ t' r M, C6At X cfg sc ℓ s c al rs sub R t' r M → AtV p i Q ret top rest 1468 r M) ∧
    ∀ k b, (∀ v t' r M, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1770 r M) →
      ∀ t' r M, C7At X cfg sc ℓ s c al rs sub R k b t' r M → AtV p i Q ret top rest 1598 r M

/-- **A10** (885 to 916, 745 to 798): query `k` added to `batched`, to the next query or the loop's exit. -/
def A10Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R k b v, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C7At X cfg sc ℓ s c al rs sub R (k + 1) (b + R.qw.getD k 0 * v) t' r M →
      AtV p i Q ret top rest 1598 r M) →
    (∀ t' r M, C8At X cfg sc ℓ s c al rs sub R (b + R.qw.getD k 0 * v) t' r M → AtV p i Q ret top rest 1838 r M) →
    ∀ t' r M, C7aAt X cfg sc ℓ s c al rs sub R k b v t' r M → AtV p i Q ret top rest 1770 r M

/-- **A11** (919 to 975, 1301 to 1304): the words freed, the OOD claim pushed. -/
def A11Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C9At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1952 r M) →
    ∀ t' r M, C8At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1838 r M

/-- **A12** (976 to 1071, 1305 to 1308): the queries' claim pushed. -/
def A12Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C10At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2144 r M) →
    ∀ t' r M, C9At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 1952 r M

/-- **A13** (1072 to 1193): the halves, `high`, the rounds and the subspace freed, the next root copied. -/
def A13Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C10aAt X cfg sc ℓ s c al R b t' r M → AtV p i Q ret top rest 2388 r M) →
    ∀ t' r M, C10At X cfg sc ℓ s c al rs sub R b t' r M → AtV p i Q ret top rest 2144 r M

/-- **A14** (1194 to 1300): the claim's reduction, the next level's head. -/
def A14Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al R b, Hyp env p i L n need X Q ret top →
    (∀ t' r M, C2At X cfg sc (ℓ + 1) ⟨claim' c R b, al, glued' s al (X.logN - al.length) R, R.nextRoot⟩ t' r M →
      AtV p i Q ret top rest 294 r M) →
    ∀ t' r M, C10aAt X cfg sc ℓ s c al R b t' r M → AtV p i Q ret top rest 2388 r M

/-- **A15** (1466 to 1487, 1686 to 1718): the final level's reads; on an `Err` to `D3` (through R19) or to `D1`,
`D2` (through R17, R18). -/
def A15Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub, Hyp env p i L n need X Q ret top →
    (∀ F t' r M, C12At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3438 r M) →
    (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C11At X cfg sc ℓ s c al rs sub t' r M → AtV p i Q ret top rest 2932 r M

/-- **A16** (1719 to 1803): from C12 to the checks' head (checked, with queries) or their exit; from check `k` to
check `k + 1`, the exit, or on a mismatch through R17, R18 to `D1`, `D2`. -/
def A16Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub F, Hyp env p i L n need X Q ret top →
    ((∀ t' r M, C13At X cfg sc ℓ s c al rs sub F 0 t' r M → AtV p i Q ret top rest 3472 r M) →
      (∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M) →
      ∀ t' r M, C12At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3438 r M) ∧
    ∀ k, (∀ t' r M, C13At X cfg sc ℓ s c al rs sub F (k + 1) t' r M → AtV p i Q ret top rest 3472 r M) →
      (∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M) →
      (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
      (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
      ∀ t' r M, C13At X cfg sc ℓ s c al rs sub F k t' r M → AtV p i Q ret top rest 3472 r M

/-- **A17** (1804 to 1898): `vec![None; μ]`, `sumcheck`, the point, closure 1; on `sumcheck`'s `Err` or unchecked
through R17, R18 to `D1`, `D2`. -/
def A17Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s c al rs sub F, Hyp env p i L n need X Q ret top →
    (∀ tail c' w0 t' r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t' r M → AtV p i Q ret top rest 3798 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C14At X cfg sc ℓ s c al rs sub F t' r M → AtV p i Q ret top rest 3608 r M

/-- **A18** (1899 to 1928): the glued claims' terminal weight; on `evaluate`'s `Err` through R17, R18 to `D1`,
`D2`. -/
def A18Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w0, Hyp env p i L n need X Q ret top →
    (∀ w t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M) →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t' r M → AtV p i Q ret top rest 3798 r M

/-- **A19's call of `multilinear_eval`** (1929 to 1937): its arguments `folded[..2^μ]` and `tail` meet F's
`MultilinearEvalEPre`, the result's slot apart from both slices, with the blocks in use the allocator's. -/
def A19MleGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w, Hyp env p i L n need X Q ret top →
    (∀ r M, (∃ h lv, AllocAt X.env.alloc M h lv ∧ MultilinearEvalEPre X.env
        (F.folded.take (2 ^ ((X.logN - al.length) % 64))) tail lv X.τ r M) →
      AtV p i Q ret top rest 3874 r M) →
    ∀ t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M

/-- **A19** (1929 to 2053): the residual, the verdict, the final level's drops, to `D1` or `D2`. -/
def A19Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest cfg sc ℓ s al rs sub F tail c' w, Hyp env p i L n need X Q ret top →
    (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) →
    (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) →
    ∀ t' r M, C16At X cfg sc ℓ s al rs sub F tail c' w t' r M → AtV p i Q ret top rest 3858 r M

/-- **A21** (1556 to 1593, the pilot's `drop_full_ok` with its new entries): from each drop to `M`. -/
def A21Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) →
    (∀ r M, D0At X r M → AtV p i Q ret top rest 3112 r M) ∧ (∀ r M, D1At X r M → AtV p i Q ret top rest 3122 r M) ∧
      (∀ r M, D2At X r M → AtV p i Q ret top rest 3138 r M) ∧ (∀ r M, D3At X r M → AtV p i Q ret top rest 3142 r M)

/-- **A22** (1326 to 1448, the pilot's `drop_ok` with its new entries): from `M`, `XC` or `XS` to `X`. -/
def A22Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, XAt X r M → AtV p i Q ret top rest 2898 r M) →
    (∀ r M, MAt X r M → AtV p i Q ret top rest 2652 r M) ∧ (∀ r M, XCAt X r M → AtV p i Q ret top rest 2854 r M) ∧
      (∀ r M, XSAt X r M → AtV p i Q ret top rest 2892 r M)

end Rv64mc.ProofF.Whir.StackedOpening
