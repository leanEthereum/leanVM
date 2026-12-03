/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Parts

  **The parts of `verify_layer`'s proof as statements** (C1's discipline: each a `def …Goal : Prop`, proved later
  as a theorem of that type), and **`total_of_parts`**: `VerifyLayerC` from them. The parts follow
  `campaign/faithful/maps/verify-layer.md`'s section 5 between the cuts of `Cuts.lean`; each is in the continuation
  form of the drop and `Bytecode::new` proofs: from its cut, given that every cut it reaches is total, its own label
  is total. Instruction `2 N` of the template's body is label `N`.

  `Ok V L need` bundles what every part may use: the template at `V.i` with its link `L`, the callees' contracts
  (`Callees`), the image's allocator, the static data the code reads (`VlDataAt`, `Data.lean`), the entry's `HoldsTH`
  precondition and the contract's two continuations (the return, `hk`; the stop, `hstop`, T's exact stop). The stops
  of the parts (the allocations' failures at labels 695 and 1230, a callee's `HeapStop`, and a transcript callee's
  panic, which `vlFail` collects) go to `hstop`; every panic stub is unreachable under `VlPre` (the map's section 6).

  ## Main definitions

  * `Callees`, `Ok`, the goals `GA`, `GP`, `GQ`, `GR`, `GS1`, `GS0`, `GS2`, `GT0`, `GT1`, `GE0`, `GU`, `GV`, `GW1`,
    `GW2`, `GX`, `GY`, `GZ`, `GZ0`, `GZ1`, `GAA`, `GAB`, `GAC`, `GAD`, `GE1a`, `GE1b`, `GE1c`, `GE1d`, `GL3`, `GL2`,
    `GL1`, `GL0`, `GRet`

  ## Main results

  * `total_of_parts`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Cuts
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Data
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Keccak.ZipNew
import Rv64mcFaithful.ProofF.Keccak.SumLocal.Defs
import Rv64mcFaithful.ProofF.Keccak.LaneWeights.Defs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Link.Verifier.Keccak

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- **The callees' contracts**, each at some stack need that fits below the frame (`0x4e0` bytes) within `need`. -/
def Callees (env : EnvH) (p : Lprog (Op Reg) Reg) (L : Link) (need : Nat) : Prop :=
  (∃ n, NextScalarsC env p L.nextScalars.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, Rv64mc.ProofF.Shared.Contracts.ClmulC env p L.clmul.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, EqKernelC env p L.eqKernel.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, GrindCheckC env p L.grindCheck.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, DuplexC env p L.duplex.idx n ∧ 0x4e0 + n ≤ need) ∧
    Alloc.AllocateFirstFit.AffSpecT env p L.allocateFirstFit.idx ∧
    (∃ n, PolyEvalC env p L.polyEval.idx n ∧ 0x4e0 + n ≤ need) ∧
    AbortsH env p L.capacityOverflow.idx 0 ∧
    (∃ n, SumcheckC env p L.sumcheck.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, ZipNew.ZipNewC env p L.new.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, SumLocal.SumLocalC env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, EMulC env p L.mul.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, SampleC env p L.sample.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, LaneWeights.LaneWeightsC env p L.tryFromFnNeverShortCircuHc949fc7d.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, NextWeights.NextWeightsC env p L.fromIter.idx n ∧ 0x4e0 + n ≤ need) ∧
    (∃ n, LinearTranspose.LinearTransposeC env p L.linearTransposeE.idx n ∧ 0x4e0 + n ≤ need) ∧
    AbortsH env p L.sliceIndexFail.idx 0 ∧ AbortsH env p L.panicBoundsCheck.idx 0 ∧ HaltH env p L.halt.idx

/-- **What every part may use**: the template and its link, the callees, the image's allocator, the entry's
precondition (`HoldsTH.pre`: the return address, `sp = top`, the stack's room, the static data, `VlPre` and
`HeapPre`, the alignment, the windows), and the contract's continuations. -/
structure Ok (V : Ent) (L : Link) (need : Nat) : Prop where
  hp : V.p[V.i]? = some (tmpl L)
  hL : L.WF V.p
  callees : Callees V.env V.p L need
  hae : V.env.alloc = AllocEnv.image
  /-- The link's four `ALLOCATOR` references are the image's allocator static (the inlined frees and allocations
load them). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64
  hDA2 : L.d_ALLOCATOR_2.addr = 0xa0002008#64
  hDA3 : L.d_ALLOCATOR_3.addr = 0xa0002008#64
  data : VlDataAt V.env L
  /-- The eleven `None`s passed to the second `sumcheck` (static data) end below the stack limit (its `ReadOk`). -/
  hNB : L.d_c264_44b8aa4d.addr.toNat + 264 ≤ V.env.stackLimit.toNat
  pre : HoldsTH.pre V.env need (fun regs m => VlPre V.env V.t V.bs V.shape V.step V.c V.cbs V.live [] V.τ regs m ∧
    HeapPre V.env.alloc V.live [] V.τ m) V.ret V.top V.regs V.m
  hk : ∀ r' m', HoldsTH.post V.env (fun regs m r' m' => HeapPost V.env.alloc V.live [] V.τ (vlPR regs m)
      (VlPost V.env V.t V.bs V.shape V.step V.c V.live [] V.τ regs m r' m') m') (HeapW V.env V.live [] VlOut)
      V.ret V.top V.regs V.m r' m' →
    rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨V.rest, r', m'⟩
  hstop : ∀ fr st r' m',
    r' .x10 = 2 ∧ (¬ Room V.env.alloc V.τ (vlPR V.regs V.m) ∨ vlFail V.shape V.step V.c V.t) →
    rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩

/-! ## The goals, by part (labels in the comments; `pc = 2 label`) -/

/-- **V-A** (labels 0 to 73, 333 to 336): the prologue, `next_scalars(47)`, the checked test, the masks; to the
projected loop at `c = 0` (74), to `grind_check` unchecked (549), or `next_scalars`' `Err` to the epilogue. -/
def GA : Prop := ∀ V L need, Ok V L need →
  (∀ r M, C74 V 0 r M → At V 148 r M) → (∀ r M, C549 V r M → At V 1098 r M) →
  (∀ r M, C1572 V r M → At V 3144 r M) → At V 0 V.regs V.m

/-- **V-P0 .. V-P13** (labels 74 to 233): the head (`k = 0`, from 74) or the join `k - 1` to the join `k`. -/
def GP (k : Nat) : Prop := ∀ V L need c r M, Ok V L need →
  (if k = 0 then C74 V c r M else J V c (k - 1) r M) →
  (∀ r' M', J V c k r' M' → At V (2 * joinLabel.getD k 0) r' M') →
  At V (2 * (if k = 0 then 74 else joinLabel.getD (k - 1) 0)) r M

/-- **V-Q** (labels 234 to 299): the term `c` multiplied and added; to the head at `c + 1` or past the loop. -/
def GQ : Prop := ∀ V L need c r M, Ok V L need → J V c 13 r M →
  (∀ r' M', c + 1 < 47 → C74 V (c + 1) r' M' → At V 148 r' M') → (∀ r' M', C300 V r' M' → At V 600 r' M') →
  At V 468 r M

/-- **V-R** (labels 300 to 360, 1737 to 1745): `eq_kernel(&point[pack_bits..])`, the inlined `segments()`. -/
def GR : Prop := ∀ V L need r M, Ok V L need → C300 V r M →
  (∀ r' M', C421 V 0 r' M' → At V 842 r' M') → At V 600 r M

/-- **V-S** (labels 421 to 445): a segment's head; to the bit loop or past the segments. -/
def GS1 : Prop := ∀ V L need seg r M, Ok V L need → C421 V seg r M →
  (∀ r' M', seg < V.nseg → C449 V seg 0 r' M' → At V 898 r' M') →
  (∀ r' M', seg = V.nseg → C459 V r' M' → At V 918 r' M') → At V 842 r M

/-- **V-S0** (labels 446 to 458): one bit; to the next or past the bits. -/
def GS0 : Prop := ∀ V L need seg z r M, Ok V L need → C449 V seg z r M →
  (∀ r' M', z + 1 < 64 → C449 V seg (z + 1) r' M' → At V 898 r' M') →
  (∀ r' M', C361 V seg r' M' → At V 722 r' M') → At V 898 r M

/-- **V-S, the product** (labels 361 to 420): `iota += weight · sum`; to the next segment's head, or, where no
segment is left (`x14 = 0` at label 420), past the segments. -/
def GS2 : Prop := ∀ V L need seg r M, Ok V L need → C361 V seg r M →
  (∀ r' M', seg + 1 < V.shape.segments → C421 V (seg + 1) r' M' → At V 842 r' M') →
  (∀ r' M', seg + 1 = V.nseg → C459 V r' M' → At V 918 r' M') → At V 722 r M

/-- **V-T, the entry** (labels 459 to 464): to `E::sum(mu)`'s head. -/
def GT0 : Prop := ∀ V L need r M, Ok V L need → C459 V r M →
  (∀ r' M', C465 V 0 r' M' → At V 930 r' M') → At V 918 r M

/-- **V-T, the sum and the check** (labels 465 to 548): one element, or past the sum the product's check
(`KeccakProduct` to 1193; else `segments` freed, to 549). -/
def GT1 : Prop := ∀ V L need k r M, Ok V L need → C465 V k r M →
  (∀ r' M', k + 1 < 16 → C465 V (k + 1) r' M' → At V 930 r' M') →
  (∀ r' M', C549 V r' M' → At V 1098 r' M') → (∀ r' M', C1193 V r' M' → At V 2386 r' M') → At V 930 r M

/-- **V-E0** (labels 1193 to 1214): `KeccakProduct`'s `Err`, `segments` freed; to the product's free or the
epilogue. -/
def GE0 : Prop := ∀ V L need r M, Ok V L need → C1193 V r M →
  (∀ r' M', C1561 V r' M' → At V 3122 r' M') → (∀ r' M', C1572 V r' M' → At V 3144 r' M') → At V 2386 r M

/-- **V-U** (labels 549 to 626): `grind_check(3)`, the inlined `sample`, `powers = [ONE; 24]`; to the powers' head at
`b = 1`, or `grind_check`'s `Err` (labels 555 to 558) to the product's free or the epilogue. -/
def GU : Prop := ∀ V L need r M, Ok V L need → C549 V r M →
  (∀ r' M', C627 V 1 r' M' → At V 1254 r' M') → (∀ r' M', C1561 V r' M' → At V 3122 r' M') →
  (∀ r' M', C1572 V r' M' → At V 3144 r' M') → At V 1098 r M

/-- **V-V** (labels 627 to 683): one power; to the next or past the powers. -/
def GV : Prop := ∀ V L need b r M, Ok V L need → C627 V b r M →
  (∀ r' M', b + 1 < 24 → C627 V (b + 1) r' M' → At V 1254 r' M') → (∀ r' M', C684 V r' M' → At V 1368 r' M') →
  At V 1254 r M

/-- **V-W1** (labels 684 to 763): `mu`'s buffer (the inlined allocation; its failure halts: `hstop`). -/
def GW1 : Prop := ∀ V L need r M, Ok V L need → C684 V r M → (∀ r' M', C764 V r' M' → At V 1528 r' M') →
  At V 1368 r M

/-- **V-W2** (labels 764 to 856): the copies and the masks; to the embedding loop at `i = 1`. -/
def GW2 : Prop := ∀ V L need r M, Ok V L need → C764 V r M → (∀ r' M', C857 V 1 r' M' → At V 1714 r' M') →
  At V 1528 r M

/-- **V-X** (labels 857 to 1092): one instance weight; to the next or past the fifteenth. -/
def GX : Prop := ∀ V L need i r M, Ok V L need → C857 V i r M →
  (∀ r' M', i + 1 < 15 → C857 V (i + 1) r' M' → At V 1714 r' M') → (∀ r' M', C1093 V r' M' → At V 2186 r' M') →
  At V 1714 r M

/-- **V-Y** (labels 1093 to 1184): the last weight, `kappa`, `poly_eval`. -/
def GY : Prop := ∀ V L need r M, Ok V L need → C1093 V r M → (∀ r' M', C1185 V r' M' → At V 2370 r' M') →
  At V 2186 r M

/-- **V-Z** (labels 1185 to 1248): `equalities`' allocation (its failure halts); to the fill or, for an empty point,
past it. -/
def GZ : Prop := ∀ V L need r M, Ok V L need → C1185 V r M →
  (∀ r' M', 0 < V.c.point.length → C1249 V 0 r' M' → At V 2498 r' M') →
  (∀ r' M', C1257 V r' M' → At V 2514 r' M') → At V 2370 r M

/-- **V-Z0** (labels 1249 to 1256): one entry; to the next or past the fill. -/
def GZ0 : Prop := ∀ V L need k r M, Ok V L need → C1249 V k r M →
  (∀ r' M', k + 1 < V.c.point.length → C1249 V (k + 1) r' M' → At V 2498 r' M') →
  (∀ r' M', C1257 V r' M' → At V 2514 r' M') → At V 2498 r M

/-- **V-Z, the call** (labels 1257 to 1266): the first `sumcheck`. -/
def GZ1 : Prop := ∀ V L need r M, Ok V L need → C1257 V r M → (∀ r' M', C1267 V r' M' → At V 2534 r' M') →
  At V 2514 r M

/-- **V-AA** (labels 1267 to 1350): the second `sumcheck`, `next_scalars(3)`, the two kernels, `Zip::new`,
closure 3 (checked) or straight to `sample` (unchecked); the three `Err`s forwarded. -/
def GAA : Prop := ∀ V L need r M, Ok V L need → C1267 V r M →
  (∀ r' M', C1351 V r' M' → At V 2702 r' M') → (∀ r' M', C1589 V r' M' → At V 3178 r' M') →
  (∀ r' M', C1487 V r' M' → At V 2974 r' M') → (∀ r' M', C1497 V r' M' → At V 2994 r' M') →
  (∀ r' M', C1508 V r' M' → At V 3016 r' M') → At V 2534 r M

/-- **V-AB** (labels 1351 to 1443): the layer's check; to `sample` or `KeccakLayer`. -/
def GAB : Prop := ∀ V L need r M, Ok V L need → C1351 V r M →
  (∀ r' M', C1589 V r' M' → At V 3178 r' M') → (∀ r' M', C1444 V r' M' → At V 2888 r' M') → At V 2702 r M

/-- **V-AC** (labels 1589 to 1657): `sample`, closures 4 and 5, the new value, `linear_transpose`, the result's
claim. -/
def GAC : Prop := ∀ V L need r M, Ok V L need → C1589 V r M → (∀ r' M', C1658 V r' M' → At V 3316 r' M') →
  At V 3178 r M

/-- **V-AD** (labels 1658 to 1736): the `Ok` path's seven frees; to the epilogue. -/
def GAD : Prop := ∀ V L need r M, Ok V L need → C1658 V r M → (∀ r' M', C1572 V r' M' → At V 3144 r' M') →
  At V 3316 r M

/-- **V-E1** (labels 1444 to 1486): `KeccakLayer`'s three frees; to the ladder at `local`. -/
def GE1a : Prop := ∀ V L need r M, Ok V L need → C1444 V r M → (∀ r' M', C1519 V r' M' → At V 3038 r' M') →
  At V 2888 r M

/-- **V-E1** (labels 1487 to 1496): the first `sumcheck`'s `Err`; to the ladder at `equalities`. -/
def GE1b : Prop := ∀ V L need r M, Ok V L need → C1487 V r M → (∀ r' M', C1539 V r' M' → At V 3078 r' M') →
  At V 2974 r M

/-- **V-E1** (labels 1497 to 1507): the second `sumcheck`'s `Err`; to the ladder at the point. -/
def GE1c : Prop := ∀ V L need r M, Ok V L need → C1497 V r M → (∀ r' M', C1529 V r' M' → At V 3058 r' M') →
  At V 2994 r M

/-- **V-E1** (labels 1508 to 1518): `next_scalars(3)`'s `Err`; to the ladder at `local`. -/
def GE1d : Prop := ∀ V L need r M, Ok V L need → C1508 V r M → (∀ r' M', C1519 V r' M' → At V 3038 r' M') →
  At V 3016 r M

/-- **V-E2** (labels 1519 to 1528): `local` freed. -/
def GL3 : Prop := ∀ V L need r M, Ok V L need → C1519 V r M → (∀ r' M', C1529 V r' M' → At V 3058 r' M') →
  At V 3038 r M

/-- **V-E2** (labels 1529 to 1538): the point freed. -/
def GL2 : Prop := ∀ V L need r M, Ok V L need → C1529 V r M → (∀ r' M', C1539 V r' M' → At V 3078 r' M') →
  At V 3058 r M

/-- **V-E2** (labels 1539 to 1560): `equalities` and `mu` freed; to the product's free or the epilogue. -/
def GL1 : Prop := ∀ V L need r M, Ok V L need → C1539 V r M →
  (∀ r' M', C1561 V r' M' → At V 3122 r' M') → (∀ r' M', C1572 V r' M' → At V 3144 r' M') → At V 3078 r M

/-- **V-E2** (labels 1561 to 1571): the product freed. -/
def GL0 : Prop := ∀ V L need r M, Ok V L need → C1561 V r M → (∀ r' M', C1572 V r' M' → At V 3144 r' M') →
  At V 3122 r M

/-- **The epilogue** (labels 1572 to 1586): the saved registers restored, the return to `hk`. -/
def GRet : Prop := ∀ V L need r M, Ok V L need → C1572 V r M → At V 3144 r M

/-! ## The composition -/

/-- **`verify_layer` meets `VerifyLayerC`** from its parts' goals. -/
theorem total_of_parts {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hC : Callees env p L need) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64) (hDA2 : L.d_ALLOCATOR_2.addr = 0xa0002008#64)
    (hDA3 : L.d_ALLOCATOR_3.addr = 0xa0002008#64) (hD : VlDataAt env L)
    (hNB : L.d_c264_44b8aa4d.addr.toNat + 264 ≤ env.stackLimit.toNat)
    (hA : GA) (hP : ∀ k, k < 14 → GP k) (hQ : GQ) (hR : GR) (hS1 : GS1) (hS0 : GS0) (hS2 : GS2) (hT0 : GT0)
    (hT1 : GT1) (hE0 : GE0) (hU : GU) (hV : GV) (hW1 : GW1) (hW2 : GW2) (hX : GX) (hY : GY) (hZ : GZ)
    (hZ0 : GZ0) (hZ1 : GZ1) (hAA : GAA) (hAB : GAB) (hAC : GAC) (hAD : GAD) (hE1a : GE1a) (hE1b : GE1b)
    (hE1c : GE1c) (hE1d : GE1d) (hL3 : GL3) (hL2 : GL2) (hL1 : GL1) (hL0 : GL0) (hRet : GRet) :
    VerifyLayerC env p i need := by
  intro t bs shape step c cbs live own τ Q ret top rest regs m hpre hstop hk
  have hown : own = [] := hpre.1.2.2.2.1.1.1
  subst hown
  let V : Ent := ⟨env, p, i, Q, ret, top, rest, regs, m, live, τ, t, bs, shape, step, c, cbs⟩
  have O : Ok V L need := ⟨hp, hL, hC, hae, hDA, hDA1, hDA2, hDA3, hD, hNB, hpre, hk, hstop⟩
  -- the tail, backwards from the epilogue
  have k1572 : ∀ r M, C1572 V r M → At V 3144 r M := fun r M h => hRet V L need r M O h
  have k1561 : ∀ r M, C1561 V r M → At V 3122 r M := fun r M h => hL0 V L need r M O h k1572
  have k1539 : ∀ r M, C1539 V r M → At V 3078 r M := fun r M h => hL1 V L need r M O h k1561 k1572
  have k1529 : ∀ r M, C1529 V r M → At V 3058 r M := fun r M h => hL2 V L need r M O h k1539
  have k1519 : ∀ r M, C1519 V r M → At V 3038 r M := fun r M h => hL3 V L need r M O h k1529
  have k1508 : ∀ r M, C1508 V r M → At V 3016 r M := fun r M h => hE1d V L need r M O h k1519
  have k1497 : ∀ r M, C1497 V r M → At V 2994 r M := fun r M h => hE1c V L need r M O h k1529
  have k1487 : ∀ r M, C1487 V r M → At V 2974 r M := fun r M h => hE1b V L need r M O h k1539
  have k1444 : ∀ r M, C1444 V r M → At V 2888 r M := fun r M h => hE1a V L need r M O h k1519
  have k1658 : ∀ r M, C1658 V r M → At V 3316 r M := fun r M h => hAD V L need r M O h k1572
  have k1589 : ∀ r M, C1589 V r M → At V 3178 r M := fun r M h => hAC V L need r M O h k1658
  have k1351 : ∀ r M, C1351 V r M → At V 2702 r M := fun r M h => hAB V L need r M O h k1589 k1444
  have k1267 : ∀ r M, C1267 V r M → At V 2534 r M := fun r M h =>
    hAA V L need r M O h k1351 k1589 k1487 k1497 k1508
  have k1257 : ∀ r M, C1257 V r M → At V 2514 r M := fun r M h => hZ1 V L need r M O h k1267
  -- the fill, by the entries left
  have k1249 : ∀ k r M, C1249 V k r M → At V 2498 r M := by
    intro k r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ k, n = V.c.point.length - k ∧ C1249 V k R M')
      (fun n R M' ⟨k, hn, h⟩ ih => hZ0 V L need k R M' O h
        (fun r' M' hk' h' => ih _ _ _ (by omega) ⟨k + 1, rfl, h'⟩) k1257) _ _ _ ⟨k, rfl, h⟩
  have k1185 : ∀ r M, C1185 V r M → At V 2370 r M := fun r M h =>
    hZ V L need r M O h (fun r' M' _ h' => k1249 0 r' M' h') k1257
  have k1093 : ∀ r M, C1093 V r M → At V 2186 r M := fun r M h => hY V L need r M O h k1185
  -- the instance weights, by the weights left
  have k857 : ∀ i r M, C857 V i r M → At V 1714 r M := by
    intro i r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ i, n = 16 - i ∧ C857 V i R M')
      (fun n R M' ⟨i, hn, h⟩ ih => hX V L need i R M' O h
        (fun r' M' hi h' => ih _ _ _ (by omega) ⟨i + 1, rfl, h'⟩) k1093) _ _ _ ⟨i, rfl, h⟩
  have k764 : ∀ r M, C764 V r M → At V 1528 r M := fun r M h => hW2 V L need r M O h (k857 1)
  have k684 : ∀ r M, C684 V r M → At V 1368 r M := fun r M h => hW1 V L need r M O h k764
  -- the powers, by the powers left
  have k627 : ∀ b r M, C627 V b r M → At V 1254 r M := by
    intro b r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ b, n = 24 - b ∧ C627 V b R M')
      (fun n R M' ⟨b, hn, h⟩ ih => hV V L need b R M' O h
        (fun r' M' hb h' => ih _ _ _ (by omega) ⟨b + 1, rfl, h'⟩) k684) _ _ _ ⟨b, rfl, h⟩
  have k549 : ∀ r M, C549 V r M → At V 1098 r M := fun r M h => hU V L need r M O h (k627 1) k1561 k1572
  have k1193 : ∀ r M, C1193 V r M → At V 2386 r M := fun r M h => hE0 V L need r M O h k1561 k1572
  -- `E::sum(mu)`, by the elements left
  have k465 : ∀ k r M, C465 V k r M → At V 930 r M := by
    intro k r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ k, n = 16 - k ∧ C465 V k R M')
      (fun n R M' ⟨k, hn, h⟩ ih => hT1 V L need k R M' O h
        (fun r' M' hk' h' => ih _ _ _ (by omega) ⟨k + 1, rfl, h'⟩) k549 k1193) _ _ _ ⟨k, rfl, h⟩
  have k459 : ∀ r M, C459 V r M → At V 918 r M := fun r M h => hT0 V L need r M O h (k465 0)
  -- `iota`: the segments, each with its bits, by the segments left
  have k421 : ∀ seg r M, C421 V seg r M → At V 842 r M := by
    intro seg r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ seg, n = V.nseg + 1 - seg ∧ C421 V seg R M')
      (fun n R M' ⟨seg, hn, h⟩ ih => ?_) _ _ _ ⟨seg, rfl, h⟩
    have hseg : seg ≤ V.nseg := by obtain ⟨_, _, _, _, _, _, _, hs, -⟩ := h; exact hs
    have k361 : ∀ r' M', C361 V seg r' M' → At V 722 r' M' := fun r' M' h' =>
      hS2 V L need seg r' M' O h' (fun r'' M'' _ h'' => ih _ _ _ (by omega) ⟨seg + 1, rfl, h''⟩)
        (fun r'' M'' _ h'' => k459 r'' M'' h'')
    have k449 : ∀ z r' M', C449 V seg z r' M' → At V 898 r' M' := by
      intro z r' M' h'
      refine Total.loop (I := rvIsa) (fun n R M'' => ∃ z, n = 64 - z ∧ C449 V seg z R M'')
        (fun n R M'' ⟨z, hn, h''⟩ ih' => hS0 V L need seg z R M'' O h''
          (fun r'' M''' hz h''' => ih' _ _ _ (by omega) ⟨z + 1, rfl, h'''⟩) k361) _ _ _ ⟨z, rfl, h'⟩
    exact hS1 V L need seg R M' O h (fun r' M' _ h' => k449 0 r' M' h') (fun r' M' _ h' => k459 r' M' h')
  have k300 : ∀ r M, C300 V r M → At V 600 r M := fun r M h => hR V L need r M O h (k421 0)
  -- the projected loop, each iteration through its fourteen joins, by the terms left
  have k74 : ∀ c r M, C74 V c r M → At V 148 r M := by
    intro c r M h
    refine Total.loop (I := rvIsa) (fun n R M' => ∃ c, n = 47 - c ∧ C74 V c R M')
      (fun n R M' ⟨c, hn, h⟩ ih => ?_) _ _ _ ⟨c, rfl, h⟩
    have hc : c < 47 := by obtain ⟨_, _, _, _, _, hc, -⟩ := h; exact hc
    have kq : ∀ r' M', J V c 13 r' M' → At V 468 r' M' := fun r' M' h' =>
      hQ V L need c r' M' O h' (fun r'' M'' hc' h'' => ih _ _ _ (by omega) ⟨c + 1, rfl, h''⟩) k300
    -- the joins, backwards from the last
    have kj : ∀ j, j ≤ 13 → ∀ r' M', J V c (13 - j) r' M' → At V (2 * joinLabel.getD (13 - j) 0) r' M' := by
      intro j
      induction j with
      | zero => intro _ r' M' h'; exact kq r' M' h'
      | succ j ihj =>
        intro hj r' M' h'
        have e : 13 - j = 13 - (j + 1) + 1 := by omega
        have := hP (13 - (j + 1) + 1) (by omega) V L need c r' M' O
          (by simpa only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using h')
          (fun r'' M'' h'' => by rw [← e] at h'' ⊢; exact ihj (by omega) r'' M'' h'')
        simpa only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] using this
    exact hP 0 (by omega) V L need c R M' O (by simpa using h) (fun r' M' h' => kj 13 le_rfl r' M' h')
  exact hA V L need O (k74 0) k549 k1572

end Rv64mc.ProofF.Keccak.VerifyLayer

/--
info: 'Rv64mc.ProofF.Keccak.VerifyLayer.total_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.total_of_parts
