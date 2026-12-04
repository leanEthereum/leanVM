/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Cut

  **The cut predicates of `eq_kernel(point)`** (`GenF.Verifier.Multilinear.EqKernel`, 1,012 instructions,
  `campaign/faithful/maps/eq_kernel.md`), at the program counters where the parts of `EqKernel/Parts.lean` meet: the
  pass head (label 116, `HdAt k`), the table loop's head (150, `TlAt k j`), the plain pass's spread (180, `PlAt k`),
  the plain loop's head (357, `InAt k j`), the pass latch (110, `LtAt k`) and the epilogue (982, `RetAt`). A label
  `k` is at template pc `2 k`.

  The frame is `0x220` bytes below the entry's `sp` (`Ctx.sp`): thirteen saves at `sp + 0x1b8 .. 0x218`, the
  prologue's words at `sp + 0x0 .. 0x38` and `0x170 .. 0x198` (`Fix`: three 32-bit masks, the buffer's pointer plus
  `8`, the allocator's static and its hole list, the point's end, `2^n`, and the inlined product's masks), the pass's
  `k` and point cursor at `sp + 0x40`, `0x48`, the `Scaler` at `sp + 0x1a0` (`Scaler::new`'s slot), its tag copied to
  `sp + 0x168`, and in a plain pass the 24 masked pieces of `r` and its bit reversals (`Pieces`), three widened masks
  and the loop's end. The result's buffer is the block `bO` at `pw bO`, fresh, its header at the slot (`Ob`); the
  pass's `Scaled` table, when `1 << k` reaches `256`, is the block `bT`, fresh, freed at the pass's end.

  The Model's states: `outAt pt k`, the buffer after `k` passes (`eqKernelPass` over `point.zipIdx`'s first `k`), and
  `stepAt pt k j`, pass `k` after `j` steps (`eqKernelStep`).

  `capture_f4ek.py --cut ek-*` (`contracts/f4ek.py`) checks the Python twin of each at every call on the fixtures,
  `wf4_eq_kernel.py` on constructed states with adversarial placements.

  ## Main definitions

  * `Ctx`, `Fx`, `pw`, `init`, `outAt`, `stepAt`, `Fr`, `In`, `Fix`, `Ob`, `Hp`, `Pieces`
  * `HdAt`, `TlAt`, `PlAt`, `InAt`, `LtAt`, `RetAt`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Defs
import Rv64mcFaithful.ProofF.Field.ScaledMul.Defs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.BytecodeNew.Defs
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.EqKernel

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (eqKernelD eqKernelP EListAtH ESliceH)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerNewC ScalerAtH)
open Rv64mc.ProofF.Field.ScaledMul (ScaledMulC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.GenF.Verifier.Multilinear.EqKernel (Link tmpl)

/-- **One call of `eq_kernel`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
point, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  pt : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x220`. -/
def sp : Word := X.top + 0xfffffffffffffde0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The number of coordinates. -/
def n : Nat := X.pt.length

/-- The result's length, `2^n`. -/
def N : Nat := 2 ^ X.n

/-- The result's block size, the contract's drift. -/
def D : Nat := eqKernelD X.n

/-- The entry's write set. -/
def Wr : Word → Prop := HeapW X.env X.live [] (SlotOut GenF.Layouts.Vec.byteSize) X.regs X.m

end Ctx

/-- **The program and its callees**: the template at `i`, its links, the image's allocator, the callees' contracts
(`Scaler::new` at need `nN`, `Scaled::mul` at `nM`), the class mask `0x8888…` in the static data (label 75 loads it),
and room for the frame and every callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nN nM : Nat) (top : Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined allocation and free load it). -/
  hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hCO : AbortsH env p L.capacityOverflow.idx 0
  hA : AffSpecT env p L.allocateFirstFit.idx
  hMs : MemsetH env p L.memset.idx 0
  hN : ScalerNewC env p L.new.idx nN
  hM : ScaledMulC env p L.mul.idx nM
  hD : DeallocSpecTC env p L.deallocate.idx 80
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hPF : AbortsH env p L.panicFmt.idx 0
  hH : HaltH env p L.halt.idx
  hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  roomN : env.stackLimit.toNat + 0x220 + nN ≤ top.toNat
  roomM : env.stackLimit.toNat + 0x220 + nM ≤ top.toNat
  roomD : env.stackLimit.toNat + 0x220 + 80 ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The `Scaled` table's block size. -/
def tabT : Nat := alignSize (GenF.Layouts.E.byteSize * 1408)

/-! ## The Model's states -/

/-- A block's address as a word. -/
def pw (b : Hole) : Word := BitVec.ofNat 64 b.addr

/-- `vec![ZERO; 1 << len]` with `out[0] = ONE` (the shift masked, as the Model has it). -/
def init (n : Nat) : List E := (List.replicate (2 ^ (n % 64)) 0).set 0 1

/-- **The buffer after `k` passes**: `eqKernelPass` over the first `k` pairs of `point.iter().enumerate()`. -/
def outAt (pt : List E) (k : Nat) : List E :=
  (pt.zipIdx.take k).foldl (fun out rk ↦ Model.eqKernelPass rk.1 rk.2 out) (init pt.length)

/-- **Pass `k` after `j` steps**: `eqKernelStep` with `Scaler::new(point[k], 1 << k)` over `0 .. j`. -/
def stepAt (pt : List E) (k j : Nat) : List E :=
  (List.range j).foldl (Model.eqKernelStep (Model.Scaler.new (pt.getD k 0) (2 ^ k)) (2 ^ k)) (outAt pt k)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x218) = X.regs .x1 ∧ M.getMem (X.at_ 0x210) = X.regs .x8 ∧
    M.getMem (X.at_ 0x208) = X.regs .x9 ∧ M.getMem (X.at_ 0x200) = X.regs .x18 ∧
    M.getMem (X.at_ 0x1f8) = X.regs .x19 ∧ M.getMem (X.at_ 0x1f0) = X.regs .x20 ∧
    M.getMem (X.at_ 0x1e8) = X.regs .x21 ∧ M.getMem (X.at_ 0x1e0) = X.regs .x22 ∧
    M.getMem (X.at_ 0x1d8) = X.regs .x23 ∧ M.getMem (X.at_ 0x1d0) = X.regs .x24 ∧
    M.getMem (X.at_ 0x1c8) = X.regs .x25 ∧ M.getMem (X.at_ 0x1c0) = X.regs .x26 ∧
    M.getMem (X.at_ 0x1b8) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The point**, restated at every cut (every pass reads its coordinate). -/
def In (X : Ctx) (M : MachineState) : Prop :=
  ESliceH X.env (X.regs .x2) (X.regs .x11) (X.regs .x12) X.pt M

/-- **The prologue's words** (labels 34 to 108): the masks `0x55555555`, `0x33333333`, `0x0f0f0f0f` (widened at
use), the buffer's pointer plus `8`, the allocator's static `A` and its hole list `A + 8`, the point's end, `2^n`,
and the inlined product's masks `0xff000000`, `0x2222…`, `0x4444…`, `0xff00`, `0x1111…`, `0x8888…`. -/
def Fix (X : Ctx) (bO : Hole) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x0) = 0x55555555#64 ∧ M.getMem (X.at_ 0x8) = 0x33333333#64 ∧
    M.getMem (X.at_ 0x10) = 0x0f0f0f0f#64 ∧ M.getMem (X.at_ 0x18) = pw bO + 8#64 ∧
    M.getMem (X.at_ 0x20) = 0xa0002008#64 ∧ M.getMem (X.at_ 0x28) = 0xa0002010#64 ∧
    M.getMem (X.at_ 0x30) = X.regs .x11 + BitVec.ofNat 64 (16 * X.n) ∧
    M.getMem (X.at_ 0x38) = BitVec.ofNat 64 X.N ∧
    M.getMem (X.at_ 0x170) = 0xff000000#64 ∧ M.getMem (X.at_ 0x178) = 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x180) = 0x4444444444444444#64 ∧ M.getMem (X.at_ 0x188) = 0xff00#64 ∧
    M.getMem (X.at_ 0x190) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0x198) = 0x8888888888888888#64

/-- The masks the passes keep in `s2`, `s7`, `s10`, `s11`. -/
def Masks (r : Reg → Word) : Prop :=
  r .x18 = 0x1111111111111111#64 ∧ r .x23 = 0xff0000#64 ∧ r .x26 = 0x4444444444444444#64 ∧
    r .x27 = 0x2222222222222222#64

/-- **The result's buffer**, the block `bO` at `pw bO`: `alignSize (16 · 2^n)` bytes, new at the call, ending by
`τ + D`, 8-aligned, inside the heap; its header at the slot (capacity and length `2^n`). -/
def Ob (X : Ctx) (bO : Hole) (M : MachineState) : Prop :=
  bO.size = X.D ∧ bO ∉ X.live ∧ bO.stop ≤ X.τ + X.D ∧ bO.addr % 8 = 0 ∧ X.env.alloc.bottom ≤ bO.addr ∧
    bO.addr + GenF.Layouts.E.byteSize * X.N ≤ X.env.alloc.top ∧
    M.getMem (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 X.N ∧
    M.getMem (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = pw bO ∧
    M.getMem (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 X.N

/-- **The ghost allocator** in memory with `lv` in use and the top at most `τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (lv : List Hole) (δ : Nat) : Prop :=
  ∃ h, AllocAt X.env.alloc M h lv ∧ h.list.hi ≤ X.τ + δ

/-- **What every cut inside a pass keeps**: the frame, the point, the prologue's words, the result's buffer holding
`xs`, the pass's `k` and point cursor at `0x40`, `0x48`, `k` below `n`. -/
def Pass (X : Ctx) (bO : Hole) (k : Nat) (xs : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Fix X bO M ∧ Ob X bO M ∧ Masks r ∧ k < X.n ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 k ∧ M.getMem (X.at_ 0x48) = X.regs .x11 + BitVec.ofNat 64 (16 * k) ∧
    EListAtH M (pw bO) (xs.map Model.limbs)

/-! ## The cuts -/

/-- **The pass head** (label 116), `k` passes done (`k < n`): the point cursor `pt + 16 k` in `s8`, `k` in `s9`, the
buffer `outAt pt k`, the blocks in use `bO :: live`. -/
def HdAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Fix X bO M ∧ Ob X bO M ∧ Masks r ∧ k < X.n ∧
    r .x24 = X.regs .x11 + BitVec.ofNat 64 (16 * k) ∧ r .x25 = BitVec.ofNat 64 k ∧
    EListAtH M (pw bO) ((outAt X.pt k).map Model.limbs) ∧ Hp X M (bO :: X.live) X.D

/-- **The table loop's head** (label 150), pass `k` (`256 ≤ 2^k`) after `j < 2^k` steps: the `Scaler` at `0x1a0` a
`Table` of `Scaled::new(point[k])` owning the fresh block `bT`, its capacity word copied to `0x168`; the table's
pointer and length in `s3`, `s4`; the low and high cursors `pw bO + 8 + 16 j`, `+ 16 (2^k + j)` in `s0`, `s5`, the
high end `pw bO + 8 + 32 · 2^k` in `s6`; the buffer `stepAt pt k j`, the blocks in use `bT :: bO :: live` (no top
bound: the free's `Canon.hi_le` gives `LtAt`'s from `Ob` and the entry's). -/
def TlAt (X : Ctx) (bO bT : Hole) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.pt k j) r M ∧ 8 ≤ k ∧ j < 2 ^ k ∧
    ScalerAtH M (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x1a0) ∧ r .x19 = M.getMem (X.at_ 0x1a8) ∧
    r .x20 = M.getMem (X.at_ 0x1b0) ∧
    r .x8 = pw bO + BitVec.ofNat 64 (8 + 16 * j) ∧ r .x21 = pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) ∧
    r .x22 = pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k) ∧
    bT ∉ bO :: X.live ∧ ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

/-- **The plain pass's spread** (label 180), pass `k` (`2^k < 256`), no step yet: `r`'s limbs in `s3`, `s4`;
`16 · 2^k` in `t1` and `a6`; the buffer `outAt pt k`, the blocks in use `bO :: live`. -/
def PlAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (outAt X.pt k) r M ∧ k < 8 ∧
    r .x19 = (Model.limbs (X.pt.getD k 0)).1 ∧ r .x20 = (Model.limbs (X.pt.getD k 0)).2 ∧
    r .x6 = BitVec.ofNat 64 (16 * 2 ^ k) ∧ r .x16 = BitVec.ofNat 64 (16 * 2 ^ k) ∧ Hp X M (bO :: X.live) X.D

/-- **The 24 pieces of `x`** for the inlined carry-less products, at their frame slots: each of `x`'s limbs and their
sum masked by the four class masks, then its bit reversal masked likewise. -/
def Pieces (X : Ctx) (M : MachineState) (x : E) : Prop :=
  M.getMem (X.at_ 0x118) = (Model.limbs x).1 &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x110) = (Model.limbs x).1 &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x100) = (Model.limbs x).1 &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xf8) = (Model.limbs x).1 &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xf0) = (Model.limbs x).1.reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xe8) = (Model.limbs x).1.reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xe0) = (Model.limbs x).1.reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xd8) = (Model.limbs x).1.reverse &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xd0) = (Model.limbs x).2 &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xc8) = (Model.limbs x).2 &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xc0) = (Model.limbs x).2 &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xb8) = (Model.limbs x).2 &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xb0) = (Model.limbs x).2.reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xa8) = (Model.limbs x).2.reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xa0) = (Model.limbs x).2.reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x98) = (Model.limbs x).2.reverse &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0x90) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x88) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x80) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x78) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0x70) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x60) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x58) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x50) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x8888888888888888#64

/-- **The plain loop's head** (label 357), pass `k` (`2^k < 256`) after `j < 2^k` steps: the pieces of `point[k]`,
the widened masks `0x0f0f…`, `0x3333…`, `0x5555…` at `0x158`, `0x108`, `0x160`, the high end
`pw bO + 8 + 32 · 2^k` at `0x68`; the low and high cursors in `a1`, `t1`; the masks `0xff00`, `0xff000000` in `s1`,
`s9`; the buffer `stepAt pt k j`, the blocks in use `bO :: live`. -/
def InAt (X : Ctx) (bO : Hole) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.pt k j) r M ∧ k < 8 ∧ j < 2 ^ k ∧ Pieces X M (X.pt.getD k 0) ∧
    M.getMem (X.at_ 0x158) = 0x0f0f0f0f0f0f0f0f#64 ∧ M.getMem (X.at_ 0x108) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x160) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x68) = pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k) ∧
    r .x11 = pw bO + BitVec.ofNat 64 (8 + 16 * j) ∧ r .x6 = pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) ∧
    r .x9 = 0xff00#64 ∧ r .x25 = 0xff000000#64 ∧ Hp X M (bO :: X.live) X.D

/-- **The pass latch** (label 110), pass `k` done: the buffer `outAt pt (k + 1)`, the blocks in use `bO :: live`. -/
def LtAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (outAt X.pt (k + 1)) r M ∧ Hp X M (bO :: X.live) X.D

/-- **The epilogue** (label 982): the result `Model.eqKernelRust pt` at the slot (`EVecAtH`) owning the fresh block
`bO`, the blocks in use `bO :: live`. -/
def RetAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧
    ∃ bO, bO ∉ X.live ∧ bO.stop ≤ X.τ + X.D ∧ Hp X M (bO :: X.live) X.D ∧
      EVecAtH M (X.regs .x10) ((Model.eqKernelRust X.pt).map Model.limbs) [bO]

end Rv64mc.ProofF.Multilinear.EqKernel
