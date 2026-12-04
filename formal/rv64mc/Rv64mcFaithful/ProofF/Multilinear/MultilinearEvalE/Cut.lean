/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Cut

  **The cut predicates of `multilinear_eval::<E>(mle, point)`** (`GenF.Verifier.Multilinear.MultilinearEvalE`, 1,009
  instructions, `campaign/faithful/maps/multilinear_eval_e.md`), at the program counters where the parts of
  `MultilinearEvalE/Parts.lean` meet: the pass head (label 111, `HdAt k`), the table loop's head (138, `TlAt k i`),
  the plain pass's spread (161, `PlAt k`), the plain loop's head (333, `InAt k i`), the pass latch (105, `LtAt k`),
  the result's read (967, `FnAt`) and the epilogue (980, `RetAt`). A label `k` is at template pc `2 k`.

  The frame is `0x260` bytes below the entry's `sp` (`Ctx.sp`): thirteen saves at `sp + 0x1f8 .. 0x258`, the
  prologue's words at `sp + 0x0 .. 0x38` and `0x190 .. 0x1d0` (`Fix`: the copy's pointer, its size, the slot, the
  copy's pointer plus `16` and `8`, the allocator's static and its hole list, the point's end, and the inlined
  product's masks), the pass's length, point cursor, `Scaler` tag and half length at `sp + 0x40 .. 0x58`, the `Scaler`
  at `sp + 0x1e0` (`Scaler::new`'s slot), the loop's doubled index at `sp + 0x1d8`, and in a plain pass the 24 masked
  pieces of `r` and its bit reversals (`Pieces`) and the loop's bounds at `0x120`, `0x128`. The copy `cur` is the
  block `bO` at `pw bO`, fresh, of `16 · |mle|` bytes (`Ob`); a pass's `Scaled` table, when its half length reaches
  `256`, is the block `bT`, fresh, freed at the pass's end. Every cut but the epilogue lies past the size check, so
  `n < 64` and `|mle| = 2^n` (`Sz`).

  The Model's states: `curAt mle pt k`, the copy after `k` passes (`mlePass` over the point's first `k`
  coordinates), of length `2^(n - k)`, and `stepAt mle pt k i`, pass `k` after `i` steps (`mleStep`). The memory
  holds `curAt` as the copy's first `2^(n - k)` elements; the rest is stale and stated nowhere.

  `capture_f5mle.py --cut mle-*` (`contracts/f5mle.py`) checks the Python twin of each at every call on the fixtures,
  `wf5_mle.py` on constructed states with adversarial placements.

  ## Main definitions

  * `Ctx`, `Fx`, `pw`, `curAt`, `stepAt`, `Fr`, `In`, `Sz`, `Fix`, `Ob`, `Hp`, `Pass`, `Pieces`
  * `HdAt`, `TlAt`, `PlAt`, `InAt`, `LtAt`, `FnAt`, `RetAt`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Defs
import Rv64mcFaithful.ProofF.Field.ScaledMul.Defs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.MultilinearEvalE

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerNewC ScalerAtH)
open Rv64mc.ProofF.Field.ScaledMul (ScaledMulC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

/-- **One call of `multilinear_eval::<E>`**: the entry's registers and memory, its stack top, and the contract's
ghosts (the table, the point, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  mle : List E
  pt : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x260`. -/
def sp : Word := X.top + 0xfffffffffffffda0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The number of coordinates. -/
def n : Nat := X.pt.length

/-- The table's length. -/
def t : Nat := X.mle.length

/-- The copy's block size. -/
def D : Nat := alignSize (GenF.Layouts.E.byteSize * X.t)

/-- The entry's write set. -/
def Wr : Word → Prop := HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize) X.regs X.m

end Ctx

/-- **The program and its callees**: the template at `i`, its links, the image's allocator, the callees' contracts
(`Scaler::new` at need `nN`, `Scaled::mul` at `nM`), the class mask `0x8888…` in the static data (label 64 loads
it), and room for the frame and every callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (nN nM : Nat) (top : Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hA : AffSpecT env p L.allocateFirstFit.idx
  hN : ScalerNewC env p L.new.idx nN
  hM : ScaledMulC env p L.mul.idx nM
  hD : DeallocSpecTC env p L.deallocate.idx 80
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hH : HaltH env p L.halt.idx
  hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  roomN : env.stackLimit.toNat + 0x260 + nN ≤ top.toNat
  roomM : env.stackLimit.toNat + 0x260 + nM ≤ top.toNat
  roomD : env.stackLimit.toNat + 0x260 + 80 ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The `Scaled` table's block size. -/
def tabT : Nat := alignSize (GenF.Layouts.E.byteSize * 1408)

/-! ## The Model's states -/

/-- A block's address as a word. -/
def pw (b : Hole) : Word := BitVec.ofNat 64 b.addr

/-- **The copy after `k` passes**: `mlePass` over the point's first `k` coordinates. -/
def curAt (mle pt : List E) (k : Nat) : List E := (pt.take k).foldl Model.mlePass mle

/-- **Pass `k` after `i` steps**: `mleStep` with `Scaler::new(point[k], len / 2)` over `0 .. i`. -/
def stepAt (mle pt : List E) (k i : Nat) : List E :=
  (List.range i).foldl (Model.mleStep (Model.Scaler.new (pt.getD k 0) ((curAt mle pt k).length / 2)))
    (curAt mle pt k)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x258) = X.regs .x1 ∧ M.getMem (X.at_ 0x250) = X.regs .x8 ∧
    M.getMem (X.at_ 0x248) = X.regs .x9 ∧ M.getMem (X.at_ 0x240) = X.regs .x18 ∧
    M.getMem (X.at_ 0x238) = X.regs .x19 ∧ M.getMem (X.at_ 0x230) = X.regs .x20 ∧
    M.getMem (X.at_ 0x228) = X.regs .x21 ∧ M.getMem (X.at_ 0x220) = X.regs .x22 ∧
    M.getMem (X.at_ 0x218) = X.regs .x23 ∧ M.getMem (X.at_ 0x210) = X.regs .x24 ∧
    M.getMem (X.at_ 0x208) = X.regs .x25 ∧ M.getMem (X.at_ 0x200) = X.regs .x26 ∧
    M.getMem (X.at_ 0x1f8) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The table and the point**, restated at every cut (the post restates both). -/
def In (X : Ctx) (M : MachineState) : Prop :=
  ESliceH X.env (X.regs .x2) (X.regs .x11) (X.regs .x12) X.mle M ∧
    ESliceH X.env (X.regs .x2) (X.regs .x13) (X.regs .x14) X.pt M

/-- **The sizes the check accepts**: fewer than `64` coordinates, `2^n` entries. -/
def Sz (X : Ctx) : Prop := X.n < 64 ∧ X.t = 2 ^ X.n

/-- **The prologue's words** (labels 32 to 103): the copy's pointer, its byte size `16 · 2^n`, the slot, the copy's
pointer plus `16` and `8`, the allocator's static `A` and its hole list `A + 8`, the point's end, and the inlined
product's masks `0x3333…`, `0xff00`, `0x1111…`, `0x2222…`, `0x4444…`, `0x5555…`, `0x0f0f…`, `0xff000000`,
`0x8888…`. -/
def Fix (X : Ctx) (bO : Hole) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x0) = pw bO ∧ M.getMem (X.at_ 0x8) = BitVec.ofNat 64 (16 * X.t) ∧
    M.getMem (X.at_ 0x10) = X.regs .x10 ∧ M.getMem (X.at_ 0x18) = pw bO + 16#64 ∧
    M.getMem (X.at_ 0x20) = pw bO + 8#64 ∧ M.getMem (X.at_ 0x28) = 0xa0002008#64 ∧
    M.getMem (X.at_ 0x30) = 0xa0002010#64 ∧ M.getMem (X.at_ 0x38) = X.regs .x13 + BitVec.ofNat 64 (16 * X.n) ∧
    M.getMem (X.at_ 0x190) = 0x3333333333333333#64 ∧ M.getMem (X.at_ 0x198) = 0xff00#64 ∧
    M.getMem (X.at_ 0x1a0) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0x1a8) = 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x1b0) = 0x4444444444444444#64 ∧ M.getMem (X.at_ 0x1b8) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x1c0) = 0x0f0f0f0f0f0f0f0f#64 ∧ M.getMem (X.at_ 0x1c8) = 0xff000000#64 ∧
    M.getMem (X.at_ 0x1d0) = 0x8888888888888888#64

/-- **The copy's block** `bO` at `pw bO`: `alignSize (16 · 2^n)` bytes, new at the call, ending by `τ + D`,
8-aligned, its `16 · 2^n` bytes inside the heap. -/
def Ob (X : Ctx) (bO : Hole) : Prop :=
  bO.size = X.D ∧ bO ∉ X.live ∧ bO.stop ≤ X.τ + X.D ∧ bO.addr % 8 = 0 ∧ X.env.alloc.bottom ≤ bO.addr ∧
    bO.addr + GenF.Layouts.E.byteSize * X.t ≤ X.env.alloc.top

/-- **The ghost allocator** in memory with `lv` in use and the top at most `τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (lv : List Hole) (δ : Nat) : Prop :=
  ∃ h, AllocAt X.env.alloc M h lv ∧ h.list.hi ≤ X.τ + δ

/-- **What every cut inside a pass keeps**: the frame, the slices, the sizes, the prologue's words, the copy's block
holding `xs`, the pass's length `2^(n - k)`, point cursor and half length at `0x40`, `0x48`, `0x58`, `k` below
`n`. -/
def Pass (X : Ctx) (bO : Hole) (k : Nat) (xs : List E) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Sz X ∧ Fix X bO M ∧ Ob X bO ∧ k < X.n ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    M.getMem (X.at_ 0x48) = X.regs .x13 + BitVec.ofNat 64 (16 * k) ∧
    M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (2 ^ (X.n - k - 1)) ∧ EListAtH M (pw bO) (xs.map Model.limbs)

/-! ## The cuts -/

/-- **The pass head** (label 111), `k` passes done (`k < n`): the point cursor `pt + 16 k` in `s4`, the length
`2^(n - k)` in `s8`, the copy `curAt mle pt k`, the blocks in use `bO :: live`. -/
def HdAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Sz X ∧ Fix X bO M ∧ Ob X bO ∧ k < X.n ∧
    r .x20 = X.regs .x13 + BitVec.ofNat 64 (16 * k) ∧ r .x24 = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    EListAtH M (pw bO) ((curAt X.mle X.pt k).map Model.limbs) ∧ Hp X M (bO :: X.live) X.D

/-- **The table loop's head** (label 138), pass `k` (half length `2^(n - k - 1)` at least `256`) after `i` steps
(`i` below it): the `Scaler` at `0x1e0` a `Table` of `Scaled::new(point[k])` owning the fresh block `bT`, its
capacity word copied to `0x50`; the table's pointer and length in `s2`, `s9`; the loop's bound `2 · half` in `s3`, the
length in `s4`, the doubled index `2 i` at `0x1d8`; the store and load cursors `pw bO + 8 + 16 i`,
`pw bO + 16 + 32 i` in `s8`, `s10`; the copy `stepAt mle pt k i`, the blocks in use `bT :: bO :: live` (no top
bound: the free's `Canon.hi_le` gives `LtAt`'s from `Ob` and the entry's). -/
def TlAt (X : Ctx) (bO bT : Hole) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.mle X.pt k i) r M ∧ 256 ≤ 2 ^ (X.n - k - 1) ∧ i < 2 ^ (X.n - k - 1) ∧
    ScalerAtH M (X.at_ 0x1e0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
    M.getMem (X.at_ 0x50) = M.getMem (X.at_ 0x1e0) ∧ r .x18 = M.getMem (X.at_ 0x1e8) ∧
    r .x25 = M.getMem (X.at_ 0x1f0) ∧
    r .x19 = BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) ∧ r .x20 = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (2 * i) ∧
    r .x24 = pw bO + BitVec.ofNat 64 (8 + 16 * i) ∧ r .x26 = pw bO + BitVec.ofNat 64 (16 + 32 * i) ∧
    bT ∉ bO :: X.live ∧ ∃ h, AllocAt X.env.alloc M h (bT :: bO :: X.live)

/-- **The plain pass's spread** (label 161), pass `k` (half length below `256`), no step yet: the `Scaler`'s tag
`Plain` at `0x50`; `r`'s limbs in `s2`, `s9`; `2 · half` in `s3`, the length in `s4`; the copy `curAt mle pt k`, the
blocks in use `bO :: live`. -/
def PlAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (curAt X.mle X.pt k) r M ∧ 2 ^ (X.n - k - 1) < 256 ∧
    M.getMem (X.at_ 0x50) = BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.tag ∧
    r .x18 = (Model.limbs (X.pt.getD k 0)).1 ∧ r .x25 = (Model.limbs (X.pt.getD k 0)).2 ∧
    r .x19 = BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) ∧ r .x20 = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    Hp X M (bO :: X.live) X.D

/-- **The 24 pieces of `x`** for the inlined carry-less products, at their frame slots: each of `x`'s limbs and their
sum masked by the four class masks, then its bit reversal masked likewise. -/
def Pieces (X : Ctx) (M : MachineState) (x : E) : Prop :=
  M.getMem (X.at_ 0x118) = (Model.limbs x).1 &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x110) = (Model.limbs x).1 &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x108) = (Model.limbs x).1 &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x100) = (Model.limbs x).1 &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xf8) = (Model.limbs x).1.reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xf0) = (Model.limbs x).1.reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xe8) = (Model.limbs x).1.reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xe0) = (Model.limbs x).1.reverse &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xd8) = (Model.limbs x).2 &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xd0) = (Model.limbs x).2 &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xc8) = (Model.limbs x).2 &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xc0) = (Model.limbs x).2 &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0xb8) = (Model.limbs x).2.reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xb0) = (Model.limbs x).2.reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0xa8) = (Model.limbs x).2.reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xa0) = (Model.limbs x).2.reverse &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0x98) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x90) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x88) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x80) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0x78) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x70) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x68) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x60) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x8888888888888888#64

/-- **The plain loop's head** (label 333), pass `k` (half length below `256`) after `i` steps (`i` below it): the
tag `Plain` at `0x50`, the pieces of `point[k]`, the length and `2 · half` at `0x120`, `0x128`, the length in `s4`,
the doubled index `2 i` at `0x1d8`; the load and store cursors `pw bO + 16 + 32 i`, `pw bO + 8 + 16 i` in `a1`, `a2`;
the copy `stepAt mle pt k i`, the blocks in use `bO :: live`. -/
def InAt (X : Ctx) (bO : Hole) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Pass X bO k (stepAt X.mle X.pt k i) r M ∧ 2 ^ (X.n - k - 1) < 256 ∧ i < 2 ^ (X.n - k - 1) ∧
    M.getMem (X.at_ 0x50) = BitVec.ofNat 64 GenF.Layouts.Scaler.Plain.tag ∧ Pieces X M (X.pt.getD k 0) ∧
    M.getMem (X.at_ 0x120) = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    M.getMem (X.at_ 0x128) = BitVec.ofNat 64 (2 * 2 ^ (X.n - k - 1)) ∧ r .x20 = BitVec.ofNat 64 (2 ^ (X.n - k)) ∧
    M.getMem (X.at_ 0x1d8) = BitVec.ofNat 64 (2 * i) ∧
    r .x11 = pw bO + BitVec.ofNat 64 (16 + 32 * i) ∧ r .x12 = pw bO + BitVec.ofNat 64 (8 + 16 * i) ∧
    Hp X M (bO :: X.live) X.D

/-- **The pass latch** (label 105), pass `k` done: the point cursor at `0x48`, the next length at `0x58`, the copy
`curAt mle pt (k + 1)`, the blocks in use `bO :: live`. -/
def LtAt (X : Ctx) (bO : Hole) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Sz X ∧ Fix X bO M ∧ Ob X bO ∧ k < X.n ∧
    M.getMem (X.at_ 0x48) = X.regs .x13 + BitVec.ofNat 64 (16 * k) ∧
    M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (2 ^ (X.n - k - 1)) ∧
    EListAtH M (pw bO) ((curAt X.mle X.pt (k + 1)).map Model.limbs) ∧ Hp X M (bO :: X.live) X.D

/-- **The result's read** (label 967), every pass done (from the latch, or from the entry when `n = 0`): the
allocator's static `A` in `s0`, the slot in `s1`, the copy's pointer in `a1` and its byte size in `s2`, the hole list
`A + 8` at `0x30`; the copy `curAt mle pt n` (one element), the blocks in use `bO :: live` (no top bound: the free
and `RetAt` read none). -/
def FnAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ Sz X ∧
    ∃ bO, Ob X bO ∧ (∃ h, AllocAt X.env.alloc M h (bO :: X.live)) ∧ r .x8 = 0xa0002008#64 ∧
      r .x9 = X.regs .x10 ∧ r .x11 = pw bO ∧
      r .x18 = BitVec.ofNat 64 (16 * X.t) ∧ M.getMem (X.at_ 0x30) = 0xa0002010#64 ∧
      EListAtH M (pw bO) ((curAt X.mle X.pt X.n).map Model.limbs)

/-- **The epilogue** (label 980): the result `Model.multilinearEvalRust mle pt` at the slot (`ResultEAtH`), an
`Err`'s payload naming a `VerifierError` variant (`ErrWordOk`), the blocks in use the entry's. -/
def RetAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ In X M ∧ ResultEAtH M (X.regs .x10) (Model.multilinearEvalRust X.mle X.pt) ∧
    (Model.multilinearEvalRust X.mle X.pt = none →
      ErrWordOk M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0)) ∧
    ∃ h, AllocAt X.env.alloc M h X.live

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
