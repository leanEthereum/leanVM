/-
  Rv64mcFaithful.ProofF.Keccak.Open.Cuts

  **The cut predicates of `keccak::open`** (`maps/keccak-open.md` section 5), at the program counters where the
  parts of `Open/Parts.lean` meet: the fill loop's head (label 65), `sumcheck`'s call (69), the loops' set-up (123),
  the segment loop's body (201), a lane's body (398), the inner loop's head (1188), a chunk's latch (1802), the `Ok`
  exit (1811) and the `Err` exit (1851). The executor's pc is twice the label. Each names the frame's words, the
  registers the next part reads, the ghost allocator with the blocks in use, the transcript's Model state and the row
  so far (`Model.openRow`'s prefix: whole segments, then whole lanes of the current segment, then positions of the
  current lane). The straight-line products between 398 and 1188 (the scale `S[seg] · T[idx]`, 790 instructions) and
  between 1188 and 1802 (one position, 614) are cut further by the parts' own lemmas (the map's O-E1 to O-E6 and O-F1
  to O-F5, at labels 540, 683, 808, 932, 1061 and 1320, 1458, 1581, 1703); their intermediate values (partial
  masked-product sums) are named there, where the executor's goals show them.

  `capture.py --cut open-*` (`contracts/k2_open.py`) checks the Python twin of each at every call on the fixtures.

  ## Main definitions

  * `Ctx`, `Wins`, `Fr`, `Al`, `HeapBuf`, `Kept`, `Masks`, `Hp`, `Tr0`, `WAt`, `rowSeg`, `rowLane`, `rowInner`, `pieces`
  * `FillAt`, `SumAt`, `LoopsAt`, `SegAt`, `LaneAt`, `InnerAt`, `LatchAt`, `OkAt`, `ErrAt`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Defs

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-- **One call of `open`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
transcript's state, the claim and its blocks, the value, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  t : Model.TState
  bs : List Hole
  c : KeccakClaim
  bsc : List Hole
  v : E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x770`. -/
def sp : Word := X.top + 0xfffffffffffff890#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

def sb : Nat := (shapeOf X.regs).slotBits
def pb : Nat := (X.regs .x12).toNat - 4
def first : Nat := (X.regs .x15).toNat
def count : Nat := (X.regs .x16).toNat
def a24 : Nat := alignSize (24 * X.sb)
/-- The segment kernel `eq_kernel(&point[pack_bits..])`. -/
def S : List E := Model.eqKernelRust (X.c.point.drop X.pb)
def W : List E := X.c.weights
/-- The number of lanes, `weights.chunks(64)`'s length. -/
def nl : Nat := (Model.chunksRust 64 X.W).length
/-- Lane `l`'s chunk. -/
def chunk (l : Nat) : List E := (Model.chunksRust 64 X.W).getD l []
/-- The entry's write set. -/
def Wr : Word → Prop := HeapW X.env X.live [] OpenOut X.regs X.m

end Ctx

/-! ## The row so far -/

/-- The scale of lane `l` of segment `seg`: `segments[seg] * slots[25 (first + seg) + l]`. -/
def scaleOf (S T : List E) (first seg l : Nat) : E := S.getD seg 0 * T.getD (25 * (first + seg) + l) 0

/-- `z` positions of a lane: `row[k] += scale * chunk[k]` for `k < z`. -/
def innerRow (sc : E) (ch row : List E) (z : Nat) : List E :=
  (List.range z).foldl (fun row k ↦ row.set k (row.getD k 0 + sc * ch.getD k 0)) row

/-- The row after segment `seg`'s lanes in `cls` (`chunks(64).enumerate()`'s pairs). -/
def lanesRow (S T : List E) (first seg : Nat) (row : List E) (cls : List (List E × Nat)) : List E :=
  cls.foldl (fun row cl ↦ innerRow (scaleOf S T first seg cl.2) cl.1 row (min 64 cl.1.length)) row

/-- The row after `seg` whole segments: `Model.openRow`'s prefix (`rowSeg … count = openRow …`, `rowSeg_eq`). -/
def rowSeg (S T W : List E) (first seg : Nat) : List E :=
  (List.range seg).foldl (fun row s ↦ lanesRow S T first s row (Model.chunksRust 64 W).zipIdx)
    (List.replicate 64 0)

/-- The row after `lane` whole lanes of segment `seg`. -/
def rowLane (S T W : List E) (first seg lane : Nat) : List E :=
  lanesRow S T first seg (rowSeg S T W first seg) ((Model.chunksRust 64 W).zipIdx.take lane)

/-- The row after `z` positions of lane `lane` of segment `seg`. -/
def rowInner (S T W : List E) (first seg lane z : Nat) : List E :=
  innerRow (scaleOf S T first seg lane) ((Model.chunksRust 64 W).getD lane []) (rowLane S T W first seg lane) z

theorem rowSeg_eq (S T W : List E) (first count : Nat) :
    rowSeg S T W first count = Model.openRow S T W first count := rfl

/-- **The 24 pieces of a factor `x`** for the inlined carry-less products: each limb's and their sum's four masked
classes (`x &&& classMask k`), then their bit reversals' (`x.reverse &&& classMask k`), in the frame's order from
the highest slot down. -/
def pieces (x : E) : List Word :=
  [(Model.limbs x).1, (Model.limbs x).2, (Model.limbs x).1 ^^^ (Model.limbs x).2].flatMap fun w ↦
    [w &&& 0x1111111111111111#64, w &&& 0x2222222222222222#64, w &&& 0x4444444444444444#64,
      w &&& 0x8888888888888888#64, w.reverse &&& 0x1111111111111111#64, w.reverse &&& 0x2222222222222222#64,
      w.reverse &&& 0x4444444444444444#64, w.reverse &&& 0x8888888888888888#64]

/-- **The pieces at a run of descending frame slots**: piece `j` at `hi - 8 j`. -/
def PiecesAt (X : Ctx) (M : MachineState) (hi : Nat) (x : E) : Prop :=
  ∀ j < 24, M.getMem (X.at_ (hi - 8 * j)) = (pieces x).getD j 0#64

/-! ## The frame -/

/-- **The windows of the regions every part loads through**, constant over the call: the result slot and the
transcript on the caller's stack, the claim's header readable. -/
def Wins (X : Ctx) : Prop :=
  X.top.toNat ≤ (X.regs .x10).toNat ∧ (X.regs .x10).toNat + GenF.Layouts.ResultLayerOut.byteSize ≤ 0xc0000000 ∧
    X.top.toNat ≤ (X.regs .x11).toNat ∧ (X.regs .x11).toNat + GenF.Layouts.Transcript.byteSize ≤ 0xc0000000 ∧
    ReadOk X.env X.top (X.regs .x14) GenF.Layouts.KeccakClaim.byteSize

/-- **The frame** after the prologue: `sp`, the thirteen saved registers, the result's address, `first`, `count`;
the memory outside the entry's write set kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x768) = X.regs .x1 ∧ M.getMem (X.at_ 0x760) = X.regs .x8 ∧
    M.getMem (X.at_ 0x758) = X.regs .x9 ∧ M.getMem (X.at_ 0x750) = X.regs .x18 ∧
    M.getMem (X.at_ 0x748) = X.regs .x19 ∧ M.getMem (X.at_ 0x740) = X.regs .x20 ∧
    M.getMem (X.at_ 0x738) = X.regs .x21 ∧ M.getMem (X.at_ 0x730) = X.regs .x22 ∧
    M.getMem (X.at_ 0x728) = X.regs .x23 ∧ M.getMem (X.at_ 0x720) = X.regs .x24 ∧
    M.getMem (X.at_ 0x718) = X.regs .x25 ∧ M.getMem (X.at_ 0x710) = X.regs .x26 ∧
    M.getMem (X.at_ 0x708) = X.regs .x27 ∧
    M.getMem (X.at_ 0x30) = X.regs .x10 ∧ M.getMem (X.at_ 0x78) = X.regs .x15 ∧
    M.getMem (X.at_ 0x80) = X.regs .x16 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code ∧ Wins X

/-- The allocator's static and its `HoleList` in the frame (labels 49, 61 on). -/
def Al (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x38) = 0xa0002008#64 ∧ M.getMem (X.at_ 0x40) = 0xa0002010#64

/-- Before the loops: the value's limbs, the claim, `log_steps` and the transcript kept in `s4 .. s8`. -/
def Kept (X : Ctx) (r : Reg → Word) : Prop :=
  r .x20 = X.regs .x28 ∧ r .x21 = X.regs .x17 ∧ r .x22 = X.regs .x14 ∧ r .x23 = X.regs .x12 ∧
    r .x24 = X.regs .x11

/-- **The ghost allocator** in memory with `lv` in use and the top at most `τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (lv : List Hole) (δ : Nat) : Prop :=
  ∃ h, AllocAt X.env.alloc M h lv ∧ h.list.hi ≤ X.τ + δ

/-- The equalities' block `eqb` at `x27`, fresh, with the blocks in use `eqb :: live`, apart from the transcript and
its `Proof`, its `24 slotBits` bytes inside the heap (the fill's stores and `sumcheck`'s loads). -/
def EqB (X : Ctx) (r : Reg → Word) (M : MachineState) (eqb : Hole) : Prop :=
  eqb.addr = (r .x27).toNat ∧ eqb.size = X.a24 ∧ eqb ∉ X.live ∧ Hp X M (eqb :: X.live) X.a24 ∧
    ApartB (X.regs .x11) GenF.Layouts.Transcript.byteSize eqb ∧
    ApartB (proofAddr X.m (X.regs .x11)) GenF.Layouts.Proof.byteSize eqb ∧
    r .x26 = BitVec.ofNat 64 X.sb ∧ r .x25 = BitVec.ofNat 64 (24 * X.sb) ∧
    X.env.alloc.bottom ≤ (r .x27).toNat ∧ (r .x27).toNat + 24 * X.sb ≤ X.env.alloc.top

/-- The masks the loops keep in the frame (labels 183 to 191) and the four class masks in registers. -/
def Masks (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x298) = 0xff00#64 ∧ M.getMem (X.at_ 0x2a0) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0x2a8) = 0xff000000#64 ∧ M.getMem (X.at_ 0x2b0) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x2b8) = 0x5555555555555555#64 ∧ M.getMem (X.at_ 0x2c0) = 0x8888888888888888#64 ∧
    M.getMem (X.at_ 0x2c8) = 0x4444444444444444#64 ∧ M.getMem (X.at_ 0x2d0) = 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0x180) = 0x2222222222222222#64 ∧
    r .x7 = 0x8888888888888888#64 ∧ r .x23 = 0x4444444444444444#64 ∧ r .x24 = 0x2222222222222222#64 ∧
    r .x25 = 0x1111111111111111#64

/-! ## Before `sumcheck` -/

/-- **The transcript before `sumcheck`**: at the entry's state, owning the entry's proof blocks `X.bs` (T's explicit
form), its proof where it was. -/
def Tr0 (X : Ctx) (M : MachineState) : Prop :=
  TranscriptAtH X.env M (X.regs .x11) X.t X.bs ∧
    proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)

/-- **The fill loop's head** (label 65), `k` tags written: `x10` at tag `k`, `x11` at the last, `k + 1 < slotBits`
(the loop stores tag `k`, then exits where it reached the last, which label 68 stores). -/
def FillAt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ Kept X r ∧ r .x8 = 0xa0002008#64 ∧ Tr0 X M ∧
    (∃ eqb, EqB X r M eqb) ∧ k + 1 < X.sb ∧ r .x10 = r .x27 + BitVec.ofNat 64 (24 * k) ∧
    r .x11 = r .x27 + BitVec.ofNat 64 (24 * (X.sb - 1)) ∧
    ∀ j < k, M.getMem (r .x27 + BitVec.ofNat 64 (24 * j)) = 0#64

/-- **`sumcheck`'s set-up** (label 69): the equalities `vec![None; slotBits]` at `x27`. -/
def SumAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ Kept X r ∧ Tr0 X M ∧ (∃ eqb, EqB X r M eqb) ∧
    OptionsAtH M (r .x27) (List.replicate X.sb none) ∧ KeccakClaimAtH M (X.regs .x14) X.c X.bsc

/-- **`sumcheck` failed** (label 1851): its `Err` in the frame (the niche at `0x2f0`), the error's words in `x10`,
`x9`, `x8`, the equalities still to free. -/
def ErrAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ (∃ eqb, EqB X r M eqb) ∧
    (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = none ∧
    ¬ openFail X.t X.v X.regs ∧ r .x10 = BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag

/-! ## After `sumcheck`: `slot`, `v'`, `t'` its result -/

/-- **A kernel's buffer** of `n` `E`s at `p`: 8-aligned, inside the heap (a block in use). -/
def HeapBuf (X : Ctx) (_M : MachineState) (p : Word) (n : Nat) : Prop :=
  X.env.alloc.bottom ≤ p.toNat ∧ p.toNat + 16 * n ≤ X.env.alloc.top ∧ p.toNat % 8 = 0

/-- What every cut after `sumcheck` keeps: the slot's `Vec` (`bS`) at `0x18`, the value's limbs at `0x10`, `0x8`,
the two kernels (`bSeg`, `bT`) at `0x2d8` and `0x6f0`, the blocks in use, the transcript at `t'`. -/
def Mid (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (M : MachineState)
    (bS bSeg bT : List Hole) : Prop :=
  (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t') ∧
    EVecAtH M (X.at_ 0x18) (slot.map Model.limbs) bS ∧
    M.getMem (X.at_ 0x10) = (Model.limbs v').1 ∧ M.getMem (X.at_ 0x8) = (Model.limbs v').2 ∧
    EVecAtH M (X.at_ 0x2d8) (X.S.map Model.limbs) bSeg ∧
    EVecAtH M (X.at_ 0x6f0) ((Model.eqKernelRust slot).map Model.limbs) bT ∧
    (∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb) ∧ (∀ b ∈ bSeg ++ bT, b ∉ X.live) ∧
    Hp X M (bT ++ bSeg ++ bS ++ X.live) (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb) + ekD X.sb) ∧
    TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧
    proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11) ∧
    HeapBuf X M (M.getMem (X.at_ 0x2e0)) X.S.length ∧ HeapBuf X M (M.getMem (X.at_ 0x6f8)) (2 ^ slot.length)

/-- **The loops' set-up** (label 123): `Mid`, the row zero. -/
def LoopsAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ r .x22 = X.regs .x14 ∧ KeccakClaimAtH M (X.regs .x14) X.c X.bsc ∧
    (∃ bS bSeg bT, Mid X slot v' t' M bS bSeg bT) ∧
    EListAtH M (X.at_ 0x2f0) ((List.replicate 64 (0 : E)).map Model.limbs)

/-- The loops' cursors in the frame (labels 130 to 165): the kernels' pointers and lengths, the weights' pointer, the
first chunk's length, end and what is left after it. -/
def Hd (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x58) = M.getMem (X.at_ 0x2e0) ∧ M.getMem (X.at_ 0x68) = M.getMem (X.at_ 0x2e8) ∧
    M.getMem (X.at_ 0x98) = M.getMem (X.at_ 0x6f8) ∧ M.getMem (X.at_ 0xa0) = M.getMem (X.at_ 0x700) ∧
    M.getMem (X.at_ 0x70) = M.getMem (X.regs .x14 + 0x38#64) ∧
    M.getMem (X.at_ 0x60) = BitVec.ofNat 64 (min 64 X.W.length) ∧
    M.getMem (X.at_ 0x48) = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * min 64 X.W.length) ∧
    M.getMem (X.at_ 0x50) = BitVec.ofNat 64 (X.W.length - min 64 X.W.length)

/-- **The weights the loops read**, at their pointer in `0x70`: holding `W`, 8-aligned, inside the heap (the
weights' buffer is a block in use), so that no store into the frame reaches them. -/
def WAt (X : Ctx) (M : MachineState) : Prop :=
  let P := M.getMem (X.at_ 0x70)
  EListAtH M P (X.W.map Model.limbs) ∧ X.env.alloc.bottom ≤ P.toNat ∧ P.toNat + 16 * X.W.length ≤ X.env.alloc.top ∧
    P.toNat % 8 = 0

/-- What every loop cut keeps: `Mid`, `Hd`, `WAt`, `Masks` and the saved frame. -/
def Loop (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ Hd X M ∧ WAt X M ∧ Masks X r M ∧ (∃ bS bSeg bT, Mid X slot v' t' M bS bSeg bT) ∧
    X.W ≠ []

/-- **A segment's body** (label 201): segment `seg < count` in `x12`, the row after `seg` segments; the remaining
`Masks` registers `x5`, `x6`, `x17`. -/
def SegAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (seg : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Loop X slot v' t' r M ∧ seg < X.count ∧ r .x12 = BitVec.ofNat 64 seg ∧
    r .x5 = 0x3333333333333333#64 ∧ r .x6 = 0x5555555555555555#64 ∧ r .x17 = 0x0f0f0f0f0f0f0f0f#64 ∧
    EListAtH M (X.at_ 0x2f0) ((rowSeg X.S (Model.eqKernelRust slot) X.W X.first seg).map Model.limbs)

/-- **A lane's body** (label 398): lane `lane` of segment `seg`; `0x88` holds `seg + 1`, `0x90` the segment's slot
base `25 (first + seg)`, `0xa8 .. 0x160` the segment weight's pieces; `x13` the slot index, `x12 = lane + 1`, `x6`,
`x14`, `x15` the chunk's pointer, length and end, `x11` the weights after it; the row after `lane` lanes. -/
def LaneAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (seg lane : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Loop X slot v' t' r M ∧ seg < X.count ∧ lane < X.nl ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 (seg + 1) ∧
    M.getMem (X.at_ 0x90) = BitVec.ofNat 64 (25 * (X.first + seg)) ∧ PiecesAt X M 0x160 (X.S.getD seg 0) ∧
    r .x13 = BitVec.ofNat 64 (25 * (X.first + seg) + lane) ∧ r .x12 = BitVec.ofNat 64 (lane + 1) ∧
    r .x6 = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane) ∧
    r .x14 = BitVec.ofNat 64 (X.chunk lane).length ∧
    r .x15 = r .x6 + BitVec.ofNat 64 (16 * (X.chunk lane).length) ∧
    r .x11 = BitVec.ofNat 64 (X.W.length - 64 * lane - (X.chunk lane).length) ∧
    EListAtH M (X.at_ 0x2f0) ((rowLane X.S (Model.eqKernelRust slot) X.W X.first seg lane).map Model.limbs)

/-- **The inner loop's head** (label 1188): position `z` of lane `lane`; `0x168`, `0x170`, `0x178` the lane
cursor (this chunk's end, `lane + 1`, the weights left), `0x188` the chunk's end plus 8, `0x190 .. 0x248` the scale's
pieces; `x13` the row cursor `sp + 0x2f8 + 16 z`, `x11` the weight cursor (8 past weight `z`); the row after `z`
positions. -/
def InnerAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (seg lane z : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Loop X slot v' t' r M ∧ seg < X.count ∧ lane < X.nl ∧ z < (X.chunk lane).length ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 (seg + 1) ∧
    M.getMem (X.at_ 0x90) = BitVec.ofNat 64 (25 * (X.first + seg)) ∧ PiecesAt X M 0x160 (X.S.getD seg 0) ∧
    M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * (X.chunk lane).length) ∧
    M.getMem (X.at_ 0x170) = BitVec.ofNat 64 (lane + 1) ∧
    M.getMem (X.at_ 0x178) = BitVec.ofNat 64 (X.W.length - 64 * lane - (X.chunk lane).length) ∧
    M.getMem (X.at_ 0x188) =
      M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * (X.chunk lane).length + 8) ∧
    PiecesAt X M 0x248 (scaleOf X.S (Model.eqKernelRust slot) X.first seg lane) ∧
    r .x13 = X.at_ (0x2f8 + 16 * z) ∧
    r .x11 = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * z + 8) ∧
    EListAtH M (X.at_ 0x2f0) ((rowInner X.S (Model.eqKernelRust slot) X.W X.first seg lane z).map Model.limbs)

/-- **A chunk's latch** (label 1802): lane `lane` of segment `seg` done; the lane cursor in the frame; the row after
`lane + 1` lanes. -/
def LatchAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (seg lane : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Loop X slot v' t' r M ∧ seg < X.count ∧ lane < X.nl ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 (seg + 1) ∧
    M.getMem (X.at_ 0x90) = BitVec.ofNat 64 (25 * (X.first + seg)) ∧ PiecesAt X M 0x160 (X.S.getD seg 0) ∧
    M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (1024 * lane + 16 * (X.chunk lane).length) ∧
    M.getMem (X.at_ 0x170) = BitVec.ofNat 64 (lane + 1) ∧
    M.getMem (X.at_ 0x178) = BitVec.ofNat 64 (X.W.length - 64 * lane - (X.chunk lane).length) ∧
    EListAtH M (X.at_ 0x2f0) ((rowLane X.S (Model.eqKernelRust slot) X.W X.first seg (lane + 1)).map Model.limbs)

/-- **The `Ok` exit** (label 1811): the row `Model.openRow … first count`. -/
def OkAt (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ (∃ bS bSeg bT, Mid X slot v' t' M bS bSeg bT) ∧
    EListAtH M (X.at_ 0x2f0) ((Model.openRow X.S (Model.eqKernelRust slot) X.W X.first X.count).map Model.limbs)

end Rv64mc.ProofF.Keccak.Open
