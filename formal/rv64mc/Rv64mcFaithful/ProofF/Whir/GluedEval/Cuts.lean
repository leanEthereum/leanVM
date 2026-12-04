/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Cuts

  **The cut predicates of `GluedWeight::evaluate`** (`induced_weight` inlined; the map
  `campaign/faithful/maps/glued_evaluate.md`, section 5), at the program counters where its parts (`Parts.lean`) meet:
  the entry G0 (label 0), the inverses' loop head G2 (59), the subspace built G3 (83), a query's body G4 (158), the
  inner loop's head G5 (190) and its nine straight-line cuts I1 to I9 (318, 438, 575, 721, 840, 977, 1088, 1221,
  1340), a query's `what` freed G7 (1437) and the next query G8 (148), the queries done GE (1450) and the result
  stored GX (1479). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the ghost allocator with the function's own blocks and the top's bound `τ + δ` (`qδ`: `subspace_roots`' peak,
  the inverses' buffer, one `Subspace::at` buffer per query begun, `gluedP`'s terms), and the Model's values so far:
  the queries' sum `tot`, the query's product `prodJ`. Inside the inner loop's body the cuts name every live word as a
  term over the iteration's words (`It`: the point's coordinate `c0`, `c1`, `what`'s value `w`, the product `p0`,
  `p1`) in the vocabulary of `clmul_low` (`cls`, `tm`, `zp`, `zq`, `zm`), `reverse_bits` (`bswap`, `sw4`, `sw2`, the
  last swap's halves `shr1`, `shl1`) and `reduce` (`hiv`, `vv`), the operands of the five carry-less products being
  `(c0, k)`, `(c1, k)` (`k = w + 1`, `mulKE`'s two `base_mul`s) and Karatsuba's `(p0, f0)`, `(p1, f1)`, `(p0 + p1, f0
  + f1)` (`f = 1 + mulKE c k`).

  `fuzz_ge.py` (`contracts/gluedeval_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `Fr`, `Wt`, `Mks`, `Mk`, `Sl`, `Hp`, `PF`, `QF0`, `QF`, `IF`, `InvAt`, `qδ`
  * `stepF`, `qTerm`, `tot`, `whatK`, `prodJ`, `It`, `itOf`
  * `cls`, `tm`, `zp`, `zq`, `zm`, `sw4`, `sw2`, `shr1`, `shl1`, `hiv`, `vv`
  * `G0At`, `G2At`, `G3At`, `G4At`, `G5At`, `I1At` to `I9At`, `G7At`, `G8At`, `GEAt`, `GXAt`
-/

import Rv64mcFaithful.ProofF.Whir.Callees
import Rv64mcFaithful.ProofF.Whir.Repr
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `GluedWeight::evaluate`**: the entry's registers and memory and the contract's ghosts (the weight
and its blocks, the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  g : Model.GluedWeightRust
  gb : List Hole
  x : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x1c0`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- What the call may write (`GluedEvalC`'s `HeapW`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **One coordinate's step** of a query's product (`inducedWeightRust`'s inner fold, verbatim). -/
def stepF (product : E) (cv : E × K) : E := product * (1 + Model.mulKE cv.1 (1 + cv.2))

/-- **A query's term**: its weight times the product over the point zipped with `s.at(query)`. -/
def qTerm (s : Model.SubspaceRust) (x : List E) (wq : E × BitVec 64) : E :=
  (x.zip (s.at (BF64.ofBitVec wq.2))).foldl stepF wq.1

/-- **The sum of the first `k` queries' terms** (`inducedWeightRust`'s outer fold). -/
def tot (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k : Nat) : E :=
  ((qw.zip qs).take k).foldl (fun total wq => total + qTerm s x wq) 0

/-- **Query `k`'s `what`**: `s.at(qs[k])`. -/
def whatK (s : Model.SubspaceRust) (qs : List (BitVec 64)) (k : Nat) : List K := s.at (BF64.ofBitVec (qs.getD k 0))

/-- **Query `k`'s product after `j` coordinates**, from its weight. -/
def prodJ (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k j : Nat) : E :=
  ((x.zip (whatK s qs k)).take j).foldl stepF (qw.getD k 0)

/-- **The top's bound** at query `k` (`gluedP`'s terms): `subspace_roots`' peak, the inverses' buffer of `n` words,
`k` buffers of `Subspace::at`. -/
def qδ (ml n k : Nat) : Nat :=
  (48 * ml + 128) + allocP (GenF.Layouts.K.byteSize * n) + k * allocP (GenF.Layouts.K.byteSize * n)

/-! ## The inner body's vocabulary -/

/-- **`clmul_low`'s class `i`** of an operand. -/
def cls (a : Word) (i : Nat) : Word := a &&& Model.classMask i

/-- **Term `i` of `clmul_low`'s class-`k` sum**: `x_i * y_{(k - i) mod 4}`, the Rust's order. -/
def tm (a b : Word) (k i : Nat) : Word := cls a i * cls b ((k + 4 - i) % 4)

/-- **The first `q + 1` terms** of the class-`k` sum `z_k`. -/
def zp (a b : Word) (k : Nat) : Nat → Word
  | 0 => tm a b k 0
  | q + 1 => zp a b k q ^^^ tm a b k (q + 1)

/-- **Two terms** `i`, `j` of `z_k`. -/
def zq (a b : Word) (k i j : Nat) : Word := tm a b k i ^^^ tm a b k j

/-- **`z_k` masked to its class**, one of `clmul_low`'s four pieces. -/
def zm (a b : Word) (k : Nat) : Word := zp a b k 3 &&& Model.classMask k

/-- `reverse_bits`' first two stages: the byte swap, then the nibble swap. -/
def sw4 (x : Word) : Word := swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap x)

/-- `reverse_bits`' third stage, the 2-bit swap. -/
def sw2 (x : Word) : Word := swapBits 2 0x3333333333333333#64 (sw4 x)

/-- The last stage's right half: `reverse = shr1 ||| shl1` (`reverse_net`). -/
def shr1 (x : Word) : Word := sw2 x >>> 1 &&& 0x5555555555555555#64

/-- The last stage's left half. -/
def shl1 (x : Word) : Word := (sw2 x &&& 0x5555555555555555#64) <<< 1

/-- **A carry-less product's high word**, as `clmul` computes it (`hi128 (Model.clmul a b)`). -/
def hiv (a b : Word) : Word := (Model.clmulLow a.reverse b.reverse).reverse >>> 1

/-- **`reduce`'s `v`**: the high word with its spill. -/
def vv (a b : Word) : Word := hiv a b ^^^ (hiv a b >>> 63 ^^^ hiv a b >>> 61 ^^^ hiv a b >>> 60)

/-- **One inner iteration's words**: the point's coordinate `c0`, `c1`, `what`'s value `w`, the product `p0`, `p1`. -/
structure It where
  c0 : Word
  c1 : Word
  w : Word
  p0 : Word
  p1 : Word

/-- `K(1) + value`. -/
def It.k (t : It) : Word := t.w ^^^ 1#64

/-- `ONE + challenge * (K(1) + value)`'s low limb. -/
def It.f0 (t : It) : Word := 1#64 ^^^ Model.baseMul t.c0 t.k

/-- Its high limb. -/
def It.f1 (t : It) : Word := Model.baseMul t.c1 t.k

/-- **Query `k`'s coordinate `j`**: `x[j]`, `what[j]` and the product after `j` coordinates. -/
def itOf (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k j : Nat) : It :=
  ⟨(Model.limbs (x.getD j 0)).1, (Model.limbs (x.getD j 0)).2, ((whatK s qs k).getD j 0).toBitVec,
    (Model.limbs (prodJ s x qw qs k j)).1, (Model.limbs (prodJ s x qw qs k j)).2⟩

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x1b8) = X.regs .x1 ∧ M.getMem (X.at_ 0x1b0) = X.regs .x8 ∧
    M.getMem (X.at_ 0x1a8) = X.regs .x9 ∧ M.getMem (X.at_ 0x1a0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x198) = X.regs .x19 ∧ M.getMem (X.at_ 0x190) = X.regs .x20 ∧
    M.getMem (X.at_ 0x188) = X.regs .x21 ∧ M.getMem (X.at_ 0x180) = X.regs .x22 ∧
    M.getMem (X.at_ 0x178) = X.regs .x23 ∧ M.getMem (X.at_ 0x170) = X.regs .x24 ∧
    M.getMem (X.at_ 0x168) = X.regs .x25 ∧ M.getMem (X.at_ 0x160) = X.regs .x26 ∧
    M.getMem (X.at_ 0x158) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The weight and the point**, kept: the weight at `a1` owning `gb`, `x`'s limbs at `a2`. -/
def Wt (X : Ctx) (M : MachineState) : Prop :=
  GluedWeightAtH M (X.regs .x11) X.g X.gb ∧ EListAtH M (X.regs .x12) (X.x.map Model.limbs)

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The slots of a `Queries` weight's call** (labels 20 to 39): the `sret` slot, the queries' and the weights'
pointers (the weight's), the allocator static, `n` and `8 n` for `n` roots. -/
def Sl (X : Ctx) (M : MachineState) (n : Nat) : Prop :=
  M.getMem (X.at_ 0x18) = X.regs .x10 ∧ M.getMem (X.at_ 0x58) = M.getMem (X.regs .x11 + 8#64) ∧
    M.getMem (X.at_ 0x50) = M.getMem (X.regs .x11 + 0x20#64) ∧
    M.getMem (X.at_ 0x38) = BitVec.ofNat 64 X.env.alloc.heap ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 n ∧
    M.getMem (X.at_ 0x10) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * n)

/-- **The masks' slots** (labels 136 to 146): the class masks, the bit reversal's masks, `ALLOC + 8`, the point's
cursor start, `|x|` and the zip's length `q`. -/
def Mks (X : Ctx) (M : MachineState) (q : Nat) : Prop :=
  M.getMem (X.at_ 0xe0) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0xf8) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xf0) = 0x2222222222222222#64 ∧ M.getMem (X.at_ 0xe8) = 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xd0) = 0x00000000ff000000#64 ∧ M.getMem (X.at_ 0xd8) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0x108) = 0x3333333333333333#64 ∧ M.getMem (X.at_ 0x100) = 0x000000000000ff00#64 ∧
    M.getMem (X.at_ 0x80) = 0x0000000055555555#64 ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x30) = X.regs .x12 + 8#64 ∧ M.getMem (X.at_ 0x48) = X.regs .x13 ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 q

/-- **The masks the query loop keeps in registers.** -/
def Mk (r : Reg → Word) : Prop :=
  r .x8 = 0x0000000000ff0000#64 ∧ r .x18 = 0x8888888888888888#64 ∧ r .x19 = 0x1111111111111111#64 ∧
    r .x20 = 0x2222222222222222#64 ∧ r .x21 = 0x00000000ff000000#64 ∧ r .x22 = 0x4444444444444444#64 ∧
    r .x25 = 0x0f0f0f0f0f0f0f0f#64

/-- **The inverses' buffer at `ptr`** owning `bI` (`8 n` bytes for `n` roots), its first `i` words the roots'
inverses (`K::inv`). -/
def InvAt (M : MachineState) (ptr : Word) (roots : List K) (i : Nat) (bI : List Hole) : Prop :=
  BufH ptr (GenF.Layouts.K.byteSize * roots.length) bI ∧
    ptr.toNat + GenF.Layouts.K.byteSize * roots.length < 2 ^ 64 ∧
    ∀ t (h : t < roots.length), t < i →
      M.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) = Model.kInv (roots[t]).toBitVec

/-- **Before the subspace is built** (labels 33 to 83): the frame, the weight `Queries ml qs qw` with `ml = |x|`,
`subspace_roots(ml)`'s roots at `0x140` owning `bR`, the slots, and the registers the weight's fields went to:
`|qs|` in `x8`, `x`'s pointer in `x9`, `|qw|` in `x26`, `|x|` in `x27`. -/
def PF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (bR : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Wt X M ∧ X.g = .queries ml qs qw ∧ ml = X.x.length ∧ Model.subspaceRootsRust ml = some roots ∧
    Sl X M roots.length ∧ KVecAtH M (X.at_ 0x140) (roots.map BF64.toBitVec) bR ∧
    r .x8 = BitVec.ofNat 64 qs.length ∧ r .x9 = X.regs .x12 ∧ r .x26 = BitVec.ofNat 64 qw.length ∧
    r .x27 = X.regs .x13

/-- **The subspace built** (labels 92 to 1450): the frame, the weight, `ml = |x|`, the subspace `s` at `0x110` owning
`bR ++ bI` (the inverses' capacity `n`, their pointer again at `0x8`), the slots. -/
def QF0 (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Wt X M ∧ X.g = .queries ml qs qw ∧ ml = X.x.length ∧ Model.SubspaceRust.new ml = some s ∧
    Sl X M s.roots.length ∧ SubspaceAtH M (X.at_ 0x110) s (bR ++ bI) ∧
    M.getMem (X.at_ 0x128) = BitVec.ofNat 64 s.roots.length ∧ M.getMem (X.at_ 0x8) = M.getMem (X.at_ 0x130)

/-- **The query loop's frame** (labels 147 to 1447): `QF0` and the masks' slots for `q` queries (the path with no
query, 98 to 1448, stores none). -/
def QF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  QF0 X ml qs qw s bR bI r M ∧ Mks X M (min qw.length qs.length)

/-- **Inside query `k`, at coordinate `j`** (labels 190 to 1427): the query loop's frame, `k < q`, `j` below the
zip's length, `k` and the sum of the queries before at `0x68`, `0x70`, `0x78`, `what = s.at(qs[k])` at `0x140` owning
`bW`, its pointer at `0x60` and its zip's end at `0x88`, and the allocator after `k + 1` queries begun. -/
def IF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ k < min qw.length qs.length ∧ j < min X.x.length (whatK s qs k).length ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧ M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    KVecAtH M (X.at_ 0x140) ((whatK s qs k).map BF64.toBitVec) bW ∧ M.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x148) ∧
    M.getMem (X.at_ 0x88) =
      M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * min X.x.length (whatK s qs k).length) ∧
    Hp X M (bR ++ bI ++ bW) (qδ ml s.roots.length (k + 1))

/-! ## The cuts -/

/-- **G0, the entry** (label 0): the contract's `Pre` with the weight's blocks `gb`, the entry's registers and
memory, the allocator. -/
def G0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ GluedEvalPre X.env X.g X.x X.live X.τ X.regs X.m ∧
    GluedWeightAtH X.m (X.regs .x11) X.g X.gb ∧ (∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b) ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **G2, the inverses' loop head** (label 59) at root `i < n`: the roots' cursor and end in `x18`, `x19`, the
buffer at `x21` with its first `i` inverses, its cursor in `x20`. -/
def G2At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (i : Nat) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  PF X ml qs qw roots bR r M ∧ i < roots.length ∧ InvAt M (r .x21) roots i bI ∧
    r .x18 = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i) ∧
    r .x19 = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * roots.length) ∧
    r .x20 = r .x21 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i) ∧
    Hp X M (bR ++ bI) (qδ ml roots.length 0)

/-- **G3, the inverses done** (label 83): every inverse in the buffer at `x13` (`8`, owning nothing, where there are
no roots). -/
def G3At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  PF X ml qs qw roots bR r M ∧ InvAt M (r .x13) roots roots.length bI ∧ (roots = [] → r .x13 = 8#64) ∧
    Hp X M (bR ++ bI) (qδ ml roots.length 0)

/-- **G4, query `k`'s body** (label 158): `k < q` in `x13`, the sum of the queries before in `x15`, `x14`, `|x|` in
`x27`, the masks. -/
def G4At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ r .x13 = BitVec.ofNat 64 k ∧
    r .x15 = (Model.limbs (tot s X.x qw qs k)).1 ∧ r .x14 = (Model.limbs (tot s X.x qw qs k)).2 ∧
    r .x27 = X.regs .x13 ∧ Hp X M (bR ++ bI) (qδ ml s.roots.length k)

/-- **G5, the inner loop's head** (label 190) at coordinate `j`: `what`'s cursor in `x11`, the point's in `x12`
(eight past the coordinate's), the product after `j` coordinates in `x23`, `x26`, the masks. -/
def G5At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IF X ml qs qw s k j bR bI bW r M ∧ Mk r ∧
    r .x11 = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) ∧
    r .x12 = X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j) ∧
    r .x23 = (Model.limbs (prodJ s X.x qw qs k j)).1 ∧ r .x26 = (Model.limbs (prodJ s X.x qw qs k j)).2

/-- **An inner cut's frame**: `IF`, `what`'s cursor at `0xc8` and the point's at `0xa8`. -/
def IC (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IF X ml qs qw s k j bR bI bW r M ∧
    M.getMem (X.at_ 0xc8) = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) ∧
    M.getMem (X.at_ 0xa8) = X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j)

/-- **I1** (label 318): `clmul_low(c0, k)`'s sixteen products summed into three spilled classes, `c0` and `k` reversed;
every live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I1At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x1 = cls t.c0 3 ∧
    r .x5 = t.c1 ∧
    r .x6 = cls t.k 3 ∧
    r .x7 = cls t.c0 2 * cls t.k 1 ∧
    r .x13 = t.c0.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = cls t.k 0 ∧
    r .x17 = cls t.k 2 ∧
    r .x18 = 0x8888888888888888#64 ∧
    r .x26 = zp t.c0 t.k 3 1 ∧
    r .x30 = t.k.reverse ∧
    M.getMem (X.at_ 0x90) = zp t.c0 t.k 1 3 ∧
    M.getMem (X.at_ 0x98) = zp t.c0 t.k 0 3 ∧
    M.getMem (X.at_ 0xa0) = zp t.c0 t.k 2 3 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xb8) = cls t.k 1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I2** (label 438): `clmul(c0, k)`: its low word and `reduce`'s `v` of its high word; every live word a term of
query `k`'s coordinate `j` (`itOf`). -/
def I2At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.c1 ∧
    r .x6 = cls t.k 3 ∧
    r .x10 = vv t.c0 t.k ∧
    r .x11 = Model.clmulLow t.c0 t.k ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = cls t.k 0 ∧
    r .x17 = cls t.k 2 ∧
    r .x28 = cls t.k.reverse 0 ∧
    r .x29 = cls t.k.reverse 1 ∧
    r .x30 = cls t.k.reverse 3 ∧
    r .x31 = cls t.k.reverse 2 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xb8) = cls t.k 1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I3** (label 575): `base_mul(c0, k)` reduced; `clmul_low(c1, k)`'s classes and its reversed product; every live
word a term of query `k`'s coordinate `j` (`itOf`). -/
def I3At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x7 = Model.baseMul t.c0 t.k ∧
    r .x10 = zp t.c1 t.k 1 3 ∧
    r .x11 = zp t.c1 t.k 3 3 ∧
    r .x12 = zp t.c1 t.k 2 3 ∧
    r .x13 = Model.clmulLow t.c1.reverse t.k.reverse ∧
    r .x14 = zp t.c1 t.k 0 3 ∧
    r .x15 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I4** (label 721): `f0`, `base_mul(c1, k)`; `clmul_low(p0, f0)`'s classes, `p0` half reversed; every live word a
term of query `k`'s coordinate `j` (`itOf`). -/
def I4At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = zp t.p0 t.f0 3 2 ∧
    r .x7 = Model.baseMul t.c0 t.k ∧
    r .x10 = zp t.p0 t.f0 2 3 ∧
    r .x11 = zp t.p0 t.f0 1 3 ∧
    r .x12 = cls t.p0 3 * cls t.f0 0 ∧
    r .x13 = zp t.p0 t.f0 0 3 ∧
    r .x14 = sw4 t.p0 ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I5** (label 840): `clmul_low(p0, f0)`'s masked classes and its reversed product; every live word a term of query
`k`'s coordinate `j` (`itOf`). -/
def I5At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x10 = zm t.p0 t.f0 2 ∧
    r .x11 = zm t.p0 t.f0 1 ∧
    r .x12 = zp t.p0 t.f0 3 3 ∧
    r .x13 = zm t.p0 t.f0 0 ∧
    r .x14 = Model.clmulLow t.p0.reverse t.f0.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I6** (label 977): `P0`'s low word and reversed product spilled; `clmul_low(p1, f1)`'s classes, `p1` half reversed;
every live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I6At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.p1 ∧
    r .x6 = zp t.p1 t.f1 0 3 ∧
    r .x7 = zp t.p1 t.f1 3 1 ∧
    r .x10 = zp t.p1 t.f1 2 3 ∧
    r .x11 = zp t.p1 t.f1 1 3 ∧
    r .x12 = zq t.p1 t.f1 3 2 3 ∧
    r .x13 = sw2 t.p1 ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I7** (label 1088): `clmul_low(p1, f1)`'s pieces and its reversed product; every live word a term of query `k`'s
coordinate `j` (`itOf`). -/
def I7At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.p1 ∧
    r .x10 = zp t.p1 t.f1 2 3 ∧
    r .x11 = (zm t.p1 t.f1 0 ||| zm t.p1 t.f1 1) ∧
    r .x12 = zp t.p1 t.f1 3 3 ∧
    r .x13 = Model.clmulLow t.p1.reverse t.f1.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I8** (label 1221): `P1`'s low word; the middle product's classes, `p0 + p1` half reversed; every live word a term
of query `k`'s coordinate `j` (`itOf`). -/
def I8At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = Model.clmulLow t.p1 t.f1 ∧
    r .x6 = zm t.p1 t.f1 3 ∧
    r .x7 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 0 3 ∧
    r .x12 = sw2 (t.p0 ^^^ t.p1) ∧
    r .x14 = sw2 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x17 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 2 3 ∧
    r .x28 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 3 3 ∧
    r .x29 = (t.f0 ^^^ t.f1) ∧
    r .x30 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 1 3 ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0

/-- **I9** (label 1340): the middle product's reversed product and pieces, `P0`'s high word, the masks reloaded; every
live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I9At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = Model.clmulLow t.p1 t.f1 ∧
    r .x6 = zm t.p1 t.f1 3 ∧
    r .x8 = 0x0000000000ff0000#64 ∧
    r .x9 = 0x3333333333333333#64 ∧
    r .x10 = Model.clmulLow (t.p0 ^^^ t.p1).reverse (t.f0 ^^^ t.f1).reverse ∧
    r .x11 = shl1 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x12 = hiv t.p0 t.f0 ∧
    r .x13 = (zm (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 0 ||| zm (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 1) ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = shr1 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x17 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 2 3 ∧
    r .x18 = 0x8888888888888888#64 ∧
    r .x19 = 0x1111111111111111#64 ∧
    r .x20 = 0x2222222222222222#64 ∧
    r .x21 = 0x00000000ff000000#64 ∧
    r .x22 = 0x4444444444444444#64 ∧
    r .x24 = 0x000000000000ff00#64 ∧
    r .x25 = 0x0f0f0f0f0f0f0f0f#64 ∧
    r .x28 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 3 3 ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0

/-- **G7, `what`'s free** (label 1437): its capacity, nonzero, in `x13`; the query's term in `x23`, `x26`. -/
def G7At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧
    M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    KVecAtH M (X.at_ 0x140) ((whatK s qs k).map BF64.toBitVec) bW ∧ M.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x148) ∧
    r .x13 = M.getMem (X.at_ 0x140) ∧ r .x13 ≠ 0#64 ∧
    r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1 ∧
    r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2 ∧
    Hp X M (bR ++ bI ++ bW) (qδ ml s.roots.length (k + 1))

/-- **G8, the next query** (label 148): query `k`'s term in `x23`, `x26`, its `what` freed, `k` and the sum before
it at `0x68`, `0x70`, `0x78`. -/
def G8At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧
    M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1 ∧
    r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2 ∧
    Hp X M (bR ++ bI) (qδ ml s.roots.length (k + 1))

/-- **GE, the queries done** (label 1450): the sum of every query's term in `x15`, `x14`. -/
def GEAt (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  QF0 X ml qs qw s bR bI r M ∧ r .x15 = (Model.limbs (tot s X.x qw qs (min qw.length qs.length))).1 ∧
    r .x14 = (Model.limbs (tot s X.x qw qs (min qw.length qs.length))).2 ∧
    Hp X M (bR ++ bI) (qδ ml s.roots.length (min qw.length qs.length))

/-- **GX, the result stored** (label 1479): the frame, the Model's `Option E` in the slot (`GluedEvalC`'s post), no
own block left. -/
def GXAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ (match X.g.evaluate X.x with
    | some v => ResultEAtH M (X.regs .x10) (some v)
    | none => ResultEAtH M (X.regs .x10) none ∧
        ErrWordOk M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail X.g X.x) ∧
    Hp X M [] (gluedP X.g X.x)

end Rv64mc.ProofF.Whir.GluedEval
