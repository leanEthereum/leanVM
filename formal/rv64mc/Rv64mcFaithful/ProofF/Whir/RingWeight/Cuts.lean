/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Cuts

  **The cut predicates of `RingWeight::evaluate`** (the map `campaign/faithful/maps/ring_weight_evaluate.md`, section
  5), at the program counters where its parts (`Parts.lean`) meet: the entry C0 (label 0), the inner loop's head I0
  (120) and six interior cuts of one inner iteration I1 to I6 (251, 382, 498, 645, 794, 895), the free X (1007), the
  empty point's loop head EL (1023) and the return R (1030). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads, the ghost allocator with the function's
  block (the copy `buf` of the point, fresh) and the caller's live set, the top at most `τ + ringEvalP w`, and the
  Model's state: after `k` coefficients' passes (`passes`, `Model.ringWeightPass`) and, inside coefficient `k`, after
  `i` coordinates of the inner loop (`innerAt`, `Model.ringWeightInner`). An interior cut names each live register of
  the inlined carry-less products by the product it is part of: a class sum before its mask (`zc`), part of one
  (`zq`, the products of the given classes of the first operand), an operand's class (`&&& classMask j`), a reversal
  or a stage of the reversal network (`bswap`, `swapBits`), as `Model.clmulLow` and `Model.clmul` compute them.

  `fuzz_rw.py` (`contracts/ringweight_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `passes`, `innerAt`, `prodAt`, `frobAt`, `valAt`, `chAt`, `sAt`, `pm`, `zq`, `zc`, `net2`
  * `Fr`, `Hp`, `Bf`, `Ks`, `Mk`, `Cur`, `C0At`, `I0At`, `I1At` to `I6At`, `XAt`, `ELAt`, `RAt`
-/

import Rv64mcFaithful.ProofF.Whir.RingWeight.Contract
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Whir.RingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `RingWeight::evaluate`**: the entry's registers and memory and the contract's ghosts (the weight,
the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  w : Model.RingWeightRust
  x : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x180`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe80#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The point's length `n`. -/
def n : Nat := X.w.point.length

/-- The coefficients' count. -/
def nc : Nat := X.w.coefficients.length

/-- The coefficients' pointer (the header's word at `coefficients + Vec.ptr`). -/
def cp : Word := X.m.getMem (X.regs .x10 + BitVec.ofNat 64 (GenF.Layouts.RingWeight.coefficients +
  GenF.Layouts.Vec.ptr))

/-- The opening point's pointer. -/
def xp : Word := X.regs .x11

/-- The contract's write set: the stack below the entry's `sp`, the allocator's static, the heap outside the blocks
in use; no `Out`. -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

/-- **After `k` coefficients' passes**: the running total and `frobenius` (`ring_weight`'s loop from
`(ZERO, r.to_vec())`). -/
def passes (k : Nat) : E × List E := (X.w.coefficients.take k).foldl (Model.ringWeightPass X.x) (0, X.w.point)

/-- **Coefficient `k`'s inner loop after `i` coordinates**: the product and the `i` values squared. -/
def innerAt (k i : Nat) : E × List E :=
  Model.ringWeightInner (X.w.coefficients.getD k 0) ((X.passes k).2.take i) (X.x.take i)

/-- The product at `(k, i)`. -/
def prodAt (k i : Nat) : E := (X.innerAt k i).1

/-- `frobenius` at `(k, i)`: the first `i` values squared once more. -/
def frobAt (k i : Nat) : List E := (X.innerAt k i).2 ++ (X.passes k).2.drop i

/-- The value `frobenius[i]` the iteration `(k, i)` reads. -/
def valAt (k i : Nat) : E := (X.passes k).2.getD i 0

/-- The challenge `r_prime[i]`. -/
def chAt (i : Nat) : E := X.x.getD i 0

/-- The iteration's factor `ONE + value + challenge`. -/
def sAt (k i : Nat) : E := 1 + X.valAt k i + X.chAt i

end Ctx

/-! ## The inlined carry-less products -/

/-- The low limb. -/
abbrev e0 (e : E) : Word := (Model.limbs e).1

/-- The high limb. -/
abbrev e1 (e : E) : Word := (Model.limbs e).2

/-- **A product of classes**: the bits of `a` in class `i` times those of `b` in class `j`, as integers
(`Model.clmulLow`'s terms). -/
def pm (a : Word) (i : Nat) (b : Word) (j : Nat) : Word := (a &&& Model.classMask i) * (b &&& Model.classMask j)

/-- **Part of class sum `k`**: the products of `a`'s classes `js` with `b`'s matching classes, `(k - j) mod 4`. -/
def zq (a b : Word) (k : Nat) (js : List Nat) : Word :=
  js.foldl (fun acc j => acc ^^^ pm a j b ((k + 4 - j) % 4)) 0

/-- **Class sum `k`** before its mask (`Model.clmulLow`'s `z_k`). -/
def zc (a b : Word) (k : Nat) : Word := zq a b k [0, 1, 2, 3]

/-- The reversal network's first two stages after the byte swap (`reverse_net`'s inner part). -/
def net2 (v : Word) : Word := swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap v))

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x178) = X.regs .x1 ∧ M.getMem (X.at_ 0x170) = X.regs .x8 ∧
    M.getMem (X.at_ 0x168) = X.regs .x9 ∧ M.getMem (X.at_ 0x160) = X.regs .x18 ∧
    M.getMem (X.at_ 0x158) = X.regs .x19 ∧ M.getMem (X.at_ 0x150) = X.regs .x20 ∧
    M.getMem (X.at_ 0x148) = X.regs .x21 ∧ M.getMem (X.at_ 0x140) = X.regs .x22 ∧
    M.getMem (X.at_ 0x138) = X.regs .x23 ∧ M.getMem (X.at_ 0x130) = X.regs .x24 ∧
    M.getMem (X.at_ 0x128) = X.regs .x25 ∧ M.getMem (X.at_ 0x120) = X.regs .x26 ∧
    M.getMem (X.at_ 0x118) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The copy `buf`** (labels 36 to 49): its pointer in `0x8`, owning `bB`, the allocator's static and its
`HoleList` in `0x20`, `0x10`, the size `16 n` in `0x18`; the ghost allocator owning `bB`, the top at most
`τ + ringEvalP w`. -/
def Bf (X : Ctx) (M : MachineState) (bB : List Hole) : Prop :=
  BufH (M.getMem (X.at_ 0x8)) (GenF.Layouts.E.byteSize * X.n) bB ∧
    (M.getMem (X.at_ 0x8)).toNat + GenF.Layouts.E.byteSize * X.n < 2 ^ 64 ∧
    M.getMem (X.at_ 0x10) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x18) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.n) ∧
    M.getMem (X.at_ 0x20) = BitVec.ofNat 64 X.env.alloc.heap ∧ Hp X M bB (ringEvalP X.w)

/-- **What every inner cut keeps** (labels 92 to 116, the coefficient `k`'s head; section 2 of the map): the lengths
agree, `0 < n`, `k < |co|`, `i < n`; `Bf`; `buf` holding `frobAt k i`; the cursors' starts `buf + 8`, `x + 8` in
`0x28`, `0x30`, the ends `co + 16 |co|`, `x + 8 + 16 n` in `0x38`, `0x60`; the total after `k` passes in `0x48`,
`0x40`; the coefficient cursor `co + 16 k` in `0x50`; the masks of the map's section 2. -/
def Ks (X : Ctx) (k i : Nat) (M : MachineState) : Prop :=
  X.x.length = X.n ∧ 0 < X.n ∧ k < X.nc ∧ i < X.n ∧
    (∃ bB, Bf X M bB) ∧ EListAtH M (M.getMem (X.at_ 0x8)) ((X.frobAt k i).map Model.limbs) ∧
    M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x8) + 8#64 ∧ M.getMem (X.at_ 0x30) = X.xp + 8#64 ∧
    M.getMem (X.at_ 0x38) = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.nc) ∧
    M.getMem (X.at_ 0x60) = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * X.n) ∧
    M.getMem (X.at_ 0x48) = e0 (X.passes k).1 ∧ M.getMem (X.at_ 0x40) = e1 (X.passes k).1 ∧
    M.getMem (X.at_ 0x50) = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) ∧
    M.getMem (X.at_ 0x58) = 0x55555555#64 ∧ M.getMem (X.at_ 0x68) = 0xffffffff#64 ∧
    M.getMem (X.at_ 0x70) = 0x0000ffff0000ffff#64 ∧ M.getMem (X.at_ 0x78) = 0x00ff00ff00ff00ff#64 ∧
    M.getMem (X.at_ 0xc0) = 0xff000000#64 ∧ M.getMem (X.at_ 0xc8) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0xd0) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0xd8) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xe0) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0xe8) = 0xff00#64 ∧
    M.getMem (X.at_ 0xf0) = 0x2222222222222222#64

/-- **The masks held in registers** at I0, I5 and I6: `x6 = 0x0f0f…`, `x7 = 0xff0000`, `x25 = 0x8888…`,
`x26 = 0x4444…`, `x27 = 0x1111…`, `x31 = 0x3333…`. -/
def Mk (r : Reg → Word) : Prop :=
  r .x6 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x7 = 0xff0000#64 ∧ r .x25 = 0x8888888888888888#64 ∧
    r .x26 = 0x4444444444444444#64 ∧ r .x27 = 0x1111111111111111#64 ∧ r .x31 = 0x3333333333333333#64

/-- **Iteration `(k, i)`'s slots** from label 128: the cursors `x + 8 + 16 i`, `buf + 8 + 16 i` in `0xa8`, `0xb8`, the
value's limbs in `0xa0`, `0xb0`. -/
def Cur (X : Ctx) (k i : Nat) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0xa8) = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    M.getMem (X.at_ 0xb8) = M.getMem (X.at_ 0x8) + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    M.getMem (X.at_ 0xa0) = e0 (X.valAt k i) ∧ M.getMem (X.at_ 0xb0) = e1 (X.valAt k i)

/-! ## The cuts -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the entry's registers and memory. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ RingEvalPre X.env X.w X.x X.live X.τ X.regs X.m ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **I0, the inner loop's head** (label 120) at `(k, i)`: `Ks`, the product in `x8`, `x9`, the cursors
`buf + 8 + 16 i`, `x + 8 + 16 i` in `x10`, `x11`, the masks `Mk`. -/
def I0At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ks X k i M ∧ r .x8 = e0 (X.prodAt k i) ∧ r .x9 = e1 (X.prodAt k i) ∧
    r .x10 = M.getMem (X.at_ 0x8) + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧
    r .x11 = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * i) ∧ Mk r

/-- **I1** (label 251): the first product `p0 * s0`'s low classes: `z0`, `z1` in `x18`, `x20`, `z2` in `0x90`, `z3`
in two parts, `x22` (classes 0 to 2 of `p0`) and `x19` (class 3); the reversed operands in `x10`, `x13`; `s0` in
`0x88`, `c1` in `0x98`. -/
def I1At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧ r .x10 = (e0 p).reverse ∧
    r .x13 = (e0 s).reverse ∧ r .x18 = zc (e0 p) (e0 s) 0 ∧ r .x20 = zc (e0 p) (e0 s) 1 ∧
    r .x22 = zq (e0 p) (e0 s) 3 [0, 1, 2] ∧ r .x19 = zq (e0 p) (e0 s) 3 [3] ∧
    r .x24 = 0x5555555555555555#64 ∧ r .x31 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x90) = zc (e0 p) (e0 s) 2 ∧
    M.getMem (X.at_ 0x98) = e1 (X.chAt i)

/-- **I2** (label 382): `clmulLow p0 s0` in `0x98`, the reversed operands' low product two stages into the reversal
network in `x10`; the second product `p1 * s1`'s operands' classes (`x16`, `x17`, `x5`, `x6`; `x7`, `x28`, `x29`,
`x30`) and the four products of its `z0` (`x31`, `x18`, `x19`, `x20`); `s1` in `x21`, `s0` in `0x88`. -/
def I2At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧
    r .x10 = net2 (Model.clmulLow (e0 p).reverse (e0 s).reverse) ∧
    r .x16 = e1 p &&& Model.classMask 0 ∧ r .x17 = e1 p &&& Model.classMask 1 ∧
    r .x5 = e1 p &&& Model.classMask 2 ∧ r .x6 = e1 p &&& Model.classMask 3 ∧
    r .x7 = e1 s &&& Model.classMask 0 ∧ r .x28 = e1 s &&& Model.classMask 1 ∧
    r .x29 = e1 s &&& Model.classMask 2 ∧ r .x30 = e1 s &&& Model.classMask 3 ∧
    r .x31 = zq (e1 p) (e1 s) 0 [0] ∧ r .x18 = zq (e1 p) (e1 s) 0 [1] ∧ r .x19 = zq (e1 p) (e1 s) 0 [2] ∧
    r .x20 = zq (e1 p) (e1 s) 0 [3] ∧ r .x21 = e1 s ∧
    r .x23 = 0x3333333333333333#64 ∧ r .x24 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I3** (label 498): the first product's reversed low product reversed back in `0x90`; the second product's
classes `z0`, `z1`, `z2` in `x31`, `x18`, `x24`, its `z3` in two parts (`x29`: classes 0, 1 of `p1`; `x19`: 2, 3), its
reversed operands in `x13`, `x14`; `s1` in `x21`. -/
def I3At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 p ∧ r .x9 = e1 p ∧ r .x13 = (e1 p).reverse ∧
    r .x14 = (e1 s).reverse ∧ r .x31 = zc (e1 p) (e1 s) 0 ∧ r .x18 = zc (e1 p) (e1 s) 1 ∧
    r .x24 = zc (e1 p) (e1 s) 2 ∧ r .x29 = zq (e1 p) (e1 s) 3 [0, 1] ∧ r .x19 = zq (e1 p) (e1 s) 3 [2, 3] ∧
    r .x21 = e1 s ∧ r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x88) = e0 s ∧ M.getMem (X.at_ 0x90) = (Model.clmulLow (e0 p).reverse (e0 s).reverse).reverse ∧
    M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I4** (label 645): `clmulLow p1 s1` in `0x88` and its `z3`'s masked class in `0x80`, the reversed operands' low
product two stages into the network in `x18`; the third product's operands `ps = p0 ^ p1`, `ss = s0 ^ s1` (`x19`,
`x29`), classes of them (`x16`, `x22`; `x14`, `x17`), its `z0`, `z1` (`x21`, `x9`), `z2` in three parts (`x10`:
classes 0, 1 of `ps`; `x1`: 2; `x6`: 3) and `z3`'s first two products (`x27`, `x5`). -/
def I4At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  let ps := e0 p ^^^ e1 p
  let ss := e0 s ^^^ e1 s
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x19 = ps ∧ r .x29 = ss ∧
    r .x16 = ps &&& Model.classMask 2 ∧ r .x22 = ps &&& Model.classMask 3 ∧
    r .x14 = ss &&& Model.classMask 0 ∧ r .x17 = ss &&& Model.classMask 1 ∧
    r .x21 = zc ps ss 0 ∧ r .x9 = zc ps ss 1 ∧ r .x10 = zq ps ss 2 [0, 1] ∧ r .x1 = zq ps ss 2 [2] ∧
    r .x6 = zq ps ss 2 [3] ∧ r .x27 = zq ps ss 3 [0] ∧ r .x5 = zq ps ss 3 [1] ∧
    r .x18 = net2 (Model.clmulLow (e1 p).reverse (e1 s).reverse) ∧
    r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x80) = zc (e1 p) (e1 s) 3 &&& Model.classMask 3 ∧
    M.getMem (X.at_ 0x88) = Model.clmulLow (e1 p) (e1 s) ∧
    M.getMem (X.at_ 0x90) = (Model.clmulLow (e0 p).reverse (e0 s).reverse).reverse ∧
    M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I5** (label 794): the third product's four class sums (`x21`, `x9`, `x8`, `x22`) and its reversed operands'
(`x15`, `x16`, `x13`, `x11`); the first product's high word in `x29`; the second's reversed low product two stages
into the network in `x18`; the masks `Mk` and `x20 = 0x5555…`, `x23 = 0xffffffff`, `x24 = 0x2222…`,
`x28 = 0x00ff…`, `x30 = 0xff000000`. -/
def I5At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  let p := X.prodAt k i
  let s := X.sAt k i
  let ps := e0 p ^^^ e1 p
  let ss := e0 s ^^^ e1 s
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x21 = zc ps ss 0 ∧ r .x9 = zc ps ss 1 ∧ r .x8 = zc ps ss 2 ∧
    r .x22 = zc ps ss 3 ∧ r .x15 = zc ps.reverse ss.reverse 0 ∧ r .x16 = zc ps.reverse ss.reverse 1 ∧
    r .x13 = zc ps.reverse ss.reverse 2 ∧ r .x11 = zc ps.reverse ss.reverse 3 ∧
    r .x29 = Rv64mc.Spec.Field.hi128 (Model.clmul (e0 p) (e0 s)) ∧
    r .x18 = net2 (Model.clmulLow (e1 p).reverse (e1 s).reverse) ∧
    Mk r ∧ r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0xffffffff#64 ∧ r .x24 = 0x2222222222222222#64 ∧
    r .x28 = 0x00ff00ff00ff00ff#64 ∧ r .x30 = 0xff000000#64 ∧
    M.getMem (X.at_ 0x80) = zc (e1 p) (e1 s) 3 &&& Model.classMask 3 ∧
    M.getMem (X.at_ 0x88) = Model.clmulLow (e1 p) (e1 s) ∧ M.getMem (X.at_ 0x98) = Model.clmulLow (e0 p) (e0 s)

/-- **I6** (label 895): the new product `p * s` (`prodAt k (i + 1)`) in `x8`, `x9`; the value's low limb in `x13`
and its high half in `x12`; the inner loop's end `x + 8 + 16 n` in `x22`; the masks `Mk` and `x20 = 0x5555…`,
`x23 = 0xffffffff`, `x28 = 0x00ff…`, `x29 = 0x0000ffff…`. -/
def I6At (X : Ctx) (k i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Ks X k i M ∧ Cur X k i M ∧ r .x8 = e0 (X.prodAt k (i + 1)) ∧ r .x9 = e1 (X.prodAt k (i + 1)) ∧
    r .x13 = e0 (X.valAt k i) ∧ r .x12 = e0 (X.valAt k i) >>> 32 ∧
    r .x22 = X.xp + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * X.n) ∧ Mk r ∧
    r .x20 = 0x5555555555555555#64 ∧ r .x23 = 0xffffffff#64 ∧ r .x28 = 0x00ff00ff00ff00ff#64 ∧
    r .x29 = 0x0000ffff0000ffff#64

/-- **X, the free** (label 1007): the lengths agree, `0 < n`; `Bf`; the total after every coefficient's pass in
`x8`, `x19`. -/
def XAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.x.length = X.n ∧ 0 < X.n ∧ (∃ bB, Bf X M bB) ∧ r .x8 = e0 (X.passes X.nc).1 ∧
    r .x19 = e1 (X.passes X.nc).1

/-- **EL, the empty point's loop head** (label 1023) after `k < |co|` coefficients: `n = |x| = 0`; the total after
`k` passes in `x8`, `x19`, the cursor `co + 16 k` in `x18`, the end `co + 16 |co|` in `x10`; the entry's allocator. -/
def ELAt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.n = 0 ∧ X.x = [] ∧ k < X.nc ∧ (∃ h, AllocAt X.env.alloc M h X.live ∧ h.list.hi ≤ X.τ) ∧
    r .x8 = e0 (X.passes k).1 ∧ r .x19 = e1 (X.passes k).1 ∧
    r .x18 = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) ∧
    r .x10 = X.cp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.nc)

/-- **R, the return's join** (label 1030): the lengths agree; the total after every pass in `x8`, `x19`; the ghost
allocator with the entry's blocks in use. -/
def RAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ X.x.length = X.n ∧ (∃ h, AllocAt X.env.alloc M h X.live) ∧ r .x8 = e0 (X.passes X.nc).1 ∧
    r .x19 = e1 (X.passes X.nc).1

end Rv64mc.ProofF.Whir.RingWeight
