module

public import Bridge.FieldAsm.Statement.Common
public import Bridge.FieldAsm.Code.X64
public import Kraken.X64.WP.Basic

/-!
# Statements for the x86-64 field fragments

Each statement is a fragment contract: from its inputs, the fragment ends holding the product.

Nothing changes outside the registers it lists, and the flags in a contract that writes general registers.

`Program.wp` quantifies over every place the fragment sits in the host program.

So one proof covers every site where `asm!` inlines it.

A fragment with labels states `RunsHere`, over every copy with its labels named apart.

The end theorem is `FieldAsm.X64.theorems_hold : Theorems`, in `Proofs/field_asm/FieldAsm/X64.lean`.
-/

@[expose] public section

namespace FieldAsm.Statement.X64

open LeanVM.Parameters

/-- The low 128 bits of vector register `r`. -/
def xmm (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)

/-- The 256 bits of vector register `r`. -/
def ymm (s : MachineData) (r : RegMm) : BitVec 256 := s.zmms.get (.ymm r)

/-- The 512 bits of vector register `r`. -/
def zmm (s : MachineData) (r : RegMm) : BitVec 512 := s.zmms.get (.zmm r)

/-- Byte `n` is `(n ^^^ n >>> 1 ^^^ n >>> 3) * (x^4 + x^3 + x + 1)`, carry-less.

It reduces what `hi * (x^4 + x^3 + x + 1)` carries past `x^63`, for `n` the top nibble of `hi`. -/
def spill : BitVec 128 := 0xc3d8eef59982b4af6c77415a362d1b00#128

/-- Eight `K` elements as the quadwords of a 512-bit value, `f 0` in the low one. -/
def plane (f : Fin 8 → K) : BitVec 512 :=
  bits (f 7) ++ bits (f 6) ++ bits (f 5) ++ bits (f 4) ++ bits (f 3) ++ bits (f 2) ++ bits (f 1) ++ bits (f 0)

/-- The lane-by-lane products of eight elements by eight. -/
def mul8 {α : Type} [Mul α] (x y : Fin 8 → α) (i : Fin 8) : α := x i * y i

/-- The spill table in each 128-bit block. -/
def spill8 : BitVec 512 := spill ++ spill ++ spill ++ spill

/-- `f` lane by lane on eight elements and eight. -/
def zip8 {α β γ : Type} (f : α → β → γ) (x : Fin 8 → α) (y : Fin 8 → β) (i : Fin 8) : γ := f (x i) (y i)

/-- The even lanes' 128-bit values, lane `2j` in block `j`. -/
def evens (f : Fin 8 → BitVec 128) : BitVec 512 := f 6 ++ f 4 ++ f 2 ++ f 0

/-- The odd lanes' 128-bit values, lane `2j + 1` in block `j`. -/
def odds (f : Fin 8 → BitVec 128) : BitVec 512 := f 7 ++ f 5 ++ f 3 ++ f 1

/-- The sum of the four 128-bit blocks. -/
def blockSum (v : BitVec 512) : BitVec 128 :=
  v.extractLsb' 384 128 ^^^ v.extractLsb' 256 128 ^^^ v.extractLsb' 128 128 ^^^ v.extractLsb' 0 128

/-- Lane `i` reduced from its 128-bit value: block `i / 2` of `e` for an even lane, of `o` for an odd one. -/
def reduce8 (e o : BitVec 512) (i : Fin 8) : K :=
  reduceK ((if i.val % 2 = 0 then e else o).extractLsb' (128 * (i.val / 2)) 128)

/-- `s'` equals `s` but for the vector registers in `writes`. -/
def Keeps (writes : List RegMm) (s s' : MachineData) : Prop :=
  s'.regs = s.regs ∧ s'.status = s.status ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧
    ∀ r ∉ writes, s'.zmms.get512 r = s.zmms.get512 r

/-- Wherever `code` sits in the host, it runs from `s` to its end into a state satisfying `Q`, raising no exception. -/
def Runs [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :=
  code.wp Q (fun _ _ => False) s

/-- The `E` product: `xmm0 = [x0, x1]`, `xmm1 = [x2, x2]`, `xmm2 = [y0, y1]`, `xmm3 = [y2, y2]`. -/
def EMul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : E) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → xmm s .mm1 = pair x.c2 x.c2 →
    xmm s .mm2 = pair y.c0 y.c1 → xmm s .mm3 = pair y.c2 y.c2 → xmm s .mm4 = spill →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (x * y).c0 (x * y).c1 ∧ low (xmm s' .mm1) = bits (x * y).c2 ∧ Keeps writes s s'

/-- The `E` square: `xmm0 = [x0, x1]`, `low xmm1 = x2`. -/
def ESquare (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x : E) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → low (xmm s .mm1) = bits x.c2 → xmm s .mm4 = spill →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (x * x).c0 (x * x).c1 ∧ low (xmm s' .mm1) = bits (x * x).c2 ∧ Keeps writes s s'

/-- The product of `x : E` by `k : K`: `xmm0 = [x0, x1]`, `low xmm1 = x2`, `low xmm2 = k`. -/
def EMulK (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x : E) (k : K) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → low (xmm s .mm1) = bits x.c2 → low (xmm s .mm2) = bits k →
    xmm s .mm4 = spill →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (x * ofK k).c0 (x * ofK k).c1 ∧ low (xmm s' .mm1) = bits (x * ofK k).c2 ∧
        Keeps writes s s'

/-- The `K` product: `low xmm0 = a`, `low xmm1 = b`. -/
def KMul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (a b : K) (s : MachineData),
    low (xmm s .mm0) = bits a → low (xmm s .mm1) = bits b → xmm s .mm4 = spill →
    Runs code s fun s' ↦ low (xmm s' .mm0) = bits (a * b) ∧ Keeps writes s s'

/-- Eight `E` products, lane by lane: `zmm0` to `zmm2` the coefficients of `x`, `zmm5` to `zmm7` those of `y`. -/
def E8Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 8 → E) (s : MachineData),
    zmm s .mm0 = plane (E.c0 ∘ x) → zmm s .mm1 = plane (E.c1 ∘ x) → zmm s .mm2 = plane (E.c2 ∘ x) →
    zmm s .mm5 = plane (E.c0 ∘ y) → zmm s .mm6 = plane (E.c1 ∘ y) → zmm s .mm7 = plane (E.c2 ∘ y) →
    zmm s .mm4 = spill8 →
    Runs code s fun s' ↦
      zmm s' .mm0 = plane (E.c0 ∘ mul8 x y) ∧ zmm s' .mm1 = plane (E.c1 ∘ mul8 x y) ∧
        zmm s' .mm2 = plane (E.c2 ∘ mul8 x y) ∧ Keeps writes s s'

/-- Eight `K` products, lane by lane: `zmm0` holds `a`, `zmm1` holds `b`. -/
def K8Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (a b : Fin 8 → K) (s : MachineData),
    zmm s .mm0 = plane a → zmm s .mm1 = plane b → zmm s .mm4 = spill8 →
    Runs code s fun s' ↦ zmm s' .mm0 = plane (mul8 a b) ∧ Keeps writes s s'

/-- Eight unreduced `E` products, summed over each block's two lanes: inputs as in `E8Mul`, but no spill table. -/
def E8MulSum (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 8 → E) (s : MachineData),
    zmm s .mm0 = plane (E.c0 ∘ x) → zmm s .mm1 = plane (E.c1 ∘ x) → zmm s .mm2 = plane (E.c2 ∘ x) →
    zmm s .mm5 = plane (E.c0 ∘ y) → zmm s .mm6 = plane (E.c1 ∘ y) → zmm s .mm7 = plane (E.c2 ∘ y) →
    Runs code s fun s' ↦
      zmm s' .mm16 = evens (zip8 (unreducedE 0) x y) ^^^ odds (zip8 (unreducedE 0) x y) ∧
        zmm s' .mm17 = evens (zip8 (unreducedE 1) x y) ^^^ odds (zip8 (unreducedE 1) x y) ∧
        zmm s' .mm18 = evens (zip8 (unreducedE 2) x y) ^^^ odds (zip8 (unreducedE 2) x y) ∧ Keeps writes s s'

/-- Eight `E` products before the reductions of `K`, lane by lane, inputs as in `E8Mul` but no spill table: the even
lanes' coefficients in `zmm8`, `zmm20`, `zmm21`, the odd lanes' in `zmm9`, `zmm23`, `zmm24`. -/
def E8MulUnreduced (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 8 → E) (s : MachineData),
    zmm s .mm0 = plane (E.c0 ∘ x) → zmm s .mm1 = plane (E.c1 ∘ x) → zmm s .mm2 = plane (E.c2 ∘ x) →
    zmm s .mm5 = plane (E.c0 ∘ y) → zmm s .mm6 = plane (E.c1 ∘ y) → zmm s .mm7 = plane (E.c2 ∘ y) →
    Runs code s fun s' ↦
      zmm s' .mm8 = evens (zip8 (unreducedE 0) x y) ∧ zmm s' .mm20 = evens (zip8 (unreducedE 1) x y) ∧
        zmm s' .mm21 = evens (zip8 (unreducedE 2) x y) ∧ zmm s' .mm9 = odds (zip8 (unreducedE 0) x y) ∧
        zmm s' .mm23 = odds (zip8 (unreducedE 1) x y) ∧ zmm s' .mm24 = odds (zip8 (unreducedE 2) x y) ∧
        Keeps writes s s'

/-- The block sums of `zmm16` to `zmm18`, reduced: `xmm0 = [c0, c1]`, `low xmm1 = c2`. -/
def Sum8Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (v0 v1 v2 : BitVec 512) (s : MachineData),
    zmm s .mm16 = v0 → zmm s .mm17 = v1 → zmm s .mm18 = v2 → zmm s .mm4 = spill8 →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (reduceK (blockSum v0)) (reduceK (blockSum v1)) ∧
        low (xmm s' .mm1) = bits (reduceK (blockSum v2)) ∧ Keeps writes s s'

/-- Eight unreduced products `c * k`, added to the even lanes' sums `e` and the odd lanes' `o`. -/
def Mixed8Add (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (c : Fin 8 → E) (k : Fin 8 → K) (e0 e1 e2 o0 o1 o2 : BitVec 512) (s : MachineData),
    zmm s .mm0 = plane (E.c0 ∘ c) → zmm s .mm1 = plane (E.c1 ∘ c) → zmm s .mm2 = plane (E.c2 ∘ c) →
    zmm s .mm3 = plane k → zmm s .mm8 = e0 → zmm s .mm9 = e1 → zmm s .mm10 = e2 → zmm s .mm11 = o0 →
    zmm s .mm12 = o1 → zmm s .mm13 = o2 →
    Runs code s fun s' ↦
      zmm s' .mm8 = e0 ^^^ evens (zip8 clmulK (E.c0 ∘ c) k) ∧ zmm s' .mm9 = e1 ^^^ evens (zip8 clmulK (E.c1 ∘ c) k) ∧
        zmm s' .mm10 = e2 ^^^ evens (zip8 clmulK (E.c2 ∘ c) k) ∧ zmm s' .mm11 = o0 ^^^ odds (zip8 clmulK (E.c0 ∘ c) k) ∧
        zmm s' .mm12 = o1 ^^^ odds (zip8 clmulK (E.c1 ∘ c) k) ∧ zmm s' .mm13 = o2 ^^^ odds (zip8 clmulK (E.c2 ∘ c) k) ∧
        Keeps writes s s'

/-- Eight unreduced products `c * k`: the even lanes' coefficients in `zmm8` to `zmm10`, the odd lanes' in `zmm11` to
`zmm13`. -/
def Mixed8Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (c : Fin 8 → E) (k : Fin 8 → K) (s : MachineData),
    zmm s .mm0 = plane (E.c0 ∘ c) → zmm s .mm1 = plane (E.c1 ∘ c) → zmm s .mm2 = plane (E.c2 ∘ c) →
    zmm s .mm3 = plane k →
    Runs code s fun s' ↦
      zmm s' .mm8 = evens (zip8 clmulK (E.c0 ∘ c) k) ∧ zmm s' .mm9 = evens (zip8 clmulK (E.c1 ∘ c) k) ∧
        zmm s' .mm10 = evens (zip8 clmulK (E.c2 ∘ c) k) ∧ zmm s' .mm11 = odds (zip8 clmulK (E.c0 ∘ c) k) ∧
        zmm s' .mm12 = odds (zip8 clmulK (E.c1 ∘ c) k) ∧ zmm s' .mm13 = odds (zip8 clmulK (E.c2 ∘ c) k) ∧
        Keeps writes s s'

/-- The even lanes' sums in `zmm8` to `zmm10` and the odd lanes' in `zmm11` to `zmm13`, reduced lane by lane. -/
def Mixed8Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (e0 e1 e2 o0 o1 o2 : BitVec 512) (s : MachineData),
    zmm s .mm8 = e0 → zmm s .mm9 = e1 → zmm s .mm10 = e2 → zmm s .mm11 = o0 → zmm s .mm12 = o1 → zmm s .mm13 = o2 →
    zmm s .mm4 = spill8 →
    Runs code s fun s' ↦
      zmm s' .mm0 = plane (reduce8 e0 o0) ∧ zmm s' .mm1 = plane (reduce8 e1 o1) ∧ zmm s' .mm2 = plane (reduce8 e2 o2) ∧
        Keeps writes s s'

/-- `s'` equals `s` but for the general registers in `gprs`, the flags and the vector registers in `writes`. -/
def KeepsGprs (gprs : List Reg64) (writes : List RegMm) (s s' : MachineData) : Prop :=
  (∀ r ∉ gprs, s'.regs.get64 r = s.regs.get64 r) ∧ s'.df = s.df ∧ s'.dmem = s.dmem ∧
    ∀ r ∉ writes, s'.zmms.get512 r = s.zmms.get512 r

/-- The `K` inverse: `xmm0 = [a, _]`, `rdi` the tables. -/
def KInv (code : Program) (gprs : List Reg64) (writes : List RegMm) : Prop :=
  ∀ [Host] (a : K) (s : MachineData),
    low (xmm s .mm0) = bits a → xmm s .mm4 = spill → Powers s.dmem (s.regs.get64 .rdi) →
    Runs code s fun s' ↦ low (xmm s' .mm0) = bits a⁻¹ ∧ KeepsGprs gprs writes s s'

/-- The `E` inverse: `xmm0 = [x0, x1]`, `low xmm1 = x2`, `rdi` the tables. -/
def EInv (code : Program) (gprs : List Reg64) (writes : List RegMm) : Prop :=
  ∀ [Host] (x : E) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → low (xmm s .mm1) = bits x.c2 → xmm s .mm4 = spill →
      Powers s.dmem (s.regs.get64 .rdi) →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair x⁻¹.c0 x⁻¹.c1 ∧ low (xmm s' .mm1) = bits x⁻¹.c2 ∧ KeepsGprs gprs writes s s'

/-- The `E` product before the reductions of `K`: inputs as in `EMul`, but no spill table. -/
def EMulUnreduced (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : E) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → xmm s .mm1 = pair x.c2 x.c2 →
    xmm s .mm2 = pair y.c0 y.c1 → xmm s .mm3 = pair y.c2 y.c2 →
    Runs code s fun s' ↦
      xmm s' .mm0 = unreducedE 0 x y ∧ xmm s' .mm1 = unreducedE 1 x y ∧ xmm s' .mm9 = unreducedE 2 x y ∧
        Keeps writes s s'

/-- `x : E` times `k : K` before the reductions of `K`: `xmm0 = [x0, x1]`, `low xmm1 = x2`, `low xmm2 = k`. -/
def EMulKUnreduced (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x : E) (k : K) (s : MachineData),
    xmm s .mm0 = pair x.c0 x.c1 → low (xmm s .mm1) = bits x.c2 → low (xmm s .mm2) = bits k →
    Runs code s fun s' ↦
      xmm s' .mm5 = clmulK x.c0 k ∧ xmm s' .mm6 = clmulK x.c1 k ∧ xmm s' .mm7 = clmulK x.c2 k ∧ Keeps writes s s'

/-- The reductions of `K` of three 128-bit values in `xmm0` to `xmm2`: `xmm0 = [c0, c1]`, `low xmm1 = c2`. -/
def EReduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (v0 v1 v2 : BitVec 128) (s : MachineData),
    xmm s .mm0 = v0 → xmm s .mm1 = v1 → xmm s .mm2 = v2 → xmm s .mm4 = spill →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (reduceK v0) (reduceK v1) ∧ low (xmm s' .mm1) = bits (reduceK v2) ∧ Keeps writes s s'

/-- The low quadword of each 128-bit block, block `j`'s in quadword `j`. -/
def lows (v : BitVec 512) : BitVec 256 :=
  v.extractLsb' 384 64 ++ v.extractLsb' 256 64 ++ v.extractLsb' 128 64 ++ v.extractLsb' 0 64

/-- Four `K` elements as the quadwords of a 256-bit value, `f 0` in the low one. -/
def quad (f : Fin 4 → K) : BitVec 256 := bits (f 3) ++ bits (f 2) ++ bits (f 1) ++ bits (f 0)

/-- Four 128-bit values as the blocks of a 512-bit one, `f 0` in the low one. -/
def blocks4 (f : Fin 4 → BitVec 128) : BitVec 512 := f 3 ++ f 2 ++ f 1 ++ f 0

/-- The lane-by-lane products of four elements by four. -/
def mul4 {α : Type} [Mul α] (x y : Fin 4 → α) (i : Fin 4) : α := x i * y i

/-- `f` lane by lane on four elements and four. -/
def zip4 {α β γ : Type} (f : α → β → γ) (x : Fin 4 → α) (y : Fin 4 → β) (i : Fin 4) : γ := f (x i) (y i)

/-- The coefficients `c0` and `c1` of an `E` element, `c0` in the low quadword. -/
def pair01 (e : E) : BitVec 128 := pair e.c0 e.c1

/-- Four `E` products before the reductions of `K`, one per block: block `j`'s low quadword of `zmm0` to `zmm2` holds
`x_j`'s coefficients, of `zmm5` to `zmm7` `y_j`'s. -/
def E4MulUnreduced (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 4 → E) (s : MachineData),
    lows (zmm s .mm0) = quad (E.c0 ∘ x) → lows (zmm s .mm1) = quad (E.c1 ∘ x) → lows (zmm s .mm2) = quad (E.c2 ∘ x) →
    lows (zmm s .mm5) = quad (E.c0 ∘ y) → lows (zmm s .mm6) = quad (E.c1 ∘ y) → lows (zmm s .mm7) = quad (E.c2 ∘ y) →
    Runs code s fun s' ↦
      zmm s' .mm8 = blocks4 (zip4 (unreducedE 0) x y) ∧ zmm s' .mm9 = blocks4 (zip4 (unreducedE 1) x y) ∧
        zmm s' .mm10 = blocks4 (zip4 (unreducedE 2) x y) ∧ Keeps writes s s'

/-- Four `E` products, one per block: inputs as in `E4MulUnreduced`, and the spill table in each block of `zmm4`. -/
def E4Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 4 → E) (s : MachineData),
    lows (zmm s .mm0) = quad (E.c0 ∘ x) → lows (zmm s .mm1) = quad (E.c1 ∘ x) → lows (zmm s .mm2) = quad (E.c2 ∘ x) →
    lows (zmm s .mm5) = quad (E.c0 ∘ y) → lows (zmm s .mm6) = quad (E.c1 ∘ y) → lows (zmm s .mm7) = quad (E.c2 ∘ y) →
    zmm s .mm4 = spill8 →
    Runs code s fun s' ↦
      zmm s' .mm0 = blocks4 (pair01 ∘ mul4 x y) ∧ lows (zmm s' .mm1) = quad (E.c2 ∘ mul4 x y) ∧ Keeps writes s s'

/-- The low quadword of each 128-bit block of a 256-bit value. -/
def lows2 (v : BitVec 256) : BitVec 128 := v.extractLsb' 128 64 ++ v.extractLsb' 0 64

/-- The spill table in each 128-bit block of a 256-bit value. -/
def spill4 : BitVec 256 := spill ++ spill

/-- Two `E` products before the reductions of `K`, one per block: block `j`'s low quadword of `ymm0` to `ymm2` holds
`x_j`'s coefficients, of `ymm5` to `ymm7` `y_j`'s; the coefficients `0`, `1`, `2` end in `ymm9`, `ymm8`, `ymm10`. -/
def E2MulUnreduced (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x0 x1 y0 y1 : E) (s : MachineData),
    lows2 (ymm s .mm0) = pair x0.c0 x1.c0 → lows2 (ymm s .mm1) = pair x0.c1 x1.c1 →
    lows2 (ymm s .mm2) = pair x0.c2 x1.c2 → lows2 (ymm s .mm5) = pair y0.c0 y1.c0 →
    lows2 (ymm s .mm6) = pair y0.c1 y1.c1 → lows2 (ymm s .mm7) = pair y0.c2 y1.c2 →
    Runs code s fun s' ↦
      ymm s' .mm9 = unreducedE 0 x1 y1 ++ unreducedE 0 x0 y0 ∧ ymm s' .mm8 = unreducedE 1 x1 y1 ++ unreducedE 1 x0 y0 ∧
        ymm s' .mm10 = unreducedE 2 x1 y1 ++ unreducedE 2 x0 y0 ∧ Keeps writes s s'

/-- Two `E` products, one per block: inputs as in `E2MulUnreduced`, and the spill table in each block of `ymm4`; block
`j` of `ymm0` holds `[c0, c1]` of `x_j * y_j`, the low quadword of block `j` of `ymm1` its `c2`. -/
def E2Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x0 x1 y0 y1 : E) (s : MachineData),
    lows2 (ymm s .mm0) = pair x0.c0 x1.c0 → lows2 (ymm s .mm1) = pair x0.c1 x1.c1 →
    lows2 (ymm s .mm2) = pair x0.c2 x1.c2 → lows2 (ymm s .mm5) = pair y0.c0 y1.c0 →
    lows2 (ymm s .mm6) = pair y0.c1 y1.c1 → lows2 (ymm s .mm7) = pair y0.c2 y1.c2 → ymm s .mm4 = spill4 →
    Runs code s fun s' ↦
      ymm s' .mm0 = pair01 (x1 * y1) ++ pair01 (x0 * y0) ∧ lows2 (ymm s' .mm1) = pair (x0 * y0).c2 (x1 * y1).c2 ∧
        Keeps writes s s'

/-- The even lanes' 128-bit values of four, lane `2j` in block `j`. -/
def evens4 (f : Fin 4 → BitVec 128) : BitVec 256 := f 2 ++ f 0

/-- The odd lanes' 128-bit values of four, lane `2j + 1` in block `j`. -/
def odds4 (f : Fin 4 → BitVec 128) : BitVec 256 := f 3 ++ f 1

/-- The sum of the two 128-bit blocks. -/
def blockSum2 (v : BitVec 256) : BitVec 128 := v.extractLsb' 128 128 ^^^ v.extractLsb' 0 128

/-- Lane `i` of four reduced from its 128-bit value: block `i / 2` of `e` for an even lane, of `o` for an odd one. -/
def reduce4 (e o : BitVec 256) (i : Fin 4) : K :=
  reduceK ((if i.val % 2 = 0 then e else o).extractLsb' (128 * (i.val / 2)) 128)

/-- Four `K` products, lane by lane: `ymm0` holds `a`, `ymm1` holds `b`. -/
def K4Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (a b : Fin 4 → K) (s : MachineData),
    ymm s .mm0 = quad a → ymm s .mm1 = quad b → ymm s .mm4 = spill4 →
    Runs code s fun s' ↦ ymm s' .mm0 = quad (mul4 a b) ∧ Keeps writes s s'

/-- Four `E` products before the reductions of `K`, lane by lane: `ymm0` to `ymm2` the coefficients of `x`, `ymm5` to
`ymm7` those of `y`; the even lanes' coefficients in `ymm8` to `ymm10`, the odd lanes' in `ymm11` to `ymm13`. -/
def E4LaneMulSplit (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 4 → E) (s : MachineData),
    ymm s .mm0 = quad (E.c0 ∘ x) → ymm s .mm1 = quad (E.c1 ∘ x) → ymm s .mm2 = quad (E.c2 ∘ x) →
    ymm s .mm5 = quad (E.c0 ∘ y) → ymm s .mm6 = quad (E.c1 ∘ y) → ymm s .mm7 = quad (E.c2 ∘ y) →
    Runs code s fun s' ↦
      ymm s' .mm8 = evens4 (zip4 (unreducedE 0) x y) ∧ ymm s' .mm9 = evens4 (zip4 (unreducedE 1) x y) ∧
        ymm s' .mm10 = evens4 (zip4 (unreducedE 2) x y) ∧ ymm s' .mm11 = odds4 (zip4 (unreducedE 0) x y) ∧
        ymm s' .mm12 = odds4 (zip4 (unreducedE 1) x y) ∧ ymm s' .mm13 = odds4 (zip4 (unreducedE 2) x y) ∧
        Keeps writes s s'

/-- Four `E` products, lane by lane: inputs as in `E4LaneMulSplit`, and the spill table in each block of `ymm4`. -/
def E4LaneMul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 4 → E) (s : MachineData),
    ymm s .mm0 = quad (E.c0 ∘ x) → ymm s .mm1 = quad (E.c1 ∘ x) → ymm s .mm2 = quad (E.c2 ∘ x) →
    ymm s .mm5 = quad (E.c0 ∘ y) → ymm s .mm6 = quad (E.c1 ∘ y) → ymm s .mm7 = quad (E.c2 ∘ y) →
    ymm s .mm4 = spill4 →
    Runs code s fun s' ↦
      ymm s' .mm0 = quad (E.c0 ∘ mul4 x y) ∧ ymm s' .mm1 = quad (E.c1 ∘ mul4 x y) ∧
        ymm s' .mm2 = quad (E.c2 ∘ mul4 x y) ∧ Keeps writes s s'

/-- Four unreduced `E` products, summed over each block's two lanes: inputs as in `E4LaneMulSplit`. -/
def E4LaneMulSum (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (x y : Fin 4 → E) (s : MachineData),
    ymm s .mm0 = quad (E.c0 ∘ x) → ymm s .mm1 = quad (E.c1 ∘ x) → ymm s .mm2 = quad (E.c2 ∘ x) →
    ymm s .mm5 = quad (E.c0 ∘ y) → ymm s .mm6 = quad (E.c1 ∘ y) → ymm s .mm7 = quad (E.c2 ∘ y) →
    Runs code s fun s' ↦
      ymm s' .mm8 = evens4 (zip4 (unreducedE 0) x y) ^^^ odds4 (zip4 (unreducedE 0) x y) ∧
        ymm s' .mm9 = evens4 (zip4 (unreducedE 1) x y) ^^^ odds4 (zip4 (unreducedE 1) x y) ∧
        ymm s' .mm10 = evens4 (zip4 (unreducedE 2) x y) ^^^ odds4 (zip4 (unreducedE 2) x y) ∧ Keeps writes s s'

/-- The block sums of `ymm8` to `ymm10`, reduced: `xmm0 = [c0, c1]`, `low xmm1 = c2`. -/
def Sum4Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (v0 v1 v2 : BitVec 256) (s : MachineData),
    ymm s .mm8 = v0 → ymm s .mm9 = v1 → ymm s .mm10 = v2 → ymm s .mm4 = spill4 →
    Runs code s fun s' ↦
      xmm s' .mm0 = pair (reduceK (blockSum2 v0)) (reduceK (blockSum2 v1)) ∧
        low (xmm s' .mm1) = bits (reduceK (blockSum2 v2)) ∧ Keeps writes s s'

/-- Four unreduced products `c * k`, added to the even lanes' sums `e` and the odd lanes' `o`: `ymm0` to `ymm2` the
coefficients of `c`, `ymm3` holds `k`, `e` in `ymm8` to `ymm10`, `o` in `ymm11` to `ymm13`. -/
def Mixed4Add (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (c : Fin 4 → E) (k : Fin 4 → K) (e0 e1 e2 o0 o1 o2 : BitVec 256) (s : MachineData),
    ymm s .mm0 = quad (E.c0 ∘ c) → ymm s .mm1 = quad (E.c1 ∘ c) → ymm s .mm2 = quad (E.c2 ∘ c) →
    ymm s .mm3 = quad k → ymm s .mm8 = e0 → ymm s .mm9 = e1 → ymm s .mm10 = e2 → ymm s .mm11 = o0 →
    ymm s .mm12 = o1 → ymm s .mm13 = o2 →
    Runs code s fun s' ↦
      ymm s' .mm8 = e0 ^^^ evens4 (zip4 clmulK (E.c0 ∘ c) k) ∧
        ymm s' .mm9 = e1 ^^^ evens4 (zip4 clmulK (E.c1 ∘ c) k) ∧
        ymm s' .mm10 = e2 ^^^ evens4 (zip4 clmulK (E.c2 ∘ c) k) ∧
        ymm s' .mm11 = o0 ^^^ odds4 (zip4 clmulK (E.c0 ∘ c) k) ∧
        ymm s' .mm12 = o1 ^^^ odds4 (zip4 clmulK (E.c1 ∘ c) k) ∧
        ymm s' .mm13 = o2 ^^^ odds4 (zip4 clmulK (E.c2 ∘ c) k) ∧ Keeps writes s s'

/-- Four unreduced products `c * k`: the even lanes' coefficients in `ymm8` to `ymm10`, the odd lanes' in `ymm0` to
`ymm2`. -/
def Mixed4Mul (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (c : Fin 4 → E) (k : Fin 4 → K) (s : MachineData),
    ymm s .mm0 = quad (E.c0 ∘ c) → ymm s .mm1 = quad (E.c1 ∘ c) → ymm s .mm2 = quad (E.c2 ∘ c) →
    ymm s .mm3 = quad k →
    Runs code s fun s' ↦
      ymm s' .mm8 = evens4 (zip4 clmulK (E.c0 ∘ c) k) ∧ ymm s' .mm9 = evens4 (zip4 clmulK (E.c1 ∘ c) k) ∧
        ymm s' .mm10 = evens4 (zip4 clmulK (E.c2 ∘ c) k) ∧ ymm s' .mm0 = odds4 (zip4 clmulK (E.c0 ∘ c) k) ∧
        ymm s' .mm1 = odds4 (zip4 clmulK (E.c1 ∘ c) k) ∧ ymm s' .mm2 = odds4 (zip4 clmulK (E.c2 ∘ c) k) ∧
        Keeps writes s s'

/-- The even lanes' sums in `ymm8` to `ymm10` and the odd lanes' in `ymm11` to `ymm13`, reduced lane by lane. -/
def Mixed4Reduce (code : Program) (writes : List RegMm) : Prop :=
  ∀ [Host] (e0 e1 e2 o0 o1 o2 : BitVec 256) (s : MachineData),
    ymm s .mm8 = e0 → ymm s .mm9 = e1 → ymm s .mm10 = e2 → ymm s .mm11 = o0 → ymm s .mm12 = o1 → ymm s .mm13 = o2 →
    ymm s .mm4 = spill4 →
    Runs code s fun s' ↦
      ymm s' .mm0 = quad (reduce4 e0 o0) ∧ ymm s' .mm1 = quad (reduce4 e1 o1) ∧ ymm s' .mm2 = quad (reduce4 e2 o2) ∧
        Keeps writes s s'

/-- `d` with its label, or its conditional jump's target, renamed by `ρ`. -/
def relabel (ρ : Label → Label) : Directive → Directive
  | .label l => .label (ρ l)
  | .instr (.regular a w (.jcc cc l)) => .instr (.regular a w (.jcc cc (ρ l)))
  | d => d

/-- `Runs`, for a fragment with labels: wherever a copy of `code` sits, its labels renamed and resolving inside it.

It holds at every copy whose labels the host names apart, as the assembler resolves each copy's numeric labels inside it. -/
def RunsHere [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :=
  ∀ (ρ : Label → Label) k, (code.map (relabel ρ)).IsInfixAt Host.prog k →
    (∀ i l, code[i]? = some (.label l) → label (ρ l) = Host.addrOf (k + i)) →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + code.length) ∧ Q st.data) ⟨s, Host.addrOf k⟩

/-- The 64 bytes of `m` at `a` hold `v`, little-endian. -/
def Holds (m : Mem 64) (a : BitVec 64) (v : BitVec 512) : Prop := Mem.loadInt m a 64 = some (v.toNat : Int)

/-- Row `r` of eight `E` weights as the mixed inner product reads them.

Block `j` holds `[w_2j.c0, w_2j.c1]` in row 0, `[w_2j+1.c0, w_2j+1.c1]` in row 1, `[w_2j.c2, w_2j+1.c2]` in row 2. -/
def weightRow (w : Fin 8 → E) : Fin 3 → BitVec 512
  | 0 => evens fun i => pair (w i).c0 (w i).c1
  | 1 => odds fun i => pair (w i).c0 (w i).c1
  | 2 => plane fun i => (w i).c2

/-- Coefficient `f` of `sum_i w_i * k_i` over eight terms, before the reductions of `K`. -/
def blockDot (f : E → K) (w : Fin 8 → E) (k : Fin 8 → K) : BitVec 128 :=
  clmulK (f (w 0)) (k 0) ^^^ clmulK (f (w 1)) (k 1) ^^^ clmulK (f (w 2)) (k 2) ^^^ clmulK (f (w 3)) (k 3) ^^^
    clmulK (f (w 4)) (k 4) ^^^ clmulK (f (w 5)) (k 5) ^^^ clmulK (f (w 6)) (k 6) ^^^ clmulK (f (w 7)) (k 7)

/-- Coefficient `f` of the mixed inner product over the first `n` blocks of eight, before the reductions of `K`. -/
def dotBase (f : E → K) (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K) : Nat → BitVec 128
  | 0 => 0
  | n + 1 => dotBase f w k n ^^^ blockDot f (w n) (k n)

/-- The mixed inner product over `n` blocks: `rdx = n`, `rdi` their weights' rows, `rsi` their scalars.

A block's rows take 192 bytes, its scalars 64. -/
def DotBase (code : Program) (gprs : List Reg64) (writes : List RegMm) : Prop :=
  ∀ [Host] (n : Nat) (w : Nat → Fin 8 → E) (k : Nat → Fin 8 → K) (s : MachineData),
    (s.regs.get64 .rdx).toNat = n →
    (∀ b < n, ∀ r : Fin 3,
      Holds s.dmem (s.regs.get64 .rdi + BitVec.ofNat 64 (192 * b + 64 * r.val)) (weightRow (w b) r)) →
    (∀ b < n, Holds s.dmem (s.regs.get64 .rsi + BitVec.ofNat 64 (64 * b)) (plane (k b))) →
    RunsHere code s fun s' ↦
      xmm s' .mm0 = dotBase E.c0 w k n ∧ xmm s' .mm1 = dotBase E.c1 w k n ∧ xmm s' .mm2 = dotBase E.c2 w k n ∧
        KeepsGprs gprs writes s s'

/-- The registers the `E` products write. -/
abbrev eMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12,
  .mm13, .mm14]

/-- The registers the square and the product by `K` write. -/
abbrev eNarrowWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8]

/-- The registers the `K` product writes. -/
abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5]

/-- The registers the unreduced `E` product writes. -/
abbrev eMulUnreducedWrites : List RegMm := [.mm0, .mm1, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
  .mm14]

/-- The registers the unreduced product by `K` writes. -/
abbrev eMulKUnreducedWrites : List RegMm := [.mm5, .mm6, .mm7]

/-- The registers the reductions write. -/
abbrev eReduceWrites : List RegMm := [.mm0, .mm1, .mm3, .mm5, .mm6, .mm7, .mm8]

/-- The general registers the `E` inverse writes. -/
abbrev eInvGprs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r8, .r9]

/-- The vector registers the `E` inverse writes. -/
abbrev eInvWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
  .mm14, .mm15]

/-- The general registers the `K` inverse writes. -/
abbrev kInvGprs : List Reg64 := [.rax, .rcx, .rdx, .rsi]

/-- The vector registers the `K` inverse writes. -/
abbrev kInvWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7]

/-- The registers the eight-lane `E` product writes. -/
abbrev e8MulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16,
  .mm17, .mm18, .mm19, .mm20, .mm21, .mm22]

/-- The registers the eight-lane `K` product writes. -/
abbrev k8MulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6]

/-- The registers the eight-lane unreduced sum writes. -/
abbrev e8MulSumWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16,
  .mm17, .mm18, .mm19]

/-- The registers the reduction of the block sums writes. -/
abbrev sum8ReduceWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8, .mm16, .mm17, .mm18]

/-- The registers the unreduced eight-lane `E` products write. -/
abbrev e8MulUnreducedWrites : List RegMm := [.mm8, .mm9, .mm10, .mm14, .mm15, .mm16, .mm17, .mm18, .mm19, .mm20,
  .mm21, .mm22, .mm23, .mm24, .mm25]

/-- The registers the unreduced mixed products write. -/
abbrev mixed8MulWrites : List RegMm := [.mm8, .mm9, .mm10, .mm11, .mm12, .mm13]

/-- The registers the mixed products' accumulation writes. -/
abbrev mixed8AddWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16]

/-- The registers the lane-by-lane reduction writes. -/
abbrev mixed8ReduceWrites : List RegMm := [.mm0, .mm1, .mm2, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17, .mm18,
  .mm19, .mm20, .mm21, .mm22]

/-- The registers the four unreduced `E` products write. -/
abbrev e4MulUnreducedWrites : List RegMm := [.mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17,
  .mm18, .mm19]

/-- The registers the four `E` products write. -/
abbrev e4MulWrites : List RegMm := [.mm0, .mm1, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15, .mm16, .mm17,
  .mm18, .mm19, .mm20]

/-- The registers the two unreduced `E` products write. -/
abbrev e2MulUnreducedWrites : List RegMm := [.mm0, .mm1, .mm2, .mm5, .mm6, .mm8, .mm9, .mm10, .mm11]

/-- The registers the two `E` products write. -/
abbrev e2MulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11]

/-- The registers the four-lane `K` products write. -/
abbrev k4MulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6]

/-- The registers the four-lane unreduced `E` products write. -/
abbrev e4LaneMulSplitWrites : List RegMm := [.mm0, .mm1, .mm3, .mm5, .mm6, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
  .mm14, .mm15]

/-- The registers the four-lane `E` products write. -/
abbrev e4LaneMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13,
  .mm14, .mm15]

/-- The registers the four-lane summed products write. -/
abbrev e4LaneMulSumWrites : List RegMm := [.mm0, .mm1, .mm3, .mm5, .mm6, .mm8, .mm9, .mm10, .mm11, .mm12]

/-- The registers the two-block sums' reduction writes. -/
abbrev sum4ReduceWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8]

/-- The registers the four-lane mixed products' accumulation writes. -/
abbrev mixed4AddWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14]

/-- The registers the four-lane unreduced mixed products write. -/
abbrev mixed4MulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10]

/-- The registers the four-lane reduction writes. -/
abbrev mixed4ReduceWrites : List RegMm := [.mm0, .mm1, .mm2, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14]

/-- The general registers the mixed inner product writes. -/
abbrev dotBaseGprs : List Reg64 := [.rdi, .rsi, .rdx]

/-- The registers the mixed inner product writes. -/
abbrev dotBaseWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12]

/-- Every x86-64 field fragment meets its contract. -/
structure Theorems : Prop where
  eMulAvx512 : EMul Code.X64.eMulAvx512 eMulWrites
  eMulAvx : EMul Code.X64.eMulAvx eMulWrites
  eSquareAvx : ESquare Code.X64.eSquareAvx eNarrowWrites
  eMulKAvx : EMulK Code.X64.eMulKAvx eNarrowWrites
  kMulAvx : KMul Code.X64.kMulAvx kMulWrites
  eMulUnreducedAvx : EMulUnreduced Code.X64.eMulUnreducedAvx eMulUnreducedWrites
  eMulKUnreducedAvx : EMulKUnreduced Code.X64.eMulKUnreducedAvx eMulKUnreducedWrites
  eReduceAvx : EReduce Code.X64.eReduceAvx eReduceWrites
  kInvAvx : KInv Code.X64.kInvAvx kInvGprs kInvWrites
  eInvAvx512 : EInv Code.X64.eInvAvx512 eInvGprs eInvWrites
  eInvAvx : EInv Code.X64.eInvAvx eInvGprs eInvWrites
  e8MulAvx512 : E8Mul Code.X64.e8MulAvx512 e8MulWrites
  k8MulAvx512 : K8Mul Code.X64.k8MulAvx512 k8MulWrites
  e8MulSumAvx512 : E8MulSum Code.X64.e8MulSumAvx512 e8MulSumWrites
  sum8ReduceAvx512 : Sum8Reduce Code.X64.sum8ReduceAvx512 sum8ReduceWrites
  mixed8AddAvx512 : Mixed8Add Code.X64.mixed8AddAvx512 mixed8AddWrites
  mixed8MulAvx512 : Mixed8Mul Code.X64.mixed8MulAvx512 mixed8MulWrites
  e8MulUnreducedAvx512 : E8MulUnreduced Code.X64.e8MulUnreducedAvx512 e8MulUnreducedWrites
  mixed8ReduceAvx512 : Mixed8Reduce Code.X64.mixed8ReduceAvx512 mixed8ReduceWrites
  dotBaseAvx512 : DotBase Code.X64.dotBaseAvx512 dotBaseGprs dotBaseWrites
  e4MulUnreducedAvx512 : E4MulUnreduced Code.X64.e4MulUnreducedAvx512 e4MulUnreducedWrites
  e4MulAvx512 : E4Mul Code.X64.e4MulAvx512 e4MulWrites
  e2MulUnreducedAvx2 : E2MulUnreduced Code.X64.e2MulUnreducedAvx2 e2MulUnreducedWrites
  e2MulAvx2 : E2Mul Code.X64.e2MulAvx2 e2MulWrites
  dotBaseAvx2 : DotBase Code.X64.dotBaseAvx2 dotBaseGprs dotBaseWrites
  k4MulAvx2 : K4Mul Code.X64.k4MulAvx2 k4MulWrites
  e4LaneMulSplitAvx2 : E4LaneMulSplit Code.X64.e4MulSplitAvx2 e4LaneMulSplitWrites
  e4LaneMulAvx2 : E4LaneMul Code.X64.e4LaneMulAvx2 e4LaneMulWrites
  e4LaneMulSumAvx2 : E4LaneMulSum Code.X64.e4MulSumAvx2 e4LaneMulSumWrites
  sum4ReduceAvx2 : Sum4Reduce Code.X64.sum4ReduceAvx2 sum4ReduceWrites
  mixed4AddAvx2 : Mixed4Add Code.X64.mixed4AddAvx2 mixed4AddWrites
  mixed4MulAvx2 : Mixed4Mul Code.X64.mixed4MulAvx2 mixed4MulWrites
  mixed4ReduceAvx2 : Mixed4Reduce Code.X64.mixed4ReduceAvx2 mixed4ReduceWrites

end FieldAsm.Statement.X64
