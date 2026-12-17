module

public import Spec.Field
public import Bridge.FieldAsm.Code.X64
public import Kraken.X64.WP.Basic

/-!
# Statements for the x86-64 field fragments

Each statement is a fragment contract: from its inputs, the fragment ends holding the product.

Nothing changes outside the registers it lists.

`Program.wp` quantifies over every place the fragment sits in the host program.

So one proof covers every site where `asm!` inlines it.

The end theorem is `FieldAsm.X64.theorems_hold : Theorems`, in `Proofs/field_asm/FieldAsm/X64.lean`.
-/

@[expose] public section

namespace FieldAsm.Statement.X64

open LeanVM.Parameters

/-- The low 128 bits of vector register `r`. -/
def xmm (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)

/-- The low quadword of a 128-bit value. -/
def low (v : BitVec 128) : BitVec 64 := v.setWidth 64

/-- The bits of a `K` element. -/
def bits (a : K) : BitVec 64 := a.lane.toBitVec

/-- The quadwords `[lo, hi]`, `lo` in the low half. -/
def pair (lo hi : K) : BitVec 128 := bits hi ++ bits lo

/-- Byte `n` is `(n ^^^ n >>> 1 ^^^ n >>> 3) * (x^4 + x^3 + x + 1)`, carry-less.

It reduces what `hi * (x^4 + x^3 + x + 1)` carries past `x^63`, for `n` the top nibble of `hi`. -/
def spill : BitVec 128 := 0xc3d8eef59982b4af6c77415a362d1b00#128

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

/-- The registers the `E` products write. -/
abbrev eMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12,
  .mm13, .mm14]

/-- The registers the square and the product by `K` write. -/
abbrev eNarrowWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5, .mm6, .mm7, .mm8]

/-- The registers the `K` product writes. -/
abbrev kMulWrites : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm5]

/-- Every x86-64 field fragment meets its contract. -/
structure Theorems : Prop where
  eMulAvx512 : EMul Code.X64.eMulAvx512 eMulWrites
  eMulAvx : EMul Code.X64.eMulAvx eMulWrites
  eSquareAvx : ESquare Code.X64.eSquareAvx eNarrowWrites
  eMulKAvx : EMulK Code.X64.eMulKAvx eNarrowWrites
  kMulAvx : KMul Code.X64.kMulAvx kMulWrites

end FieldAsm.Statement.X64
