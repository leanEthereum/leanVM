module

public import X86.Auto.LMAWalks
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.FieldMul
public import X86.Pilot.EqTableSerialLanes

/-!
# `keccak_gkr::layer::mul_add` (`Layer_mul_add_db2c0601`): the contract and the invariants

`mul_add(acc, a, b)`: `acc[i + t] += a[i] * b[t]` for every `i < a.len()`, `t < b.len()` with `i + t < acc.len()`,
each product `lanes::mul` (`field::mul`'s `X86_mul_b93ad682`, called). The model is `LayerMulAdd`'s (`accAfter`,
`mulP`). The contract is `LayerMulAdd`'s restated for the new code: 96 bytes of stack (six pushes, 40 bytes, `mul`'s
return address) instead of the push's slot, `mul`'s `G_SPILL` table (`FieldMul.tableAddr`) instead of the inline
product's, and the three slices pairwise apart (each is a region of the cuts).
-/

namespace X86.Auto.LMA

open X86 X86.Sym X86.Cfg X86.Code.F.Layer_mul_add_db2c0601 X86.Pilot
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf aW bW cW mulP accAfter AccAt nOf)

@[expose] public section

section
variable [XHostV]

def T : BitVec 64 := FieldMul.tableAddr
/-- The stack below the return address: the frame and `mul`'s return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 96

/-- The precondition: `a`, `b` not empty and `acc` at least as long as `a` (both loops test at their ends); the slices
(below `2^59` elements), the stack and `mul`'s table data memory, not wrapping, pairwise apart (`acc` from the table
too); the table `G_SPILL`. -/
structure Pre (m : MachineData) : Prop where
  a1 : 1 ≤ nAOf m
  b1 : 1 ≤ nBOf m
  ac : nAOf m ≤ nCOf m
  aLt : nAOf m < 2 ^ 59
  bLt : nBOf m < 2 ^ 59
  cLt : nCOf m < 2 ^ 59
  sp : 96 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (F m) 104
  kNw : NoWrap (F m) 104
  aMap : Mapped m.dmem (AOf m) (16 * nAOf m)
  aNw : NoWrap (AOf m) (16 * nAOf m)
  bMap : Mapped m.dmem (BOf m) (16 * nBOf m)
  bNw : NoWrap (BOf m) (16 * nBOf m)
  cMap : Mapped m.dmem (COf m) (16 * nCOf m)
  cNw : NoWrap (COf m) (16 * nCOf m)
  aK : Apart (AOf m) (16 * nAOf m) (F m) 104
  bK : Apart (BOf m) (16 * nBOf m) (F m) 104
  cK : Apart (COf m) (16 * nCOf m) (F m) 104
  ab : Apart (AOf m) (16 * nAOf m) (BOf m) (16 * nBOf m)
  aC : Apart (AOf m) (16 * nAOf m) (COf m) (16 * nCOf m)
  bC : Apart (BOf m) (16 * nBOf m) (COf m) (16 * nCOf m)
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  tAl : T.toNat % 2 ^ 4 = 0
  tV : word128 m.dmem T = EqTableSerial.gSpill
  tK : Apart T 16 (F m) 104
  tC : Apart T 16 (COf m) (16 * nCOf m)

/-- The postcondition: every element of `acc` with all the products added; every byte but `acc`'s and the stack's as
it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < nCOf m, cW m'.dmem m j 0 = (accAfter m (nAOf m) j).1 ∧ cW m'.dmem m j 1 = (accAfter m (nAOf m) j).2) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (F m) 96 p) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Only `acc` and the stack written. -/
def Wr (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d (fun p => InRange (COf m) (16 * nCOf m) p ∨ InRange (F m) 96 p)

/-- The row `i` and the named values every cut keeps: the slices, `b.len()`, `acc.len()`, `a`'s end,
`acc.len() - i`. -/
abbrev iN (g : Nat → BitVec 64) : Nat := (g 24).toNat
abbrev tN (g : Nat → BitVec 64) : Nat := (g 29).toNat

def Keep (m : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 18 = AOf m ∧ g 19 = COf m ∧ g 20 = BOf m ∧ g 21 = m.regs.get64 .r9 ∧ g 22 = m.regs.get64 .rsi ∧
    g 23 = AOf m + BitVec.ofNat 64 (16 * nAOf m) ∧ (g 34).toNat = nCOf m - iN g

/-- **The outer head**: rows `0..i` added, `i < a.len()`. -/
def InvO (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  iN g < nAOf m ∧ Keep m g ∧ Wr m d.dmem ∧ AccAt m d.dmem (iN g) 0

/-- `a[i]` carved. -/
def InvA (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvO m g d ∧ g 25 = AOf m + BitVec.ofNat 64 (16 * iN g)

/-- **The inner head**: row `i`'s first `t` products added, `a[i]`'s words, the row's length in bytes. -/
def InvI (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  iN g < nAOf m ∧ tN g < nOf m (iN g) ∧ Keep m g ∧ Wr m d.dmem ∧ AccAt m d.dmem (iN g) (tN g) ∧
    g 26 = aW m (iN g) 0 ∧ g 27 = aW m (iN g) 1 ∧ g 28 = BitVec.ofNat 64 (16 * nOf m (iN g))

/-- `b[t]` carved. -/
def InvB (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvI m g d ∧ g 30 = BOf m + BitVec.ofNat 64 (16 * tN g)

/-- Back from `mul`: the product. -/
def InvK (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvI m g d ∧ g 31 = (mulP (aW m (iN g) 0) (aW m (iN g) 1) (bW m (tN g) 0) (bW m (tN g) 1)).1 ∧
    g 32 = (mulP (aW m (iN g) 0) (aW m (iN g) 1) (bW m (tN g) 0) (bW m (tN g) 1)).2

/-- `acc[i + t]` carved. -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvK m g d ∧ g 33 = COf m + BitVec.ofNat 64 (16 * (iN g + tN g))

end

end

end X86.Auto.LMA
