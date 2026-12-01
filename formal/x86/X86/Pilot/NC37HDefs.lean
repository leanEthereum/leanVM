module

public import X86.Pilot.NC37TKit

/-!
# `induce_basis`' tables task: the points of the query's tail

`high = tensor(&what[lo..mu]).map(|h| weights[i].mul_base(h))`: back from `high`'s `__rust_alloc` (`C167`), the
products loop's head (`L180 j`, `high[..j]` stored), back from `try_map` (`C209 j`, `high[j]` in the frame), after
`free` of the second tensor (`A228`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

/-- `A152`'s frame table. -/
def tb152 (m : MachineData) (i cL : Nat) (pL : BitVec 64) (c2 : Nat) (p2 : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (L8 m) ++ vecT 48 c2 p2 (nH m)

/-- The frame table from `high`'s allocation on: `low`, the second tensor's pointer and capacity, `what`'s length. -/
def tb167 (m : MachineData) (i cL : Nat) (pL : BitVec 64) (c2 : Nat) (p2 : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (L8 m) ++
    [(128, p2), (144, BitVec.ofNat 64 c2), (152, BitVec.ofNat 64 (mu m + 1))]

/-- From the loop on: `high`'s length and pointer, the second tensor's end. -/
def tbH (m : MachineData) (i cL : Nat) (pL : BitVec 64) (c2 : Nat) (p2 pH : BitVec 64) : List (Nat × BitVec 64) :=
  tb167 m i cL pL c2 p2 ++ [(88, BitVec.ofNat 64 (nH m)), (96, pH), (200, p2 + BitVec.ofNat 64 (8 * nH m))]

/-- `what`, `low`, the second tensor. -/
def bl3 (m : MachineData) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat) (p2 : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(p, 8 * (mu m + 1)), (pL, cL * 8), (p2, c2 * 8)]

section
variable [XHostV] [AllocModel]

/-- `low` and the second tensor's values. -/
structure LH (m : MachineData) (i cL : Nat) (pL : BitVec 64) (c2 : Nat) (p2 : BitVec 64) (d : DataMem) : Prop where
  c63 : cL * 8 < 2 ^ 63
  le : L8 m ≤ cL
  lv : vals d pL (L8 m) = lowL m i
  c63' : c2 * 8 < 2 ^ 63
  le2 : nH m ≤ c2
  hv : vals d p2 (nH m) = highT m i

/-- Back from `high`'s `__rust_alloc`: its block at RAX appended to the query's blocks. -/
structure C167 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat)
    (p2 : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 167)
  q : QS m i (bl3 m p cL pL c2 p2 ++ [(reg st.data .rax, nH m * 16)]) (tb167 m i cL pL c2 p2) st.data
  r13 : reg st.data .r13 = p2
  r14 : reg st.data .r14 = BitVec.ofNat 64 (nH m)
  rbp : reg st.data .rbp = p
  lh : LH m i cL pL c2 p2 st.data.dmem

/-- The products loop's head: `high[..j]` stored at `pH`. -/
structure L180 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat)
    (p2 pH : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 180)
  q : QS m i (bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)]) (tbH m i cL pL c2 p2 pH) st.data
  jn : j < nH m
  rbx : reg st.data .rbx = pH
  r13 : reg st.data .r13 = p2 + BitVec.ofNat 64 (8 * j)
  r14 : reg st.data .r14 = wP m + BitVec.ofNat 64 (16 * i)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = p
  lh : LH m i cL pL c2 p2 st.data.dmem
  hw : ∀ j' < j, ∀ h < 2, word st.data.dmem (pH + BitVec.ofNat 64 (16 * j' + 8 * h)) = hiW m i j' h

/-- Back from `try_map`: `high[j]` at 112. -/
structure C209 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat)
    (p2 pH : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 209)
  q : QS m i (bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)])
    (tbH m i cL pL c2 p2 pH ++ [(112, hiW m i j 0), (120, hiW m i j 1)]) st.data
  jn : j < nH m
  rbx : reg st.data .rbx = pH
  r13 : reg st.data .r13 = p2 + BitVec.ofNat 64 (8 * (j + 1))
  r14 : reg st.data .r14 = wP m + BitVec.ofNat 64 (16 * i)
  r15 : reg st.data .r15 = BitVec.ofNat 64 j
  rbp : reg st.data .rbp = p
  lh : LH m i cL pL c2 p2 st.data.dmem
  hw : ∀ j' < j, ∀ h < 2, word st.data.dmem (pH + BitVec.ofNat 64 (16 * j' + 8 * h)) = hiW m i j' h

/-- After `free` of the second tensor: `high` done. -/
structure A228 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64) (c2 : Nat)
    (p2 pH : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 228)
  q : QS m i [(p, 8 * (mu m + 1)), (pL, cL * 8), (pH, nH m * 16)] (tbH m i cL pL c2 p2 pH) st.data
  r15 : reg st.data .r15 = BitVec.ofNat 64 (nH m)
  rbp : reg st.data .rbp = p
  c63 : cL * 8 < 2 ^ 63
  le : L8 m ≤ cL
  lv : vals st.data.dmem pL (L8 m) = lowL m i
  hw : ∀ j < nH m, ∀ h < 2, word st.data.dmem (pH + BitVec.ofNat 64 (16 * j + 8 * h)) = hiW m i j h

end

end

end X86.Pilot.NC37Model
