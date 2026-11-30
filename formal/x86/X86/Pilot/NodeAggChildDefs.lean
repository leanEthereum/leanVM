module

public import X86.Pilot.NodeAggCuts

/-!
# `Node::__aggregate_with`: the children's loop's cuts

`ChildOk` (564 to 564 or 691) split at each callee's return: 574 (`bytecode_sums`: the carried claim's sums at 336),
579 (`clone` of the point at 928), 587 (`from_sums`: the carried claim at 384, the sums' block also at 24), 595
(`statement_digest`: the statement at 928), 647 (the statement and both claims pushed; the sums' zeros appended by
`spec_extend_with`), 653 (`reserve`), 663 (`memcpy` of the sums), 671 (the sums' length; `free` of their block).
`LW` holds the registers and words every point of a turn keeps; `childOk_of` composes the nine steps.
-/

namespace X86.Pilot.NodeAggCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **What a turn keeps**: `80 i` in RBP, `da_pick` in R12; the lists' cursor at 8, the root's address at 40, the bytes
left at 56, `2 i` at 64. -/
structure LW (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  rbp : d.regs.get64 .rbp = BitVec.ofNat 64 (80 * i)
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  w8 : word d.dmem (fa m 8) = word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * i)
  w40 : word d.dmem (fa m 40) = chP m + BitVec.ofNat 64 (160 * i + 48)
  w56 : word d.dmem (fa m 56) = BitVec.ofNat 64 (160 * (nCh m - i))
  w64 : word d.dmem (fa m 64) = BitVec.ofNat 64 (2 * i)

/-- A vector at `o` with its block new since the entry. -/
def NewVec (m : MachineData) (d : DataMem) (o : BitVec 64) (e : Nat) : Prop :=
  VecAt d o e ∧ NewBlk m.dmem 0 0 (blkR d o e)

/-- `MK` at the frame's words. -/
abbrev MKw (F : Fns) (m : MachineData) (d : DataMem) : Prop :=
  MK F m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104))

/-- `VSepX` at the frame's words. -/
abbrev VSw (m : MachineData) (d : DataMem) (i : Nat) (ex : List (BitVec 64 × Nat)) : Prop :=
  VSepX m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) i ex

variable (F : Fns)

/-- **At 574** (`bytecode_sums` returned): the child's point's pointer and length in R14 and R15; the count left plus
one at 16; the carried claim's sums at 336 (`cSumsM`'s `i`-th). -/
structure L574 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  r14 : d.regs.get64 .r14 = word m.dmem (chA m i + 96#64)
  r15 : d.regs.get64 .r15 = word m.dmem (chA m i + 104#64)
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m + 1 - i)
  mem : MKw F m d.dmem
  vs : VS F m d.dmem i
  s336 : NewVec m d.dmem (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d.dmem (fa m 336))
  sep : VSw m d.dmem i [blkR d.dmem (fa m 336) 16]

/-- **At 579** (`clone` returned): 574's facts; the point's copy at 928 (its address in RBX). -/
structure L579 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  rbx : d.regs.get64 .rbx = fa m 928
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m + 1 - i)
  mem : MKw F m d.dmem
  vs : VS F m d.dmem i
  s336 : NewVec m d.dmem (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d.dmem (fa m 336))
  c928 : NewVec m d.dmem (fa m 928) 16
  pt : vecV d.dmem (fa m 928) = (childOf m i).point
  sep : VSw m d.dmem i [blkR d.dmem (fa m 928) 16, blkR d.dmem (fa m 336) 16]

/-- **At 587** (`from_sums` returned): the sums' block at 24 and length in R13, the claim's address in R14 and 928 in
RBX; the carried claim at 384. -/
structure L587 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  rbx : d.regs.get64 .rbx = fa m 928
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d.dmem (fa m 336))
  r14 : d.regs.get64 .r14 = fa m 384
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m + 1 - i)
  w24 : word d.dmem (fa m 24) = ptrAt d.dmem (fa m 336)
  mem : MKw F m d.dmem
  vs : VS F m d.dmem i
  s336 : NewVec m d.dmem (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d.dmem (fa m 336))
  c384 : DeferAt d.dmem (fa m 384) ((carried F m).getD i ([], 0)) ∧ NewBlk m.dmem 0 0 (blkR d.dmem (fa m 384) 16)
  sep : VSw m d.dmem i [blkR d.dmem (fa m 384) 16, blkR d.dmem (fa m 336) 16]

/-- **At 595** (`statement_digest` returned): 587's facts, the count left at 16; the statement at 928. -/
structure L595 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  rbx : d.regs.get64 .rbx = fa m 928
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d.dmem (fa m 336))
  r14 : d.regs.get64 .r14 = fa m 384
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m - i)
  w24 : word d.dmem (fa m 24) = ptrAt d.dmem (fa m 336)
  mem : MKw F m d.dmem
  vs : VS F m d.dmem i
  s336 : NewVec m d.dmem (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d.dmem (fa m 336))
  c384 : DeferAt d.dmem (fa m 384) ((carried F m).getD i ([], 0)) ∧ NewBlk m.dmem 0 0 (blkR d.dmem (fa m 384) 16)
  st : elV d.dmem (fa m 928) 2 = (pisM F m).getD i []
  sep : VSw m d.dmem i [blkR d.dmem (fa m 384) 16, blkR d.dmem (fa m 336) 16]

/-- **At 647** (the statement and both claims pushed, the sums' zeros appended): the sums' vector's address in RBX,
the sums' length in R13, `2 i + 2` in R14; `VP` of `i + 1`; the sums' vector at 280 with child `i`'s zeros. -/
structure L647 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  rbx : d.regs.get64 .rbx = fa m 280
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d.dmem (fa m 336))
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (2 * i + 2)
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m - i)
  w24 : word d.dmem (fa m 24) = ptrAt d.dmem (fa m 336)
  mem : MKw F m d.dmem
  vp : VP F m d.dmem (i + 1)
  s280 : NewVec m d.dmem (fa m 280) 16
  z280 : vecV d.dmem (fa m 280) =
    sumsOf ((cSumsM F m).take i) ++ List.replicate (lenAt d.dmem (fa m 336)) 0
  s336 : NewVec m d.dmem (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d.dmem (fa m 336))
  sep : VSw m d.dmem (i + 1) [blkR d.dmem (fa m 336) 16]

/-- **At 653** (`reserve` returned): 647's facts, room for the sums, the sums' capacity in R15. -/
structure L653 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  l : L647 F m i d
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 336)
  room : lenAt d.dmem (fa m 280) + lenAt d.dmem (fa m 336) ≤ capAt d.dmem (fa m 280)

/-- **At 663** (the sums copied): the old length in RBX; 653's facts but the sums' elements: child `i`'s past the
length. -/
structure L663 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (lenAt d.dmem (fa m 280))
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d.dmem (fa m 336))
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (2 * i + 2)
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 336)
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m - i)
  w24 : word d.dmem (fa m 24) = ptrAt d.dmem (fa m 336)
  mem : MKw F m d.dmem
  vp : VP F m d.dmem (i + 1)
  s280 : NewVec m d.dmem (fa m 280) 16
  room : lenAt d.dmem (fa m 280) + lenAt d.dmem (fa m 336) ≤ capAt d.dmem (fa m 280)
  e280 : elV d.dmem (ptrAt d.dmem (fa m 280)) (lenAt d.dmem (fa m 280) + lenAt d.dmem (fa m 336)) =
    sumsOf ((cSumsM F m).take (i + 1))
  s336 : NewVec m d.dmem (fa m 336) 16
  sep : VSw m d.dmem (i + 1) [blkR d.dmem (fa m 336) 16]

/-- **At 671** (the sums' length set, their block freed): `2 i + 2` in R14; the count left at 16; `VS` of `i + 1`. -/
structure L671 (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lw : LW m i d
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (2 * i + 2)
  w16 : word d.dmem (fa m 16) = BitVec.ofNat 64 (nCh m - i)
  mem : MKw F m d.dmem
  vs : VS F m d.dmem (i + 1)
  sep : VSw m d.dmem (i + 1) []

def I574 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L574 F m i d
def I579 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L579 F m i d
def I587 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L587 F m i d
def I595 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L595 F m i d
def I647 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L647 F m i d
def I653 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L653 F m i d
def I663 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L663 F m i d
def I671 (m : MachineData) (i : Nat) (d : MachineData) : Prop := i < nC m ∧ L671 F m i d

variable (k K Kc D : Nat)

/-- **`bytecode_sums`** (564 to 574). -/
def C564Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 564 (IChild F m i) st →
  Eventually stepX (At k K m 574 (I574 F m i)) st

/-- **`clone`** (574 to 579). -/
def C574Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 574 (I574 F m i) st →
  Eventually stepX (At k K m 579 (I579 F m i)) st

/-- **`clone` of a point of capacity zero** (574 to 579). `VecClone.Pre` asks the source's elements apart from the
stack even when there is none to copy, and the entry says nothing of an empty point's pointer: this case is left. -/
def C574ZOk : Prop := Step F k K Kc D fun m => ∀ i st, capAt m.dmem (chA m i + 88#64) = 0 →
  At k K m 574 (I574 F m i) st → Eventually stepX (At k K m 579 (I579 F m i)) st

/-- **`from_sums`** (579 to 587). -/
def C579Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 579 (I579 F m i) st →
  Eventually stepX (At k K m 587 (I587 F m i)) st

/-- **`statement_digest`** (587 to 595). -/
def C587Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 587 (I587 F m i) st →
  Eventually stepX (At k K m 595 (I595 F m i)) st

/-- **The pushes and `spec_extend_with`** (595 to 647). -/
def C595Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 595 (I595 F m i) st →
  Eventually stepX (At k K m 647 (I647 F m i)) st

/-- **`reserve`** (647 to 653). -/
def C647Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 647 (I647 F m i) st →
  Eventually stepX (At k K m 653 (I653 F m i)) st

/-- **`memcpy`** (653 to 663). -/
def C653Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 653 (I653 F m i) st →
  Eventually stepX (At k K m 663 (I663 F m i)) st

/-- **The sums' length and `free`** (663 to 671). -/
def C663Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 663 (I663 F m i) st →
  Eventually stepX (At k K m 671 (I671 F m i)) st

/-- **The cursors** (671 to the next child, or past the last to 691). -/
def C671Ok : Prop := Step F k K Kc D fun m => ∀ i st, At k K m 671 (I671 F m i) st →
  Eventually stepX (fun st' => At k K m 564 (IChild F m (i + 1)) st' ∨ At k K m 691 (IDisp F m) st') st

variable {F k K Kc D}

/-- **The children's loop's steps**, together. -/
structure ChildSteps (F : Fns) (k K Kc D : Nat) : Prop where
  c564 : C564Ok F k K Kc D
  c574 : C574Ok F k K Kc D
  c579 : C579Ok F k K Kc D
  c587 : C587Ok F k K Kc D
  c595 : C595Ok F k K Kc D
  c647 : C647Ok F k K Kc D
  c653 : C653Ok F k K Kc D
  c663 : C663Ok F k K Kc D
  c671 : C671Ok F k K Kc D

theorem childOk_of (h : ChildSteps F k K Kc D) : ChildOk F k K Kc D := fun hp hc m hpre _ st hA =>
  (h.c564 hp hc m hpre _ st hA).bind fun _ h1 =>
  (h.c574 hp hc m hpre _ _ h1).bind fun _ h2 =>
  (h.c579 hp hc m hpre _ _ h2).bind fun _ h3 =>
  (h.c587 hp hc m hpre _ _ h3).bind fun _ h4 =>
  (h.c595 hp hc m hpre _ _ h4).bind fun _ h5 =>
  (h.c647 hp hc m hpre _ _ h5).bind fun _ h6 =>
  (h.c653 hp hc m hpre _ _ h6).bind fun _ h7 =>
  (h.c663 hp hc m hpre _ _ h7).bind fun _ h8 => h.c671 hp hc m hpre _ _ h8

end

end

end X86.Pilot.NodeAggCuts
