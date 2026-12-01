module

public import X86.Pilot.ToBytesPhCuts

/-!
# `write_phase`: the cuts of the positions, the leaves and the levels

`distinct` complete (`DV` at `dIdx m p`) at every cut. The positions' loop at path `i` (`A266`), past it (`A284`);
the leaves' loop at distinct path `j` (`A314`), inside its leaf at word `w` (`A328`), past them (`A343`); the levels'
loop at level `l` (`A351`); a level's collection at distinct path `i` (`A382`, `nodes` at `nb`), the dedup's scan at
node `j` (`A411`: no repeat before), its compaction reading node `r` with `w` kept (`A485`), the nodes' loop at node
`t` (`A430`), its binary search (`A442`) and last probe (`A453`), past the level (`A466`); the phase's end (`A501`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.ToBytesSort
open X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The positions' loop** (266) at path `i`. -/
structure A266 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 266)
  lt : p < phasesN m
  hi : i < phN m p
  rsp : rspOf st.data = fa m 16
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (56 * i)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r13 : st.data.regs.get64 .r13 = fa m 32
  r14 : st.data.regs.get64 .r14 = fa m 120
  rbp : st.data.regs.get64 .rbp = 513
  mid : Mid G (ws266 m p c q) m (b266 m p i) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Past the positions** (284). -/
structure A284 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 284)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  r13 : st.data.regs.get64 .r13 = fa m 32
  r14 : st.data.regs.get64 .r14 = fa m 120
  rbp : st.data.regs.get64 .rbp = 513
  mid : Mid G (ws266 m p c q) m (b266 m p (phN m p)) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **The leaves' loop** (314) at distinct path `j`. -/
structure A314 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 314)
  lt : p < phasesN m
  hj : j < dN m p
  rsp : rspOf st.data = fa m 16
  rdx : st.data.regs.get64 .rdx = q + BitVec.ofNat 64 (8 * j)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (zerosOf m p)
  mid : Mid G (ws314 m p c q) m (b314 m p j) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Inside distinct leaf `j`** (328) at word `w`. -/
structure A328 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (j w : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 328)
  lt : p < phasesN m
  hj : j < dN m p
  zw : zerosOf m p ≤ w
  hw : w < (path m p (dAt m p j)).leaf.length
  rsp : rspOf st.data = fa m 16
  r14 : st.data.regs.get64 .r14 = leafP m p (dAt m p j)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (8 * w)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (8 * (path m p (dAt m p j)).leaf.length)
  r13 : st.data.regs.get64 .r13 = fa m 120
  r12 : st.data.regs.get64 .r12 = fa m 32
  rbp : st.data.regs.get64 .rbp = fa m 40
  mid : Mid G (ws314 m p c q ++ [(24, q + BitVec.ofNat 64 (8 * (j + 1)))]) m (b328 m p j w) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Past the leaves** (343). -/
structure A343 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 343)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  mid : Mid G (ws314 m p c q) m (b314 m p (dN m p)) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- The registers the levels' loop keeps. -/
structure LRegs (m : MachineData) (d : MachineData) : Prop where
  r13 : d.regs.get64 .r13 = fa m 64
  r14 : d.regs.get64 .r14 = fa m 120

/-- **The levels' loop** (351) at level `l`. -/
structure A351 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 351)
  lt : p < phasesN m
  hl : l < heightOf m p
  rsp : rspOf st.data = fa m 16
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 l
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (dN m p)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * dN m p)
  regs : LRegs m st.data
  mid : Mid G (ws351 m p c q) m (b351 m p l) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **A level's collection** (382) at distinct path `i`, `nodes` at `nb`. -/
structure A382 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (i : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 382)
  lt : p < phasesN m
  hl : l < heightOf m p
  hi : i < dN m p
  rsp : rspOf st.data = fa m 16
  r12 : st.data.regs.get64 .r12 = nb
  r11 : st.data.regs.get64 .r11 = q
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 (dN m p)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  rdi : st.data.regs.get64 .rdi = nb + BitVec.ofNat 64 (40 * i + 8)
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 i - 1
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 l
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 l
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (l + 1)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * dN m p)
  regs : LRegs m st.data
  mid : Mid G (ws382 m p c q nb) m (b351 m p l) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) ((esOf m p l).take i) (dN m p) [] st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **The dedup's scan** (411) at node `j`: no node before it repeats its predecessor's key. -/
structure A411 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (j : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 411)
  lt : p < phasesN m
  hl : l < heightOf m p
  hj : j + 1 < dN m p
  nd : ∀ t < j, ((esOf m p l).getD (t + 1) (0, [])).1 ≠ ((esOf m p l).getD t (0, [])).1
  rsp : rspOf st.data = fa m 16
  r8 : st.data.regs.get64 .r8 = nb + BitVec.ofNat 64 (40 * j)
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 j
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (dN m p - 2 - j)
  rcx : st.data.regs.get64 .rcx = nb + BitVec.ofNat 64 (40 * j + 80)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (dN m p - 1)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (dN m p)
  r12 : st.data.regs.get64 .r12 = nb
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b351 m p l) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) (esOf m p l) (dN m p) [] st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **The dedup's compaction** (485) reading node `r`: the first `w` nodes the dedup of the first `r`. -/
structure A485 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (r : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 485)
  lt : p < phasesN m
  hl : l < heightOf m p
  hr : r < dN m p
  w0 : 0 < (dedupByKey Prod.fst ((esOf m p l).take r)).length
  wr : (dedupByKey Prod.fst ((esOf m p l).take r)).length < r
  rsp : rspOf st.data = fa m 16
  rcx : st.data.regs.get64 .rcx = nb + BitVec.ofNat 64 (40 * r)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (dedupByKey Prod.fst ((esOf m p l).take r)).length
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (dN m p - r)
  r12 : st.data.regs.get64 .r12 = nb
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b351 m p l) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) (dedupByKey Prod.fst ((esOf m p l).take r)) r (esOf m p l) st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- The registers the nodes' loop keeps. -/
structure TRegs (m : MachineData) (p l : Nat) (nb : BitVec 64) (t : Nat) (d : MachineData) : Prop where
  rbp : d.regs.get64 .rbp = nb + BitVec.ofNat 64 (40 * t)
  r15 : d.regs.get64 .r15 = nb + BitVec.ofNat 64 (40 * (nodesOf m p l).length)
  rbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nodesOf m p l).length
  r12 : d.regs.get64 .r12 = nb

/-- **The nodes' loop** (430) at node `t`. -/
structure A430 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (t : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 430)
  lt : p < phasesN m
  hl : l < heightOf m p
  ht : t < (nodesOf m p l).length
  rsp : rspOf st.data = fa m 16
  tr : TRegs m p l nb t st.data
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b430 m p l t) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) (nodesOf m p l) (dN m p) [] st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **The nodes' binary search** (442) for node `t`'s neighbour: base `b`, size `s`, its sibling in the frame. -/
structure A442 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (t b s : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 442)
  lt : p < phasesN m
  hl : l < heightOf m p
  ht : t < (nodesOf m p l).length
  s2 : 2 ≤ s
  bs : b + s ≤ (nodesOf m p l).length
  run : bsLoop (nAt m p l) (nAt m p l t ^^^ 1) b s = bsLoop (nAt m p l) (nAt m p l t ^^^ 1) 0 (nodesOf m p l).length
  rsp : rspOf st.data = fa m 16
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nAt m p l t ^^^ 1)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 b
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 s
  sib : bytesOf st.data.dmem (fa m 32) 32 = ((nodesOf m p l).getD t (0, [])).2
  tr : TRegs m p l nb t st.data
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b430 m p l t) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) (nodesOf m p l) (dN m p) [] st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **The nodes' last probe** (453) for node `t`'s neighbour. -/
structure A453 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64) (t : Nat)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 453)
  lt : p < phasesN m
  hl : l < heightOf m p
  ht : t < (nodesOf m p l).length
  rsp : rspOf st.data = fa m 16
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (nAt m p l t ^^^ 1)
  rdx : st.data.regs.get64 .rdx =
    BitVec.ofNat 64 (bsLoop (nAt m p l) (nAt m p l t ^^^ 1) 0 (nodesOf m p l).length)
  sib : bytesOf st.data.dmem (fa m 32) 32 = ((nodesOf m p l).getD t (0, [])).2
  tr : TRegs m p l nb t st.data
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b430 m p l t) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  nbuf : NB m nb (dN m p) (nodesOf m p l) (dN m p) [] st.data.dmem
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **Past level `l`** (466): `nodes` still owned. -/
structure A466 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (l : Nat) (nb : BitVec 64)
    (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 466)
  lt : p < phasesN m
  hl : l < heightOf m p
  rsp : rspOf st.data = fa m 16
  r12 : st.data.regs.get64 .r12 = nb
  regs : LRegs m st.data
  mid : Mid G (ws411 m p c q nb l) m (b351 m p (l + 1)) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem
  buf : Buf m st.data.dmem nb (40 * dN m p)
  apQ : c.toNat ≠ 0 → Apart nb (40 * dN m p) q (c.toNat * 8)

/-- **The phase's end** (501): the vector holds the phase's bytes. -/
structure A501 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 501)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  mid : Mid G (ws501 m p c q) m (bs0 m p ++ phaseBytes (phaseOf m p)) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

end

end

end X86.Pilot.ToBytes
