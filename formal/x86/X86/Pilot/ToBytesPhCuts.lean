module

public import X86.Pilot.ToBytesPhDefs

/-!
# `write_phase`: the cuts of the insertion and of the zeros

Phase `p`, every cut with RSP at `B G m + 16`, `Mid` over the phase's slots and the vector at `bs0` (nothing of the
phase written yet), `distinct` (`DV`) at capacity `c` and pointer `q`. The insertion: its head at path `i` (`A131`,
`distinct` the first `i` paths' distinct ones), the binary search's head (`A145`, base `b` and size `s`), its last
probe (`A156`), the insertion at position `pos` (`A161`); past it (`A191`). The zeros: the first distinct leaf's loop
(`A203`), past it (`A215`, its zeros `z0`), the other leaves' loop (`A223`: distinct path `t + 1` next, `z` the least so
far; `A234` inside its leaf), past them (`A251`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.ToBytesSort
open X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The insertion's distinct paths after `i` paths. -/
abbrev dlI (m : MachineData) (p i : Nat) : List Nat := distinctOf (pkey m p) i

/-- **The insertion's head** (131) at path `i`. -/
structure A131 (k : Nat) (m : MachineData) (p i : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 131)
  lt : p < phasesN m
  hi : i < phN m p
  rsp : rspOf st.data = fa m 16
  rbp : st.data.regs.get64 .rbp = pA m p i
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dlI m p i).length
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (ws131 m p c q (dlI m p i).length) m (bs0 m p) st.data
  dv : DV m p c q (dlI m p i) st.data.dmem

/-- **The binary search's head** (145) for path `i`: base `b`, size `s`. -/
structure A145 (k : Nat) (m : MachineData) (p i : Nat) (c q : BitVec 64) (b s : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 145)
  lt : p < phasesN m
  hi : i < phN m p
  s2 : 2 ≤ s
  bs : b + s ≤ (dlI m p i).length
  run : bsLoop (kAt m p (dlI m p i)) (pkey m p i) b s =
    bsLoop (kAt m p (dlI m p i)) (pkey m p i) 0 (dlI m p i).length
  rsp : rspOf st.data = fa m 16
  rax : st.data.regs.get64 .rax = idxW m p i
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 b
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 s
  rbp : st.data.regs.get64 .rbp = pA m p i
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dlI m p i).length
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (ws131 m p c q (dlI m p i).length) m (bs0 m p) st.data
  dv : DV m p c q (dlI m p i) st.data.dmem

/-- **The search's last probe** (156) for path `i`: the base the loop leaves. -/
structure A156 (k : Nat) (m : MachineData) (p i : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 156)
  lt : p < phasesN m
  hi : i < phN m p
  pos : 0 < (dlI m p i).length
  rsp : rspOf st.data = fa m 16
  rax : st.data.regs.get64 .rax = idxW m p i
  r15 : st.data.regs.get64 .r15 =
    BitVec.ofNat 64 (bsLoop (kAt m p (dlI m p i)) (pkey m p i) 0 (dlI m p i).length)
  rbp : st.data.regs.get64 .rbp = pA m p i
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dlI m p i).length
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (ws131 m p c q (dlI m p i).length) m (bs0 m p) st.data
  dv : DV m p c q (dlI m p i) st.data.dmem

/-- **The insertion** (161) of path `i` at position `pos`: no distinct path has its position, `pos` of them a smaller
one. -/
structure A161 (k : Nat) (m : MachineData) (p i : Nat) (c q : BitVec 64) (pos : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 161)
  lt : p < phasesN m
  hi : i < phN m p
  new : ∀ x ∈ dlI m p i, pkey m p x ≠ pkey m p i
  ins : pos = ((dlI m p i).takeWhile fun x => decide (pkey m p x < pkey m p i)).length
  rsp : rspOf st.data = fa m 16
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 pos
  rbp : st.data.regs.get64 .rbp = pA m p i
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dlI m p i).length
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (ws131 m p c q (dlI m p i).length) m (bs0 m p) st.data
  dv : DV m p c q (dlI m p i) st.data.dmem

/-- **Past the insertion** (191): `distinct` complete. -/
structure A191 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 191)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  r9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (dN m p)
  r10 : st.data.regs.get64 .r10 = q
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : st.data.regs.get64 .rbx = phP m p
  r14 : st.data.regs.get64 .r14 = fa m 36
  mid : Mid G (wsZ m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- The registers the zeros' loops keep. -/
structure ZRegs (m : MachineData) (p : Nat) (q : BitVec 64) (d : MachineData) : Prop where
  r9 : d.regs.get64 .r9 = BitVec.ofNat 64 (dN m p)
  r10 : d.regs.get64 .r10 = q
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (56 * phN m p)
  rbx : d.regs.get64 .rbx = phP m p
  r13 : d.regs.get64 .r13 = fa m 32
  r14 : d.regs.get64 .r14 = fa m 36
  rbp : d.regs.get64 .rbp = 513

/-- **The first distinct leaf's loop** (203) at word `j`: the words before it zero. -/
structure A203 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 203)
  lt : p < phasesN m
  hj : j < (path m p (dAt m p 0)).leaf.length
  zs : ∀ u < j, (path m p (dAt m p 0)).leaf.getD u 0 = 0
  rsp : rspOf st.data = fa m 16
  rcx : st.data.regs.get64 .rcx = leafP m p (dAt m p 0)
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 j
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * ((path m p (dAt m p 0)).leaf.length - j))
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (path m p (dAt m p 0)).leaf.length
  regs : ZRegs m p q st.data
  mid : Mid G (wsZ m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Past the first distinct leaf** (215): its zeros. -/
structure A215 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 215)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (lz (path m p (dAt m p 0)))
  regs : ZRegs m p q st.data
  mid : Mid G (wsZ m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- The least zeros of the first `t` distinct leaves. -/
def zUpTo (m : MachineData) (p t : Nat) : Nat :=
  ((((dIdx m p).take t).map fun j => lz (path m p j)).min?).getD 0

/-- **The other leaves' loop** (223): distinct path `t + 1` next, `z` the least zeros of the first `t + 1`. -/
structure A223 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (t : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 223)
  lt : p < phasesN m
  ht : t + 1 < dN m p
  rsp : rspOf st.data = fa m 16
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 t
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (dN m p - 1)
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (zUpTo m p (t + 1))
  regs : ZRegs m p q st.data
  mid : Mid G (ws223 m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Inside distinct leaf `t + 1`** (234) at word `j`: the words before it zero. -/
structure A234 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (t j : Nat) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 234)
  lt : p < phasesN m
  ht : t + 1 < dN m p
  hj : j < (path m p (dAt m p (t + 1))).leaf.length
  zs : ∀ u < j, (path m p (dAt m p (t + 1))).leaf.getD u 0 = 0
  rsp : rspOf st.data = fa m 16
  rsi : st.data.regs.get64 .rsi = leafP m p (dAt m p (t + 1))
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 j
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * ((path m p (dAt m p (t + 1))).leaf.length - j))
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (path m p (dAt m p (t + 1))).leaf.length
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 t
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (dN m p - 1)
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (zUpTo m p (t + 1))
  regs : ZRegs m p q st.data
  mid : Mid G (ws223 m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

/-- **Past the zeros** (251). -/
structure A251 (k : Nat) (m : MachineData) (p : Nat) (c q : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 251)
  lt : p < phasesN m
  rsp : rspOf st.data = fa m 16
  r11 : st.data.regs.get64 .r11 = BitVec.ofNat 64 (zerosOf m p)
  regs : ZRegs m p q st.data
  mid : Mid G (ws223 m p c q) m (bs0 m p) st.data
  dv : DV m p c q (dIdx m p) st.data.dmem

end

end

end X86.Pilot.ToBytes
