module

public import X86.Pilot.NewCall0CTq

/-!
# `New_call`: a child slot's cuts, the replay's

The walks' starts from `Sponge::new`'s return (87) to `replay_whir`'s (1858), and the error's frees (1798,
1804, 1809, 1617, 1620): each cut its address, `CB`, its loop indices (below `2 ^ 64`) and the frame pointers its walk's
start state assumes, RBP one, and the model state (`scratchpad/nc0c/extra.py`). Written by
`scratchpad/nc0c/gen.py`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `Sponge::new` (87). -/
structure X87 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 87)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  rbx : st.data.regs.get64 .rbx = prA m i
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  sp : SpongeModel.spongeOf st.data.dmem (T m) = s0 m i
  gnd : word st.data.dmem (T m) = 0
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- A loop's head, at `j` (97). -/
structure X97 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 97)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  j8 : j < 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * j)
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  jl : j ≤ (cIn m i).z.L
  tm : TM m i (annS m i j, j, 0) st.data.dmem
  an : Ann m i j st.data.dmem
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- Back from `next_scalar`, at `j` (102). -/
structure X102 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 102)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  j8 : j < 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * j)
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  jl : j ≤ (cIn m i).z.L
  an : Ann m i j st.data.dmem
  ok : j < (cIn m i).z.L → word st.data.dmem (R m + BitVec.ofNat 64 592) = 0 ∧ word st.data.dmem (R m + BitVec.ofNat
    64 600) = RVKc.c0 (cIn m i).z j ∧ word st.data.dmem (R m + BitVec.ofNat 64 608) = RVKc.c1 (cIn m i).z j ∧ TM m i
    (annS m i (j + 1), j + 1, 0) st.data.dmem
  er : (cIn m i).z.L ≤ j → word st.data.dmem (R m + BitVec.ofNat 64 592) = 1
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- Back from `malloc` (1193). -/
structure X1193 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1193)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  l8 : 8 ≤ (cIn m i).z.L
  tm : TM m i (annS m i 8, 8, 0) st.data.dmem
  an : Ann m i 8 st.data.dmem
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  r15 : st.data.regs.get64 .r15 = RVKc.c0 (cIn m i).z 0
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rax) 48
  nz : st.data.regs.get64 .rax ≠ 0
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- A loop's head, at `c` (1218). -/
structure X1218 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1218)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  c6 : c ≤ 6
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * c)
  rax : st.data.regs.get64 .rax = st.data.regs.get64 .rbx + BitVec.ofNat 64 48
  rdx : st.data.regs.get64 .rdx = RVKc.c0 (cIn m i).z 7
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl)
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  r15 : st.data.regs.get64 .r15 = RVKc.c0 (cIn m i).z 0
  l8 : 8 ≤ (cIn m i).z.L
  tm : TM m i (annS m i 8, 8, 0) st.data.dmem
  an : Ann m i 8 st.data.dmem
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  ck : ∀ k < c, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- Back from `__rust_alloc` (1267). -/
structure X1267 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1267)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl - 4)
  r14 : st.data.regs.get64 .r14 = word m.dmem (gA m + BitVec.ofNat 64 120)
  r15 : st.data.regs.get64 .r15 = RVKc.c0 (cIn m i).z 0
  l8 : 8 ≤ (cIn m i).z.L
  tm : TM m i (annS m i 8, 8, 0) st.data.dmem
  an : Ann m i 8 st.data.dmem
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  lb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  ck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (st.data.regs.get64 .rax) 48
  nz : st.data.regs.get64 .rax ≠ 0
  ap : Apart (st.data.regs.get64 .rbx) 48 (st.data.regs.get64 .rax) 48
  w592 : word st.data.dmem (R m + BitVec.ofNat 64 592) = st.data.regs.get64 .rbx
  w600 : word st.data.dmem (R m + BitVec.ofNat 64 600) = st.data.regs.get64 .rbx + BitVec.ofNat 64 48
  w608 : word st.data.dmem (R m + BitVec.ofNat 64 608) = 0
  w616 : word st.data.dmem (R m + BitVec.ofNat 64 616) = BitVec.ofNat 64 6
  w672 : word st.data.dmem (R m + BitVec.ofNat 64 672) = 0
  w680 : word st.data.dmem (R m + BitVec.ofNat 64 680) = 0
  fl : ∀ k < 6, word st.data.dmem (R m + BitVec.ofNat 64 (624 + 8 * k)) = word m.dmem (KeccakF.tbl fL + BitVec.ofNat
    64 (8 * k))
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- A loop's head, at `c` (1296). -/
structure X1296 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1296)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  c6 : c < 6
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * c)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (wsum (cIn m i) c)
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (hsM (cIn m i).z 5)
  r15 : st.data.regs.get64 .r15 = RVKc.c0 (cIn m i).z 0
  l8 : 8 ≤ (cIn m i).z.L
  tm : TM m i (annS m i 8, 8, 0) st.data.dmem
  an : Ann m i 8 st.data.dmem
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  lb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  ck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (st.data.regs.get64 .rdi) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (st.data.regs.get64 .rdi) 48
  hw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rdi + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (hsM (cIn m
    i).z k)
  w64 : word st.data.dmem (R m + BitVec.ofNat 64 64) = RVKc.c0 (cIn m i).z 0
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (Nat.log2 (cIn m i).bl - 4)
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

/-- Back from `skip_scalars` (1323). -/
structure X1323 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1323)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  ok : ∀ y, rp1 m i = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st.data.dmem
  er : rp1 m i = none → st.data.regs.get64 .rax = BitVec.ofNat 64 2
  hs : HB m i d0 st

/-- Back from `grind_check` (1553). -/
structure X1553 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1553)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  ok : ∀ y, rp2 m i = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TG m i y st.data.dmem
  er : rp2 m i = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615
  hs : HB m i d0 st

/-- Back from `skip_samples` (1560). -/
structure X1560 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1560)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  y3 : ∃ y, rp3 m i = some y ∧ TM m i y st.data.dmem
  hs : HB m i d0 st

/-- Back from `next_scalar` (1563). -/
structure X1563 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1563)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  ok : ∀ y, rp4 m i = some y → word st.data.dmem (R m + BitVec.ofNat 64 592) = 0 ∧ TM m i y st.data.dmem
  er : rp4 m i = none → word st.data.dmem (R m + BitVec.ofNat 64 592) = 1
  hs : HB m i d0 st

/-- A loop's head, at `c` (1572). -/
structure X1572 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1572)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  c6 : c < 6
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (8 * c)
  rdi : st.data.regs.get64 .rdi = word st.data.dmem (R m + BitVec.ofNat 64 32)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (bsum (cIn m i) c)
  tm : ∃ y, rp4 m i = some y ∧ TM m i y st.data.dmem
  hs : HB m i d0 st

/-- Back from `grind_check` (1612). -/
structure X1612 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1612)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  ok : ∀ y, rp5 m i = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TG m i y st.data.dmem
  er : rp5 m i = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (bsum (cIn m i) 6)
  w80 : word st.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (busDepth (szOf m i))
  hs : HB m i d0 st

/-- Back from `skip_samples` (1649). -/
structure X1649 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1649)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  y6 : ∃ y, rp6 m i = some y ∧ TM m i y st.data.dmem
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (bsum (cIn m i) 6)
  w80 : word st.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (busDepth (szOf m i))
  hs : HB m i d0 st

/-- Back from `skip_scalars` (1652). -/
structure X1652 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1652)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  ok : ∀ y, rp7 m i = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st.data.dmem
  er : rp7 m i = none → st.data.regs.get64 .rax = BitVec.ofNat 64 2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (bsum (cIn m i) 6)
  w80 : word st.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (busDepth (szOf m i))
  hs : HB m i d0 st

/-- A loop's head, at `t` (1661). -/
structure X1661 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1661)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  ly : ∃ l pt x, LyAt m i t l pt x ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 l ∧ TM m i x st.data.dmem ∧ VF m d0 480
    pt st
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `Sponge::sample`, at `t` (1667). -/
structure X1667 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1667)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232
  ly : ∃ l pt x, LyAt m i t l pt x ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 (l % 2) ∧ word st.data.dmem (vA m 80) =
    BitVec.ofNat 64 l ∧ TM m i (smp1 x) st.data.dmem ∧ VF m d0 480 pt st
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `replay_sumcheck`, at `t` (1678). -/
structure X1678 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1678)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232
  ly : ∃ l pt x, LyAt m i t l pt x ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 (l % 2) ∧ word st.data.dmem (vA m 80) =
    BitVec.ofNat 64 l ∧ VF m d0 480 pt st ∧ VA m 480 592 st ∧ (∀ r, rscL m i l pt x = some r → st.data.regs.get64 .rax
    = BitVec.ofNat 64 18446744073709551615 ∧ TM m i r.2 st.data.dmem ∧ VF m d0 592 r.1 st) ∧ (rscL m i l pt x = none →
    st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615 ∧ ∃ xs, VF m d0 592 xs st)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `skip_scalars`, at `t` (1684). -/
structure X1684 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1684)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232
  ly : ∃ l pt x r, LyAt m i t l pt x ∧ rscL m i l pt x = some r ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 (l % 2) ∧
    word st.data.dmem (vA m 80) = BitVec.ofNat 64 l ∧ VF m d0 480 pt st ∧ VF m d0 592 r.1 st ∧ VA m 480 592 st ∧ (∀ y,
    skL m i l r.2 = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st.data.dmem) ∧
    (skL m i l r.2 = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- A loop's head, at `t`, `s` (1694). -/
structure X1694 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1694)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧ st.data.regs.get64
    .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VF m d0 592 ((smps s y).1 ++ r.1) st ∧ TM m i (smps s y).2 st.data.dmem
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `Sponge::sample`, at `t`, `s` (1697). -/
structure X1697 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1697)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧ st.data.regs.get64
    .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VF m d0 592 ((smps s y).1 ++ r.1) st ∧ TM m i (smps (s + 1) y).2
    st.data.dmem ∧ (st.data.regs.get64 .rax, st.data.regs.get64 .rdx) = (X86.Model.Sponge.sample (smps s y).2.1).2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `grow_one`, at `t`, `s` (1703). -/
structure X1703 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1703)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧ st.data.regs.get64
    .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VF m d0 592 ((smps s y).1 ++ r.1) st ∧ r.1.length + s < PushKit.capAt
    st.data.dmem (vA m 592) ∧ TM m i (smps (s + 1) y).2 st.data.dmem ∧ (st.data.regs.get64 .r15, st.data.regs.get64
    .r13) = (X86.Model.Sponge.sample (smps s y).2.1).2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- A loop's head, at `t`, `s` (1705). -/
structure X1705 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1705)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧ st.data.regs.get64
    .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VF m d0 592 ((smps s y).1 ++ r.1) st ∧ r.1.length + s < PushKit.capAt
    st.data.dmem (vA m 592) ∧ TM m i (smps (s + 1) y).2 st.data.dmem ∧ (st.data.regs.get64 .rax, st.data.regs.get64
    .rdx) = (X86.Model.Sponge.sample (smps s y).2.1).2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `memmove`, at `t`, `s` (1717). -/
structure X1717 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1717)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y w, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧
    st.data.regs.get64 .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VH m d0 592 (r.1.length + s) st ∧ r.1.length + s <
    PushKit.capAt st.data.dmem (vA m 592) ∧ PushKit.elems st.data.dmem (PushKit.ptrAt st.data.dmem (vA m 592)) 2
    (r.1.length + s + 1) = ews ((smps s y).1 ++ w :: r.1) ∧ st.data.regs.get64 .r15 = PushKit.ptrAt st.data.dmem (vA m
    592) + BitVec.ofNat 64 (16 * s) ∧ TM m i (smps (s + 1) y).2 st.data.dmem ∧ (st.data.regs.get64 .r13, word
    st.data.dmem (vA m 88)) = (X86.Model.Sponge.sample (smps s y).2.1).2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- A loop's head, at `t`, `s` (1719). -/
structure X1719 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1719)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616
  ly : ∃ l pt x r y w, LyIn m i d0 t s l pt x r y st ∧ st.data.regs.get64 .r14 = BitVec.ofNat 64 s ∧
    st.data.regs.get64 .rbp = BitVec.ofNat 64 (r.1.length + s) ∧ VH m d0 592 (r.1.length + s) st ∧ r.1.length + s <
    PushKit.capAt st.data.dmem (vA m 592) ∧ PushKit.elems st.data.dmem (PushKit.ptrAt st.data.dmem (vA m 592)) 2
    (r.1.length + s + 1) = ews ((smps s y).1 ++ w :: r.1) ∧ st.data.regs.get64 .r15 = PushKit.ptrAt st.data.dmem (vA m
    592) + BitVec.ofNat 64 (16 * s) ∧ TM m i (smps (s + 1) y).2 st.data.dmem ∧ (st.data.regs.get64 .rax,
    st.data.regs.get64 .rdx) = (X86.Model.Sponge.sample (smps s y).2.1).2
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- A loop's head, at `t` (1727). -/
structure X1727 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1727)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  ly : ∃ l pt x pt2 x2, LyAt m i t l pt x ∧ layer1 (cIn m i).z l pt x = some (pt2, x2) ∧ word st.data.dmem (vA m 80) =
    BitVec.ofNat 64 l ∧ word st.data.dmem (vA m 56) = BitVec.ofNat 64 (stp l) ∧ VF m d0 480 pt st ∧ VF m d0 592 pt2 st
    ∧ VA m 480 592 st ∧ TM m i x2 st.data.dmem
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `free`, at `t` (1731). -/
structure X1731 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1731)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  ly : ∃ l pt x pt2 x2, LyAt m i t l pt x ∧ layer1 (cIn m i).z l pt x = some (pt2, x2) ∧ word st.data.dmem (vA m 80) =
    BitVec.ofNat 64 l ∧ word st.data.dmem (vA m 56) = BitVec.ofNat 64 (stp l) ∧ VF m d0 592 pt2 st ∧ TM m i x2
    st.data.dmem
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `skip_scalars` (1743). -/
structure X1743 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1743)
  cb : CB m i d0 st
  ly : ∃ x7 pt x, rp7 m i = some x7 ∧ layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt, x) ∧ VF m d0 480
    pt st ∧ (∀ y, skS (cIn m i).z 5 x = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m
    i y st.data.dmem) ∧ (skS (cIn m i).z 5 x = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `replay_sumcheck` (1754). -/
structure X1754 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1754)
  cb : CB m i d0 st
  ly : ∃ x7 pt x y, rp7 m i = some x7 ∧ layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt, x) ∧ skS (cIn m
    i).z 5 x = some y ∧ (∀ r, rsc (cIn m i).z 3 4 y = some r → st.data.regs.get64 .rax = BitVec.ofNat 64
    18446744073709551615 ∧ TM m i r.2 st.data.dmem ∧ VF m d0 480 (pt.take (szOf m i).lb ++ r.1) st) ∧ (rsc (cIn m i).z
    3 4 y = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615 ∧ ∃ n, VH m d0 480 n st)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `next_scalar` (1759). -/
structure X1759 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1759)
  cb : CB m i d0 st
  ly : ∃ r, bq m i = some r ∧ VF m d0 480 r.1 st ∧ (∀ w, ns (cIn m i).z r.2 = some w → word st.data.dmem (R m +
    BitVec.ofNat 64 592) = 0 ∧ TM m i w st.data.dmem) ∧ (ns (cIn m i).z r.2 = none → word st.data.dmem (R m +
    BitVec.ofNat 64 592) = 1)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `Sponge::sample` (1773). -/
structure X1773 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1773)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  ly : ∃ r w, bq m i = some r ∧ ns (cIn m i).z r.2 = some w ∧ VF m d0 480 r.1 st ∧ TM m i (smp1 w) st.data.dmem ∧
    st.data.regs.get64 .r14 = word st.data.dmem (R m + BitVec.ofNat 64 480) ∧ st.data.regs.get64 .rbp = BitVec.ofNat
    64 r.1.length ∧ word st.data.dmem (R m + BitVec.ofNat 64 56) = word st.data.dmem (R m + BitVec.ofNat 64 488) ∧
    st.data.regs.get64 .r15 = word st.data.dmem (R m + BitVec.ofNat 64 32)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- Back from `replay_sumcheck` (1788). -/
structure X1788 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1788)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  ly : ∃ r w, bq m i = some r ∧ ns (cIn m i).z r.2 = some w ∧ VF m d0 480 r.1 st ∧ st.data.regs.get64 .r14 = word
    st.data.dmem (R m + BitVec.ofNat 64 480) ∧ st.data.regs.get64 .rbp = BitVec.ofNat 64 r.1.length ∧ word
    st.data.dmem (R m + BitVec.ofNat 64 56) = word st.data.dmem (R m + BitVec.ofNat 64 488) ∧ (∀ y, rs (cIn m i).z 4
    ((szOf m i).hs.foldl max 0) (smp1 w) = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧
    TM m i y st.data.dmem) ∧ (rs (cIn m i).z 4 ((szOf m i).hs.foldl max 0) (smp1 w) = none → st.data.regs.get64 .rax ≠
    BitVec.ofNat 64 18446744073709551615)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HL m i d0 st

/-- A loop's head, at `w` (1820). -/
structure X1820 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1820)
  cb : CB m i d0 st
  lt : w < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  w8 : 2 ≤ w ∧ w < 8
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 w
  tq : ∃ r v x, TQ m i d0 r v st ∧ tqW m i v (w - 2) = some x ∧ TM m i x st.data.dmem
  tw : ∀ k < 6, word st.data.dmem (R m + BitVec.ofNat 64 (608 + 8 * k)) = BitVec.ofNat 64 (tableW.getD k 0)

/-- Back from `skip_scalars`, at `w` (1825). -/
structure X1825 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1825)
  cb : CB m i d0 st
  lt : w < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  w8 : 2 ≤ w ∧ w < 8
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 w
  tq : ∃ r v, TQ m i d0 r v st ∧ (∀ y, tqW m i v (w - 1) = some y → st.data.regs.get64 .rax = BitVec.ofNat 64
    18446744073709551615 ∧ TM m i y st.data.dmem) ∧ (tqW m i v (w - 1) = none → st.data.regs.get64 .rax ≠ BitVec.ofNat
    64 18446744073709551615)
  tw : ∀ k < 6, word st.data.dmem (R m + BitVec.ofNat 64 (608 + 8 * k)) = BitVec.ofNat 64 (tableW.getD k 0)

/-- Back from `Sponge::sample` (1833). -/
structure X1833 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1833)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  tq : ∃ r v x, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ TM m i x st.data.dmem

/-- Back from `replay_keccak` (1840). -/
structure X1840 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1840)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  tq : ∃ r v x, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ st.data.regs.get64 .r15 = BitVec.ofNat 64 x.2.1 ∧ (∀ y, tq2 m
    i v = some y → st.data.regs.get64 .rax = BitVec.ofNat 64 18446744073709551615 ∧ TM m i y st.data.dmem) ∧ (tq2 m i
    v = none → st.data.regs.get64 .rax ≠ BitVec.ofNat 64 18446744073709551615)

/-- Back from `grind_check` (1846). -/
structure X1846 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1846)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  tq : ∃ r v x y, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ tq2 m i v = some y ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 x.2.1 ∧ st.data.regs.get64 .r12 = BitVec.ofNat 64 y.2.1 ∧ (∀ z, tq3 m i v = some z → st.data.regs.get64 .rax =
    BitVec.ofNat 64 18446744073709551615 ∧ TG m i z st.data.dmem) ∧ (tq3 m i v = none → st.data.regs.get64 .rax ≠
    BitVec.ofNat 64 18446744073709551615)

/-- Back from `skip_samples` (1852). -/
structure X1852 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1852)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  tq : ∃ r v x y z, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ tq2 m i v = some y ∧ st.data.regs.get64 .r15 =
    BitVec.ofNat 64 x.2.1 ∧ st.data.regs.get64 .r12 = BitVec.ofNat 64 y.2.1 ∧ tq4 m i v = some z ∧ TM m i z
    st.data.dmem

/-- Back from `Sponge::sample` (1854). -/
structure X1854 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1854)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  tq : ∃ r v x y z, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ tq2 m i v = some y ∧ st.data.regs.get64 .r15 =
    BitVec.ofNat 64 x.2.1 ∧ st.data.regs.get64 .r12 = BitVec.ofNat 64 y.2.1 ∧ tq5 m i v = some z ∧ TM m i z
    st.data.dmem

/-- Back from `replay_whir` (1858). -/
structure X1858 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1858)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  tq : ∃ r v x y, TQ m i d0 r v st ∧ tq1 m i v = some x ∧ tq2 m i v = some y ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 x.2.1 ∧ st.data.regs.get64 .r12 = BitVec.ofNat 64 y.2.1 ∧ (∀ z, tq6 m i v = some z → st.data.regs.get64 .rax =
    BitVec.ofNat 64 18446744073709551615 ∧ TM m i z st.data.dmem) ∧ (tq6 m i v = none → st.data.regs.get64 .rax ≠
    BitVec.ofNat 64 18446744073709551615)
  pr : word st.data.dmem (R m + BitVec.ofNat 64 1560) = prA m i

/-- An error past the bus (1790). -/
structure X1790 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1790)
  cb : CB m i d0 st
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  v1 : ∃ n, VH m d0 480 n st
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (R m + BitVec.ofNat 64 480)
  w56 : word st.data.dmem (R m + BitVec.ofNat 64 56) = word st.data.dmem (R m + BitVec.ofNat 64 488)

/-- Back from `free` (1798). -/
structure X1798 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1798)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48

/-- A loop's head (1799). -/
structure X1799 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1799)
  cb : CB m i d0 st
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  v1 : ∃ n, VH m d0 480 n st
  v2 : ∃ n, VH m d0 592 n st
  va : VA m 480 592 st

/-- Back from `free` (1804). -/
structure X1804 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1804)
  cb : CB m i d0 st
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  v1 : ∃ n, VH m d0 480 n st

/-- Back from `free` (1809). -/
structure X1809 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1809)
  cb : CB m i d0 st
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48

/-- The heights' `free` (1615). -/
structure X1615 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1615)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (st.data.regs.get64 .rdi) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (st.data.regs.get64 .rdi) 48

/-- Back from `free` (1617). -/
structure X1617 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1617)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  nr : chRes m i = none
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48

/-- Back from `free` (1620). -/
structure X1620 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1620)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 1
  nr : chRes m i = none

end

end X86.Pilot.NewCall0CCuts
