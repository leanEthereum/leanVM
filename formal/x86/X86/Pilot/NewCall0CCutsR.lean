module

public import X86.Pilot.NewCall0CCuts

/-!
# `New_call`: a child slot's cuts, the replay's

The walks' starts from `Sponge::new`'s return (87) to `replay_whir`'s (1858), and the error's frees (1798,
1804, 1809, 1617, 1620): each cut its address, `CB`, its loop indices (below `2 ^ 64`) and the frame pointers its walk's
start state assumes. Written by `scratchpad/nc0c/gen.py`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model

@[expose] public section

variable [AllocModel] [XHost]

/-- Back from `Sponge::new` (87). -/
structure X87 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 87)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592

/-- A loop's head, at `j` (97). -/
structure X97 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 97)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592

/-- Back from `next_scalar`, at `j` (102). -/
structure X102 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 102)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 592

/-- Back from `malloc` (1193). -/
structure X1193 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1193)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- A loop's head, at `c` (1218). -/
structure X1218 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1218)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `__rust_alloc` (1267). -/
structure X1267 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1267)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- A loop's head, at `c` (1296). -/
structure X1296 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1296)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `skip_scalars` (1323). -/
structure X1323 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1323)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `grind_check` (1553). -/
structure X1553 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1553)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `skip_samples` (1560). -/
structure X1560 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1560)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `next_scalar` (1563). -/
structure X1563 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1563)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- A loop's head, at `c` (1572). -/
structure X1572 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1572)
  cb : CB m i d0 st
  lt : c < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `grind_check` (1612). -/
structure X1612 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1612)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `skip_samples` (1649). -/
structure X1649 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1649)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- Back from `skip_scalars` (1652). -/
structure X1652 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1652)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 1232

/-- A loop's head, at `t` (1661). -/
structure X1661 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1661)
  cb : CB m i d0 st
  lt : t < 18446744073709551616

/-- Back from `Sponge::sample`, at `t` (1667). -/
structure X1667 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1667)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232

/-- Back from `replay_sumcheck`, at `t` (1678). -/
structure X1678 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1678)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232

/-- Back from `skip_scalars`, at `t` (1684). -/
structure X1684 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1684)
  cb : CB m i d0 st
  lt : t < 18446744073709551616
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232

/-- A loop's head, at `t`, `s` (1694). -/
structure X1694 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1694)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616

/-- Back from `Sponge::sample`, at `t`, `s` (1697). -/
structure X1697 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1697)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616

/-- Back from `grow_one`, at `t`, `s` (1703). -/
structure X1703 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1703)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616

/-- Back from `memmove`, at `t`, `s` (1717). -/
structure X1717 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (s : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 1717)
  cb : CB m i d0 st
  lt : t < 18446744073709551616 ∧ s < 18446744073709551616

/-- Back from `free`, at `t` (1731). -/
structure X1731 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1731)
  cb : CB m i d0 st
  lt : t < 18446744073709551616

/-- Back from `skip_scalars` (1743). -/
structure X1743 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1743)
  cb : CB m i d0 st

/-- Back from `replay_sumcheck` (1754). -/
structure X1754 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1754)
  cb : CB m i d0 st

/-- Back from `next_scalar` (1759). -/
structure X1759 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1759)
  cb : CB m i d0 st

/-- Back from `Sponge::sample` (1773). -/
structure X1773 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1773)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `replay_sumcheck` (1788). -/
structure X1788 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1788)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- A loop's head, at `w` (1820). -/
structure X1820 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1820)
  cb : CB m i d0 st
  lt : w < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `skip_scalars`, at `w` (1825). -/
structure X1825 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1825)
  cb : CB m i d0 st
  lt : w < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `Sponge::sample` (1833). -/
structure X1833 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1833)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `replay_keccak` (1840). -/
structure X1840 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1840)
  cb : CB m i d0 st
  r12 : st.data.regs.get64 .r12 = R m + BitVec.ofNat 64 1232
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `grind_check` (1846). -/
structure X1846 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1846)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `skip_samples` (1852). -/
structure X1852 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1852)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232

/-- Back from `Sponge::sample` (1854). -/
structure X1854 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1854)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232

/-- Back from `replay_whir` (1858). -/
structure X1858 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1858)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232

/-- Back from `free` (1798). -/
structure X1798 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1798)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `free` (1804). -/
structure X1804 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1804)
  cb : CB m i d0 st
  r15 : st.data.regs.get64 .r15 = R m + BitVec.ofNat 64 1232

/-- Back from `free` (1809). -/
structure X1809 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1809)
  cb : CB m i d0 st

/-- Back from `free` (1617). -/
structure X1617 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1617)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

/-- Back from `free` (1620). -/
structure X1620 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1620)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1247

end

end X86.Pilot.NewCall0CCuts
