module

public import X86.Pilot.ProjFe
public import X86.Pilot.ProjAcc

/-!
# `Terms::project`: the summing loop's and the frees' cuts

All over `d0`, the memory at `A92`. The summing loop's head before task `t` (`H99`) and its inner head before element
`i` (`I122`): RSP, the frame, only the rows written since `d0` (`LM`), the registers (`LR`), the rows (`RowsAt`). The
frees' state before part `b` (`FS`): only the rows, the result, the stack, the registry and the parts' buffers before
`b` written since `d0`; data memory and the registry kept but there; the rows summed, the result written; at the frees'
head (`F144`) and before the last free (`C160`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The loops' memory**: RSP, the frame, only the rows written since `d0`, its data memory kept. -/
structure LM (m : MachineData) (c q : BitVec 64) (d0 : DataMem) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws5 m c q) d
  same : SameOutside d0 d.dmem (InRange q (16 * (nSeq m * row m)))
  kept : Kept d0 d.dmem

/-- **The loop's registers** before task `t`. -/
structure LR (m : MachineData) (p q : BitVec 64) (t : Nat) (d : MachineData) : Prop where
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 t
  r8 : d.regs.get64 .r8 = p + BitVec.ofNat 64 (24 * t)
  r12 : d.regs.get64 .r12 = p + BitVec.ofNat 64 (24 * tot m)
  rsi : d.regs.get64 .rsi = q
  rdi : d.regs.get64 .rdi = BitVec.ofNat 64 (nSeq m * row m)
  rbp : d.regs.get64 .rbp = rowW m
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (tot m)
  r15 : d.regs.get64 .r15 = p

/-- **The loop's head** before task `t`. -/
structure H99 (k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 99)
  lm : LM m c q d0 st.data
  lr : LR m p q t st.data
  rows : RowsAt X m q t 0 st.data.dmem
  lt : t < tot m

/-- **The inner loop's head** before element `i` of task `t`. -/
structure I122 (k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (t i : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 122)
  lm : LM m c q d0 st.data
  lr : LR m p q t st.data
  rows : RowsAt X m q t i st.data.dmem
  lt : t < tot m
  il : i < row m
  rax : st.data.regs.get64 .rax = q + BitVec.ofNat 64 (16 * (t / nR m * row m))
  r10 : st.data.regs.get64 .r10 = BitVec.ofNat 64 i
  r9 : st.data.regs.get64 .r9 = pptr d0 p t + BitVec.ofNat 64 (16 * i + 8)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (row m - i)

/-- Part `b'`'s buffer for some `b' < b`. -/
def Freed (d0 : DataMem) (p : BitVec 64) (b : Nat) (a : BitVec 64) : Prop :=
  ∃ b' < b, pcap d0 p b' ≠ 0 ∧ InRange (pptr d0 p b') (16 * (pcap d0 p b').toNat) a

/-- **The frees' state** before part `b`. -/
structure FS (D : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (b : Nat) (d : MachineData) :
    Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws5 m c q) d
  same : SameOutside d0 d.dmem (fun a => InRange q (16 * (nSeq m * row m)) a ∨ InRange (resP m) 24 a ∨
    InRange (K D X m) (Z D X) a ∨ InRange base size a ∨ Freed d0 p b a)
  kept : ∀ a, (d0.get? a).isSome → ¬Freed d0 p b a → (d.dmem.get? a).isSome
  lv : ∀ a, (∀ b' < b, pcap d0 p b' ≠ 0 → a ≠ pptr d0 p b') → live d.dmem a = live d0 a
  rows : RowsAt X m q (tot m) 0 d.dmem
  w0 : word d.dmem (resP m) = c
  w8 : word d.dmem (resP m + BitVec.ofNat 64 8) = q
  w16 : word d.dmem (resP m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nSeq m * row m)

/-- **The frees' head** before part `b`. -/
structure F144 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (b : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 144)
  fs : FS D X m p c q d0 b st.data
  lt : b < tot m
  rbx : st.data.regs.get64 .rbx = p + BitVec.ofNat 64 (24 * b + 8)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (tot m - b)
  r15 : st.data.regs.get64 .r15 = p

/-- **Before the last free**: every part's buffer freed. -/
structure C160 (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 160)
  fs : FS D X m p c q d0 (tot m) st.data
  r15 : st.data.regs.get64 .r15 = p

end

end

end X86.Pilot.Proj
