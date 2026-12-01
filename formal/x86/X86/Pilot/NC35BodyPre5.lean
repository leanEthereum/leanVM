module

public import X86.Pilot.NC35BodyPre4
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the runs' initialization loop's head

`A73` to the loop's head (91, `L91 0`): `posix_memalign`'s result checked, the runs' `Vec` (frame 1696) stored.
`L91 r`: runs `r' < r` initialized, R14 run `r`, R12 the runs left.
-/

namespace X86.Pilot.NC35BodyPre5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The initialization loop's head** (91) at run `r`. -/
structure L91 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 91)
  fx : Fx m t d0 st
  ws : WordsAt st.data.dmem (G m) (T104 m t A)
  qh : QH m t d0 st.data.dmem A.qc A.qp
  rbx : st.data.regs.get64 .rbx = ew m (tmP m) 64
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (rgN m - r)
  r14 : st.data.regs.get64 .r14 = runA A r
  lt : r < rgN m
  heap : Heap m t d0 st.data.dmem A
  init : RunsInit st.data.dmem A.rp r

omit [AllocModel] [XHostV] in
theorem eax0 {x : BitVec 64} (h : x.toNat % 2 ^ 32 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 = true := by
  have h32 : low .W32 x = 0 := BitVec.eq_of_toNat_eq (by rw [low, BitVec.toNat_setWidth]; exact h)
  simp only [CmpOp.apply, BinOp.apply, h32, BitVec.and_self]
  rfl

end

end X86.Pilot.NC35BodyPre5
