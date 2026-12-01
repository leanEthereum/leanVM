module

public import X86.Pilot.FvPG0Walks

/-!
# `leanvm_fv_prove`'s guest: the entry to `Reader::fill`'s return at 29

`entry`: from the entry, `w0` (the pushes, the frame, the reader at 10608 holding the guest, the input's pointer at
48) and `Reader::fill` of three words to 1920 (`fill_pre`, `fill_out`): `A29`, the machine back at 29.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPG0Walks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHostV] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **Back from `Reader::fill` at 29**: RSP the frame's, the caller's words, DF, nothing written below the frame but
the frame and the call slot; the input's pointer at 48, the output, its length and the input's length in RBX, R14 and
R15; AL whether twelve bytes were there; if so the header's bytes at 1920 and the reader past them. -/
structure A29 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 29)
  rsp : rspOf st.data = G m
  saves : WordsAt st.data.dmem (SA m) (svWs m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (InRange (G m - 8#64) 19664)
  kept : Kept m.dmem st.data.dmem
  w48 : word st.data.dmem (fa m 48) = iP m
  rbx : reg st.data .rbx = oP m
  r14 : reg st.data .r14 = reg m .r9
  r15 : reg st.data .r15 = reg m .rcx
  al : low .W8 (reg st.data .rax) = if 3 ≤ gN m / 4 then 1 else 0
  out : 12 ≤ gN m → ∀ j < 3, ∀ t < 4,
    st.data.dmem.get? (fa m 1920 + BitVec.ofNat 64 (4 * j + t)) = some ((guestOf m).getD (4 * j + t) 0)
  rd : 12 ≤ gN m → RdAt m st.data.dmem ((guestOf m).drop 12)

omit [XHostV] [AllocModel] in
theorem guest_len (m : MachineData) : (guestOf m).length = gN m := by
  unfold guestOf bytesOf; simp

omit [XHostV] [AllocModel] in
/-- A frame word of the entry walk's region. -/
theorem fa_r (m : MachineData) (o : Nat) : fa m o = G m - 16#64 + BitVec.ofNat 64 (o + 16) := (fa_ptr m o).symm

end

end

end X86.Pilot.FvPG
