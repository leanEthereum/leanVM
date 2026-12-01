module

public import X86.Pilot.NewCall0XChKit

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, through a walk that writes no memory

`yr_same`, `yd_same`, `yh_same`, `yg_same`: `YR`, `YD`, `YH`, `YG` with the same memory and the registers they name
kept. `and_self_ne`: a null test of a nonzero register.
-/

namespace X86.Pilot.NewCall0XChKit2

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChKit

@[expose] public section

theorem and_self_ne {x : BitVec 64} (h : x ≠ 0) : ¬BinOp.apply .and .W64 x x = BitVec.ofNat 64 0 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact h

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem} {f : Nat} {st st' : MachineState}

theorem yr_same (h : YR m i d0 f st) (he : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = SP m) (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13) : YR m i d0 f st' :=
  ⟨yb_dmem h.yb he hdf hsp, by rw [he]; exact h.f48, by rw [h13, he]; exact h.r13, h.ne, by rw [he]; exact h.rb⟩

theorem yd_same (h : YD m i d0 f st) (he : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = SP m)
    (hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q) :
    YD m i d0 f st' :=
  ⟨yr_same h.yr he hdf hsp (hr .r13 (by simp)), by rw [hr .r14 (by simp)]; exact h.r14,
    by rw [he]; exact h.ends, by rw [he]; exact h.dv, by rw [hr .rbx (by simp), he]; exact h.rbx,
    by rw [he]; exact h.w56, by rw [he]; exact h.w128, by rw [hr .r12 (by simp)]; exact h.r12⟩

theorem yh_same (h : YH m i d0 f st) (he : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = SP m)
    (hr : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q) :
    YH m i d0 f st' :=
  ⟨yr_same h.yr he hdf hsp (hr .r13 (by simp)), by rw [hr .r14 (by simp)]; exact h.r14,
    by rw [he]; exact h.ends, by rw [hr .r12 (by simp)]; exact h.r12, by rw [hr .r15 (by simp), he]; exact h.blk,
    by rw [hr .r15 (by simp), he]; exact h.sepR, by rw [hr .r15 (by simp), he]; exact h.dg⟩

theorem yg_same (h : YG m i d0 f st) (he : st'.data.dmem = st.data.dmem) (hdf : st'.data.df = st.data.df)
    (hsp : rspOf st'.data = SP m)
    (hr : ∀ q ∈ [Reg64.rbx, .rbp, .r13], st'.data.regs.get64 q = st.data.regs.get64 q) :
    YG m i d0 f st' :=
  ⟨yr_same h.yr he hdf hsp (hr .r13 (by simp)), by rw [hr .rbp (by simp)]; exact h.rbp,
    by rw [hr .rbx (by simp), he]; exact h.gblk, by rw [hr .rbx (by simp), he]; exact h.sepG,
    by rw [hr .rbx (by simp), he]; exact h.cp⟩

end

end X86.Pilot.NewCall0XChKit2
