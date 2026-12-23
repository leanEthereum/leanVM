module

public import NativeRustcVmArm.KeccakGkr.SlotWeights.Zero
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names

/-! Frame and call rules used by the segment and column loops. -/

namespace NativeRustcVmArm.KeccakGkr.SlotWeights

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region)
open NativeRustcVm.Layout (Same)

public section

variable {m0 m m' : MachineData} {segment segments weights slots : Array EW}

abbrev Mul [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost
abbrev Copy [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

theorem bits_of {x : UInt64} {n : Nat} (h : x.toNat = n) :
    x.toBitVec = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by
  rw [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.toNat_lt])

theorem addr_cell (a : BitVec 64) (n i : Nat) :
    cell a n + BitVec.ofNat 64 (24 * i) = cell a (n + i) := by
  rw [cell, cell, NativeRustcVm.addr_add_add, Nat.mul_add]

theorem frame_ok (h : Context m0 segment weights slots) (hb : Body m0 m) :
    Region.Ok m.dmem ⟨fb m0, 368⟩ :=
  ⟨fun i hi ↦ hb.kept _ (frame_mapped h.stack frame_le i hi),
    base_noWrap (Nat.le_trans frame_le h.stack.2.1)⟩

theorem local_ok (h : Context m0 segment weights slots) (hb : Body m0 m) {o n : Nat}
    (ho : o + n ≤ 368) : Region.Ok m.dmem ⟨localAddr m0 o, n⟩ :=
  sub_ok (frame_ok h hb) ho

theorem row_avoids (h : Context m0 segment weights slots) {q : BitVec 64}
    (hq : InRange (rowA m0) 1536 q) : ¬ InRange (fb m0) 368 q :=
  NativeRustcVm.Apart.not_inRange (row_apart h) (row_ok h).2
    (base_noWrap (Nat.le_trans frame_le h.stack.2.1)) hq

theorem frame_below (h : Context m0 segment weights slots) (hb : Body m0 m)
    {n : Nat} (hn : 368 + n ≤ slotWeightsStack) :
    Apart (fb m0) 368 (stackBelow m n) n := by
  have hN := Nat.le_trans hn h.stack.2.1
  unfold Apart
  rw [stackBelow_eq hb.sp hN, base_toNat hN, base_toNat (show 368 ≤ m0.regs.SP.toNat from by omega)]
  omega

theorem local_offStack (h : Context m0 segment weights slots) (hb : Body m0 m)
    {o n : Nat} (ho : o + n ≤ 368) : OffStack m (localAddr m0 o) n ewMulStack := by
  have hf : (fb m0).toNat = m0.regs.SP.toNat - 368 :=
    base_toNat (Nat.le_trans frame_le h.stack.2.1)
  have hn := Nat.le_trans frame_le h.stack.2.1
  have ht := m0.regs.SP.toNat_lt
  have ha := NativeRustcVm.toNat_add_ofNat (a := fb m0) (i := o) (by omega)
  exact (NativeRustcVm.Apart.mono_right (frame_below h hb mul_le).symm
    (y := localAddr m0 o) (n' := n) (by rw [ha]; omega) (by rw [ha]; omega)).symm

theorem Fixed.keep (p : Fixed m0 m segments slots) (hs : Same m.dmem m'.dmem (localAddr m0 8) 120)
    (hlen : segments.size = 2) : Fixed m0 m' segments slots := by
  constructor
  · intro q hq
    have hb : 8 ≤ q.1 ∧ q.1 + 8 ≤ 128 := by
      simp only [locals, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e := hs.sub (o := q.1 - 8) (k := 8) (by omega)
    rw [NativeRustcVm.addr_add_add, show 8 + (q.1 - 8) = q.1 by omega] at e
    exact NativeRustcVm.Layout.WordAt.of_same (p.words q hq) e (by native_decide)
  · have e := hs.sub (o := 72) (k := 48) (by native_decide)
    rw [NativeRustcVm.addr_add_add] at e
    exact NativeRustcVm.Layout.BytesAt.of_same p.kernel e (by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hlen])

theorem frame_same_call (h : Context m0 segment weights slots) (hb : Body m0 m)
    {n lo sz len : Nat} (hn : 368 + n ≤ slotWeightsStack) (hlo : lo + sz ≤ 368)
    (hcut : 8 + len ≤ lo) (hs : SameOutside m.dmem m'.dmem
      (fun a ↦ InRange (localAddr m0 lo) sz a ∨ InRange (stackBelow m n) n a)) :
    Same m.dmem m'.dmem (localAddr m0 8) len := by
  have hf : NoWrap (fb m0) 368 := (frame_ok h hb).2
  apply Same.of_sameOutside hs
  intro i hi hh
  rw [NativeRustcVm.addr_add_add] at hh
  rcases hh with hh | hh
  · exact NativeRustcVm.not_inRange_sub hf hlo (by omega) (Or.inl (by omega)) hh
  · exact NativeRustcVm.Apart.not_inRange (frame_below h hb hn).symm
      (noWrap_stackBelow (hb.stackOk h.stack (by native_decide) hn)) hf hh
      (NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at hf; omega))

theorem row_same_call (h : Context m0 segment weights slots) (hb : Body m0 m)
    {n lo sz : Nat} (hn : 368 + n ≤ slotWeightsStack) (hlo : lo + sz ≤ 368)
    (hs : SameOutside m.dmem m'.dmem
      (fun a ↦ InRange (localAddr m0 lo) sz a ∨ InRange (stackBelow m n) n a)) {f : Nat → EW}
    (hr : ElemsAt m.dmem (rowA m0) f 64) : ElemsAt m'.dmem (rowA m0) f 64 := by
  refine ElemsAt.keep hr hs ?_ (row_ok h).2
  intro q hq hh
  rcases hh with hh | hh
  · exact row_avoids h hq (NativeRustcVm.InRange.of_sub hh (frame_ok h hb).2 hlo)
  · exact NativeRustcVm.Apart.not_inRange
      (hb.apart h.stack.2.1 (Areas.apart_stack h.areas List.mem_cons_self) hn)
      (row_ok h).2 (noWrap_stackBelow (hb.stackOk h.stack (by native_decide) hn)) hq hh

variable [Host]

/-- The extension-word multiplication output is the frame's final scratch element. -/
theorem mul_call (h : Context m0 segment weights slots) {st : MachineState} (hb : Body m0 st.data)
    (hmul : Mul) {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toBitVec = localAddr m0 248)
    {a b : EW} (ha : NativeRustcVm.EWAt st.data.dmem st.data.regs.X1.toBitVec a)
    (hb' : NativeRustcVm.EWAt st.data.dmem st.data.regs.X2.toBitVec b)
    (ok1 : Region.Ok st.data.dmem ⟨st.data.regs.X1.toBitVec, 24⟩)
    (ok2 : Region.Ok st.data.dmem ⟨st.data.regs.X2.toBitVec, 24⟩)
    (off1 : OffStack st.data st.data.regs.X1.toBitVec 24 ewMulStack)
    (off2 : OffStack st.data st.data.regs.X2.toBitVec 24 ewMulStack)
    {R : MachineState → Prop}
    (cont : ∀ t, Body m0 t → NativeRustcVm.EWAt t.dmem (localAddr m0 248) (a * b) →
      Same st.data.dmem t.dmem (localAddr m0 8) 240 →
      (∀ f, ElemsAt st.data.dmem (rowA m0) f 64 → ElemsAt t.dmem (rowA m0) f 64) →
      (∀ r, calleeSaved r = true → t.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨t, next⟩) : Eventually (step1 Host.exe) R st := by
  have hpre : EWMulPre st.data := by
    refine ⟨hb.stackOk h.stack (by native_decide) mul_le, ?_, ?_, ok1, off1, ok2, off2⟩
    · rw [x0]; exact local_ok h hb (by native_decide)
    · rw [x0]; exact local_offStack h hb (by native_decide)
  refine Fr.leafIn hb h.stack.2.1 mul_le (lo := 248) (n := 24) (by native_decide) (by simp) (by native_decide)
    (fun _ ↦ row_avoids h) hmul hpc hpre ?_ fun t ht hm hk ↦ ?_
  · intro t hm
    refine ⟨NativeRustcVm.SameOutside.mono hm.2.1 ?_, hm.2.2⟩
    intro q hq
    rcases hq with hq | hq
    · rw [x0] at hq; exact Or.inr (Or.inl hq)
    · exact Or.inl hq
  · have hv := hm.1 a b ha hb'
    rw [x0] at hv
    have hs := hm.2.1
    change SameOutside _ _ (fun q ↦ InRange st.data.regs.X0.toBitVec 24 q ∨ _) at hs
    rw [x0] at hs
    exact cont t ht hv (frame_same_call h hb mul_le (by native_decide) (by native_decide) hs)
      (fun _ ↦ row_same_call h hb mul_le (by native_decide) hs) hk

end
end NativeRustcVmArm.KeccakGkr.SlotWeights
