module

public import NativeRustcVmArm.Bus.BlockForm.Exec
public import NativeRustcVmArm.Bus.Frame
public import NativeRustcVm.Bus.Tuples
public meta import NativeRustcVmArm.Spec.Bus
public meta import NativeRustcVmArm.Spec.Layout

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.BlockForm
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (ewOf)

set_option linter.concreteInstances false
public section

abbrev slots : List (Nat × XReg) :=
  [(32, .X30), (40, .X25), (48, .X24), (56, .X23), (64, .X22), (72, .X21), (80, .X20), (88, .X19)]

abbrev keep : List XReg := [.X26, .X27, .X28, .X29]
theorem keep_callee : ∀ r ∈ keep, calleeSaved r = true := by native_decide
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 96 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 32 ≤ p.1 := by native_decide

abbrev output (m : MachineData) := m.regs.X4.toBitVec
abbrev outs (m : MachineData) := InRange (output m) formBufBytes
abbrev Frame (m m' : MachineData) := Fr m 96 blockFormStack slots keep (outs m) m'
abbrev localAddr (m : MachineData) (o : Nat) := base m 96 + BitVec.ofNat 64 o

@[expose] def tsp (m : MachineData) : NativeRustcVm.Data.Span :=
  (NativeRustcVm.Data.tuples[m.regs.X0.toNat]?).getD ⟨0, 0⟩

abbrev g (m : MachineData) (j : Nat) : FormW :=
  bf (tsp m).start (slice m m.regs.X1 m.regs.X2) (ewOf m.dmem m.regs.X3.toBitVec) j

theorem tsp_eq {m : MachineData} (h : m.regs.X0.toNat < NativeRustcVm.Data.tuples.length) :
    tsp m = NativeRustcVm.Data.tuples[m.regs.X0.toNat] := by
  simp [tsp, List.getElem?_eq_getElem h]

theorem tsp_end {m : MachineData} (h : m.regs.X0.toNat < NativeRustcVm.Data.tuples.length) :
    (tsp m).start + (tsp m).len ≤ 727 := by
  rw [tsp_eq h]; exact tuple_end_le _ h

theorem frame_le : 96 ≤ blockFormStack := by native_decide
theorem terms_le : 96 + formTermsStack ≤ blockFormStack := by native_decide
theorem scaled_le : 96 + formBufAddScaledStack ≤ blockFormStack := by native_decide

structure Inv (m : MachineData) (j : Nat) (st : MachineData) : Prop where
  frame : Frame m st
  le : j ≤ (tsp m).len
  x19 : st.regs.getXReg .X19 = m.regs.X4
  x20 : st.regs.getXReg .X20 = m.regs.X2
  x21 : (st.regs.getXReg .X21).toBitVec = m.regs.X1.toBitVec + BitVec.ofNat 64 (24 * j)
  x23 : (st.regs.getXReg .X23).toNat = (tsp m).start + (tsp m).len
  x24 : (st.regs.getXReg .X24).toNat = j
  x25 : (st.regs.getXReg .X25).toNat = (tsp m).len
  x8 : (st.regs.getXReg .X8).toNat = (tsp m).start + j
  form : FormBufAt st.dmem (output m) (g m j)

variable [Host] {k : Nat}

abbrev Post (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ BlockFormPost m st.data

theorem outs_rodata {m : MachineData} (h : BlockFormPre m) :
    ∀ t : NativeRustcVm.Data.Item, ∀ i < t.bytes.length,
      ¬outs m (NativeRustcVmArm.rodataAddr t + BitVec.ofNat 64 i) := by
  obtain ⟨_, hR, _, _, hF, hA, _, _⟩ := h
  exact fun t i hi ↦ rodataApart_out hA hR hF.1.2 t i hi

theorem out_frame {m : MachineData} (h : BlockFormPre m) :
    Apart (output m) formBufBytes (base m 96) 96 := by
  obtain ⟨hS, _, _, _, hF, _, _, _⟩ := h
  exact apart_frame hS.2.1 frame_le hF.2

theorem outs_frame {m : MachineData} (h : BlockFormPre m) :
    ∀ q, outs m q → ¬InRange (base m 96) 96 q := by
  have hap := out_frame h
  obtain ⟨hS, _, _, _, hF, _, _, _⟩ := h
  intro q hq hq'
  change InRange (output m) formBufBytes q at hq
  rw [Sym.inRange_iff hF.1.2] at hq
  rw [Sym.inRange_iff (Bus.frame_mapped hS frame_le).2] at hq'
  unfold Apart at hap
  change m.regs.X4.toBitVec.toNat + formBufBytes ≤ (base m 96).toNat ∨
    (base m 96).toNat + 96 ≤ m.regs.X4.toBitVec.toNat at hap
  omega

omit [Host] in
theorem local_readable {m st : MachineData} (hS : StackOk m blockFormStack) (hf : Frame m st)
    {o n : Nat} (hon : o + n ≤ 96) : Readable st (localAddr m o) n := by
  obtain ⟨hm, hn⟩ := Bus.frame_mapped hS frame_le
  unfold NativeRustcVm.NoWrap at hn
  have hb := base_toNat (m0 := m) (F := 96) (frame_le.trans hS.2.1)
  have hsp := m.regs.SP.toNat_lt
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · change (st.dmem.get? (localAddr m o + BitVec.ofNat 64 i)).isSome = true
    rw [NativeRustcVm.addr_add_add]; exact hf.kept _ (hm _ (by omega))
  · change (localAddr m o).toNat + n ≤ 2 ^ 64
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]; omega

omit [Host] in
theorem local_offStack {m st : MachineData} (hS : StackOk m blockFormStack) (hf : Frame m st)
    {n : Nat} (hn : 96 + n ≤ blockFormStack) : OffStack st (base m 96) 24 n := by
  unfold OffStack Apart
  rw [stackBelow_eq hf.sp (hn.trans hS.2.1), base_toNat (hn.trans hS.2.1),
    base_toNat (frame_le.trans hS.2.1)]
  have := hS.2.1
  right; omega

theorem output_local {m : MachineData} (h : BlockFormPre m) {o n : Nat} (hon : o + n ≤ 96) :
    Apart (output m) formBufBytes (localAddr m o) n := by
  have hb := base_toNat (m0 := m) (F := 96) (frame_le.trans h.1.2.1)
  have hsp := m.regs.SP.toNat_lt
  have ha : (localAddr m o).toNat = (base m 96).toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  exact NativeRustcVm.Apart.mono_right (out_frame h) (by omega) (by omega)

theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b5Offset) :=
  hp.label (j := b5Offset) label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b6Offset) :=
  hp.label (j := b6Offset) label_4_at
theorem lbl_5 (hp : Placed code k) : Labels.label label_5 = Host.addrOf (k + b7Offset) :=
  hp.label (j := b7Offset) label_5_at
theorem lbl_6 (hp : Placed code k) : Labels.label label_6 = Host.addrOf (k + b9Offset) :=
  hp.label (j := b9Offset) label_6_at
theorem lbl_9 (hp : Placed code k) : Labels.label label_9 = Host.addrOf (k + b13Offset) :=
  hp.label (j := b13Offset) label_9_at

end
end NativeRustcVmArm.Bus.BlockForm
