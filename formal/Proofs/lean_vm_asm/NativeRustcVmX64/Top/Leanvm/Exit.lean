module

public import NativeRustcVmX64.Top.Leanvm.Basic

/-!
# `leanvm_verify`'s returns (x86-64)

`Fin a m0 v`: returned to the caller with RAX `v`, memory changed only in the working area and the
stack, the callee-saved registers kept. The rejections return `0`: before the prologue (`exit8`,
`exit7`) or after it (`exitBody`, `b6` and `b11`).
-/

namespace NativeRustcVmX64.Top.Leanvm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LeanvmVerify NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeVm NativeRustcVm.Transcript
open NativeRustcVm.Top (workAreaBytes)

@[expose] public section

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 48

/-- **Returned** with RAX `v`. -/
def Fin (a : NativeVm.Entry.Areas) (m0 : MachineData) (v : UInt64) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ reg st.data .rax = v.toBitVec ∧
    NativeRustcVm.SameOutside m0.dmem st.data.dmem (NativeRustcVm.InAny
      [⟨a.work.toBitVec, workAreaBytes⟩, frameR m0 leanvmVerifyStack]) ∧ Saved m0 st.data

end

public section

/-- The frame is in the stack `leanvm_verify` may change. -/
theorem inFrame {m0 : MachineData} (hst : StackOk m0 leanvmVerifyStack) {a : NativeVm.Entry.Areas}
    {q : BitVec 64} (h : NativeRustcVm.InRange (fb m0) 48 q) :
    NativeRustcVm.InAny [⟨a.work.toBitVec, workAreaBytes⟩, frameR m0 leanvmVerifyStack] q := by
  refine ⟨frameR m0 leanvmVerifyStack, by simp, ?_⟩
  have hs := hst.1
  have h8 := hst.2.1
  rw [leanvmVerifyStack_eq] at hs ⊢
  change NativeRustcVm.InRange (stackBelow m0 18768) 18768 q
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [stackBelow_toNat (by omega)]; omega),
    stackBelow_toNat (by omega)] at h
  rw [inR (by unfold NativeRustcVm.NoWrap; rw [stackBelow_toNat hs]; omega), stackBelow_toNat hs]
  omega

variable [Host] {k : Nat}

/-- **`0` before the prologue** (`b8`). -/
theorem exit8 (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 leanvmVerifyStack)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b8Offset))
    (hf : Frame m0 48 [] 48 st.data) (hd : st.data.dmem = m0.dmem) (hz : reg st.data .rax = 0#64)
    (a : NativeVm.Entry.Areas) : Eventually (step1 Host.exe) (Fin a m0 0) st := by
  have hfnw := frame_noWrap (F := 48) hst (by native_decide)
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b8 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st' hm hpc' ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := ok_b8
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm hepi
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hf.load_ret hst (by native_decide), hrsp, ?_, ?_, hsv⟩
  · rw [show reg st'.data .rax = _ from hm.regs .rax _ hrax]; exact hz
  · show NativeRustcVm.SameOutside m0.dmem st'.data.dmem _
    rw [hm.dmem_eq hwf hmem]
    show NativeRustcVm.SameOutside m0.dmem st.data.dmem _
    rw [hd]; exact fun _ _ ↦ rfl

/-- **`0` before the prologue** (`b7`, then `b8`). -/
theorem exit7 (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 leanvmVerifyStack)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hf : Frame m0 48 [] 48 st.data) (hd : st.data.dmem = m0.dmem)
    (a : NativeVm.Entry.Areas) : Eventually (step1 Host.exe) (Fin a m0 0) st := by
  have hfnw := frame_noWrap (F := 48) hst (by native_decide)
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b7 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st' hm hpc' ↦ ?_
  obtain ⟨hmid, hmem, hrax⟩ := ok_b7
  simp only [PcOk] at hpc'
  exact exit8 hp hst (hpc'.trans rfl) (Frame.of_block hf hwf hm hmid (by simp))
    ((hm.dmem_eq hwf hmem).trans hd) (hm.regs .rax _ hrax) a

/-- **`0` after the prologue** (`b6`, `b11`). -/
theorem exitBody {ds : List Directive} {kk : Nat} (hk : ds.IsInfixAt Host.prog kk)
    (hx : exec ds bodyS = some (after ds bodyS, .ret (.load 0 48 8)))
    (hok : EpiOk 48 slots (after ds bodyS) = true ∧ (after ds bodyS).mem = [] ∧
      (after ds bodyS).reg .rax = some (.lit 0))
    {m0 : MachineData} (hst : StackOk m0 leanvmVerifyStack) {st : MachineState}
    (hpc : st.pc = Host.addrOf kk) (hf : Frame m0 48 slots 8 st.data)
    (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (NativeRustcVm.InRange (fb m0) 48))
    (a : NativeVm.Entry.Areas) : Eventually (step1 Host.exe) (Fin a m0 0) st := by
  have hfnw := frame_noWrap (F := 48) hst (by native_decide)
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at hk hx hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st' hm hpc' ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := hok
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm hepi
  simp only [PcOk] at hpc'
  refine .done _ ⟨by rw [hpc']; exact hf.load_ret hst (by native_decide), hrsp, hm.regs .rax _ hrax, ?_,
    hsv⟩
  show NativeRustcVm.SameOutside m0.dmem st'.data.dmem _
  rw [hm.dmem_eq hwf hmem]
  show NativeRustcVm.SameOutside m0.dmem st.data.dmem _
  exact fun q hq ↦ hs q fun h ↦ hq (inFrame hst h)

end

end NativeRustcVmX64.Top.Leanvm
