module

public import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement.Names
public import NativeRustcVmArm.Layout.LayoutWPlacement.Exec
public import NativeRustcVmArm.Layout.Common

/-!
# `LayoutW::placement`

rustc specialised it to `QKECCAK`, its one caller's column. One block: the column's `PlacementAt`
is read, and the two returned words are selected on `present`, zeros (`Placement`'s default) when
it is `0`.
-/

namespace NativeRustcVmArm.Layout.LayoutWPlacement

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LayoutWPlacement
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript (off)

public section

/-- `Layout.placement` of a column that has a slot. -/
theorem placement_eq (L : LayoutW) {c : Nat} (hc : c < L.placements.size) :
    L.placement c = L.placements[c].getD default := by
  simp [LayoutW.placement, Array.getElem?_eq_getElem hc]

variable [Host] {k : Nat}

/-- **`LayoutW::placement`'s contract.** -/
theorem layoutWPlacement_spec (hp : Placed code k) (L : LayoutW) :
    Spec (Labels.label NativeRustcVmArm.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L) := by
  rintro m ⟨hL, hmap, hnw⟩
  have hcs : qkeccak < L.placements.size := by rw [hL.placements_size]; decide
  have hP := hL.placements _ hcs
  have hpl := placement_eq L hcs
  generalize L.placements[qkeccak] = o at hP hpl
  have hle : 272 ≤ layoutBytes := by decide
  let env := Env.ofMachine m [(m.regs.X0.toBitVec, 272)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨NativeRustcVm.Mapped.mono hmap hle, NativeRustcVm.NoWrap.mono hnw hle⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env entryS m :=
    match_ofMachine (sregions := [(272, false)]) (regions := [(m.regs.X0.toBitVec, 272)])
      ⟨rfl, nofun, trivial⟩ rfl ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; rfl, trivial⟩ trivial trivial
      trivial
  have hload : ∀ {o' : Nat} {v : UInt64}, NativeRustcVm.WordAt m.dmem
      (m.regs.X0.toBitVec + BitVec.ofNat 64 o') v → env.load 0 o' 8 = v.toBitVec := fun h ↦ load_word h
  have hoff : off m.regs.X0.toBitVec (128 + placementBytes * qkeccak) =
      m.regs.X0.toBitVec + BitVec.ofNat 64 635 := rfl
  rw [hoff] at hP
  rw [show Labels.label NativeRustcVmArm.Vm.LayoutWPlacement.entryLabel =
      Host.addrOf (k + NativeRustcVmArm.Vm.LayoutWPlacement.b0Offset) from
    hp.label (j := NativeRustcVmArm.Vm.LayoutWPlacement.entryOffset) NativeRustcVmArm.Vm.LayoutWPlacement.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st hm1 hpc ↦
    .done _ ?_
  simp only [PcOk] at hpc
  have hx30 : env.regs .X30 = m.regs.X30.toBitVec := rfl
  have hd : SameOutside m.dmem st.data.dmem (fun _ ↦ False) :=
    NativeRustcVm.SameOutside.of_eq (hm1.dmem_eq hwf rfl) _
  have hs : Saved m st.data := Match.saved hm hm1 hwf rfl (by decide)
  have hpc' := hpc.trans (retOf_of_x30 hm1 rfl hx30)
  cases o with
  | none =>
    have h0 : env.load 0 635 8 = 0#64 := hload hP
    refine ⟨hpc', ?_, ?_, hd, hs⟩ <;> apply UInt64.toBitVec_inj.mp
    · refine (hm1.regs .X0 _ rfl).trans ?_
      simp [Sym.eval, SBool.eval, CmpOp.apply, h0, hpl]; rfl
    · refine (hm1.regs .X1 _ rfl).trans ?_
      simp [Sym.eval, SBool.eval, CmpOp.apply, h0, hpl]; rfl
  | some p =>
    obtain ⟨h1, -, -, hvc, hix⟩ := hP
    have h0 : env.load 0 635 8 = 1#64 := hload h1
    rw [off, NativeRustcVm.addr_add_add] at hvc hix
    have h256 : env.load 0 256 8 = p.variableCount.toUInt64.toBitVec := hload hvc
    have h264 : env.load 0 264 8 = p.index.toUInt64.toBitVec := hload hix
    refine ⟨hpc', ?_, ?_, hd, hs⟩ <;> apply UInt64.toBitVec_inj.mp
    · refine (hm1.regs .X0 _ rfl).trans ?_
      simp [Sym.eval, SBool.eval, CmpOp.apply, h0, h256, hpl]
    · refine (hm1.regs .X1 _ rfl).trans ?_
      simp [Sym.eval, SBool.eval, CmpOp.apply, h0, h264, hpl]

end

end NativeRustcVmArm.Layout.LayoutWPlacement
