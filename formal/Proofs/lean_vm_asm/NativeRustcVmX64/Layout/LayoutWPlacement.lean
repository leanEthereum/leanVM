module

public import NativeRustcVmX64.Layout.LayoutWPlacement.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.LayoutWPlacement.Names

/-!
# `LayoutW::placement` on x86-64

The column is `qkeccak`, whose slot is at offset `248`. `b0` reads `present`; `0` (`none`) goes to
`b2` with RAX and RDX zero (`Placement`'s default), else `b1` loads the variable count and the
index and falls into `b2`. Nothing writes memory; the `ret` runs from `retS` (`leaf_ret`).
-/

namespace NativeRustcVmX64.Layout.LayoutWPlacement

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LayoutWPlacement
open NativeVm.Model NativeRustcVm.Layout LeanVM.Protocol.Verifier
open NativeRustcVm.Transcript (off)
open NativeRustcVmX64.Transcript (after after_eq exec_after infix_of known_ptr)

public section

/-- `Layout.placement` of a column that has a slot. -/
theorem placement_eq (L : LayoutW) {c : Nat} (hc : c < L.placements.size) :
    L.placement c = L.placements[c].getD default := by
  simp [LayoutW.placement, Array.getElem?_eq_getElem hc]

theorem toBitVec_toUInt64_zero : (0 : Nat).toUInt64.toBitVec = 0#64 := rfl

variable [Host] {k : Nat}

/-- **`LayoutW::placement`'s contract.** -/
theorem layoutWPlacement_spec (hp : Placed code k) (L : LayoutW) :
    Spec (Labels.label NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L) := by
  rintro m ⟨hst, hL, hmap, hnw⟩
  have hcs : qkeccak < L.placements.size := by rw [hL.placements_size]; decide
  have hP := hL.placements _ hcs
  have hpl := placement_eq L hcs
  generalize L.placements[qkeccak] = o at hP hpl
  have hpa : ∀ j, off (reg m .rdi) (128 + placementBytes * qkeccak + j) =
      reg m .rdi + BitVec.ofNat 64 (248 + j) := fun _ ↦ rfl
  have hle : 272 ≤ layoutBytes := by decide
  let env := Env.ofMachine m [(reg m .rdi, 272)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨NativeRustcVm.Mapped.mono hmap hle, NativeRustcVm.NoWrap.mono hnw hle⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env entryS m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨known_ptr rfl rfl, trivial⟩ trivial trivial trivial
  have hload : ∀ {j : Nat} {v : UInt64}, NativeRustcVm.WordAt m.dmem
      (off (reg m .rdi) (128 + placementBytes * qkeccak + j)) v →
      env.load 0 (248 + j) 8 = v.toBitVec :=
    fun h ↦ Arrays.load_word (by rw [hpa] at h; exact h)
  have hload0 : ∀ {v : UInt64}, NativeRustcVm.WordAt m.dmem
      (off (reg m .rdi) (128 + placementBytes * qkeccak)) v → env.load 0 248 8 = v.toBitVec :=
    fun h ↦ hload (j := 0) h
  rw [show Labels.label NativeRustcVmX64.Vm.LayoutWPlacement.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.LayoutWPlacement.b0Offset) from hp.label NativeRustcVmX64.Vm.LayoutWPlacement.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf nofun hm
    fun st hm1 hpc ↦ ?_
  obtain ⟨hk1, hmem1, hsp1, hax1, hdx1⟩ := after_eq run_b0 ▸ ok_b0
  have hd1 : st.data.dmem = m.dmem := hm1.dmem_eq hwf hmem1
  have hs1 : Saved m st.data := Match.saved hm hm1 hwf rfl hk1
  have hrsp1 : rspOf st.data = rspOf m := hm1.regs .rsp _ hsp1
  simp only [PcOk] at hpc
  obtain ⟨hT, hF⟩ := Arrays.pc_cond hpc
  -- The `ret`, from any state that keeps memory and the saved registers.
  have ret : ∀ (s : MachineState) (ax dx : BitVec 64), Saved m s.data → rspOf s.data = rspOf m →
      s.data.dmem = m.dmem → reg s.data .rax = ax → reg s.data .rdx = dx →
      s.pc = Host.addrOf (k + b2Offset) →
      ax = (L.placement qkeccak).variableCount.toUInt64.toBitVec →
      dx = (L.placement qkeccak).index.toUInt64.toBitVec →
      Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m ∧ rspOf s'.data = rspOf m + 8#64 ∧
        LayoutWPlacementPost L m s'.data) s := by
    intro s ax dx hs hrsp hd hax hdx hpc hax' hdx'
    refine Eventually.mono (leaf_retS (infix_of b2_in_code (by simp [b2]) hp) run_b2
      (after_eq run_b2 ▸ ok_b2).1 (after_eq run_b2 ▸ ok_b2).2.1 hst hpc hs hrsp
      (fun _ _ ↦ by rw [hd])
      (Q := fun d ↦ reg d .rax = ax ∧ reg d .rdx = dx ∧ d.dmem = m.dmem)
      fun d hr hd' ↦ ⟨(hr .rax (.reg .rax) (after_eq run_b2 ▸ ok_b2).2.2.1).trans hax,
        (hr .rdx (.reg .rdx) (after_eq run_b2 ▸ ok_b2).2.2.2).trans hdx, hd'.trans hd⟩)
      fun s' ⟨h1, h2, ⟨ha, hd', hdm⟩, h4⟩ ↦
      ⟨h1, h2, ha.trans hax', hd'.trans hdx', fun q _ ↦ by rw [hdm], h4⟩
  cases o with
  | none =>
    have h0 : env.load 0 248 8 = 0#64 := hload0 hP
    have hc : SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.load 0 248 8) (.load 0 248 8)) (.lit 0)) =
        true := by
      rw [Arrays.eval_test, Arrays.eval_load, h0]; rfl
    have hpc2 := hT hc
    rw [hp.label NativeRustcVmX64.Vm.LayoutWPlacement.label_2_at] at hpc2
    refine ret st 0#64 0#64 hs1 hrsp1 hd1 ((hm1.regs .rax _ hax1).trans h0)
      ((hm1.regs .rdx _ hdx1).trans h0) hpc2 (by rw [hpl]; rfl) (by rw [hpl]; rfl)
  | some p =>
    obtain ⟨h1, hvc, hix, hwvc, hwix⟩ := hP
    have h0 : env.load 0 248 8 = 1#64 := hload0 h1
    have hc : ¬SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.load 0 248 8) (.load 0 248 8)) (.lit 0)) =
        true := by
      rw [Arrays.eval_test, Arrays.eval_load, h0]; decide
    have hpc2 := hF hc
    rw [NativeRustcVmX64.Vm.LayoutWPlacement.b0_length] at hpc2
    rw [NativeRustcVm.Transcript.off_off] at hwvc hwix
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf nofun
      (hpc2.trans (congrArg Host.addrOf (by rw [← NativeRustcVmX64.Vm.LayoutWPlacement.b0_length, Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.LayoutWPlacement.b0_next)))
      hm1 fun st2 hm2 hpc3 ↦ ?_
    obtain ⟨hk2, hmem2, hsp2, hax2, hdx2⟩ := after_eq run_b1 ▸ ok_b1
    have hd2 : st2.data.dmem = m.dmem := hm2.dmem_eq hwf hmem2
    have hs2 : Saved m st2.data := Match.saved hm hm2 hwf rfl hk2
    have hrsp2 : rspOf st2.data = rspOf m := hm2.regs .rsp _ hsp2
    simp only [PcOk] at hpc3
    refine ret st2 p.variableCount.toUInt64.toBitVec p.index.toUInt64.toBitVec hs2 hrsp2 hd2
      ((hm2.regs .rax _ hax2).trans (hload (j := 8) hwvc))
      ((hm2.regs .rdx _ hdx2).trans (hload (j := 16) hwix))
      (hpc3.trans (congrArg Host.addrOf (by
        rw [Nat.add_assoc]; exact congrArg (k + ·) NativeRustcVmX64.Vm.LayoutWPlacement.b1_next)))
      (by rw [hpl]; rfl) (by rw [hpl]; rfl)

end

end NativeRustcVmX64.Layout.LayoutWPlacement
