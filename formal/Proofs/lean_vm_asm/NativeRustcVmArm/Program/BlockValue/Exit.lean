module

public import NativeRustcVmArm.Program.BlockValue.Basic

/-!
# `block_value`'s ends (AArch64)

`b23`, the epilogue, stores the tag X8 at `out` and returns (`fin`): from `b20` with `none`
(`exit_none`), from `b22`, which stores the block's value, with `some` (`exit_some`).
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVm (Region wordOf ewOf WordAt EWAt)
open NativeRustcVm.Transcript (OptEWAt)

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- The contract's end. -/
abbrev Goal (m0 : MachineData) : MachineState → Prop :=
  fun s ↦ s.pc = retOf m0 ∧ ProgramBlockValuePost m0 s.data

theorem inf (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- Continue from a state at `pc`. -/
theorem goto {R : MachineState → Prop} {pc : Int64} {s : MachineState} (h : s.pc = pc)
    (H : Eventually (step1 Host.exe) R ⟨s.data, pc⟩) : Eventually (step1 Host.exe) R s := by
  obtain ⟨d, pc'⟩ := s
  simp only at h
  subst h
  exact H

omit [Host] in
/-- Memory a body and then a write of the first `8` bytes of `out` changed. -/
theorem same_fin {st d : MachineData} (hfr : Fr m0 st)
    (hs : SameOutside st.dmem d.dmem (InRange (oA m0) 8)) :
    SameOutside m0.dmem d.dmem (fun p ↦ InRange (oA m0) 32 p ∨ InRange (cA m0) 8 p ∨
      InRange (stackBelow m0 programBlockValueStack) programBlockValueStack p) := by
  refine NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hfr.same hs) fun p hp ↦ ?_
  rcases hp with (⟨r, hr, hp⟩ | hp) | hp
  · simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl hp
    · exact .inr (.inl hp)
  · exact .inr (.inr hp)
  · exact .inl (by unfold InRange at hp ⊢; omega)

/-- **The epilogue** (`b23`): the tag X8 at `out`, the return. -/
theorem fin (hp : Placed code k) (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st)
    (hx0 : st.regs.X0 = m0.regs.X0) {tag : UInt64} (hx8 : st.regs.X8 = tag)
    (hok : ∀ d : MachineData, SameOutside st.dmem d.dmem (InRange (oA m0) 8) →
      WordAt d.dmem (oA m0) tag →
      OptEWAt d.dmem (oA m0) ((res m0).map (·.1)) ∧
        ∀ v n, res m0 = some (v, n) → WordAt d.dmem (cA m0) n.toUInt64) :
    Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b23Offset)⟩ := by
  obtain ⟨hS, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  have hwf := wf_exit h hfr
  have hm : Match (Env.ofMachine st [(fbOf m0, 144), (oA m0, 32)]) exitS st :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hF rfl, rfl, fun h ↦ absurd h (by native_decide),
        trivial⟩
      (by rw [hfr.sp]; simp [Sym.eval, fbOf])
      ⟨by
        show (st.regs.X0).toBitVec = oA m0 + BitVec.ofInt 64 0
        rw [hx0]; simp, trivial⟩ trivial trivial trivial
  refine exec_then (inf hp b23_in_code (by simp [b23])) run_b23 hwf hm fun s1 hm1 hpc1 ↦ .done _ ?_
  have hb := after_eq run_b23 ▸ b23_restores
  obtain ⟨hsaved, hx30⟩ := hfr.ret (rs := [(oA m0, 32)]) hm1 hwf x30_mem hb.1
  have hs : SameOutside st.dmem s1.data.dmem (InRange (oA m0) 8) :=
    same_region_le hm1 hwf (r := 1) rfl (by native_decide) hb.2
  have hw : WordAt s1.data.dmem (oA m0) tag := by
    have := Match.wordAt_write hm1 (r := 1) (o := 0) rfl (by native_decide) (v := .reg .X8) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at this
    convert this using 1
    show _ = UInt64.ofBitVec (st.regs.getXReg .X8).toBitVec
    rw [UInt64.ofBitVec_toBitVec]
    exact hx8.symm
  obtain ⟨ho, hc⟩ := hok s1.data hs hw
  simp only [PcOk] at hpc1
  exact ⟨hpc1.trans (by simp only [retOf, hx30]), ho, hc, same_fin hfr hs, hsaved⟩

/-- **`none`** (`b20`, then `b23`). -/
theorem exit_none (hp : Placed code k) (h : ProgramBlockValuePre m0) {st : MachineData}
    (hb : Base m0 st) (hr : res m0 = none) :
    Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b20Offset)⟩ := by
  refine exec_then (inf hp b20_in_code (by simp [b20])) run_b20 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ ?_
  have hk := after_eq run_b20 ▸ b20_keeps
  have hfr := hb.fr.of_regs (match_nil _) hm (Env.wf_nil _) rfl hk.1 hk.2
  simp only [PcOk] at hpc
  rw [hp.label (j := b23Offset) label_18_at] at hpc
  refine goto hpc (fin hp h hfr ((Match.reg_eq (r := .X0) (match_nil _) hm rfl rfl).trans hb.x0)
    (UInt64.toBitVec_inj.mp (hm.regs .X8 _ rfl)) fun d _ hw ↦ ⟨?_, ?_⟩)
  · rw [hr]; exact hw
  · intro v n he; rw [hr] at he; cases he

/-- **`some`** (`b22`, the block's value at `out`, then `b23`). -/
theorem exit_some (hp : Placed code k) (h : ProgramBlockValuePre m0) {st : MachineData}
    (hb : Base m0 st) {v : EW} {n : Nat} (h29 : st.regs.X28 = v.c0) (h24 : st.regs.X26 = v.c1)
    (h25 : st.regs.X25 = v.c2)
    (hc : WordAt st.dmem (cA m0) n.toUInt64) (hr : res m0 = some (v, n)) :
    Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b22Offset)⟩ := by
  have hwf := wf_out h hb.fr
  have hm : Match (Env.ofMachine st [(oA m0, 32)]) outS st := match_one (by
    rw [show st.regs.getXReg .X0 = m0.regs.X0 from hb.x0]; simp)
  refine exec_then (inf hp b22_in_code (by simp [b22])) run_b22 hwf hm fun s hm1 hpc ↦ ?_
  have hk := after_eq run_b22 ▸ b22_keeps
  have hfr := Fr.of_out h hb.fr hm hm1 hwf rfl hk.1 rfl hk.2
  have hs := same_region hm1 hwf (r := 0) rfl hk.2
  have hv : EWAt s.data.dmem (oA m0 + BitVec.ofNat 64 8) v := by
    rw [NativeRustcVm.ewAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · have h := Match.wordAt_write hm1 (r := 0) (o := 8) rfl (by native_decide) (v := .reg .X28) (by native_decide)
      change WordAt s.data.dmem _ st.regs.X28 at h
      rwa [h29] at h
    · have h := Match.wordAt_write hm1 (r := 0) (o := 16) rfl (by native_decide) (v := .reg .X26) (by native_decide)
      rw [NativeRustcVm.addr_add_add]
      change WordAt s.data.dmem _ st.regs.X26 at h
      rwa [h24] at h
    · have h := Match.wordAt_write hm1 (r := 0) (o := 24) rfl (by native_decide) (v := .reg .X25) (by native_decide)
      rw [NativeRustcVm.addr_add_add]
      change WordAt s.data.dmem _ st.regs.X25 at h
      rwa [h25] at h
  obtain ⟨-, -, -, hc8, ho24, hco, -⟩ := pre_parts h
  have keepC : ∀ {d d' : DataMem} {N : Nat} {w : UInt64}, N ≤ 32 → WordAt d (cA m0) w →
      SameOutside d d' (InRange (oA m0) N) → WordAt d' (cA m0) w := fun hN hw hs ↦
    NativeRustcVm.BytesAt.of_sameOutside_apart hw hs
      (by rw [NativeRustcVm.length_wordBytes]; have := hco; unfold Apart at this
          unfold NativeRustcVm.Apart; omega)
      (by rw [NativeRustcVm.length_wordBytes]; exact hc8.1.2)
      (by have := ho24.1.2; unfold NoWrap at this; unfold NativeRustcVm.NoWrap; omega)
  have hc' := keepC le_rfl hc hs
  have hx0 : s.data.regs.X0 = m0.regs.X0 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X0 _ rfl).trans (by simp [Sym.eval]))
  have hnw := ho24.1.2
  unfold NoWrap at hnw
  have h8 : (oA m0 + BitVec.ofNat 64 8).toNat = (oA m0).toNat + 8 := toNat_add_ofNat' (by omega)
  simp only [PcOk] at hpc
  refine goto hpc (fin hp h hfr hx0 (UInt64.toBitVec_inj.mp (hm1.regs .X8 _ rfl))
    fun d hs' hw ↦ ⟨?_, ?_⟩)
  · rw [hr]
    refine ⟨hw, ?_⟩
    show EWAt _ (oA m0 + BitVec.ofNat 64 8) v
    refine NativeRustcVm.BytesAt.of_sameOutside_apart hv hs'
      (by rw [NativeRustcVm.length_ewBytes]; unfold NativeRustcVm.Apart; omega)
      (by rw [NativeRustcVm.length_ewBytes]; unfold NativeRustcVm.NoWrap; omega)
      (by unfold NativeRustcVm.NoWrap; omega)
  · intro v' n' he
    rw [hr] at he
    cases he
    exact keepC (by native_decide) hc' hs'

end

end NativeRustcVmArm.Program.BlockValue
