module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.Ring.Frame
public import NativeRustcVm.Transcript.Update
public import NativeRustcVm.Tables.Same

/-! The `verify_keccak` stack and the regions carried across its calls. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyKeccak

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyKeccak
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.KeccakGkr (scratchBytes outBytes)

@[expose] public section

/-- The prologue's nonvolatile slots and return address. -/
def slots : List (Nat × XReg) :=
  [(3712, .X29), (3720, .X30), (3728, .X26), (3736, .X25), (3744, .X24), (3752, .X23),
    (3760, .X22), (3768, .X21), (3776, .X20), (3784, .X19)]

/-- The nonvolatile registers not saved in the prologue. -/
def keep : List XReg := [.X27, .X28]

abbrev tA (m : MachineData) := m.regs.X0.toBitVec
abbrev instA (m : MachineData) := m.regs.X2.toBitVec
abbrev valuesA (m : MachineData) := m.regs.X4.toBitVec
abbrev scA (m : MachineData) := m.regs.X6.toBitVec
abbrev outA (m : MachineData) := keccakOutArg m

def outputs (m : MachineData) : List Region :=
  [⟨tA m, tstateBytes⟩, ⟨scA m, scratchBytes⟩, ⟨outA m, outBytes⟩]

def inputs [Kraken.Labels] (a : Region) (inst values : Array EW) (m : MachineData) : List Region :=
  [a, ewsRegion (instA m) inst.size, ewsRegion (valuesA m) values.size, rcRegion, projectRegion,
    rhoRegion, embedRegion, yInvRegion, outputWindowsRegion, inputWindowsRegion]

abbrev Body (m0 m : MachineData) := Fr m0 3792 verifyKeccakStack slots keep (InAny (outputs m0)) m
abbrev loc (m : MachineData) (o : Nat) := off (base m 3792) o
abbrev bodyEnv (m0 m : MachineData) := Env.ofMachine m [(base m0 3792, 3792)]

def Goal [Kraken.Labels] (a : Region) (s : TState) (inst values : Array EW) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ VerifyKeccakPost a s inst values m0 st.data

end

public section

variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem frame_le : 3792 ≤ verifyKeccakStack := Nat.le_add_right _ _

theorem slots_fit : ∀ p ∈ slots, p.1 + 8 ≤ 3792 := by decide

theorem slots_lower : ∀ p ∈ slots, 3712 ≤ p.1 := by decide

theorem keep_cs : ∀ r ∈ keep, calleeSaved r = true := by decide

theorem mainAreas [Kraken.Labels] (h : VerifyKeccakPre a s inst values m0) :
    Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0) := by
  obtain ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, hv, _, _, hA⟩ := h
  simpa only [outputs, inputs, hi, hv] using hA

theorem body_stack (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {n : Nat}
    (hn : 3792 + n ≤ verifyKeccakStack) : StackOk m n := h.stackOk hs (by decide) hn

theorem body_outside [Kraken.Labels] (hs : StackOk m0 verifyKeccakStack) (ha : Areas m0 verifyKeccakStack
    (outputs m0) (inputs a inst values m0)) {q : BitVec 64} (hq : InAny (outputs m0) q) :
    ¬ InRange (base m0 3792) 3792 q := by
  obtain ⟨w, hw, hq⟩ := hq
  exact NativeRustcVm.Apart.not_inRange
    (apart_frame hs.2.1 frame_le (KeccakGkr.Areas.apart_stack ha hw))
    (KeccakGkr.Areas.ok ha (.inl hw)).2 (base_noWrap (frame_le.trans hs.2.1)) hq

theorem body_read [Kraken.Labels] {r : Region} (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0))
    (h : Body m0 m) (hr : r ∈ inputs a inst values m0) :
    NativeRustcVm.Layout.Same m0.dmem m.dmem r.addr r.size := by
  have hw := (KeccakGkr.Areas.ok ha (.inr hr)).2
  intro i hi
  have hp := NativeRustcVm.inRange_add (a := r.addr) hi (by unfold NativeRustcVm.NoWrap at hw; omega)
  apply h.same
  rintro (hh | ⟨w, hw', hh⟩)
  · exact NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.stack_rs ha hr).symm hw
      (base_noWrap hs.2.1) hp hh
  · exact NativeRustcVm.Apart.not_inRange (KeccakGkr.Areas.apart_rs ha hw' hr).symm hw
      (KeccakGkr.Areas.ok ha (.inl hw')).2 hp hh

/-- A frame offset below the saved registers, as a natural address. -/
theorem loc_toNat (hs : StackOk m0 verifyKeccakStack) {o : Nat} (ho : o ≤ 3792) :
    (loc m0 o).toNat = m0.regs.SP.toNat - 3792 + o := by
  have hsp := frame_le.trans hs.2.1
  have hb := base_toNat (m0 := m0) hsp
  have hlt := m0.regs.SP.toNat_lt
  exact (NativeRustcVm.toNat_add_ofNat (by rw [hb]; omega)).trans (congrArg (· + o) hb)

theorem body_wf (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) : (bodyEnv m0 m).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ h.kept _ (frame_mapped hs frame_le i hi),
    base_noWrap (frame_le.trans hs.2.1)⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem body_match [Kraken.Labels] (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) :
    Match (bodyEnv m0 m) bodyS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs frame_le (by decide), trivial⟩
    (by rw [h.sp]; simp [Sym.eval]) trivial trivial trivial trivial

theorem body_regs_match [Kraken.Labels] (m : MachineData) : Match (Env.ofMachine m []) regsS m := match_nil m

/-- A block that writes only locals, keeping the unsaved nonvolatile registers. -/
theorem body_step [Kraken.Labels] (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {st : MachineData} {S : SState}
    (hwf : (bodyEnv m0 m).WF) (hm : Match (bodyEnv m0 m) S st) (hsp : S.sp = .ptr 0 0)
    (hw : S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 3712)) = true)
    (hk : ∀ r ∈ keep, S.reg r = some (.reg r)) : Body m0 st := by
  refine h.ofBlockW (body_match hs h) hm hwf rfl hsp (fun r hr ↦ ⟨.reg r, ?_, hk r hr⟩)
    rfl frame_le hs.2.1 slots_fit ?_
  · simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · intro w hw'
    have hlim := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlim
    exact .inl ⟨hlim.1, by omega, fun p hp ↦ .inl (hlim.2.trans (slots_lower p hp))⟩

/-- Local bytes may be used as call arguments without overlapping the callee's stack. -/
theorem loc_ok (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {o n : Nat} (ho : o + n ≤ 3792) :
    (⟨loc m0 o, n⟩ : Region).Ok m.dmem :=
  KeccakGkr.sub_ok ⟨fun i hi ↦ h.kept _ (frame_mapped hs frame_le i hi),
    base_noWrap (frame_le.trans hs.2.1)⟩ ho

theorem loc_offStack (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {o n N : Nat}
    (ho : o ≤ 3792) (hN : 3792 + N ≤ verifyKeccakStack) : OffStack m (loc m0 o) n N := by
  have hn := hN.trans hs.2.1
  exact .inr (by rw [stackBelow_eq h.sp hn, base_toNat hn, loc_toNat hs ho]; omega)

/-- The epilogue keeps memory and returns the verdict in X0. -/
theorem runExit [Host] {k : Nat} (hp : Placed code k) (hs : StackOk m0 verifyKeccakStack) (hf : Body m0 m)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = retOf m0 → Saved m0 st.data → st.data.dmem = m.dmem →
      st.data.regs.X0 = m.regs.X0 → R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b45Offset)⟩ := by
  have hwf := body_wf hs hf
  have hm := body_match hs hf
  refine exec_then (b45_in_code.trans hp.1 (by simp [b45])) e45 hwf hm fun st hm' hpc ↦ .done _ ?_
  obtain ⟨hr, hsv⟩ := hf.exit hm' hwf (by decide)
  exact cont st (hpc.trans hr) hsv (hm'.dmem_eq hwf rfl) (UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl))

/-- The failed guards set X0 to zero before the common epilogue. -/
theorem runFail [Host] {k : Nat} (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0) (hf : Body m0 m)
    (hn : (verifyKeccakWords m0.regs.X1.toNat inst values).run s = none) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b44Offset)⟩ := by
  have hm := body_regs_match m
  have hwf := Env.wf_nil m
  refine exec_then (b44_in_code.trans hp.1 (by simp [b44])) e44 hwf hm fun st hm' hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have hr : st.data.regs.X0 = 0 := UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  have hf' : Body m0 st.data := hf.ofBlock hm hm' hwf rfl rfl rfl (by
    intro r hp
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨_, rfl, rfl⟩)
  rw [Nat.add_assoc, b44_next] at hpc
  obtain ⟨d, pc⟩ := st
  have hpc' : pc = Host.addrOf (k + b45Offset) := hpc
  subst pc
  refine runExit hp hpre.1 hf' fun st' hret hsv hd' hr' ↦ ?_
  refine ⟨hret, ?_⟩
  unfold VerifyKeccakPost
  rw [hn]
  refine ⟨hr'.trans hr, (fun _ _ _ e ↦ by cases e), ?_, hsv⟩
  intro q hq
  rw [hd', hd]
  apply hf.same
  rintro (hh | ⟨r, hr, hh⟩)
  · exact hq ⟨stackRegion m0 verifyKeccakStack, List.mem_cons_self, hh⟩
  · exact hq ⟨r, List.mem_cons_of_mem _ hr, hh⟩

end

end NativeRustcVmArm.KeccakGkr.VerifyKeccak
