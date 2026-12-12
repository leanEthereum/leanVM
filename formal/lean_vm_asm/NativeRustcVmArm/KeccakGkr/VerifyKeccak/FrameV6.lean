module

public import NativeRustcVmArm.KeccakGkr.VerifyKeccak.Exec
public import NativeRustcVmArm.Code.Vm.VerifyKeccak.Names
meta import NativeRustcVmArm.Code.Vm.VerifyKeccak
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
open NativeRustcVm.Field (scaledBytes)

@[expose] public section

def slots : List (Nat × XReg) :=
  [(2480, .X29), (2488, .X30), (2496, .X28), (2504, .X27), (2512, .X26), (2520, .X25),
    (2528, .X24), (2536, .X23), (2544, .X22), (2552, .X21), (2560, .X20), (2568, .X19)]

abbrev tA (m : MachineData) := m.regs.X0.toBitVec
abbrev instA (m : MachineData) := m.regs.X2.toBitVec
abbrev valuesA (m : MachineData) := m.regs.X4.toBitVec
abbrev scA (m : MachineData) := m.regs.X6.toBitVec
abbrev scaledA (m : MachineData) := m.regs.X7.toBitVec
abbrev outA (m : MachineData) := keccakOutArg m

def outputs (m : MachineData) : List Region :=
  [⟨tA m, tstateBytes⟩, ⟨scA m, scratchBytes⟩,
    ⟨scaledA m, scaledBytes⟩, ⟨outA m, outBytes⟩]

def inputs [Labels] (a : Region) (inst values : Array EW) (m : MachineData) : List Region :=
  [a, ewsRegion (instA m) inst.size, ewsRegion (valuesA m) values.size, rcRegion, projectRegion,
    rhoRegion, outputWindowsRegion, inputWindowsRegion, ⟨m.regs.SP.toBitVec, 8⟩]

abbrev Body (m0 m : MachineData) := Fr m0 2576 verifyKeccakStack slots [] (InAny (outputs m0)) m
abbrev loc (m : MachineData) (o : Nat) := off (base m 2576) o
abbrev bodyEnv (m0 m : MachineData) := Env.ofMachine m [(base m0 2576, 2584)]

def Goal [Labels] (a : Region) (s : TState) (inst values : Array EW) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ VerifyKeccakPost a s inst values m0 st.data

end

public section

variable {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem stack_eq : verifyKeccakStack = 6224 := by decide

theorem slots_fit : ∀ p ∈ slots, p.1 + 8 ≤ 2576 := by decide

theorem slots_lower : ∀ p ∈ slots, 2480 ≤ p.1 := by decide

theorem mainAreas [Labels] (h : VerifyKeccakPre a s inst values m0) :
    Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0) := by
  obtain ⟨_, _, _, _, _, _, _, hi, _, _, _, _, hv, _, _, hA⟩ := h
  simpa only [outputs, inputs, hi, hv] using hA

theorem body_stack (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {n : Nat} (hn : n ≤ 3648) :
    StackOk m n :=
  h.stackOk hs (by decide) (by rw [stack_eq]; omega)

theorem body_outside [Labels] (hs : StackOk m0 verifyKeccakStack) (ha : Areas m0 verifyKeccakStack
    (outputs m0) (inputs a inst values m0)) {q : BitVec 64} (hq : InAny (outputs m0) q) :
    ¬ InRange (base m0 2576) 2576 q := by
  obtain ⟨w, hw, hq⟩ := hq
  exact NativeRustcVm.Apart.not_inRange
    (apart_frame hs.2.1 (by decide) (KeccakGkr.Areas.apart_stack ha hw))
    (KeccakGkr.Areas.ok ha (.inl hw)).2 (base_noWrap (by have := hs.2.1; rw [stack_eq] at this; omega)) hq

theorem body_read [Labels] {r : Region} (hs : StackOk m0 verifyKeccakStack)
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

theorem loc_toNat (hs : StackOk m0 verifyKeccakStack) {o : Nat} (ho : o < 2584)
    (hn : NativeRustcVm.NoWrap m0.regs.SP.toBitVec 8) :
    (loc m0 o).toNat = m0.regs.SP.toNat - 2576 + o := by
  have hsp := hs.2.1
  rw [stack_eq] at hsp
  have hb := base_toNat (m0 := m0) (F := 2576) (by omega)
  change m0.regs.SP.toNat + 8 ≤ 2 ^ 64 at hn
  exact (NativeRustcVm.toNat_add_ofNat (by rw [hb]; omega)).trans (congrArg (· + o) hb)

theorem body_wf [Labels] (hs : StackOk m0 verifyKeccakStack)
    (ha : Areas m0 verifyKeccakStack (outputs m0) (inputs a inst values m0)) (h : Body m0 m) :
    (bodyEnv m0 m).WF := by
  have hsp := hs.2.1
  rw [stack_eq] at hsp
  have harg := KeccakGkr.Areas.ok ha (r := ⟨m0.regs.SP.toBitVec, 8⟩) (.inr (by simp [inputs]))
  apply NativeRustcVmArm.Arrays.wf_one
  · intro i hi
    apply h.kept
    by_cases hlt : i < 2576
    · exact frame_mapped hs (by decide) i hlt
    · have he : base m0 2576 + BitVec.ofNat 64 i =
          m0.regs.SP.toBitVec + BitVec.ofNat 64 (i - 2576) := by
        have hi' : i = 2576 + (i - 2576) := by omega
        conv_lhs => rw [hi', ← NativeRustcVm.addr_add_add, base_add_eq]
      rw [he]
      exact harg.1 _ (by change i - 2576 < 8; omega)
  · change (base m0 2576).toNat + 2584 ≤ 2 ^ 64
    rw [base_toNat (by omega)]
    have hno : m0.regs.SP.toNat + 8 ≤ 2 ^ 64 := harg.2
    omega

theorem body_match [Labels] (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) :
    Match (bodyEnv m0 m) bodyS m :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs (by decide) (by decide), trivial⟩
    (by rw [h.sp]; simp [Sym.eval]) trivial trivial trivial trivial

theorem body_regs_match [Labels] (m : MachineData) : Match (Env.ofMachine m []) regsS m := match_nil m

/-- The symbolic body blocks write only below the saved registers. -/
theorem body_step [Labels] (hs : StackOk m0 verifyKeccakStack) (h : Body m0 m) {st : MachineData} {S : SState}
    (hwf : (bodyEnv m0 m).WF) (hm : Match (bodyEnv m0 m) S st) (hsp : S.sp = .ptr 0 0)
    (hw : S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 2480)) = true) :
    Body m0 st := by
  have hn := hs.2.1
  have hb := base_toNat (m0 := m0) (F := 2576) (by rw [stack_eq] at hn; omega)
  have hn' := base_toNat hn
  have hsp' : st.regs.SP = m.regs.SP :=
    UInt64.toBitVec_inj.mp (by rw [hm.sp, hsp, h.sp]; simp [Sym.eval])
  have dest : ∀ q, Written (bodyEnv m0 m) S q →
      (base m0 2576).toNat ≤ q.toNat ∧ q.toNat < (base m0 2576).toNat + 2480 := by
    intro q ⟨w, hw', b, n, hreg, hlo, hhi⟩
    have hlim := List.all_eq_true.mp hw w hw'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlim
    rw [hlim.1] at hreg
    change some (base m0 2576, 2584) = some (b, n) at hreg
    cases hreg
    have := hlim.2
    omega
  refine h.step hsp' (by simp) (hm.kept hwf) (hm.sameOutside hwf) (fun q hq ↦ .inl ?_) ?_
  · rw [Sym.inRange_iff (base_noWrap hn), hn', stack_eq]
    have hh := dest q hq
    rw [hb] at hh
    change 6224 ≤ m0.regs.SP.toNat at hn
    constructor
    · exact le_trans (Nat.sub_le_sub_left (by decide : 2576 ≤ 6224) _) hh.1
    · have h2576 := Nat.le_trans (by decide : 2576 ≤ 6224) hn
      calc
        _ < m0.regs.SP.toNat - 2576 + 2480 := hh.2
        _ ≤ m0.regs.SP.toNat - 2576 + 2576 := Nat.add_le_add_left (by decide : 2480 ≤ 2576) _
        _ = m0.regs.SP.toNat := Nat.sub_add_cancel h2576
        _ = m0.regs.SP.toNat - 6224 + 6224 := (Nat.sub_add_cancel hn).symm
  · intro p hp i hi hq
    have hlo := slots_lower p hp
    have hhi := slots_fit p hp
    have hd := dest _ hq
    have := m0.regs.SP.toNat_lt
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat (by rw [hb]; omega)] at hd
    omega

end

@[expose] public def exitS : SState := init [(2576, true)] (.ptr 0 0)

sym_block exit48 := exec b48 exitS

public section

variable [Host] {k : Nat} {m0 m : MachineData} {a : Region} {s : TState} {inst values : Array EW}

theorem runExit (hp : Placed code k) (hs : StackOk m0 verifyKeccakStack) (hf : Body m0 m)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = retOf m0 → Saved m0 st.data → st.data.dmem = m.dmem →
      st.data.regs.X0 = m.regs.X0 → R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b48Offset)⟩ := by
  have hF : 2576 ≤ verifyKeccakStack := by decide
  have hn := hs.2.1
  let e := Env.ofMachine m [(base m0 2576, 2576)]
  have hwf : e.WF := NativeRustcVmArm.Arrays.wf_one
    (fun i hi ↦ hf.kept _ (frame_mapped hs hF i hi)) (base_noWrap (by omega))
  have hm : Match e exitS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hF (by decide), trivial⟩
      (by rw [hf.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_then (b48_in_code.trans hp.1 (by simp [b48])) exit48 hwf hm fun st hm' hpc ↦ .done _ ?_
  obtain ⟨hr, hsv⟩ := hf.exit hm' hwf (by decide)
  exact cont st (hpc.trans hr) hsv (hm'.dmem_eq hwf rfl) (UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl))

theorem runFail (hp : Placed code k) (hpre : VerifyKeccakPre a s inst values m0) (hf : Body m0 m)
    (hn : (verifyKeccakWords m0.regs.X1.toNat inst values).run s = none) :
    Eventually (step1 Host.exe) (Goal a s inst values m0) ⟨m, Host.addrOf (k + b47Offset)⟩ := by
  refine exec_then (b47_in_code.trans hp.1 (by simp [b47])) e47 (Env.wf_nil _) (body_regs_match m)
    fun st hm hpc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm.dmem_eq (Env.wf_nil _) rfl
  have hr : st.data.regs.X0 = 0 := UInt64.toBitVec_inj.mp (hm.regs .X0 _ rfl)
  have hf' : Body m0 st.data :=
    hf.ofBlock (body_regs_match m) hm (Env.wf_nil _) rfl rfl rfl (by simp)
  rw [Nat.add_assoc, b47_next] at hpc
  obtain ⟨d, pc⟩ := st
  have hpc' : pc = Host.addrOf (k + b48Offset) := hpc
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
