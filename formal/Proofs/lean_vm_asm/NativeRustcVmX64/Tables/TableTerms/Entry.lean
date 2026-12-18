module

public import NativeRustcVmX64.Tables.TableTerms.Blocks
public import Bridge.NativeRustcVmX64.Code.Vm.TableTerms.Names

/-! # Prologue and loop entry -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

theorem lbl_entry (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.TableTerms.entryLabel = Host.addrOf (k + NativeRustcVmX64.Vm.TableTerms.b0Offset) :=
  hp.label NativeRustcVmX64.Vm.TableTerms.entry_at
theorem lbl_1 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.TableTerms.label_1 = Host.addrOf (k + NativeRustcVmX64.Vm.TableTerms.b1Offset) :=
  hp.label NativeRustcVmX64.Vm.TableTerms.label_1_at
theorem lbl_6 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.TableTerms.label_6 = Host.addrOf (k + NativeRustcVmX64.Vm.TableTerms.b15Offset) :=
  hp.label NativeRustcVmX64.Vm.TableTerms.label_6_at
theorem lbl_7 (hp : Placed code k) : Labels.label NativeRustcVmX64.Vm.TableTerms.label_7 = Host.addrOf (k + NativeRustcVmX64.Vm.TableTerms.b16Offset) :=
  hp.label NativeRustcVmX64.Vm.TableTerms.label_7_at

theorem addr_eq {i j : Nat} (h : i = j) : Host.addrOf i = Host.addrOf j := by rw [h]

/-- A machine state at an address. -/
theorem at_pc {st : MachineState} {pc : Int64} (h : st.pc = pc) {R : MachineState → Prop}
    (H : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, q⟩ := st
  simp only at h
  subst h
  exact H

/-- An argument word the entry loads: stack argument `j`. -/
theorem ld_arg {ret : BitVec 64} {j : Nat} :
    (Sym.load 1 (8 * j) 8).eval (E m0 m0 [(argA m0, 32)] ret) = stackArg m0 j := by
  show (E m0 m0 [(argA m0, 32)] ret).load 1 (8 * j) 8 = _
  rw [load_eq_wordOf]
  show (wordOf m0.dmem (rspOf m0 + 8#64 + BitVec.ofNat 64 (8 * j))).toBitVec = _
  rw [NativeRustcVm.addr_add_add]
  rfl

omit [Host] in
private theorem entryW40 : WordW 0 40 (.reg .rdi) S0 := by decide +kernel
omit [Host] in
private theorem entryW80 : WordW 0 80 (.reg .rdx) S0 := by decide +kernel
omit [Host] in
private theorem entryW88 : WordW 0 88 (.reg .rcx) S0 := by decide +kernel
omit [Host] in
private theorem entryW96 : WordW 0 96 (.reg .r8) S0 := by decide +kernel
omit [Host] in
private theorem entryW104 : WordW 0 104 (.reg .r9) S0 := by decide +kernel
omit [Host] in
private theorem entryW112 : WordW 0 112 (.reg .rsi) S0 := by decide +kernel
omit [Host] in
private theorem entryW56 : WordW 0 56 (.load 1 24 8) S0 := by decide +kernel
omit [Host] in
private theorem entryW64 : WordW 0 64 (.load 1 16 8) S0 := by decide +kernel
omit [Host] in
private theorem entryW72 : WordW 0 72 (.load 1 0 8) S0 := by decide +kernel

/-- The prologue establishes the first loop head. -/
theorem entry (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    {R : MachineState → Prop}
    (cont : ∀ d, Head a s heights forms m0 0 (0, 0, #[]) s d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b1Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have hS := Pre.stack h
  have hwf : (E m0 m0 [(argA m0, 32)] 0).WF := wf_args h (fun _ h ↦ h)
  have hal : ∀ o : Nat, (Sym.ptr 0 ((392 + o : Nat) : Int)).eval (E m0 m0 [(argA m0, 32)] 0) =
      (E m0 m0 [(argA m0, 32)] 0).base 1 + BitVec.ofInt 64 (o : Int) := by
    intro o
    rw [eval_ptr0, show 392 + o = 384 + (8 + o) by omega, frame_add]
    show _ = rspOf m0 + 8#64 + BitVec.ofInt 64 (o : Int)
    rw [BitVec.ofInt_natCast, NativeRustcVm.addr_add_add]
  have hm : Match (E m0 m0 [(argA m0, 32)] 0) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
      ⟨hal 0, hal 8, hal 16, hal 24, trivial⟩
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm
    fun st hm' hpc ↦ ?_
  have hpro : ProOk 384 8 slots S0 = true := by decide +kernel
  have hW : WrOk S0 [] = true := by decide +kernel
  have hfr : Frame m0 384 slots 8 st.data :=
    Frame.of_prologue Frame.entry hwf hm' hpro (fun p hp ↦ (slots_le p hp).2) slots_cs
  have hs0 := same_block hwf hm' (writesIn_of_pro hpro) (belowRet_of_pro hpro) hW
    (X := fun _ ↦ False) (fun _ h ↦ nomatch h)
  have hFst : ∀ q, NativeRustcVm.InRange (stackBelow m0 384) 384 q →
      NativeRustcVm.InRange (stackBelow m0 N) N q :=
    fun q hq ↦ inRange_frame_stack hS.2.1 hS.1 (by rw [N_eq]; omega) hq
  have hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem
      (fun q ↦ outs m0 q ∨ NativeRustcVm.InRange (stackBelow m0 N) N q) :=
    NativeRustcVm.SameOutside.mono hs0 fun q hq ↦ hq.elim (fun h ↦ .inr (hFst q h)) False.elim
  change st.pc = Host.addrOf (k + b0Offset + b0.length) at hpc
  refine at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b0_next]))) (cont st.data ?_)
  have rg : ∀ {r : Reg64} {v : Sym}, S0.reg r = some v →
      reg st.data r = v.eval (E m0 m0 [(argA m0, 32)] 0) := fun hv ↦ hm'.regs _ _ hv
  have hfA : (Sym.load 1 8 8).eval (E m0 m0 [(argA m0, 32)] 0) = fA m0 := ld_arg (j := 1)
  refine ⟨⟨hfr, hs⟩, ?_, rg (r := .r14) (v := .lit 16) rfl,
    rg (r := .r15) (v := .label tablesL) rfl, ?_, rg (r := .rbx) (v := .lit 0) rfl,
    rg (r := .rsi) (v := .lit 0) rfl, rg (r := .rdx) (v := .lit 0) rfl,
    rg (r := .rcx) (v := .lit 0) rfl,
    rfl, rfl, rfl, ?_, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · intro p hp
    simp only [cws, walks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact wroteW hm' (by omega) (v := .reg .rdi) entryW40 rfl
    · exact wroteW hm' (by omega) (v := .reg .rdx) entryW80 rfl
    · exact wroteW hm' (by omega) (v := .reg .rcx) entryW88 rfl
    · exact wroteW hm' (by omega) (v := .reg .r8) entryW96 rfl
    · exact wroteW hm' (by omega) (v := .reg .r9) entryW104 rfl
    · exact wroteW hm' (by omega) (v := .reg .rsi) entryW112 rfl
    · have hw : (Sym.load 1 24 8).eval (E m0 m0 [(argA m0, 32)] 0) = ev m0 := ld_arg (j := 3)
      exact wroteW hm' (by omega) entryW56 (by
        simpa only [evi, Nat.mul_zero, NativeRustcVm.addr_add_zero] using hw)
    · have hw : (Sym.load 1 16 8).eval (E m0 m0 [(argA m0, 32)] 0) = wA m0 := ld_arg (j := 2)
      exact wroteW hm' (by omega) entryW64 (by simpa only [Nat.mul_zero, NativeRustcVm.addr_add_zero] using hw)
    · have hw : (Sym.load 1 0 8).eval (E m0 m0 [(argA m0, 32)] 0) = hA m0 := ld_arg (j := 0)
      exact wroteW hm' (by omega) entryW72 (by simpa only [Nat.mul_zero, NativeRustcVm.addr_add_zero] using hw)
  · rw [rg (r := .rbp) (v := .bin .add .W64 (.load 1 8 8) (.lit 15832)) rfl, eval_add, hfA]
    simp only [fR, Nat.mul_zero, NativeRustcVm.addr_add_zero]
    rfl
  · exact (Pre.ts h).frame (hm'.kept hwf)
      (fun q hq ↦ (ctx h).stack_not_t (hq.elim (hFst q) False.elim)) hs0

end

end NativeRustcVmX64.Tables.TableTerms
