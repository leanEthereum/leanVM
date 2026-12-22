module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Arrays

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm (Region EWAt)
set_option linter.concreteInstances false

@[expose] public section

abbrev BinaryPre (S : Nat) (lhs rhs : Array EW) (m : MachineData) : Prop :=
  StackOk m S ∧ SliceOk m (reg m .rsi) (reg m .rdx) S ∧ SliceOk m (reg m .rcx) (reg m .r8) S ∧
  EWResultOk m S ∧ EWResultApart m (reg m .rsi) (reg m .rdx) ∧ EWResultApart m (reg m .rcx) (reg m .r8) ∧
  slice m (reg m .rsi) (reg m .rdx) = lhs ∧ slice m (reg m .rcx) (reg m .r8) = rhs

end

public section

variable {m0 d old : MachineData}

theorem binary_pre {S o : Nat} {x y nx ny : BitVec 64} {xs ys : Array EW}
    (hst : StackOk m0 N) (hb : BodyAt m0 0 d) (hle : F + S ≤ N) (ho : o + 32 ≤ F)
    (hl : CheckArray m0 d x nx xs) (hr : CheckArray m0 d y ny ys)
    (di : reg d .rdi = slotA m0 o) (si : reg d .rsi = x) (dx : reg d .rdx = nx)
    (cx : reg d .rcx = y) (r8 : reg d .r8 = ny) : BinaryPre S xs ys d := by
  obtain ⟨hm, hn, ha⟩ := check_slot_ok hst hb hle ho
  refine ⟨hb.callStack hst hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [si, dx]; exact check_sliceOk hst hb hle hl.ok
  · rw [cx, r8]; exact check_sliceOk hst hb hle hr.ok
  · unfold EWResultOk; rw [di]; exact ⟨⟨hm, hn⟩, ha⟩
  · unfold EWResultApart; rw [di, si, dx]; exact check_slot_apart hst ho hl.ok
  · unfold EWResultApart; rw [di, cx, r8]; exact check_slot_apart hst ho hr.ok
  · rw [si, dx]; exact hl.slice
  · rw [cx, r8]; exact hr.slice

theorem mul_pre {o l r : Nat} {x y : EW} (hst : StackOk m0 N) (hb : BodyAt m0 0 d)
    (ho : o + 32 ≤ F) (hl : l + 32 ≤ F) (hr : r + 32 ≤ F)
    (di : reg d .rdi = slotA m0 o) (si : reg d .rsi = slotA m0 l) (dx : reg d .rdx = slotA m0 r)
    (hx : SlotAt m0 d l x) (hy : SlotAt m0 d r y) :
    EWMulPre d ∧ EWAt d.dmem (reg d .rsi) x ∧ EWAt d.dmem (reg d .rdx) y := by
  have hle : F + ewMulStack ≤ N := by decide
  refine ⟨⟨hb.callStack hst hle, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [di]; exact check_slot_ok hst hb hle ho
  · rw [si]; exact check_slot_ok hst hb hle hl
  · rw [dx]; exact check_slot_ok hst hb hle hr
  · rw [si]; exact hx
  · rw [dx]; exact hy

variable [Kraken.Labels]

theorem arg_word {rest : List (BitVec 64 × Nat)} {ret v : BitVec 64} {T : SState} {r : Reg64} {o : Nat}
    (hm : Match (checkEnv m0 old rest ret) T d) (hr : T.reg r = some (word o))
    (hw : frameWord m0 old o v) : reg d r = v :=
  (hm.regs _ _ hr).trans (frame_load hw)

theorem arg_loc {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {T : SState} {r : Reg64} {o : Nat}
    (hm : Match (checkEnv m0 old rest ret) T d) (hr : T.reg r = some (loc o)) : reg d r = slotA m0 o :=
  (hm.regs _ _ hr).trans (eval_ptr0 (o + 8))

theorem arg_reg {env : Env} {T : SState} {r s : Reg64} (hm : Match env T d) (hr : T.reg r = some (.reg s)) :
    reg d r = env.regs s := hm.regs _ _ hr

variable [Host]

theorem check_mle_spec
    (hs : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost) (lhs rhs : Array EW) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      (fun m ↦ MleOfMultilinearEvalPre m ∧ slice m (reg m .rdx) (reg m .rcx) = lhs ∧
        slice m (reg m .r8) (reg m .r9) = rhs)
      (ArithmeticPost mleStack (multilinearEval lhs rhs)) := by
  intro m ⟨hp, hl, hr⟩
  exact (hs m hp).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦ ⟨hpc, hsp, by rwa [hl, hr] at hv, hc, hsv⟩

theorem check_eq_spec (hs : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEval.entryLabel)
      EqEvalPre EqEvalPost) (lhs rhs : Array EW) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEval.entryLabel)
      (BinaryPre eqEvalStack lhs rhs) (ArithmeticPost eqEvalStack (eqEval lhs rhs)) := by
  intro m ⟨hst, hl, hr, ho, ha, hb, el, er⟩
  exact (hs m ⟨hst, hl, hr, ho, ha, hb⟩).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [el, er] at hv, hc, hsv⟩

theorem check_dot_spec (hs : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Dot.entryLabel)
      DotPre DotPost) (lhs rhs : Array EW) (hpos : 0 < min lhs.size rhs.size) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Dot.entryLabel)
      (BinaryPre dotStack lhs rhs) (ArithmeticPost dotStack (dot lhs rhs)) := by
  intro m ⟨hst, hl, hr, ho, ha, hb, el, er⟩
  have hn : 0 < min (reg m .rdx).toNat (reg m .r8).toNat := by
    rw [← el, ← er] at hpos; simpa [slice] using hpos
  exact (hs m ⟨hst, hl, hr, ho, ha, hb, hn⟩).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [el, er] at hv, hc, hsv⟩

theorem check_mul_spec (hs : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (lhs rhs : EW) : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel)
      (fun m ↦ EWMulPre m ∧ EWAt m.dmem (reg m .rsi) lhs ∧ EWAt m.dmem (reg m .rdx) rhs)
      (ArithmeticPost ewMulStack (lhs * rhs)) := by
  intro m ⟨hp, hl, hr⟩
  exact (hs m hp).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [NativeRustcVm.ewOf_of_ewAt hl, NativeRustcVm.ewOf_of_ewAt hr] at hv, hc, hsv⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
