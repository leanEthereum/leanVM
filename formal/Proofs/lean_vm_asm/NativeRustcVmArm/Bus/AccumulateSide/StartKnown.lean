module

public import NativeRustcVmArm.Bus.AccumulateSide.StartKit

/-! Framework known sum entry and handoff. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout NativeVm.Model

@[expose] public section

abbrev onesEntry [Host] (SL : BusLayoutW) (k : Nat) : Int64 :=
  Host.addrOf (k + if SL.framework.size = 0 then b9Offset else b14Offset)

/-- The nonzero known-sum path spills its scalar arguments while using their registers. -/
def knownRestoreSlots : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.reg .X26, 17), (.reg .X23, 18), (.reg .X29, 14),
    (.load 0 160 8, 6), (.load 0 168 8, 7), (.load 0 128 8, 3),
    (.load 0 104 8, 2), (.load 0 96 8, 12), (.load 0 112 8, 13),
    (.load 0 136 8, 1), (.load 0 144 8, 5), (.load 0 40 8, 0), (.load 0 152 8, 4)]

end

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

private theorem pc_count_zero {env : Env} {st : MachineState} {r : XReg}
    (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (hn : (Sym.reg r).eval env = (sv m0 17).toBitVec)
    {f : Nat} (hc : PcOk env (.cond (.cmp .eq .W64 (.reg r) (.lit 0)) label_5)
      (Host.addrOf (k + f)) st) (hf : f = b14Offset) : st.pc = onesEntry SL k := by
  have hz : SBool.eval env (.cmp .eq .W64 (.reg r) (.lit 0)) = decide (SL.framework.size = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, hn]
    change ((sv m0 17).toBitVec == 0#64) = decide (SL.framework.size = 0)
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← sv17 h]
    constructor
    · intro he
      simpa using congrArg BitVec.toNat he
    · intro he
      apply BitVec.eq_of_toNat_eq
      simpa using he
  change st.pc = (if _ then _ else _) at hc
  rw [hz, hf, hp.label (j := b9Offset) label_5_at] at hc
  by_cases hz : SL.framework.size = 0 <;> simpa [onesEntry, hz] using hc

/-- The empty known part stores zero and skips directly to the selector sum. -/
theorem known_empty (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hc : cK SL m0 = 0) (hfr : Fr m0 F N slots keep (outs m0) m)
    (hd : Holds (rsA m0) (sv m0) (DA ++ DA') m) (h23 : m.regs.X23 = sv m0 18)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', OnesReady SL m0 m' → FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  let rs := rs0 m0
  let D := (DA ++ DA') ++ [(.reg .X23, 18)]
  have hd0 : Holds rs (frameworkValues SL m0) D m := by
    refine Holds.congrV (Holds.reg0 (Holds.append hd ?_) (by native_decide) rfl) ?_
    · intro p hp
      have he := List.mem_singleton.mp hp
      subst p
      exact h23
    · intro p hp
      have hlt : ∀ p' ∈ D, p'.2 < 24 := by native_decide
      have := hlt p hp
      interval_cases p.2 <;> rfl
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hfr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hfr.sp
  let E : List (Sym × Nat) := [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26)]
  let D' : List (Sym × Nat) := onesSlots.drop 3
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hfr hd0 hwf hm rfl (by native_decide)
    (D' := D') (E := E) (by native_decide) (by native_decide) ?_ fun st hm' hpc hst ↦ ?_
  · intro st hm' p hp'
    simp only [E, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .lit 0)
        (by intro i hi; interval_cases i <;> rfl)]
      change _ = (kn SL m0 (cK SL m0)).c0
      rw [hc]; rfl
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .lit 0)
        (by intro i hi; interval_cases i <;> rfl)]
      change _ = (kn SL m0 (cK SL m0)).c1
      rw [hc]; rfl
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .lit 0)
        (by intro i hi; interval_cases i <;> rfl)]
      change _ = (kn SL m0 (cK SL m0)).c2
      rw [hc]; rfl
  · have hG' := keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG
    have hs : OnesReady SL m0 st.data := ⟨hst.fr, narrowDesc hst.hd (by native_decide)⟩
    have he := slotBits hd0 (s := .reg .X26) (i := 17) (by native_decide)
    have hp' : st.pc = onesEntry SL k := by
      have hn : (Sym.reg .X26).eval (Env.ofMachine m rs) = (sv m0 17).toBitVec := he
      have hz : SBool.eval (Env.ofMachine m rs) (.cmp .eq .W64 (.reg .X26) (.lit 0)) =
          decide (SL.framework.size = 0) := by
        simp only [SBool.eval, CmpOp.apply, low_W64, hn]
        change ((sv m0 17).toBitVec == 0#64) = decide (SL.framework.size = 0)
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq, ← sv17 h]
        constructor
        · intro ht; simpa using congrArg BitVec.toNat ht
        · intro ht; apply BitVec.eq_of_toNat_eq; simpa using ht
      change st.pc = (if ! SBool.eval _ _ then _ else _) at hpc
      rw [hz, hp.label (j := b14Offset) label_8_at] at hpc
      have hfall : k + b8Offset + b8.length = k + b9Offset := by rw [Nat.add_assoc, b8_next]
      by_cases hz : SL.framework.size = 0 <;> simpa [onesEntry, hz, hfall] using hpc
    exact Gkr.at_pc hp' (cont st.data hs hG')

set_option maxHeartbeats 600000 in
/-- After a nonzero known sum, restore the argument registers from their spills. -/
theorem known_restore (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hst : St m0 (frameworkValues SL m0) knownRestoreSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', OnesReady SL m0 m' → FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hst.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hst.fr.sp
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b13_in_code.trans hp.1 (by simp [b13])) run_b13 hst.fr hst.hd hwf hm rfl (by native_decide)
    (D' := onesSlots) (E := []) (by native_decide) (by native_decide) (fun _ _ _ hp ↦ nomatch hp)
    fun st hm' hpc hst' ↦ ?_
  have hs : OnesReady SL m0 st.data := by simpa only [List.append_nil] using hst'
  have hG' := keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG
  have hn := slotBits hst.hd (s := .reg .X26) (i := 17) (by native_decide)
  have hpc' : PcOk (Env.ofMachine m (rs0 m0))
      (.cond (.cmp .eq .W64 (.reg .X26) (.lit 0)) label_5)
      (Host.addrOf (k + b14Offset)) st := by
    rw [← b13_next, ← Nat.add_assoc]
    exact hpc
  have he := pc_count_zero (r := .X26) (f := b14Offset) hp h hn hpc' rfl
  exact Gkr.at_pc he (cont st.data hs hG')

/-- Store the known sum after the last of the first two framework products. -/
theorem known_store (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    {j : Nat} (hj : cK SL m0 = j) (hf : St m0 (knownValues SL m0 j) knownFirstSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ m', OnesReady SL m0 m' → FormsAt m'.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨m', onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by native_decide) (by native_decide) hf.fr.sp
  let D := knownRestoreSlots.drop 3
  let E := knownRestoreSlots.take 3
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hf.fr hf.hd hwf hm rfl (by native_decide)
    (D' := D) (E := E) (by native_decide) (by native_decide) ?_ fun st hm' hpc hst ↦ ?_
  · intro st hm' p hp
    simp only [E, knownRestoreSlots, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .reg .X21)
        (by intro i hi; interval_cases i <;> rfl)]
      have he := slotValue hf.hd (s := .reg .X21) (i := 40) (by native_decide)
      change _ = (kn SL m0 (cK SL m0)).c0
      rw [hj]
      exact he
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .reg .X19)
        (by intro i hi; interval_cases i <;> rfl)]
      have he := slotValue hf.hd (s := .reg .X19) (i := 41) (by native_decide)
      change _ = (kn SL m0 (cK SL m0)).c1
      rw [hj]
      exact he
    · rw [tval_write hm' rfl rfl (by native_decide) (v := .reg .X20)
        (by intro i hi; interval_cases i <;> rfl)]
      have he := slotValue hf.hd (s := .reg .X20) (i := 42) (by native_decide)
      change _ = (kn SL m0 (cK SL m0)).c2
      rw [hj]
      exact he
  · have hG' := keep_forms h (frameworkWrites h.stack hm' hwf (by native_decide)) hG
    have hc : st.pc = Host.addrOf (k + b13Offset) := hpc.trans (hp.label (j := b13Offset) label_7_at)
    have hD : Holds (rs0 m0) (knownValues SL m0 j) knownRestoreSlots st.data :=
      narrowDesc hst.hd (by native_decide)
    have hn : St m0 (frameworkValues SL m0) knownRestoreSlots st.data := by
      refine ⟨hst.fr, Holds.congrV hD fun p hp ↦ ?_⟩
      have hlt : ∀ q ∈ knownRestoreSlots, q.2 < 37 := by native_decide
      have := hlt p hp
      unfold knownValues
      split <;> first | omega | rfl
    exact Gkr.at_pc hc (known_restore hp h hn hG' cont)

end
end NativeRustcVmArm.Bus.AccumulateSide
