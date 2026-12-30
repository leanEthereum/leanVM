module

public import NativeRustcVmArm.Whir.LanesOf.Inv

/-!
# `lanes_of`'s returns

`b17`: X0 the lane count, the lanes written.
-/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.LanesOf

public section

variable [Host] {k : Nat}

/-- The contract's end. -/
abbrev Q (m0 : MachineData) : MachineState → Prop :=
  fun s ↦ s.pc = retOf m0 ∧ LanesOfPost m0 s.data

theorem inf (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

omit [Host] in
theorem retOf_eq {st m0 : MachineData} (h : st.regs.X30 = m0.regs.X30) : retOf st = retOf m0 := by
  simp only [retOf, h]

/-- Continue from a state at `pc`. -/
theorem goto {R : MachineState → Prop} {pc : Int64} {s : MachineState} (h : s.pc = pc)
    (H : Eventually (step1 Host.exe) R ⟨s.data, pc⟩) : Eventually (step1 Host.exe) R s := by
  obtain ⟨d, pc'⟩ := s
  simp only at h
  subst h
  exact H

omit [Host] in
theorem pc_taken [Labels] {env : Env} {c : SBool} {l : Label} {next : Int64} {s : MachineState}
    (h : PcOk env (.cond c l) next s) (hc : c.eval env = true) : s.pc = Labels.label l := by
  simp only [PcOk, hc, ↓reduceIte] at h
  exact h

omit [Host] in
theorem pc_fall [Labels] {env : Env} {c : SBool} {l : Label} {next : Int64} {s : MachineState}
    (h : PcOk env (.cond c l) next s) (hc : c.eval env = false) : s.pc = next := by
  simp only [PcOk, hc, Bool.false_eq_true, ↓reduceIte] at h
  exact h

omit [Host] in
theorem toNat_of_eq {x : UInt64} {v : BitVec 64} {n : Nat} (h : x.toBitVec = v)
    (hv : v.toNat = n) : x.toNat = n := by
  rw [← hv, ← h]; rfl

omit [Host] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **`b17`**: X0 the count, the lanes written. -/
theorem ret17 (hp : Placed code k) {m0 st : MachineData} {f : Nat → EW} {n : Nat}
    (hb : Body m0 f n st) (hx0 : st.regs.X0.toNat = n) (hsz : (lanesM m0).size = n)
    (hf : ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = f j) :
    Eventually (step1 Host.exe) (Q m0) ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.LanesOf.b17Offset)⟩ := by
  refine exec_then (inf hp b17_in_code (by simp [b17])) run_b17 (Env.wf_nil _) (match_nil _)
    fun s hm hpc ↦ .done _ ?_
  have hk := after_eq run_b17 ▸ b17_keeps
  have hfr := hb.fr.of_regsS hm hk.1 hk.2
  have hd := hm.dmem_eq (Env.wf_nil _) hk.2
  have h30 : s.data.regs.X30 = m0.regs.X30 := (reg_kept hm (r := .X30) rfl).trans hb.x30
  simp only [PcOk] at hpc
  refine ⟨hpc.trans (retOf_eq h30), post_some hfr (hb.lanes.of_dmem hd) hsz hf ?_⟩
  rw [show s.data.regs.X0 = st.regs.X0 from reg_kept hm (r := .X0) rfl]
  exact hx0

end

end NativeRustcVmArm.Whir.LanesOf
