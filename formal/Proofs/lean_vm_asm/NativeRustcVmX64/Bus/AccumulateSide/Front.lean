module

public import NativeRustcVmX64.Bus.AccumulateSide.LoopKB
public import NativeRustcVmX64.Bus.AccumulateSide.LoopO
import all NativeRustcVmX64.Bus.AccumulateSide.Exec

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private abbrev OnesPrep :=
  frontCore ++ knownSpill ++ [(Rg .r14, 6), (Rg .r15, 7), (Rg .r11, 8)]

private theorem to_ones (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hs : St m0 noWrites (frontV SL m0 (cA SL m0) 0) knownAfter 8 m) :
    Eventually (step1 Host.exe) (fun d ↦
      (d.pc = Host.addrOf (k + b6Offset) ∧ 0 < SL.framework.size ∨
        d.pc = Host.addrOf (k + b10Offset) ∧ SL.framework.size = 0) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) 0) OnesPrep 8 d.data)
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have hr : exec b5 fS = some (testFramework.out, .cond (zeroQ (Lw 64)) label_4) := testFramework.run
  refine St.run h (rest := []) (sz := [296]) (vs := fun _ ↦ 0) (ret := 0) (D' := OnesPrep) (o' := 8) rfl
    (infix_of b5_in_code (by simp [b5]) hp) hr nofun hs.fr hs.same hs.hd (by native_decide)
    (wfRo h hs.fr.kept (by simp)) hs.mt_frame (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun d _ hpc hd _ ↦ ?_
  have hn : (Lw 64).eval (envRo m0 m [] 0) = BitVec.ofNat 64 SL.framework.size :=
    hs.hd.load (r := 0) (o := 72) (i := 6) (by native_decide)
  have hl := h.fw.1
  simp only [PcOk] at hpc
  rw [eval_zero, hn, bvNat (by omega)] at hpc
  refine .done _ ⟨?_, hd⟩
  by_cases he : SL.framework.size = 0
  · exact .inr ⟨by rw [hpc, he]; exact hp.label label_4_at, he⟩
  · refine .inl ⟨?_, by omega⟩
    rw [hpc, decide_eq_false he]
    change Host.addrOf (k + b5Offset + b5.length) = _
    rw [Nat.add_assoc, b5_next]

private theorem ones_init (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hs : St m0 noWrites (frontV SL m0 (cA SL m0) 0) OnesPrep 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b7Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) 0) onesHead 8 d.data)
      ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  let e := envRo m0 m [] 0
  let V := frontV SL m0 (cA SL m0) 0
  let D := frontCore ++ knownSpill ++ [(Rg .r11, 8)]
  have hr : exec b6 fS = some (initFramework.out, .fall) := initFramework.run
  refine St.run h (rest := []) (sz := [296]) (vs := fun _ ↦ 0) (ret := 0) (D' := D) (o' := 8) rfl
    (infix_of b6_in_code (by simp [b6]) hp) hr nofun hs.fr hs.same hs.hd (by native_decide)
    (wfRo h hs.fr.kept (by simp)) hs.mt_frame (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun d _ hpc hd hfresh ↦ ?_
  have hn := hs.hd.reg (r := .r14) (i := 6) (by native_decide)
  have ha := hs.hd.reg (r := .r15) (i := 7) (by native_decide)
  have hlen := h.fw.1
  have hnew : Holds [(fb m0, F + 8)] V
      (onesSum ++ [(Rg .r14, 23), (Rg .r12, 24), (Rg .r15, 25)]) d.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_
      (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _))))))
    · exact hfresh (Rg .r13) (.lit 1) rfl (by rfl)
    · exact hfresh (Rg .rbp) (.lit 0) rfl (by rfl)
    · exact hfresh (Rg .rbx) (.lit 0) rfl (by rfl)
    · rw [hfresh (Rg .r14) (plus (Rg .r15) (shl (Rg .r14))) rfl (by rfl)]
      change U (m.regs.get64 .r15 + BinOp.apply .shl .W64 (m.regs.get64 .r14) 4#64) = _
      rw [ha, hn, shl4]
      change U (off (stackArg m0 1) 16 +
        BitVec.ofNat 64 (16 * (BitVec.ofNat 64 SL.framework.size).toNat)) = _
      rw [bvNat (by omega : SL.framework.size < 2 ^ 64)]
      exact congrArg U (off_off _ _ _)
    · exact hfresh (Rg .r12) (.lit 0) rfl (by rfl)
    · rw [hfresh (Rg .r15) (Rg .r15) rfl (by rfl)]
      exact congrArg U ha
  refine .done _ ⟨?_, (St.add hd (V' := V) (fun _ _ ↦ rfl) hnew).sub (D' := onesHead) (by native_decide)⟩
  rw [hpc]
  rw [Nat.add_assoc, b6_next]

private theorem empty_ones (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hn : SL.framework.size = 0) (hs : St m0 noWrites (frontV SL m0 (cA SL m0) 0) OnesPrep 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b11Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 d.data)
      ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  let D := frontCore ++ knownSpill ++ [(Rg .r11, 8)]
  have hr : exec b10 fS = some (emptyFramework.out, .fall) := emptyFramework.run
  refine St.run h (rest := []) (sz := [296]) (vs := fun _ ↦ 0) (ret := 0) (D' := D) (o' := 8) rfl
    (infix_of b10_in_code (by simp [b10]) hp) hr nofun hs.fr hs.same hs.hd (by native_decide)
    (wfRo h hs.fr.kept (by simp)) hs.mt_frame (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun d _ hpc hd hfresh ↦ ?_
  have hnew : Holds [(fb m0, F + 8)] (frontV SL m0 (cA SL m0) 0) onesSum d.data :=
    holds_cons (hfresh (Rg .r13) (.lit 1) rfl (by rfl))
      (holds_cons (hfresh (Rg .rbp) (.lit 0) rfl (by rfl))
      (holds_cons (hfresh (Rg .rbx) (.lit 0) rfl (by rfl)) (holds_nil _ _ _)))
  refine .done _ ⟨?_, ?_⟩
  · rw [hpc]
    rw [Nat.add_assoc, b10_next]
  · rw [hn]
    exact (St.add hd (V' := frontV SL m0 (cA SL m0) 0) (fun _ _ ↦ rfl) hnew).sub (by native_decide)

private theorem jump_ones (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hs : St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b11Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 d.data)
      ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  have hr : exec b9 fS = some (jumpFramework.out, .jump label_7) := jumpFramework.run
  refine St.run h (rest := []) (sz := [296]) (vs := fun _ ↦ 0) (ret := 0) (D' := frontDone) (o' := 8) rfl
    (infix_of b9_in_code (by simp [b9]) hp) hr nofun hs.fr hs.same hs.hd (by native_decide)
    (wfRo h hs.fr.kept (by simp)) hs.mt_frame (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) fun d _ hpc hd _ ↦ .done _ ⟨hpc.trans (hp.label label_7_at), hd⟩

private theorem known_loop (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec) (hmul : MulSpec)
    {i : Nat} (hi : i < cA SL m0) {m : MachineData} (hs : St m0 noWrites (frontV SL m0 i 0) knownHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b5Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) 0) knownAfter 8 d.data) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  refine Eventually.bind (known_turn hp h hee hmul hi hs) fun ⟨d, pc⟩ hc ↦ ?_
  rcases hc with ⟨hpc, hi', hd⟩ | ⟨hpc, hi', hd⟩
  · simp only at hpc hd; subst pc
    exact known_loop hp h hee hmul hi' hd
  · rw [hi'] at hd
    exact .done _ ⟨hpc, hd⟩
termination_by cA SL m0 - i

private theorem ones_loop (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec)
    {j : Nat} (hj : j < SL.framework.size) {m : MachineData}
    (hs : St m0 noWrites (frontV SL m0 (cA SL m0) j) onesHead 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b11Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 d.data)
      ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  refine Eventually.bind (ones_turn hp h hee hj hs) fun ⟨d, pc⟩ hc ↦ ?_
  rcases hc with ⟨hpc, hj', hd⟩ | ⟨hpc, hj', hd⟩
  · simp only at hpc hd; subst pc
    exact ones_loop hp h hee hj' hd
  · simp only at hpc hd; subst pc
    rw [hj'] at hd
    exact jump_ones hp h hd
termination_by SL.framework.size - j

/-- The prologue and the two framework loops precede any caller-buffer write. -/
theorem front (hp : Placed code k) (h : Pre L rows bl Fm SL m0) (hee : EqSpec) (hmul : MulSpec) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b11Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) SL.framework.size) frontDone 8 d.data)
      ⟨m0, Labels.label entryLabel⟩ := by
  have hknown : Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b5Offset) ∧
      St m0 noWrites (frontV SL m0 (cA SL m0) 0) knownAfter 8 d.data) ⟨m0, Labels.label entryLabel⟩ := by
    refine Eventually.bind (entry hp h) fun ⟨d, pc⟩ ⟨hbranch, hs⟩ ↦ ?_
    rcases hbranch with ⟨hpc, hi⟩ | ⟨hpc, hi⟩
    · simp only at hpc hs; subst pc
      refine Eventually.bind (known_init hp h hs) fun ⟨d, pc⟩ ⟨hpc, hd⟩ ↦ ?_
      simp only at hpc hd; subst pc
      exact known_loop hp h hee hmul hi hd
    · rw [hi]
      exact .done _ ⟨hpc, hs.sub (D' := knownAfter) (by native_decide)⟩
  refine Eventually.bind hknown fun ⟨d, pc⟩ ⟨hpc, hd⟩ ↦ ?_
  simp only at hpc hd; subst pc
  refine Eventually.bind (to_ones hp h hd) fun ⟨d, pc⟩ ⟨hbranch, hs⟩ ↦ ?_
  rcases hbranch with ⟨hpc, hi⟩ | ⟨hpc, hi⟩
  · simp only at hpc hs; subst pc
    refine Eventually.bind (ones_init hp h hs) fun ⟨d, pc⟩ ⟨hpc, hd⟩ ↦ ?_
    simp only at hpc hd; subst pc
    exact ones_loop hp h hee hi hd
  · simp only at hpc hs; subst pc
    exact empty_ones hp h hi hs

end
end NativeRustcVmX64.Bus.AccumulateSide
