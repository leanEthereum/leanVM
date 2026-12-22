module

public import NativeRustcVmX64.Whir.NextLevel.Frame

set_option linter.concreteInstances false

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level}
  {w : WhirStateW} {alphas : Array EW} {m : MachineData}

omit [Host] in
/-- The compiler materializes a boolean in AL even when the remaining RAX bits are unspecified. -/
theorem tailAlTrunc (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat % 256 = x.toNat % 256 := by
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  show x.toNat % 2 ^ 32 % 2 ^ 64 % 256 = _
  omega

/-- The common epilogue keeps the two outputs and restores all callee-saved registers. -/
theorem tailReturn (hp : Placed code k) (c : PrefixInput a s level w m) {st : MachineState}
    (pc : st.pc = Kraken.Labels.label! label_13) (hb : TailBody m st.data)
    (hAl : (reg st.data .r14).toNat % 256 = (okWord (prefixRun m s level w alphas).isSome).toNat)
    (hT : NextAt st.data.dmem (trPtr m) a (prefixRun m s level w alphas))
    (hW : ∀ w' s', prefixRun m s level w alphas = some (w', s') → WhirAt st.data.dmem (workPtr m) w') :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have hwf := c.wf (ret := 0) hb.fr.kept
  refine exec_at (infix_of b20_in_code (by decide) hp) run_b20 hwf nofun
    (pc.trans (hp.label label_13_at)) (tailMatch hb) fun d hd hret ↦ .done _ ?_
  have hs : Match (envNL m st.data) (after b20 body) d.data := after_eq run_b20 ▸ hd
  obtain ⟨hsv, hsp⟩ := Frame.epilogueA hb.fr hwf hs (by decide +kernel)
  have hend : d.data.dmem = st.data.dmem := hs.dmem_eq hwf (by decide +kernel)
  have ha : reg d.data .rax = UnOp.apply .trunc .W32 (reg st.data .r14) :=
    hs.regs _ (.un .trunc .W32 (.reg .r14)) (by decide +kernel)
  refine ⟨hret.trans (Frame.load_retA hb.fr c.stack (by decide)), hsp, ?_, ?_, ?_, ?_, hsv⟩
  · change (reg d.data .rax).toNat % 256 = _
    rw [ha, tailAlTrunc]; exact hAl
  · change NextAt d.data.dmem _ _ (prefixRun m s level w alphas)
    rw [hend]; exact hT
  · intro w' s' he
    rw [hend]; exact hW w' s' he
  · unfold ChangesIn; rw [hend]; exact tailChanges hb.same

/-- All failed checks after squeezing write zero to the verdict register before the epilogue. -/
theorem tailReject (hp : Placed code k) (c : PrefixInput a s level w m) {st : MachineState}
    (pc : st.pc = Kraken.Labels.label! label_12) (hb : TailBody m st.data)
    (hm : prefixRun m s level w alphas = none) :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have hwf := c.wf (ret := 0) hb.fr.kept
  refine exec_at (infix_of b19_in_code (by decide) hp) run_b19 hwf nofun
    (pc.trans (hp.label label_12_at)) (tailMatch hb) fun d hd hnext ↦ ?_
  have hs : Match (envNL m st.data) (after b19 body) d.data := after_eq run_b19 ▸ hd
  have hdmem : d.data.dmem = st.data.dmem := hs.dmem_eq hwf (by decide +kernel)
  have hf := Frame.of_blockA hb.fr hwf hs (o' := 8) (by decide +kernel) nlSlots
  have hz : reg d.data .r14 = 0#64 := hs.regs _ (.lit 0) (by decide +kernel)
  simp only [PcOk, Nat.add_assoc, b19_next] at hnext
  exact tailReturn hp c (hnext.trans (hp.label label_13_at).symm)
    ⟨hf, fun p hp ↦ by rw [hdmem]; exact hb.same p hp⟩
    (by rw [hm, hz]; rfl) (by simp [hm, NextAt]) (by simp [hm])

end
end NativeRustcVmX64.Whir.Levels.NL
