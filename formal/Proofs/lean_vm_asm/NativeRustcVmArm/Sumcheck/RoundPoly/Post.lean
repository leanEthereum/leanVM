module

public import NativeRustcVmArm.Sumcheck.RoundPoly.Frame

/-! Return from `sumcheck_round_poly` with the model's tag, polynomial and transcript. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

public section

abbrev runR (m0 : MachineData) (s : TState) (c : EW) (e : Option EW) :=
  (sumcheckRoundPoly (cnt m0) c e).run s

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {e : Option EW}
  {m0 m : MachineData} {k : Nat}

/-- The shared rejection epilogue does not write memory. -/
theorem fail (hp : Placed code k) (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    (hr : runR m0 s c e = none) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c e m0 st.data)
      ⟨m, Host.addrOf (k + b12Offset)⟩ := by
  have hk := b12_in_code.trans hp.1 (by simp [b12])
  have hwf := Bus.wf_frame h.1 (by decide : 144 ≤ roundPolyStack) hf.kept
  have hm := Bus.match_frame h.1 (by decide : 144 ≤ roundPolyStack) (by decide : 144 % 16 = 0) hf.sp
  refine exec_then hk run_b12 hwf hm fun st hm' hpc ↦ ?_
  obtain ⟨hret, hsaved⟩ := hf.exit hm' hwf (by native_decide)
  have hx0 : st.data.regs.X0 = 0 := UInt64.toBitVec_inj.mp (hm'.regs .X0 _ rfl)
  have hd := hm'.dmem_eq hwf rfl
  refine Eventually.done _ ⟨hpc.trans hret, ?_, ?_, ?_, ?_, hsaved⟩
  · change st.data.regs.X0 = okWord (runR m0 s c e).isSome
    rw [hr]; exact hx0
  · intro xs si he; change runR m0 s c e = _ at he; rw [hr] at he; contradiction
  · change NextAt _ _ _ (runR m0 s c e)
    rw [hr]
    intro xs si he
    contradiction
  · rw [hd]
    exact NativeRustcVm.SameOutside.mono hf.same fun _ hq ↦
      hq.elim (.inr ∘ .inr) (fun hq ↦ hq.elim .inl (.inr ∘ .inl))

/-- A success epilogue writes the derived coefficient, restores the registers, and returns. -/
theorem success (h : RoundPolyPre a s c e m0) (hf : RFrame m0 m)
    (h19 : (m.regs.getXReg .X19).toBitVec = msgAt m0)
    {ds : List Directive} {j : Nat} {S : SState} (hp : ds.IsInfixAt Host.prog j)
    (hx : exec ds bodyS = some (S, .ret)) (hok : exitOk S 144 slots keep = true)
    (hx0 : S.reg .X0 = some (.lit 1))
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 120)
    {msg : Array EW} {si : TState} (hr : runR m0 s c e = some (msg, si))
    (ht : TStateAt m.dmem (tAt m0) a si)
    (hmsg : ∀ st, Match (envB m0 m) S st → NativeRustcVm.EWsAt st.dmem (msgAt m0) msg.toList) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ RoundPolyPost a s c e m0 st.data)
      ⟨m, Host.addrOf j⟩ := by
  have hwf := wf_envB h hf
  refine exec_then hp hx hwf (match_bodyS h hf h19) fun st hm hpc ↦ ?_
  obtain ⟨hret, hsaved⟩ := hf.exit hm hwf hok
  have hwr {q} (hq : Written (envB m0 m) S q) : InRange (msgAt m0) 120 q :=
    Written.inRange (r := 1) rfl (msgOk h).2.1 hw hq
  have hts := keep_t h (hm.sameOutside hwf) (hm.kept hwf) (fun _ hq ↦ .inl (hwr hq)) ht
  refine Eventually.done _ ⟨hpc.trans hret, ?_, ?_, ?_, ?_, hsaved⟩
  · change st.data.regs.X0 = okWord (runR m0 s c e).isSome
    rw [hr]
    exact UInt64.toBitVec_inj.mp (hm.regs .X0 _ hx0)
  · intro xs si' he
    change runR m0 s c e = _ at he
    rw [hr, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.1]
    exact hmsg _ hm
  · change NextAt _ _ _ (runR m0 s c e)
    rw [hr]
    intro xs si' he
    cases he
    exact hts
  · refine NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hf.same (hm.sameOutside hwf))
      fun q hq ↦ ?_
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr hq)
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inl (hwr hq)

end
end NativeRustcVmArm.Sumcheck.RoundPoly
