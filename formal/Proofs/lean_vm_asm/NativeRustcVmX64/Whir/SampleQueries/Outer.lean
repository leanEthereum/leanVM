module

public import NativeRustcVmX64.Whir.SampleQueries.Basic

namespace NativeRustcVmX64.Whir.SampleQueries

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Whir NativeRustcVmX64.Vm.SampleQueries
open NativeRustcVmX64.Transcript (Frame frameEnv MidOk)
open NativeRustcVm (BufWordsAt WordAt EWAt)

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s0 : TState}

private theorem keep_lows (h : SampleQueriesPre a s0 m) {d d' : MachineData}
    (hs : SameOutside d.dmem d'.dmem (fun q ↦ (InRange (stackBelow m sampleQueriesStack) sampleQueriesStack q ∧
      ¬ InRange (samplerFrame m) 152 q) ∨ InRange (challengeSlot m) 24 q ∨ InRange (transcript m) tstateBytes q))
    {o : Nat} (ho : o + 8 ≤ 72) {v : UInt64} (hv : WordAt d.dmem (loc m o) v) :
    WordAt d'.dmem (loc m o) v := by
  have c := context h
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := c.fnw
  apply local_keep hs hv
  intro i hi hq
  have hin : InRange (samplerFrame m) 152 (loc m (o + i)) := inRange_off_self (by omega) (by omega)
  rcases hq with ⟨_, hq⟩ | hq | hq
  · exact hq hin
  · have hb : (challengeSlot m).toNat = (samplerFrame m).toNat + 72 := toNat_off (by omega)
    rw [Sym.inRange_iff (by rw [hb]; omega), hb, toNat_off (by omega)] at hq
    omega
  · exact c.ofr _ (.inr hq) hin

private theorem squeeze_buf (h : SampleQueriesPre a s0 m) {d d' : MachineData} {qs : List UInt64}
    (hb : BufWordsAt d.dmem (output m) queryCap qs)
    (hs : SameOutside d.dmem d'.dmem (fun q ↦ (InRange (stackBelow m sampleQueriesStack) sampleQueriesStack q ∧
      ¬ InRange (samplerFrame m) 152 q) ∨ InRange (challengeSlot m) 24 q ∨ InRange (transcript m) tstateBytes q)) :
    BufWordsAt d'.dmem (output m) queryCap qs := by
  have c := context h
  have ho := outOk h
  have hn : (output m).toNat + queryBufBytes ≤ 2 ^ 64 := ho.2.1
  have hl : qs.length ≤ queryCap := hb.1
  have hno : ∀ q, InRange (output m) queryBufBytes q →
      ¬ ((InRange (stackBelow m sampleQueriesStack) sampleQueriesStack q ∧
        ¬ InRange (samplerFrame m) 152 q) ∨ InRange (challengeSlot m) 24 q ∨ InRange (transcript m) tstateBytes q) := by
    rintro q hq (hS | hx | ht)
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.2.2.1 ho.2.1 (noWrap_stackBelow c.stack) hq
        (Transcript.inRange_mono hS.1 (by omega))
    · exact c.ofr _ (.inl hq) (Transcript.inRange_of_off (N := 152) c.fnw (by decide : 72 + 24 ≤ 152) hx)
    · exact NativeRustcVm.Apart.not_inRange ho.2.2.1 ho.2.1 c.fp.1.2 hq ht
  refine ⟨hl, NativeRustcVm.BytesAt.of_sameOutside hb.2.1 hs fun i hi ↦ hno _
    (inRange_off_self (by have : i < 8 := hi; unfold queryBufBytes; omega) (by omega)),
    NativeRustcVm.BytesAt.of_sameOutside hb.2.2 hs fun i hi ↦ ?_⟩
  rw [NativeRustcVm.length_wordsBytes] at hi
  rw [show output m + 8#64 + BitVec.ofNat 64 i = off (output m) (8 + i) from off_off _ _ _]
  exact hno _ (inRange_off_self (by unfold queryBufBytes; omega) (by omega))

/-- `b6` pushes the caller's index and remainder into locals, calls the real cubic squeeze,
then returns with the challenge at offset 72 and the query buffer unchanged. -/
theorem squeezeStep (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {j r : Nat} {s : TState} {qs : List UInt64} (hh : Outer m a s0 j r s qs st.data)
    (hpc : st.pc = Host.addrOf (k + b6Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b7Offset) ∧
      Challenge m a j r s st'.data ∧ BufWordsAt st'.data.dmem (output m) queryCap qs ∧
      reg st'.data .rbp = u (per m) ∧ reg st'.data .r12 = u (count m) ∧
      reg st'.data .r13 = transcript m ∧ reg st'.data .r14 = u qs.length) st := by
  have c := context h
  let rret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let env := frameEnv m st.data 144 [] (ret := rret)
  have hwf : env.WF := c.wf0 hh.body.fr.kept
  refine exec_at (Transcript.infix_of b6_in_code (by native_decide) hp) run_b6 hwf (fun _ _ ↦ rfl)
    hpc hh.body.mid fun st1 hm pc1 ↦ ?_
  rw [← after_eq run_b6] at hm
  obtain ⟨hmid, hwr, hj, hr, hdi, hsi⟩ := squeeze_ok
  obtain ⟨atc, _⟩ := hh.body.atCall c hh.ts hwf hm hmid slots_le (wr0_spec hwr)
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange (samplerFrame m) 32) :=
    Transcript.sameOutside_low hwf hm (r := 0) rfl (by native_decide) (wr0_spec hwr)
  have hj' : WordAt st1.data.dmem (loc m 16) j.toUInt64 := by
    have hw := Transcript.wordAt_write hm (r := 0) (o := 16) rfl (by native_decide) (wrote_spec hj)
    change WordAt st1.data.dmem (loc m 16) (UInt64.ofBitVec (reg st.data .rax)) at hw
    rwa [hh.idx] at hw
  have hr' : WordAt st1.data.dmem (loc m 24) r.toUInt64 := by
    have hw := Transcript.wordAt_write hm (r := 0) (o := 24) rfl (by native_decide) (wrote_spec hr)
    change WordAt st1.data.dmem (loc m 24) (UInt64.ofBitVec (reg st.data .rcx)) at hw
    rwa [hh.rem] at hw
  have hn : (samplerFrame m).toNat + 152 ≤ 2 ^ 64 := c.fnw
  have hlo : ∀ {o : Nat}, 32 ≤ o → o + 8 ≤ 152 → ∀ i < 8, ¬ InRange (samplerFrame m) 32 (loc m (o + i)) := by
    intro o ha hb i hi hq
    rw [Sym.inRange_iff (by omega), toNat_off (by omega)] at hq
    omega
  have hre : st1.pc = Labels.label NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel ∧
      retOf st1.data = Host.addrOf (k + b6Offset + b6.length) := pc1
  refine atc.squeeze c hsq slots_le (by rfl : 144 + squeezeStack ≤ sampleQueriesStack)
    (ob := 72) (by native_decide) (by native_decide) (by native_decide) (hm.regs _ _ hdi)
    ((hm.regs _ _ hsi).trans hh.static.ts) hre fun st2 hp2 hw2 ht2 hx2 hsv hso ↦ .done _ ?_
  have saved : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr ↦
    (hsv r hr).trans ((Match.saved (S₀ := midS) hh.body.mid hm hwf rfl (by native_decide)).1 r hr)
  refine ⟨hp2.trans (by rw [Nat.add_assoc, b6_next]), ⟨hw2, (saved .rbx rfl).trans hh.static.out,
    (saved .r15 rfl).trans hh.static.dep, ht2, hx2, keep_lows h hso (by native_decide) hj',
    keep_lows h hso (by native_decide) hr', ?_, ?_, ?_⟩,
    squeeze_buf h (buf_frame h (by native_decide) hs hh.buf) hso, (saved .rbp rfl).trans hh.static.regPer,
    (saved .r12 rfl).trans hh.static.fuel, (saved .r13 rfl).trans hh.static.ts,
    (saved .r14 rfl).trans hh.len⟩
  · exact keep_lows h hso (by native_decide) (local_keep hs hh.static.locPer (hlo (by native_decide) (by native_decide)))
  · exact keep_lows h hso (by native_decide) (local_keep hs hh.static.locT (hlo (by native_decide) (by native_decide)))
  · exact keep_lows h hso (by native_decide) (local_keep hs hh.static.locFuel (hlo (by native_decide) (by native_decide)))

end

end NativeRustcVmX64.Whir.SampleQueries
