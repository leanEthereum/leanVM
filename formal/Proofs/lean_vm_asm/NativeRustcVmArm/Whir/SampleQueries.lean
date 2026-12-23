module

public import NativeRustcVmArm.Whir.SampleQueries.Loops

/-! `sample_queries`, with the actual squeeze and 192-bit challenge reader as callees. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm hiding InRange Apart Mapped NoWrap SameOutside BytesAt
open NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.SampleQueries NativeRustcVm
open NativeRustcVm.Transcript NativeRustcVm.Whir NativeVm.Model

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {m : MachineData} {k : Nat}

private theorem start (hp : Placed code k) (h : SampleQueriesPre a s m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (he : Ready a s m st.data) :
    Eventually (step1 Host.exe) (fun u ↦ Goal a s m u ∨
      (u.pc = Host.addrOf (k + b6Offset) ∧ Outer a s m 0 (cnt m) s [] u.data)) st := by
  refine he.fr.regsBlock (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hpc rfl rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have k1 (x : XReg) : st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    reg_of hm1 (r := x) (v := .reg x) (by cases x <;> rfl) rfl
  have en : k + b2Offset + b2.length = k + b3Offset := by rw [Nat.add_assoc, b2_next]
  simp only [PcOk] at hp1
  sym_simp at hp1
  change st1.pc = (if (st.data.regs.X20.toBitVec == 0#64) = true then Labels.label ".LSampleQueries_12"
    else Host.addrOf (k + b2Offset + b2.length)) at hp1
  simp only [beq_iff_eq, word_zero_iff, he.regs.count] at hp1
  by_cases hz : cnt m = 0
  · have hp15 : st1.pc = Host.addrOf (k + b15Offset) := by
      simpa [show m.regs.X2.toNat = 0 from hz, hp.label (j := b15Offset) label_12_at] using hp1
    have hr : auxP (dep m) (cnt m) (cnt m) s = (([] : List UInt64).toArray, s) := by
      rw [hz, auxP_zero_left]
    exact Eventually.mono (success hp h hp15 hf1 hr (hd1.symm ▸ he.buf) (hd1.symm ▸ he.ts)) (fun _ x ↦ .inl x)
  · have hp3 : st1.pc = Host.addrOf (k + b3Offset) := by
      simpa [show m.regs.X2.toNat ≠ 0 from hz, en] using hp1
    have hwf := frame_wf h hf1
    have hm := frame_match h hf1
    refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf hp3 hm fun st2 hm2 hp2 ↦ ?_
    have hp6 : st2.pc = Host.addrOf (k + b6Offset) := hp2.trans (hp.label label_6_at)
    have h3w : ∀ w ∈ (after b3 frameS).mem, w.r = 0 ∧ w.off + w.n ≤ 8 := by native_decide
    have hsl : ∀ p ∈ slots, p.1 + 8 ≤ 128 := by native_decide
    have hf2 : SFr m st2.data := Fr.ofBlockW hf1 hm hm2 hwf rfl rfl (by simp)
      rfl frame_le (pre_N h) hsl (by
        intro w hw
        obtain ⟨hw0, hw8⟩ := h3w w hw
        have hmin : ∀ p ∈ slots, 8 ≤ p.1 := by native_decide
        exact .inl ⟨hw0, by omega, fun p hp ↦ .inl (hw8.trans (hmin p hp))⟩)
    have kw {x : XReg} (hx : (after b3 frameS).reg x = some (.reg x)) :
        st2.data.regs.getXReg x = st.data.regs.getXReg x := (reg_of hm2 hx rfl).trans (k1 x)
    have htptr := (kw (x := .X23) rfl).trans he.transcript
    have hor : OutOk st1.data (tA m) a (fA m) 8 0 := by
      simpa only [NativeRustcVm.addr_add_zero] using
        (context h).localOk hf1 (by simpa using frame_le) (o := 0) (n := 8) (by native_decide)
    have hout := h.2.2.2.1
    have hs : SameOutside st1.data.dmem st2.data.dmem (InRange (fA m) 8) :=
      NativeRustcVm.SameOutside.mono (hm2.sameOutside hwf) (by
      intro q hq
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
      obtain ⟨r, hn⟩ := h3w w hw
      rw [r, show (frameEnv m st1.data).regions[0]? = some (fA m, 128) from rfl] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      exact (Sym.inRange_iff hor.2.1).mpr ⟨by omega, by omega⟩)
    have ht : TStateAt st1.data.dmem (tA m) a s := hd1.symm ▸ he.ts
    have ht' := ht.frame (hm2.kept hwf) (fun q hq ↦ ⟨
      Apart.not_inRange hor.2.2.1 hor.2.1 ht.footprint.1.2 hq,
      Apart.not_inRange hor.2.2.2.1 hor.2.1 ht.footprint.2.1.2 hq⟩) hs
    have hoa : Apart (oA m) queryBufBytes (fA m) 8 :=
      Apart.mono_right (NativeRustcVmArm.Ring.apart_frame (pre_N h) frame_le hout.2.2.2.2.1)
        le_rfl (Nat.add_le_add_left (by decide : 8 ≤ 128) _)
    have hb : BufWordsAt st1.data.dmem (oA m) queryCap [] := hd1.symm ▸ he.buf
    have hb' : BufWordsAt st2.data.dmem (oA m) queryCap [] := hb.of_sameOutside hs
      (fun q hq ho ↦ Apart.not_inRange hoa hout.2.1 hor.2.1 ho hq) hout.2.1
    have hspill := Match.wordAt_write hm2 (r := 0) (o := 0) (b := fA m) rfl (by native_decide)
      (v := .reg .X23) (by native_decide)
    have h27 := (reg_of hm2 (r := .X27) (v := .reg .X20) rfl rfl).trans ((k1 .X20).trans he.regs.count)
    have h23 : st1.data.regs.getXReg .X23 = m.regs.X0 := (k1 .X23).trans he.transcript
    refine .done _ (.inr ⟨hp6, hf2, he.regs.move (kw (x := .X19) rfl) (kw (x := .X20) rfl)
      (kw (x := .X21) rfl) (kw (x := .X24) rfl), htptr,
      congrArg UInt64.toNat (reg_of hm2 (r := .X25) (w := 0) rfl rfl),
      congrArg UInt64.toNat (reg_of hm2 (r := .X26) (w := 226) rfl rfl), congrArg UInt64.toNat h27,
      congrArg UInt64.toNat (reg_of hm2 (r := .X29) (w := 0) rfl rfl), ?_, by omega,
      Nat.zero_add _, ht', hb', Prefix.initial s m⟩)
    change WordAt st2.data.dmem (fA m + BitVec.ofNat 64 0)
      (UInt64.ofBitVec (st1.data.regs.getXReg .X23).toBitVec) at hspill
    rwa [addr_add_zero, UInt64.ofBitVec_toBitVec, h23] at hspill

/-- The placed sampler returns exactly the positions drawn by the plain WHIR model. -/
theorem sampleQueries_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hqb : Spec (Labels.label NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost) :
    ∀ a s, Spec (Labels.label entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) := by
  intro a s m h
  refine Eventually.bind (enter hp h) fun st ⟨hpc, hr⟩ ↦ ?_
  refine Eventually.bind (start hp h hpc hr) fun u hu ↦ ?_
  rcases hu with he | ⟨hp', ho⟩
  · exact .done _ he
  · exact outerRun hp h hsq hqb 0 u hp' ho

end

end NativeRustcVmArm.Whir.SampleQueries
