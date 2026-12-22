module

public import NativeRustcVmArm.Whir.SampleQueries.Tail

/-! Take a fresh challenge and set up its fixed-width bit windows. -/

namespace NativeRustcVmArm.Whir.SampleQueries

open NativeRustcArm hiding InRange Apart Mapped NoWrap SameOutside BytesAt
open NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.SampleQueries NativeRustcVm
open NativeRustcVm.Transcript NativeRustcVm.Whir NativeVm.Model

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {m : MachineData} {k : Nat}

private theorem prepare (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b9Offset)) {j r n : Nat} {s : TState} {qs : List UInt64}
    (hf : SFr m st.data) (hfixed : Fixed m st.data) (hn : n = min (192 / dep m) r)
    (hj : j < cnt m) (hr : r ≠ 0) (hdpos : 0 < dep m) (hdle : dep m ≤ 192)
    (hlen : qs.length + r = cnt m) (h22 : st.data.regs.X22.toNat = n)
    (h25 : st.data.regs.X25.toNat = j) (h27 : st.data.regs.X27.toNat = r)
    (h29 : st.data.regs.X29.toNat = qs.length) (hspill : WordAt st.data.dmem (fA m) m.regs.X0)
    (ht : TStateAt st.data.dmem (tA m) a (sq s).2) (he : EWAt st.data.dmem (off (fA m) 8) (sq s).1)
    (hb : BufWordsAt st.data.dmem (oA m) queryCap qs) (hmodel : Prefix s0 m j r s qs) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b10Offset) ∧
      Inner a s0 m j r s qs n 0 u.data) st := by
  have hc := cnt_le h
  have hlt : qs.length < queryCap := by omega
  have hqc : queryCap = 226 := rfl
  have hnpos : 0 < n := by rw [hn]; exact Nat.lt_min.mpr ⟨Nat.div_pos hdle hdpos, Nat.pos_of_ne_zero hr⟩
  refine hf.regsBlock (b9_in_code.trans hp.1 (by simp [b9])) run_b9 hpc rfl rfl rfl
    fun st' hf' hd' hm hp' ↦ ?_
  have en : k + b9Offset + b9.length = k + b10Offset := by rw [Nat.add_assoc, b9_next]
  change st'.pc = Host.addrOf (k + b9Offset + b9.length) at hp'
  have same {x : XReg} (hx : (after b9 regsS).reg x = some (.reg x)) :
      st'.data.regs.getXReg x = st.data.regs.getXReg x := reg_of hm hx rfl
  have h26 := reg_val hm (r := .X26) rfl
  sym_simp at h26
  have htest : ((Env.ofMachine st.data []).regs .X29).ult 226#64 = true := by
    change st.data.regs.X29.toBitVec.ult 226#64 = true
    rw [bv_ult_toNat, UInt64.toNat_toBitVec, h29]
    exact decide_eq_true (by change qs.length < 226; omega)
  rw [htest] at h26
  have h29' : st'.data.regs.X29.toNat = qs.length + 0 + 1 := by
    have hv := reg_val hm (r := .X29) rfl
    sym_simp at hv
    change st'.data.regs.X29.toBitVec = st.data.regs.X29.toBitVec + 1#64 at hv
    rw [word_bits h29] at hv
    have e := congrArg BitVec.toNat hv
    simpa only [UInt64.toNat_toBitVec, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : qs.length + 1 < 2 ^ 64), Nat.add_zero] using e
  refine .done _ ⟨en ▸ hp', hf', hfixed.move (same (x := .X19) rfl) (same (x := .X20) rfl)
    (same (x := .X21) rfl) (same (x := .X24) rfl),
    (congrArg UInt64.toNat (same (x := .X22) rfl)).trans h22,
    (by rw [Nat.zero_mul]; exact congrArg UInt64.toNat (reg_of hm (r := .X23) (w := 0) rfl rfl)),
    (congrArg UInt64.toNat (same (x := .X25) rfl)).trans h25,
    ?_, (congrArg UInt64.toNat (same (x := .X27) rfl)).trans h27,
    (congrArg UInt64.toNat (reg_of hm (r := .X28) (v := .reg .X22) rfl rfl)).trans h22,
    h29', hd'.symm ▸ hspill, hd'.symm ▸ he, hj, hlen, hr, hdpos, hdle, hn, hnpos,
    hd'.symm ▸ ht, ?_, hmodel⟩
  · change st'.data.regs.X26.toBitVec = BitVec.ofNat 64 qs.length - 226#64
    rw [← word_bits h29]
    exact h26
  · simpa only [List.take_zero, List.append_nil] using (hd'.symm ▸ hb)

/-- The sampler either writes a challenge's windows or advances with none (depth 0 or >192). -/
private theorem dispatch (hp : Placed code k) (h : SampleQueriesPre a s0 m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b8Offset)) {j r : Nat} {s : TState} {qs : List UInt64}
    (hf : SFr m st.data) (hfixed : Fixed m st.data) (hj : j < cnt m) (hr : r ≠ 0)
    (hlen : qs.length + r = cnt m) (h23 : st.data.regs.X23 = m.regs.X0)
    (h25 : st.data.regs.X25.toNat = j) (h26 : st.data.regs.X26.toNat = queryCap)
    (h27 : st.data.regs.X27.toNat = r) (h29 : st.data.regs.X29.toNat = qs.length)
    (hspill : WordAt st.data.dmem (fA m) m.regs.X0) (ht : TStateAt st.data.dmem (tA m) a (sq s).2)
    (he : EWAt st.data.dmem (off (fA m) 8) (sq s).1) (hb : BufWordsAt st.data.dmem (oA m) queryCap qs)
    (hmodel : Prefix s0 m j r s qs) :
    Eventually (step1 Host.exe) (fun u ↦ (u.pc = Host.addrOf (k + b5Offset) ∧
      Advance a s0 m j r 0 (sq s).2 qs u.data) ∨ (u.pc = Host.addrOf (k + b10Offset) ∧
      Inner a s0 m j r s qs (min (192 / dep m) r) 0 u.data)) st := by
  refine hf.regsBlock (b8_in_code.trans hp.1 (by simp [b8])) run_b8 hpc rfl rfl rfl fun u hf' hd' hm hp' ↦ ?_
  have same {x : XReg} (hx : (after b8 regsS).reg x = some (.reg x)) :
      u.data.regs.getXReg x = st.data.regs.getXReg x := reg_of hm hx rfl
  have hfixed' : Fixed m u.data := hfixed.move (same (x := .X19) rfl) (same (x := .X20) rfl)
    (same (x := .X21) rfl) (same (x := .X24) rfl)
  have h22 : u.data.regs.X22.toNat = min (192 / dep m) r := by
    have hv := reg_val hm (r := .X22) rfl
    sym_simp at hv
    have he := congrArg BitVec.toNat hv
    change u.data.regs.X22.toNat = (if st.data.regs.X27.toBitVec.ult st.data.regs.X24.toBitVec = true then
      st.data.regs.X27.toBitVec else st.data.regs.X24.toBitVec).toNat at he
    rw [bv_ult_toNat] at he
    change u.data.regs.X22.toNat = (if decide (st.data.regs.X27.toNat < st.data.regs.X24.toNat) = true then
      st.data.regs.X27.toBitVec else st.data.regs.X24.toBitVec).toNat at he
    rw [h27, hfixed.per] at he
    by_cases hn : r < 192 / dep m
    · simpa only [hn, decide_true, ↓reduceIte, UInt64.toNat_toBitVec, h27,
        Nat.min_eq_right (Nat.le_of_lt hn)] using he
    · simpa only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_toBitVec, hfixed.per,
        Nat.min_eq_left (Nat.le_of_not_gt hn)] using he
  have h25' := (congrArg UInt64.toNat (same (x := .X25) rfl)).trans h25
  have h27' := (congrArg UInt64.toNat (same (x := .X27) rfl)).trans h27
  have h29' := (congrArg UInt64.toNat (same (x := .X29) rfl)).trans h29
  have e8 : k + b8Offset + b8.length = k + b9Offset := by rw [Nat.add_assoc, b8_next]
  simp only [PcOk] at hp'
  sym_simp at hp'
  change u.pc = (if (st.data.regs.X24.toBitVec == 0#64) = true then Labels.label ".LSampleQueries_5"
    else Host.addrOf (k + b8Offset + b8.length)) at hp'
  simp only [beq_iff_eq, word_zero_iff, hfixed.per] at hp'
  by_cases hz : 192 / dep m = 0
  · have hb5 : u.pc = Host.addrOf (k + b5Offset) := by
      simpa [hz, hp.label (j := b5Offset) label_5_at] using hp'
    have hpref : Prefix s0 m (j + 1) r (sq s).2 qs := by
      have he0 : (chunk (dep m) (sq s).1 0).toList = [] := by simp [← List.length_eq_zero_iff, chunk_size]
      simpa only [Prefix, hz, Nat.zero_min, Nat.sub_zero, he0, List.append_nil] using
        (auxP_next hmodel hj hr)
    refine .done _ (.inl ⟨hb5, hf', hfixed', by simpa [hz] using h22, (same (x := .X23) rfl).trans h23,
      h25', (congrArg UInt64.toNat (same (x := .X26) rfl)).trans h26, h27', h29',
      hd'.symm ▸ hspill, hj, Nat.zero_le _, hlen, hd'.symm ▸ ht, hd'.symm ▸ hb, hpref⟩)
  · have hb9 : u.pc = Host.addrOf (k + b9Offset) := by simpa [hz, e8] using hp'
    have hdpos : 0 < dep m := by
      by_cases h0 : dep m = 0
      · exact False.elim (hz (by rw [h0]))
      · exact Nat.pos_of_ne_zero h0
    have hdle : dep m ≤ 192 := by by_contra! hbig; exact hz (Nat.div_eq_of_lt hbig)
    exact Eventually.mono (prepare hp h hb9 hf' hfixed' rfl hj hr hdpos hdle hlen h22 h25' h27' h29'
      (hd'.symm ▸ hspill) (hd'.symm ▸ ht) (hd'.symm ▸ he) (hd'.symm ▸ hb) hmodel) (fun _ hh ↦ .inr hh)

/-- At b6, return if all positions were written; otherwise run the real squeeze call. -/
theorem outerStep (hp : Placed code k) (h : SampleQueriesPre a s0 m)
    (hsq : ∀ sp, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset))
    {j r : Nat} {s : TState} {qs : List UInt64} (ho : Outer a s0 m j r s qs st.data) :
    Eventually (step1 Host.exe) (fun u ↦ Goal a s0 m u ∨ (u.pc = Host.addrOf (k + b5Offset) ∧
      Advance a s0 m j r 0 (sq s).2 qs u.data) ∨ (u.pc = Host.addrOf (k + b10Offset) ∧
      Inner a s0 m j r s qs (min (192 / dep m) r) 0 u.data)) st := by
  refine ho.fr.regsBlock (b6_in_code.trans hp.1 (by simp [b6])) run_b6 hpc rfl rfl rfl
    fun st1 hf1 hd1 hm1 hp1 ↦ ?_
  have k1 (x : XReg) : st1.data.regs.getXReg x = st.data.regs.getXReg x :=
    reg_of hm1 (r := x) (v := .reg x) (by cases x <;> rfl) rfl
  have e6 : k + b6Offset + b6.length = k + b7Offset := by rw [Nat.add_assoc, b6_next]
  simp only [PcOk] at hp1
  sym_simp at hp1
  change st1.pc = (if (st.data.regs.X27.toBitVec == 0#64) = true then Labels.label ".LSampleQueries_12"
    else Host.addrOf (k + b6Offset + b6.length)) at hp1
  simp only [beq_iff_eq, word_zero_iff, ho.remaining] at hp1
  by_cases hr : r = 0
  · subst r
    have hp15 : st1.pc = Host.addrOf (k + b15Offset) := by
      simpa [hp.label (j := b15Offset) label_12_at] using hp1
    exact Eventually.mono (success hp h hp15 hf1 ho.model.doneRemaining (hd1.symm ▸ ho.buf) (hd1.symm ▸ ho.ts))
      (fun _ hh ↦ .inl hh)
  · have hp7 : st1.pc = Host.addrOf (k + b7Offset) := by simpa [hr, e6] using hp1
    have hwf := frame_wf h hf1
    have hm := frame_match h hf1
    refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf hp7 hm fun st2 hm2 hp2 ↦ ?_
    have hf2 := Fr.ofBlock hf1 hm hm2 hwf rfl rfl rfl (by simp)
    have hd2 : st2.data.dmem = st.data.dmem := (hm2.dmem_eq hwf rfl).trans hd1
    have e7 : k + b7Offset + b7.length = k + b8Offset := by rw [Nat.add_assoc, b7_next]
    rw [e7] at hp2
    have k2 (x : XReg) (hx : calleeSaved x = true) : st2.data.regs.getXReg x = st.data.regs.getXReg x :=
      (reg_of hm2 (r := x) (v := .reg x) (by cases x <;> first | rfl | simp [calleeSaved] at hx) rfl).trans (k1 x)
    have htptr : st2.data.regs.X1.toBitVec = tA m := congrArg UInt64.toBitVec
      ((reg_of hm2 (r := .X1) (v := .reg .X23) rfl rfl).trans ((k1 .X23).trans ho.transcript))
    have hctx := context h
    have hle : 128 + squeezeStack ≤ sampleQueriesStack := by unfold sampleQueriesStack; omega
    have hfW := hctx.localOk hf2 hle (o := 8) (n := 24) (by native_decide)
    have hsW : OutOk st2.data (tA m) a (fA m) 8 squeezeStack := by
      simpa only [addr_add_zero] using hctx.localOk hf2 hle (o := 0) (n := 8) (by native_decide)
    have hN := pre_N h
    have hnF : NoWrap (fA m) 128 := base_noWrap (by omega)
    have hnS : NoWrap (stackBelow st2.data squeezeStack) squeezeStack := by
      rw [stackBelow_eq hf2.sp (by have := frame_le; omega)]
      exact NativeRustcVm.NoWrap.mono (base_noWrap (m0 := m) (F := 128 + squeezeStack) (by omega)) (by omega)
    have hfSub : Apart (fA m) 8 (off (fA m) 8) 24 := by
      left
      rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hnF; omega)]
    have hoSub : Apart (oA m) queryBufBytes (off (fA m) 8) 24 := by
      have hout := h.2.2.2.1
      have ha := NativeRustcVmArm.Ring.apart_frame hN frame_le hout.2.2.2.2.1
      apply Apart.mono_right ha
      · change (fA m).toNat ≤ (off (fA m) 8).toNat
        rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hnF; omega)]; omega
      · change (off (fA m) 8).toNat + 24 ≤ (fA m).toNat + 128
        rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hnF; omega)]; omega
    have hsSub : Apart (oA m) queryBufBytes (stackBelow st2.data squeezeStack) squeezeStack :=
      (hctx.outOk hf2 hle h.2.2.2.1).2.2.2.2.1
    refine tsqueezeWrites hctx hsq hf2 hle (by simp) (by native_decide) hp2 (o := 8) (by native_decide) (by native_decide)
      (reg_val hm2 (r := .X0) (v := .ptr 0 8) rfl) htptr (hd2.symm ▸ ho.ts) fun st3 hf3 ht3 he3 k3 hs ↦ ?_
    have hout := h.2.2.2.1
    have hnT : NoWrap (tA m) spongeBytes := NativeRustcVm.NoWrap.mono ho.ts.footprint.1.2 sponge_le'
    have hnO : NoWrap (oA m) queryBufBytes := hout.2.1
    have hb' : BufWordsAt st3.dmem (oA m) queryCap qs :=
      (hd2.symm ▸ ho.buf).of_sameOutside hs (fun q hq hqo ↦ by
        rcases hq with hq | hq | hq
        · exact NativeRustcVm.Apart.not_inRange hoSub hnO hfW.2.1 hqo hq
        · exact NativeRustcVm.Apart.not_inRange (NativeRustcVm.Apart.mono hout.2.2.1 le_rfl le_rfl
            le_rfl (Nat.add_le_add_left sponge_le' _)) hnO hnT hqo hq
        · exact NativeRustcVm.Apart.not_inRange hsSub hnO hnS hqo hq) hnO
    have hspill' : WordAt st3.dmem (fA m) m.regs.X0 :=
      (hd2.symm ▸ ho.spill).of_sameOutside hs fun z hz hq ↦ by
        have hin : InRange (fA m) 8 (fA m + BitVec.ofNat 64 z) :=
          inRange_add (by rwa [NativeRustcVm.length_wordBytes] at hz) (by native_decide)
        have hn8 : NoWrap (fA m) 8 := hnF.mono (by native_decide)
        rcases hq with hq | hq | hq
        · exact NativeRustcVm.Apart.not_inRange hfSub hn8 hfW.2.1 hin hq
        · have hs : Apart (fA m) 8 (tA m) spongeBytes :=
            NativeRustcVm.Apart.mono hsW.2.2.1 le_rfl le_rfl le_rfl (Nat.add_le_add_left sponge_le' _)
          exact NativeRustcVm.Apart.not_inRange hs hn8 hnT hin hq
        · exact NativeRustcVm.Apart.not_inRange hsW.2.2.2.2.1 hn8 hnS hin hq
    have kr (x : XReg) (hx : calleeSaved x = true) : st3.regs.getXReg x = st.data.regs.getXReg x :=
      (k3 x hx).trans (k2 x hx)
    refine Eventually.mono (dispatch hp h (st := ⟨st3, _⟩) rfl hf3 (ho.regs.keep kr) ho.jlt hr ho.len
      ((kr .X23 rfl).trans ho.transcript) ((congrArg UInt64.toNat (kr .X25 rfl)).trans ho.iterations)
      ((congrArg UInt64.toNat (kr .X26 rfl)).trans ho.cap) ((congrArg UInt64.toNat (kr .X27 rfl)).trans ho.remaining)
      ((congrArg UInt64.toNat (kr .X29 rfl)).trans ho.count) hspill' ht3 he3 hb' ho.model) fun _ hh ↦ .inr hh

end

end NativeRustcVmArm.Whir.SampleQueries
