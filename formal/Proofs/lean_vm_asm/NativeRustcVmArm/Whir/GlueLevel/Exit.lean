module

public import NativeRustcVmArm.Whir.GlueLevel.Products

set_option linter.concreteInstances false

namespace NativeRustcVmArm.Whir.GlueLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmArm.Vm.GlueLevel
open NativeRustcVm (EWAt BufEWAt BufWordsAt)
open NativeRustcVm.Transcript (off off_off Agree)

public section

variable [Host] {k : Nat} {s : WhirStateW} {p : Array EW} {qs : Array UInt64}
  {m0 start : MachineData}

/-- Write the completed claim, leaving the slot's point and queries unchanged, and restore the
caller's registers. -/
theorem exit_step (hp : Placed code k) (hpre : GlueLevelPre s p qs m0)
    (hh : Header s m0 start) {m : MachineData} (h : Products s m0 start m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ GlueLevelPost s p qs m0 st.data)
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  obtain ⟨hs, hstate, hcap, hp0, hq0, hw, -⟩ := hpre
  have hF : 112 ≤ glueLevelStack := by native_decide
  obtain ⟨hfmap, hfnw, _⟩ := frame_ok hs hF
  have hc := Readable.mono hw.1 (by decide : 24 ≤ stateBytes)
  have hap : Apart (fb m0) 112 (ptr m0) 24 := by
    have hw' := WhirIn.sub (o := 0) (n := 24) hw (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hw'
    exact NativeRustcVm.Apart.symm (apart_frame hw'.2 hF hs.2.1)
  let env := Env.ofMachine m [(fb m0, 112), (ptr m0, 24)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ h.frame.kept _ (hfmap i hi), hfnw⟩,
    h.frame.readable hc, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match env resultS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hs hF rfl, rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by rw [h.frame.sp]; simp [Sym.eval]) ⟨by simp [Sym.eval]; exact congrArg UInt64.toBitVec h.x25, trivial⟩
      trivial trivial trivial
  have hk4 := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk4 run_b4 hwf hm fun st4 hm4 hpc4 ↦ ?_
  rw [show k + b4Offset + b4.length = k + b5Offset by rw [Nat.add_assoc, b4_next]] at hpc4
  have hfoot : Foot env (after b4 resultS) (ptr m0) stateBytes (· < 24) :=
    foot_two (r₀ := 1) (r₁ := 1) (o₀ := 0) (o₁ := 0) (lo₀ := 0) (lo₁ := 0)
      (hi₀ := 24) (hi₁ := 24) rfl rfl (Nat.add_zero _).symm (Nat.add_zero _).symm
      (by rw [after_eq run_b4]; native_decide) (by native_decide) (by native_decide) (fun _ hj ↦ hj.elim And.right And.right)
  rw [after_eq run_b4] at hfoot
  obtain ⟨hf4, ha4⟩ := state_block h.frame hs hw hm hm4 hwf rfl (by native_decide) hfoot
  have hstate4 : WhirStateAt st4.data.dmem (ptr m0) (glueLevel s (lam m0) p (ood m0) qs (bat m0)) := by
    have ha : Agree m0.dmem st4.data.dmem (ptr m0) stateBytes
        (fun j ↦ (HeaderBytes s j ∨ False) ∨ j < 24) :=
      agree_trans (agree_trans hh.agree h.agree) ha4
    have hkeep := agree_mono ha (W' := fun j ↦ j < 24 ∨ (gluedOff ≤ j ∧ j < gluedOff + 8) ∨ slotOff s ≤ j)
      (fun j hj ↦ by
        rcases hj with (hh | hh) | hh
        · exact .inr (hh.elim (fun h' ↦ .inl h') fun h' ↦ .inr h'.1)
        · exact hh.elim
        · exact .inl hh)
    have hb := agree_mono (agree_trans h.agree ha4) (W' := (· < 24)) (fun _ hx ↦ hx.elim False.elim id)
    have hslt := slot_end hcap
    have hos : 760 ≤ slotOff s := by change 760 ≤ 760 + 2576 * _; omega
    obtain ⟨hb0, hb1, hb2⟩ := NativeRustcVm.ewAt_iff.mp h.batch
    have hl0 := load_word (env := env) (r := 0) (off := 0)
      (v := ((lam m0).square * bat m0).c0) (by rwa [BitVec.add_zero])
    have hl1 := load_word (env := env) (r := 0) (off := 8) hb1
    have hl2 := load_word (env := env) (r := 0) (off := 16) hb2
    have hx22 : env.regs .X22 = (s.claim + lam m0 * ood m0).c0.toBitVec :=
      congrArg (fun c : EW ↦ c.c0.toBitVec) h.claim
    have hx23 : env.regs .X23 = (s.claim + lam m0 * ood m0).c1.toBitVec :=
      congrArg (fun c : EW ↦ c.c1.toBitVec) h.claim
    have hx24 : env.regs .X24 = (s.claim + lam m0 * ood m0).c2.toBitVec :=
      congrArg (fun c : EW ↦ c.c2.toBitVec) h.claim
    have hnew : EWAt st4.data.dmem (ptr m0) (s.claim + lam m0 * ood m0 + (lam m0).square * bat m0) := by
      apply NativeRustcVm.ewAt_iff.mpr
      have w0 := Match.wordAt_write hm4 (r := 1) (o := 0) rfl (by native_decide)
        (v := .bin .eor .W64 (.reg .X22) (.load 0 0 8)) (by native_decide)
      have w1 := Match.wordAt_write hm4 (r := 1) (o := 8) rfl (by native_decide)
        (v := .bin .eor .W64 (.reg .X23) (.load 0 8 8)) (by native_decide)
      have w2 := Match.wordAt_write hm4 (r := 1) (o := 16) rfl (by native_decide)
        (v := .bin .eor .W64 (.reg .X24) (.load 0 16 8)) (by native_decide)
      sym_simp at w0 w1 w2
      rw [hx22, hl0, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, BitVec.add_zero] at w0
      rw [hx23, hl1, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at w1
      rw [hx24, hl2, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at w2
      exact ⟨w0, w1, w2⟩
    have hlen := wordAt_of_agree (agree_sub hb (o := 752) (k := 8) (by native_decide) (by omega)) le_rfl hh.len
    have hla := ewAt_of_agree (agree_sub hb (o := slotOff s) (k := 24)
      (by have hg : gluedBytes = 2576 := rfl; omega) (fun j hj hbad ↦ by omega)) le_rfl hh.lambda
    have hfold' := wordAt_of_agree (agree_sub hb (o := slotOff s + 24) (k := 8)
      (by have hg : gluedBytes = 2576 := rfl; omega) (fun j hj hbad ↦ by omega)) le_rfl
      (show NativeRustcVm.WordAt start.dmem (off (ptr m0) (slotOff s + 24)) s.alphas.size.toUInt64 from
        off_off (ptr m0) (slotOff s) 24 ▸ hh.foldStart)
    have hfold : NativeRustcVm.WordAt st4.data.dmem (off (slot m0 s) 24) s.alphas.size.toUInt64 :=
      (off_off (ptr m0) (slotOff s) 24).symm ▸ hfold'
    have htail {off' n : Nat} (hlo : 32 ≤ off') (hle : off' + n ≤ gluedBytes) :
        Agree m0.dmem st4.data.dmem (off (slot m0 s) off') n (fun _ ↦ False) := by
      rw [off_off]
      refine agree_sub ha (by omega) fun j hj hj' ↦ ?_
      rcases hj' with (hj' | hj') | hj'
      · rcases hj' with hj' | hj' <;> omega
      · exact hj'
      · omega
    have hpoint : BufEWAt st4.data.dmem (off (slot m0 s) 32) stackCap p.toList :=
      bufEWAt_of_agree (htail (off' := 32) (n := 728) (by native_decide) (by native_decide)) (by native_decide) hp0
    have hqueries : BufWordsAt st4.data.dmem (off (slot m0 s) 760) queryCap qs.toList :=
      bufWordsAt_of_agree (htail (off' := 760) (n := 1816) (by native_decide) (by native_decide)) (by native_decide) hq0
    have hfoldBound : s.alphas.size < 2 ^ 64 := by
      have h := hstate.alphas.1
      simp only [Array.length_toList, stackCap] at h
      omega
    exact hstate.glue hcap hkeep hnew hlen ⟨hla, hfoldBound, hfold, hpoint, hqueries⟩
  have h21 : st4.data.regs.X21 = s.glued.size.toUInt64 := (rv hm4 (r := .X21) rfl).trans h.x21
  let env5 := Env.ofMachine st4.data [(fb m0, 112)]
  have hwf5 := wf_frame hf4 hs
  have hk5 := b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk5 run_b5 hwf5 hpc4 (match_frame hf4 hs) fun st5 hm5 hpc5 ↦ Eventually.done _ ?_
  obtain ⟨hSaved, hX30⟩ := Frame.ret hf4 hm5 hwf5 (by simp [slots]) (by native_decide)
  have hd5 := hm5.dmem_eq hwf5 rfl
  have hx0 : st5.data.regs.X0 = 1 := by
    change st5.data.regs.getXReg .X0 = _
    rw [rv hm5 (r := .X0) rfl]
    sym_simp
    rw [show env5.regs .X21 = s.glued.size.toUInt64.toBitVec from congrArg UInt64.toBitVec h21,
      bv_ult_toNat, UInt64.toNat_toBitVec, natCast_toUInt64_toNat]
    · have hlt : s.glued.size < 5 := hcap
      simp [hlt]
    · have hlt : s.glued.size < 5 := hcap
      omega
  have hr : retOf st5.data = retOf m0 := by unfold retOf; rw [hX30]
  exact ⟨hpc5.trans hr, hx0, (by rw [hd5]; exact hstate4),
    fun q hq ↦ by rw [hd5]; exact hf4.same q hq, hSaved⟩

end

end NativeRustcVmArm.Whir.GlueLevel
