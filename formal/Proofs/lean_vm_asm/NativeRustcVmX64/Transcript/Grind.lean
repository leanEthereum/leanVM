module

public import NativeRustcVmX64.Transcript.Callee
public import NativeRustcVmX64.Transcript.Grind.Exec
public import NativeRustcVmX64.Transcript.Arith
public import NativeVm.Equiv.Transcript
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWAbsorbNonce.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateGrind.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateNextScalar.Names
public meta import NativeRustcVmX64.Transcript.Grind.Exec
namespace NativeRustcVmX64.Transcript.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateGrind
open NativeRustcVm.Transcript NativeVm.Model

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 80 := by native_decide

private theorem okSym_eval [Labels] {env : Env} {pow : UInt64}
    (hx : env.regs .rax = pow.toBitVec) :
    (okSym.eval env).toNat % 256 = (okWord (powOkW LeanVM.Parameters.Whir.queryGrindingBits pow)).toNat := by
  have hshift : (shifted.eval env).toNat = pow.toNat * 2 ^ 47 % 2 ^ 64 := by
    change (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 47)).toNat = _
    rw [hx]
    change (pow.toBitVec <<< 47).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, UInt64.toNat_toBitVec]
  have htest : (shifted.eval env == 0#64) = decide (pow.toNat % 2 ^ 17 = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hshift]
    change pow.toNat * 2 ^ 47 % 2 ^ 64 = 0 ↔ _
    omega
  simp only [okSym, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  change (BinOp.apply .merge .W8 (shifted.eval env)
    (if shifted.eval env == 0#64 then 1#64 else 0#64)).toNat % 256 = _
  rw [htest, NativeVm.Equiv.powOkW_eq]
  unfold LeanVM.Protocol.Compile.powOk okWord LeanVM.Parameters.Whir.queryGrindingBits
  by_cases h : pow.toNat % 2 ^ 17 = 0
  · simp only [h, decide_true, ↓reduceIte]
    exact merge_one_mod _
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have he := congrArg BitVec.toNat (low8_replaceLow (shifted.eval env) (low .W8 (0#64)))
    rw [toNat_low] at he
    exact he

variable [Host] {k : Nat}

/-- **`TState::grind` meets its contract.** -/
theorem grind_spec (hp : Placed code k)
    (hns : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateNextScalar.entryLabel) (NextScalarPre a s) (NextScalarPost a s))
    (han : ∀ sp x, Spec (Labels.label NativeRustcVmX64.Vm.SpongeWAbsorbNonce.entryLabel) (AbsorbNoncePre sp x) (AbsorbNoncePost sp x))
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, hgot⟩
  set t := reg m0 .rdi with htdef
  let bits := LeanVM.Parameters.Whir.queryGrindingBits
  have hb0 : bits ≠ 0 := by native_decide
  set fb := stackBelow m0 80 with hfb
  have hn : grindStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw : NativeRustcVm.NoWrap fb (80 + 8) := frame_noWrap hst (by native_decide)
  have hfnw80 : NativeRustcVm.NoWrap fb 80 := by unfold NativeRustcVm.NoWrap at hfnw ⊢; omega
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  have hTF : NativeRustcVm.Apart t 728 fb (80 + 8) := apart_frame htok.1 hn (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb (80 + 8) :=
    apart_frame htok.2.1 hn (by native_decide)
  have hRF : ∀ q, NativeRustcVm.InRange fb (80 + 8) q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart hTF hTn hfnw h hq,
      fun h ↦ not_inRange_of_apart hAF hAn hfnw h hq⟩
  have hsnw := noWrap_stackBelow hst
  have hRS : ∀ q, NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q →
      ¬ NativeRustcVm.InRange t tstateBytes q ∧ ¬ NativeRustcVm.InRange a.addr a.size q :=
    fun q hq ↦ ⟨fun h ↦ not_inRange_of_apart htok.1 hTn hsnw h (inRange_mono hq (by omega)),
      fun h ↦ not_inRange_of_apart htok.2.1 hAn hsnw h (inRange_mono hq (by omega))⟩
  have hfS : ∀ q, NativeRustcVm.InRange fb 80 q →
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q :=
    fun q h ↦ inRange_frame_stack h8 hn (by native_decide) h
  have hwf0 := frame_wf (m0 := m0) (d := m0) (F := 80) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b0Offset + b0.length)).toBitVec) ⟨frame_mapped hst (by native_decide), hfnw⟩
    (by simp) (List.pairwise_singleton _ _)
  have hm0 : Match (frameEnv m0 m0 80 [] (fun _ ↦ 0) (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b0Offset + b0.length)).toBitVec)
      entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  unfold NativeRustcVmX64.Vm.TStateGrind.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateGrind.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 (fun _ _ ↦ rfl) hm0
    fun st2 hm2 hpc2 => ?_
  obtain ⟨hpro, hws2, hx7, hx6, hx3⟩ := after_eq run_b0 ▸ ok_b0
  have hf2 : Frame m0 80 slots 0 st2.data :=
    Frame.of_prologue Frame.entry hwf0 hm2 hpro slots_le (by native_decide)
  have hs2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange fb 80) :=
    sameOutside_low hwf0 hm2 (r := 0) rfl (by native_decide) hws2
  have hsp2 : rspOf st2.data = fb := by rw [hf2.sp, off_zero]
  have hX7 : reg st2.data .rdi = off fb 40 := (hm2.regs .rdi _ hx7).trans (eval_ptr0 40)
  have hX6 : reg st2.data .rsi = t := hm2.regs .rsi _ hx6
  have hX14 : reg st2.data .rbx = t := hm2.regs .rbx _ hx3
  have hts2 : TStateAt st2.data.dmem t a s :=
    hts.frame hf2.kept (fun q hq ↦ hRF q (inRange_mono hq (by omega))) hs2
  -- `next_scalar`, its output at `fb + 40`.
  have hpre2 : NextScalarPre a s st2.data := by
    unfold NextScalarPre
    rw [hX6, hX7]
    exact ⟨stackOk_callee hst hf2.kept hsp2 (by native_decide), hts2,
      TStateOk.callee htok hsp2 hn (by native_decide),
      OutOk.frame hst (by native_decide) hsp2 hf2.kept (by native_decide) (by native_decide) htok hrc⟩
  refine call_then hpc2 (hns a s) hpre2 fun st3 hpc3 hrsp3 ⟨hout3, hnext3, hs3, hsv3⟩ => ?_
  rw [hX7] at hout3
  rw [hX6] at hnext3
  rw [hX7, hX6] at hs3
  have hcal3 : ∀ q, NativeRustcVm.InRange (stackBelow st2.data nextScalarStack) nextScalarStack q →
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q ∧
        ¬ NativeRustcVm.InRange fb (80 + 8) q :=
    fun q hq ↦ inRange_callee hsp2 h8 hn (by native_decide) hq
  have hslot : ∀ j, 40 + 32 ≤ j → j < 80 + 8 → ∀ q, q = off fb j →
      ¬ (NativeRustcVm.InRange (off fb 40) 32 q ∨ NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow st2.data nextScalarStack) nextScalarStack q) := by
    rintro j hj1 hj2 q rfl (h | h | h)
    · rw [inRange_off_iff (by omega) (by omega)] at h; omega
    · exact not_inRange_of_apart hTF hTn hfnw h (inRange_off_self hj2 (by omega))
    · exact (hcal3 _ h).2 (inRange_off_self hj2 (by omega))
  have hf3 : Frame m0 80 slots 8 st3.data :=
    Frame.call_slots hf2 hsv3 hrsp3 hs3
      (fun p hp i hi ↦ hslot _ (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        obtain rfl := hp; dsimp only; omega)
        (by have := slots_le p hp; omega) _ rfl)
      (fun j hj ↦ hslot _ (by omega) (by omega) _ rfl)
  have hso3 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem (fun q ↦
      NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    have hqf : ¬ NativeRustcVm.InRange fb 80 q := fun h ↦ hq.2 (hfS q h)
    rw [hs3 q (by
      rintro (h | h | h)
      · exact hqf (inRange_of_off hfnw80 (by native_decide) h)
      · exact hq.1 h
      · exact hq.2 (hcal3 q h).1)]
    exact hs2 q hqf
  have hX14₃ : reg st3.data .rbx = t := (hsv3.1 .rbx rfl).trans hX14
  -- `b1`: the tag's low byte.
  have hwf3 := frame_wf (m0 := m0) (d := st3.data) (F := 80) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b2Offset + b2.length)).toBitVec)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf3.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf3 nofun
    (hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateGrind.b0_next))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf3.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st4 hm4 hpc4 => ?_
  simp only [PcOk] at hpc4
  sym_simp_at hpc4
  cases hns2 : nextScalar.run s with
  | none =>
    -- `None`: `0`.
    rw [hns2] at hout3
    have h0 : NativeRustcVm.WordAt st3.data.dmem (off fb 40) 0 := hout3
    have ht0 : (frameEnv m0 st3.data 80 [] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b2Offset + b2.length)).toBitVec).load 0 40 1 = BitVec.ofNat 64 0 :=
      load1_of_tag (Or.inl rfl) h0
    simp only [ht0] at hpc4
    simp (config := { decide := true }) only [↓reduceIte] at hpc4
    have hnone : (grind bits).run s = none := by
      rw [NativeVm.Equiv.grind_run hb0, hns2]; rfl
    refine exec_at (infix_of b4_in_code (by simp [b4]) hp) (exec_after exit_b1 run_b4) hwf3 nofun
      (hpc4.trans (hp.label NativeRustcVmX64.Vm.TStateGrind.label_2_at)) hm4 fun st5 hm5 hpc5 => ?_
    obtain ⟨hepi, hmem5, hrax5⟩ := after_eq run_b4 ▸ end_b4
    obtain ⟨hsv5, hrsp5⟩ := Frame.epilogue hf3 hwf3 hm5 hepi
    have hd5 : st5.data.dmem = st3.data.dmem := hm5.dmem_eq hwf3 hmem5
    simp only [PcOk] at hpc5
    refine .done _ ⟨by rw [hpc5]; exact hf3.load_ret hst (by native_decide), hrsp5, ?_, ?_, ?_, hsv5⟩
    · show (reg st5.data .rax).toNat % 256 = (okWord ((grind bits).run s).isSome).toNat
      rw [hnone, show reg st5.data .rax = _ from hm5.regs .rax _ hrax5]; rfl
    · intro x s' h; rw [hnone] at h; cases h
    · intro q hq; rw [hd5]; exact hso3 q hq
  | some p =>
  obtain ⟨x, s1⟩ := p
  rw [hns2] at hout3
  obtain ⟨ht1, hel⟩ := (hout3 : OptEWAt st3.data.dmem (off fb 40) (some x))
  simp only [ewAt_iff, off_off] at hel
  have hts3 : TStateAt st3.data.dmem t a s1 := hnext3 x s1 hns2
  have ht1' : (frameEnv m0 st3.data 80 [] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b2Offset + b2.length)).toBitVec).load 0 40 1 = BitVec.ofNat 64 1 :=
    load1_of_tag (Or.inr rfl) ht1
  simp only [ht1'] at hpc4
  simp (config := { decide := true }) only [↓reduceIte] at hpc4
  -- `b3`: `call absorb_nonce`.
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) (exec_after exit_b1 run_b2) hwf3
    (fun _ _ ↦ rfl) (hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateGrind.b1_next)) hm4
    fun st5 hm5 hpc5 => ?_
  obtain ⟨hmid5, hws5, hx7₅, hx6₅, hw0, hw1, hw2⟩ := after_eq run_b2 ▸ ok_b2
  have hf5 : Frame m0 80 slots 0 st5.data := Frame.of_block hf3 hwf3 hm5 hmid5 slots_le
  have hs5 : NativeRustcVm.SameOutside st3.data.dmem st5.data.dmem (NativeRustcVm.InRange fb 40) :=
    sameOutside_low hwf3 hm5 (r := 0) rfl (by native_decide) hws5
  have hsp5 : rspOf st5.data = fb := by rw [hf5.sp, off_zero]
  have hX7₅ : reg st5.data .rdi = t := (hm5.regs .rdi _ hx7₅).trans hX14₃
  have hX6₅ : reg st5.data .rsi = off fb 16 := (hm5.regs .rsi _ hx6₅).trans (eval_ptr0 16)
  let e := frameEnv m0 st3.data 80 [] (fun _ ↦ 0)
    (Host.addrOf (k + NativeRustcVmX64.Vm.TStateGrind.b2Offset + b2.length)).toBitVec
  have lc0 : e.load 0 48 8 = x.c0.toBitVec := load_ofMachine (o := 48) rfl hel.1
  have lc1 : e.load 0 56 8 = x.c1.toBitVec := load_ofMachine (o := 56) rfl hel.2.1
  have lc2 : e.load 0 64 8 = x.c2.toBitVec := load_ofMachine (o := 64) rfl hel.2.2
  have hx5 : NativeRustcVm.EWAt st5.data.dmem (off fb 16) x := by
    apply ewAt_iff.mpr
    have h0 := wordAt_write hm5 (r := 0) (o := 16) (b := fb) (sz := 88) rfl (by native_decide) hw0
    have h1 := wordAt_write hm5 (r := 0) (o := 24) (b := fb) (sz := 88) rfl (by native_decide) hw1
    have h2 := wordAt_write hm5 (r := 0) (o := 32) (b := fb) (sz := 88) rfl (by native_decide) hw2
    change NativeRustcVm.WordAt _ (off fb 16) (UInt64.ofBitVec (e.load 0 48 8)) at h0
    change NativeRustcVm.WordAt _ (off fb 24) (UInt64.ofBitVec (e.load 0 56 8)) at h1
    change NativeRustcVm.WordAt _ (off fb 32) (UInt64.ofBitVec (e.load 0 64 8)) at h2
    rw [lc0, UInt64.ofBitVec_toBitVec] at h0
    rw [lc1, UInt64.ofBitVec_toBitVec] at h1
    rw [lc2, UInt64.ofBitVec_toBitVec] at h2
    exact ⟨h0, by rwa [off_off], by rwa [off_off]⟩
  have hrcOut : ∀ q, (NativeRustcVm.InRange t tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) →
      ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h (inRange_mono hq (by omega))
  have hso5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem (fun q ↦
      NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := fun q hq ↦ by
    rw [hs5 q fun h ↦ hq (Or.inr (hfS q (inRange_mono h (by native_decide))))]
    exact hso3 q hq
  have hts5 : TStateAt st5.data.dmem t a s1 :=
    hts3.frame (hm5.kept hwf3) (fun q hq ↦ hRF q (inRange_mono hq (by omega))) hs5
  have harg : OutOk st5.data t a (off fb 16) 24 absorbNonceStack :=
    OutOk.frame hst (by native_decide) hsp5 hf5.kept (by native_decide) (by native_decide) htok hrc
  have hpre5 : AbsorbNoncePre s1.sponge x st5.data := by
    unfold AbsorbNoncePre
    rw [hX7₅, hX6₅]
    have h1 : t.toNat + 728 ≤ (stackBelow m0 grindStack).toNat ∨
        (stackBelow m0 grindStack).toNat + (grindStack + 8) ≤ t.toNat := htok.1
    have h2 : t.toNat + 728 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ t.toNat := htok.2.2
    refine ⟨stackOk_callee hst hf5.kept hsp5 (by native_decide),
      RcAt.callee hrc (rc_keep hso5 hrcOut) hsp5 hn (by native_decide),
      ⟨fun j hj ↦ hts5.footprint.1.1 j (by simp only [spongeBytes] at hj; show j < 728; omega), ?_,
        apart_callee (n := grindStack) (F := 80) ?_ hsp5 hn (by native_decide), ?_⟩,
      hts5.sponge, hx5, harg.2.1,
      Apart.sub harg.2.2.1 le_rfl (Nat.add_le_add_left (by native_decide) _), harg.2.2.2.2.1, ?_⟩
    · show t.toNat + 368 ≤ 2 ^ 64; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · show t.toNat + 368 ≤ _ ∨ _ ≤ t.toNat; omega
    · refine got_callee hgot (got_keep hgot hst (writes := [(t, tstateBytes)])
        (by simp [t]) (by simpa using hTn) (by simpa using hso5))
        hsp5 hn (by native_decide) ?_
      intro l hl b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact Apart.sub ((hgot.1 l hl).2.2.2 (t, tstateBytes) (by simp [t]))
          (Nat.le_refl _) (by simp only [spongeBytes, tstateBytes]; omega)
      · exact (hgot.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc5 (han s1.sponge x) hpre5 fun st6 hpc6 hrsp6 ⟨hx0₆, hsp6, hs6, hsv6⟩ => ?_
  rw [hX7₅] at hsp6 hs6
  have hcal6 : ∀ q, NativeRustcVm.InRange (stackBelow st5.data absorbNonceStack) absorbNonceStack q →
      NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q ∧
        ¬ NativeRustcVm.InRange fb (80 + 8) q :=
    fun q hq ↦ inRange_callee hsp5 h8 hn (by native_decide) hq
  have hT368 : ∀ q, NativeRustcVm.InRange t spongeBytes q → NativeRustcVm.InRange t 728 q :=
    fun q h ↦ inRange_mono h (by simp only [spongeBytes]; omega)
  have hf6 : Frame m0 80 slots 8 st6.data := by
    refine Frame.call hf5 hsv6 hrsp6 hs6 (fun q hq ↦ ?_) hfnw slots_le
    rcases hq with hq | hq
    · exact not_inRange_of_apart hTF hTn hfnw (hT368 q hq)
    · exact (hcal6 q hq).2
  set r := s1.sponge.absorbNonce x with hrdef
  have hts6 : TStateAt st6.data.dmem t a { s1 with sponge := r.2 } := by
    refine hts5.with_sponge hsv6.2 (fun q hq ↦ hRS q (hcal6 q hq).1) (fun q hq ↦ hs6 q ?_) hsp6
    rintro (h | h)
    · obtain ⟨j, hj, hw, hq'⟩ := touch_of_inRange (o := 0) (n := 368)
        (hTn' : NativeRustcVm.NoWrap t 728) (by native_decide) (by rwa [off_zero])
      exact hq (Or.inl ⟨j, hj, hw.2, hq'⟩)
    · exact hq (Or.inr h)
  have hso6 : NativeRustcVm.SameOutside m0.dmem st6.data.dmem (fun q ↦
      NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow m0 grindStack) grindStack q) := fun q hq ↦ by
    simp only [not_or] at hq
    rw [hs6 q (by
      rintro (h | h)
      · exact hq.1 (hT368 q h)
      · exact hq.2 (hcal6 q h).1)]
    exact hso5 q (by simp only [not_or]; exact hq)
  -- `b3`: the test and epilogue.
  have hwf6 := frame_wf (m0 := m0) (d := st6.data) (F := 80) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf6.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf6 nofun
    (hpc6.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.TStateGrind.b2_next))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf6.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st7 hm7 hpc7 => ?_
  obtain ⟨hepi, hmem7, hrax7⟩ := after_eq run_b3 ▸ end_b3
  obtain ⟨hsv7, hrsp7⟩ := Frame.epilogue hf6 hwf6 hm7 hepi
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq hwf6 hmem7
  have hrun : (grind bits).run s = if powOkW bits r.1 then some ((), { s1 with sponge := r.2 })
      else none := by
    rw [NativeVm.Equiv.grind_run hb0, hns2]; rfl
  simp only [PcOk] at hpc7
  refine .done _ ⟨by rw [hpc7]; exact hf6.load_ret hst (by native_decide), hrsp7, ?_, ?_, ?_, hsv7⟩
  · show (reg st7.data .rax).toNat % 256 = (okWord ((grind bits).run s).isSome).toNat
    have hiso : ((grind bits).run s).isSome = powOkW bits r.1 := by
      rw [hrun]; split <;> simp_all
    rw [hiso, show reg st7.data .rax = _ from hm7.regs .rax _ hrax7]
    exact okSym_eval (by rw [Env.ofMachine_regs]; exact hx0₆)
  · intro u s' h
    rw [hrun] at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hd7]; exact hts6
    · cases h
  · intro q hq; rw [hd7]; exact hso6 q hq

end

end NativeRustcVmX64.Transcript.Grind
