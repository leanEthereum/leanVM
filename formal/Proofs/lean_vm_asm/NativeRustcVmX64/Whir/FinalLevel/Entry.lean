module

public import NativeRustcVmX64.Whir.FinalLevel.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import NativeRustcVm.Sumcheck.RoundPoly
public import NativeVm.Math.Whir.Roots

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel

@[expose] public section

/-- The nonvolatile inputs retained across the read and query grind. -/
structure Reading (m d : MachineData) : Prop where
  frame : Fr m 8 d
  index : NativeRustcVm.WordAt d.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi))
  t : reg d .r12 = tA m
  rate : reg d .r13 = reg m .rdx
  count : reg d .r14 = reg m .rcx
  start : reg d .rbp = reg m .r8
  residual : reg d .rbx = reg m .r9
  len : (reg d .r15).toNat = 2 ^ mu m

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private def proOut : SState := after b0 entryS

omit [Host] in
private theorem runPro : exec b0 entryS = some (proOut, .call "memset") :=
  run_b0.trans (by unfold proOut; rw [after_eq run_b0])

omit [Host] in
private theorem proOut_ok : ProOk 2256 0 slots proOut = true ∧
    (∀ x ∈ proOut.mem, x.r = 0 ∧ x.off + x.n ≤ 2256) ∧
    proOut.reg .rdi = some (.ptr 0 936) ∧ proOut.reg .rdx = some (.lit 768) ∧
    WordW 0 32 (.reg .rsi) proOut ∧
    proOut.reg .r12 = some (.reg .rdi) ∧ proOut.reg .r13 = some (.reg .rdx) ∧
    proOut.reg .r14 = some (.reg .rcx) ∧ proOut.reg .rbp = some (.reg .r8) ∧
    proOut.reg .rbx = some (.reg .r9) := by
  native_decide

private theorem gotSet_apart (c : Ctx a s level ba b w alphas m) :
    (gotAddr "memset").toNat + 8 ≤ (rspOf m).toNat - 2256 ∨
      (rspOf m).toNat + 32 ≤ (gotAddr "memset").toNat := by
  have hg := c.got.1 "memset" (by simp)
  have hs : Apart (gotAddr "memset") 8 (stackBelow m finalLevelStack) (finalLevelStack + 8) :=
    hg.2.2.1
  have ha := hg.2.2.2 (rspOf m + 8#64, 24) (by simp)
  change (gotAddr "memset").toNat + 8 ≤ (stackBelow m finalLevelStack).toNat ∨
    (stackBelow m finalLevelStack).toNat + (finalLevelStack + 8) ≤ (gotAddr "memset").toNat at hs
  change (gotAddr "memset").toNat + 8 ≤ (rspOf m + 8#64).toNat ∨
    (rspOf m + 8#64).toNat + 24 ≤ (gotAddr "memset").toNat at ha
  rw [c.stk_toNat, stack_eq] at hs
  rw [c.arg_toNat] at ha
  have hN : 5232 ≤ (rspOf m).toNat := c.geo.hN
  generalize (gotAddr "memset").toNat = got at hs ha ⊢
  generalize (rspOf m).toNat = sp at hs ha hN ⊢
  clear * - hs ha hN
  rcases hs with hs | hs
  · exact .inl (hs.trans (Nat.sub_le_sub_left (by native_decide) sp))
  · rw [← Nat.add_assoc, Nat.sub_add_cancel hN] at hs
    rcases ha with ha | ha
    · have hlt : got < sp + 8 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 8)) ha
      exact False.elim (Nat.not_lt_of_ge hs hlt)
    · exact .inr (by simpa only [Nat.add_assoc] using ha)

private theorem prologue (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + b1Offset) → Fr m 8 st.data →
      NativeRustcVm.WordAt st.data.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi)) →
      reg st.data .r12 = tA m → reg st.data .r13 = reg m .rdx →
      reg st.data .r14 = reg m .rcx → reg st.data .rbp = reg m .r8 →
      reg st.data .rbx = reg m .r9 → TStateAt st.data.dmem (tA m) a s →
      WhirAt st.data.dmem (pA m) w →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let E := argEnv m m 2256 24 [(gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hg := c.got.1 "memset" (by simp)
  have hwf : E.WF := c.wf1 (fun _ h ↦ h) (c.got.mapped (by simp)) hg.2.1 (gotSet_apart c)
  have hm : Match E entryS m := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rspA, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [E, argEnv, Sym.eval, Env.base] using c.got.byte (by simp : "memset" ∈ _) hi
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) runPro hwf
    (fun _ _ ↦ rfl) hm fun st he hpc ↦ ?_
  obtain ⟨hpro, hw, hrdi, hrdx, hword, hr12, hr13, hr14, hrbp, hrbb⟩ := proOut_ok
  have hf : Frame m 2256 slots 0 st.data :=
    Frame.of_prologueA Frame.entry hwf he hpro slots_le slots_cs
  have hchange : NativeRustcVm.SameOutside m.dmem st.data.dmem (NativeRustcVm.InRange (fa m) 2256) :=
    sameOutside_low hwf he (r := 0) rfl (by native_decide) hw
  have hs : Fr m 0 st.data := ⟨hf, hchange.mono fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
    exact .inl (c.loc_stk hj)⟩
  have ht := c.ts_frame (by native_decide) hf.kept hchange c.ts
  have hdi : reg st.data .rdi = loc m 936 := (he.regs .rdi _ hrdi).trans (eval_ptr0A 936)
  have hdx : reg st.data .rdx = 768#64 := he.regs .rdx _ hrdx
  have hi : NativeRustcVm.WordAt st.data.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi)) :=
    wordAt_write he (r := 0) (o := 32) (sz := 2288) (v := .reg .rsi) rfl (by native_decide) hword
  have hregion : NativeRustcVm.Mapped st.data.dmem (loc m 936) 768 ∧
      NativeRustcVm.NoWrap (loc m 936) 768 := (c.inLoc (by native_decide) hs (N' := 0)
        (by native_decide) (by native_decide) (by native_decide)).1
  have hpre : MemsetPre st.data := by
    dsimp only [MemsetPre]
    rw [hdi, hdx]
    refine ⟨(c.sctx (by native_decide)).stackOk (c.at_call (by native_decide) hs) (by native_decide),
      hregion.1, hregion.2, ?_⟩
    unfold Apart
    rw [hf.sp, c.loc_toNat (by decide : 936 < 2288), c.loc_toNat (by decide : 0 < 2288)]
    omega
  refine call_then hpc hset hpre fun st' hpc' hsp' ⟨_, _, hch, hsv⟩ ↦ ?_
  rw [hdi, hdx] at hch
  have hch' : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (fun q ↦
      NativeRustcVm.InRange (loc m 936) 768 q ∨ NativeRustcVm.InRange (stackBelow st.data 0) 0 q) :=
    fun q hq ↦ hch q (fun h ↦ hq (.inl h))
  obtain ⟨hf', hk⟩ := c.call (by native_decide) hs (by native_decide) hsv hsp' (lo := 936) (n := 768)
    (by native_decide) (by native_decide) (fun _ h ↦ .inr h) hch'
  have ht' := c.ts_call (by native_decide) hs (by native_decide) hsv (fun _ h ↦ c.loc_not_t (by native_decide) h) hch' ht
  refine cont st' (hpc'.trans (by rw [Nat.add_assoc]; rfl)) hf'
    (bytes_call hk (by native_decide) (by simp [NativeRustcVm.length_wordBytes])
      (by simp [NativeRustcVm.length_wordBytes]) hi) ?_ ?_ ?_ ?_ ?_ ht' ?_
  · exact (hsv.1 .r12 rfl).trans (he.regs .r12 _ hr12)
  · exact (hsv.1 .r13 rfl).trans (he.regs .r13 _ hr13)
  · exact (hsv.1 .r14 rfl).trans (he.regs .r14 _ hr14)
  · exact (hsv.1 .rbp rfl).trans (he.regs .rbp _ hrbp)
  · exact (hsv.1 .rbx rfl).trans (he.regs .rbx _ hrbb)
  · refine c.work_call (by native_decide) hs (by native_decide) hch' (fun q h h' ↦ ?_)
      (c.work_frame (by native_decide) hchange c.wa)
    exact c.loc_not_work (by native_decide) h (inRange_mono h' (by native_decide))

omit [Host] in
private def above (n : Nat) : SBool :=
  .and (.not (.cmp .ult .W64 (.reg .rbx) (.lit n))) (.not (.cmp .eq .W64 (.reg .rbx) (.lit n)))

omit [Host] in
private theorem above_false [Labels] (E : Env) {n : Nat} (hn : n < 2 ^ 64)
    (h : (E.regs .rbx).toNat ≤ n) : (above n).eval E = false := by
  have hl : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  simp only [above, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, hl]
  by_cases hh : (E.regs .rbx).toNat < n
  · simp [hh]
  · rw [show E.regs .rbx = BitVec.ofNat 64 n from
      BitVec.eq_of_toNat_eq (by rw [hl]; omega)]
    simp

omit [Host] in
private def residualPower : Sym := .bin .shl .W64 (.lit 1) (.un .trunc .W32 (.reg .rbx))

omit [Host] in
private theorem residualPower_eval [Labels] (E : Env) (hx : (E.regs .rbx).toNat ≤ 5) :
    ((residualPower.eval E).toNat) = 2 ^ (E.regs .rbx).toNat := by
  have h64 : (E.regs .rbx).toNat < 64 := by omega
  have hs : shiftCount .W64 (UnOp.apply .trunc .W32 (E.regs .rbx)) = (E.regs .rbx).toNat := by
    simp only [shiftCount, shiftMask, toNat_low, UnOp.apply, toNat_ext, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega : (E.regs .rbx).toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : (E.regs .rbx).toNat < 2 ^ 8)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) h64
  simp only [residualPower, Sym.eval, BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  simpa using Nat.mod_eq_of_lt (by omega : 2 ^ (E.regs .rbx).toNat < 2 ^ 64)

omit [Host] in
private def savedInput : List Reg64 := [.r12, .r13, .r14, .rbp, .rbx]

omit [Host] in
private def keepInput (S : SState) : Prop := ∀ r ∈ savedInput, S.reg r = some (.reg r)

private instance (S : SState) : Decidable (keepInput S) := by unfold keepInput; infer_instance

omit [Host] in
private theorem guard1 : exec b1 body = some (after b1 body, .cond (above 63) label_26) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)

omit [Host] in
private theorem guard2 : exec b2 body = some (after b2 body, .cond (above 5) label_25) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)

omit [Host] in
private theorem guard2_ok : MidOk 2256 8 slots (after b2 body) = true ∧
    (after b2 body).mem = [] ∧ keepInput (after b2 body) ∧
    (after b2 body).reg .r15 = some residualPower := by native_decide

private theorem guards (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (hf : Fr m 8 st.data)
    (hrbx : reg st.data .rbx = reg m .r9) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b3Offset) → Fr m 8 st'.data →
      st'.data.dmem = st.data.dmem →
      (∀ r ∈ savedInput, reg st'.data r = reg st.data r) →
      (reg st'.data .r15).toNat = 2 ^ mu m → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine Eventually.bind (cond_spec hp c b1_in_code (by simp [b1]) guard1
    (by native_decide) hf hpc) fun st1 ⟨hr, hd, hc⟩ ↦ ?_
  have hg1 : (above 63).eval (argEnv m st.data 2256 24 []) = false :=
    above_false _ (by decide : 63 < 2 ^ 64) (by change (reg st.data .rbx).toNat ≤ 63; rw [hrbx]; exact Nat.le_of_lt_succ c.mu64)
  rw [hg1] at hc
  have hc1 : st1.pc = Host.addrOf (k + b2Offset) := hc.trans (by rw [Nat.add_assoc]; rfl)
  have hf1 := hf.congr hr hd
  have hb1 := (hr .rbx).trans hrbx
  let E := argEnv m st1.data 2256 24 []
  have he : (E.regs .rbx).toNat = mu m := congrArg BitVec.toNat hb1
  have hb : (E.regs .rbx).toNat ≤ 5 := by rw [he]; exact c.mu_le
  have hwf : E.WF := c.wf0 hf1.frame.kept
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) guard2 hwf nofun hc1 (match_body hf1)
    fun st2 hm hc2 ↦ ?_
  obtain ⟨hmid, hmem, hkeep, hpow⟩ := guard2_ok
  have hd2 : st2.data.dmem = st1.data.dmem := hm.dmem_eq hwf hmem
  have hf2 : Fr m 8 st2.data :=
    ⟨Frame.of_blockA hf1.frame hwf hm hmid slots_le, by rw [Sm, hd2]; exact hf1.same⟩
  have hrg : ∀ r ∈ savedInput, reg st2.data r = reg st.data r :=
    fun r hr' ↦ (hm.regs r _ (hkeep r hr')).trans (hr r)
  have hp2 := congrArg BitVec.toNat (hm.regs .r15 _ hpow)
  rw [residualPower_eval E hb, he] at hp2
  have hg2 : (above 5).eval E = false := above_false E (by native_decide) hb
  simp only [PcOk, hg2, Bool.false_eq_true, ite_false] at hc2
  exact cont st2 (hc2.trans (by rw [Nat.add_assoc]; rfl)) hf2 (hd2.trans hd) hrg hp2

omit [Host] in
private theorem runRead : exec b3 body = some (after b3 body, .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) :=
  run_b3.trans (by rw [after_eq run_b3])

omit [Host] in
private theorem readBlock : MidOk 2256 0 slots (after b3 body) = true ∧
    (∀ x ∈ (after b3 body).mem, x.r = 0 ∧ x.off + x.n ≤ 8) ∧
    (after b3 body).reg .rdi = some (.reg .r12) ∧
    (after b3 body).reg .rsi = some (.ptr 0 936) ∧
    (after b3 body).reg .rdx = some (.reg .r15) ∧
    keepInput (after b3 body) ∧ (after b3 body).reg .r15 = some (.reg .r15) := by native_decide

omit [Host] in
private theorem readTest : exec b4 body = some (after b4 body, .cond cAl label_25) :=
  run_b4.trans (by rw [after_eq run_b4])

/-- Read exactly `2^μ` residual values, without consuming the query-grind nonce yet. -/
theorem entry (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (cont : ∀ st folded t, st.pc = Host.addrOf (k + b5Offset) → Reading m st.data →
      WhirAt st.data.dmem (pA m) w → TStateAt st.data.dmem (tA m) a t → OpenOk a t →
      folded.size = 2 ^ mu m → NativeRustcVm.EWsAt st.data.dmem (loc m 936) folded.toList →
      runF level b w alphas m s =
        (C1 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas folded).run t →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) st) :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  refine prologue hp c hset fun st hpc hf hi ht hrate hcnt hstart hmu hts hw ↦ ?_
  refine guards hp c hpc hf hmu fun st0 hpc0 hf0 hd0 hrg hlen ↦ ?_
  let E := argEnv m st0.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf : E.WF := c.wf0 hf0.frame.kept
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) runRead hwf (fun _ _ ↦ rfl) hpc0
    (match_body hf0) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hdi, hsi, hdx, hkeep, h15⟩ := readBlock
  obtain ⟨hf1, hch1⟩ := c.blk hf0 hwf hm1 hmid (by native_decide) hmem
  have hdi1 : reg st1.data .rdi = tA m :=
    (hm1.regs .rdi _ hdi).trans ((hrg .r12 (by simp [savedInput])).trans ht)
  have hsi1 : reg st1.data .rsi = loc m 936 := (hm1.regs .rsi _ hsi).trans (eval_ptr0A 936)
  have hdx1 : (reg st1.data .rdx).toNat = 2 ^ mu m :=
    (congrArg BitVec.toNat (hm1.regs .rdx _ hdx)).trans hlen
  have hlen1 : (reg st1.data .r15).toNat = 2 ^ mu m :=
    (congrArg BitVec.toNat (hm1.regs .r15 _ h15)).trans hlen
  have ht0 : TStateAt st0.data.dmem (tA m) a s := by rw [hd0]; exact hts
  have ht1 := c.ts_frame (by native_decide) (hm1.kept hwf) hch1 ht0
  have hwa1 := c.work_frame (by native_decide) hch1 (by rw [hd0]; exact hw)
  have Hlen : 24 * 2 ^ mu m ≤ 768 := Nat.mul_le_mul_left 24 c.folded
  have hi1 : NativeRustcVm.WordAt st1.data.dmem (loc m 32) (UInt64.ofBitVec (reg m .rsi)) := by
    apply (show NativeRustcVm.WordAt st0.data.dmem (loc m 32) _ by rw [hd0]; exact hi).of_sameOutside hch1
    intro j hj hq
    have hN := c.geo.hN
    have hA := c.geo.hA
    have hj8 : j < 8 := by simpa only [NativeRustcVm.length_wordBytes] using hj
    have hq' := (c.inLc (j := 0) (n := 8) (q := loc m 32 + BitVec.ofNat 64 j)
      (by native_decide) (by native_decide)).mp (by simpa only [loc, off_zero] using hq)
    rw [off_add, c.loc_toNat (by omega : 32 + j < 2288)] at hq'
    omega
  have hle : 2256 + readScalarsStack ≤ finalLevelStack := by native_decide
  have hwh := c.whirT (c.at_call (by native_decide) hf1) hf1.same hle
  have hpre : ReadScalarsPre a s st1.data := by
    dsimp only [ReadScalarsPre]
    rw [hdi1, hsi1, hdx1]
    refine ⟨hwh.1, hwh.2.1, ht1, hwh.2.2.2.1, c.outLoc (by native_decide) hf1 hle (by native_decide)
      (by omega), c.got_call hf1 (by native_decide) hle (by native_decide) ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact c.got_loc (by native_decide) (by omega)
    · exact c.got_rc
  refine call_then hpc1 (hrs a s) hpre fun st2 hpc2 hsp2 hp2 ↦ ?_
  dsimp only [ReadScalarsPost] at hp2
  rw [hdi1, hsi1, hdx1] at hp2
  obtain ⟨hal, hfold, hnext, hch, hsv⟩ := hp2
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      (NativeRustcVm.InRange (loc m 936) (24 * 2 ^ mu m) q ∨ NativeRustcVm.InRange (tA m) tstateBytes q) ∨
      NativeRustcVm.InRange (stackBelow st1.data readScalarsStack) readScalarsStack q) := by
    simpa only [sameOutside_iff, inRange_iff, or_assoc] using hch
  obtain ⟨hf2, hk2⟩ := c.call (by native_decide) hf1 hle hsv hsp2 (lo := 936) (n := 24 * 2 ^ mu m)
    (by native_decide) (by omega) (by intro q h; exact h.elim Or.inr fun ht' ↦ .inl (.inr ht')) hch'
  have hw2 := c.work_call (by native_decide) hf1 hle hch' (fun q h h' ↦ by
    have hp := inRange_mono h' (show stateBytes ≤ whirBytes by native_decide)
    rcases h with h | h
    · exact c.loc_not_work (by omega) h hp
    · exact c.work_not_t h hp) hwa1
  have hpc4 : st2.pc = Host.addrOf (k + b4Offset) := hpc2.trans (by rw [Nat.add_assoc]; rfl)
  refine Eventually.bind (test_spec hp c b4_in_code (by native_decide) readTest (by native_decide) hf2 hpc4 hal)
    fun st3 ⟨hr3, hd3, hpc3⟩ ↦ ?_
  have hf3 := hf2.congr hr3 hd3
  have heq : runF level b w alphas m s =
      (readScalars (2 ^ mu m) >>= C1 (reg m .rsi).toNat level (mu m) (laneFolds m) b w alphas).run s := by
    rw [runF, finalLevelM_eq]
  cases hread : (readScalars (2 ^ mu m)).run s with
  | none =>
    simp only [hread, Option.isSome_none, Bool.false_eq_true, ite_false] at hpc3
    exact none41 hp c hf3 (hpc3.trans (l25 hp)) (heq.trans (run_bind_none hread))
  | some p =>
    simp only [hread, Option.isSome_some, ite_true] at hpc3
    obtain ⟨folded, t⟩ := p
    have hpc5 : st3.pc = Host.addrOf (k + b5Offset) := hpc3.trans (by rw [Nat.add_assoc]; rfl)
    have hk (r : Reg64) (hr : r ∈ savedInput) (hs : calleeSaved r = true) :
        reg st3.data r = reg st.data r :=
      (hr3 r).trans ((hsv.1 r hs).trans ((hm1.regs r _ (hkeep r hr)).trans (hrg r hr)))
    have hi2 := bytes_call hk2 (j := 32) (by native_decide) (by simp [NativeRustcVm.length_wordBytes])
      (by simp [NativeRustcVm.length_wordBytes]) hi1
    have hR : Reading m st3.data := ⟨hf3, by rw [hd3]; exact hi2,
      (hk .r12 (by simp [savedInput]) rfl).trans ht, (hk .r13 (by simp [savedInput]) rfl).trans hrate,
      (hk .r14 (by simp [savedInput]) rfl).trans hcnt, (hk .rbp (by simp [savedInput]) rfl).trans hstart,
      (hk .rbx (by simp [savedInput]) rfl).trans hmu,
      (congrArg BitVec.toNat ((hr3 .r15).trans (hsv.1 .r15 rfl))).trans hlen1⟩
    have ht3 : TStateAt st3.data.dmem (tA m) a t := by rw [hd3]; exact hnext _ _ hread
    have hrts := (NativeVm.Math.KeepsRoots.readScalars (2 ^ mu m)).keeps s folded t hread
    have hoo : OpenOk a t := ⟨by rw [hrts]; exact c.oo.1, c.oo.2⟩
    exact cont st3 folded t hpc5 hR (by rw [hd3]; exact hw2) ht3 hoo
      (NativeRustcVm.Sumcheck.readScalars_size hread) (by rw [hd3]; exact hfold _ _ hread)
      (heq.trans (run_bind_some hread))

end
end
end NativeRustcVmX64.Whir.Levels.FL
