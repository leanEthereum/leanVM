module

public import NativeRustcVmX64.Ring.Claim.Exec
public import NativeRustcVmX64.Ring.Stack
public import NativeRustcVmX64.Got
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingWeight.Names
public meta import NativeRustcVmX64.Ring.Claim.Exec
public meta import NativeRustcVmX64.Spec.Ring

/-!
# `ring_claim_weight` on x86-64

The closure computes `eq_above` into the frame, followed by `ring_weight` on the low
coordinates. The successful ring result is multiplied into the output payload, and
the epilogue stores the success tag separately.
-/

namespace NativeRustcVmX64.Ring.Claim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.RingClaimWeight NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Ring
open NativeRustcVm (EWAt)

set_option linter.concreteInstances false

public section

/-! ## The values `b0` computes -/

section
variable [Labels] (env : Env)

theorem eval_sat : (satS.eval env).toNat = (env.load 1 8 8).toNat - (env.regs .rsi).toNat := by
  simp only [satS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc
  · simp; omega
  · rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]

theorem eval_min : (minS.eval env).toNat = min (env.regs .rsi).toNat (env.load 1 8 8).toNat := by
  simp only [minS, Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  split <;> rename_i hc <;> simp only [BitVec.ult, decide_eq_true_eq] at hc <;> omega

theorem eval_shr :
    (shrS.eval env).toNat = (env.regs .rdx).toNat >>> (env.regs .rsi).toNat := by
  simp only [shrS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true']
  have hr := (env.regs .rdx).isLt
  split <;> rename_i hc
  · have hc' : 64 ≤ (env.regs .rsi).toNat := by simpa [BitVec.ult] using hc
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hc'))]
    rfl
  · have hc' : (env.regs .rsi).toNat < 64 := by simpa [BitVec.ult] using hc
    have hs : shiftCount .W64 (env.regs .rsi) = (env.regs .rsi).toNat := by
      show ((env.regs .rsi).setWidth 8).toNat &&& 63 = _
      rw [BitVec.toNat_setWidth, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [hs]
    exact BitVec.toNat_ushiftRight _ _

theorem eval_above :
    aboveS.eval env = if (env.load 1 8 8).toNat < (env.regs .rsi).toNat then 8#64
      else env.load 1 0 8 + BitVec.ofNat 64 (24 * (env.regs .rsi).toNat) := by
  simp only [aboveS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  have hoff : (env.regs .rsi + env.regs .rsi * 2#64) * 8#64 =
      BitVec.ofNat 64 (24 * (env.regs .rsi).toNat) := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    calc
      _ = (env.regs .rsi * 1#64 + env.regs .rsi * 2#64) * 8#64 := by rw [BitVec.mul_one]
      _ = env.regs .rsi * (1#64 + 2#64) * 8#64 := by rw [BitVec.mul_add]
      _ = 24#64 * env.regs .rsi := by rw [BitVec.mul_assoc, BitVec.mul_comm]; rfl
  split <;> rename_i hc
  · simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq] at hc
    have : ¬ (env.load 1 8 8).toNat < (env.regs .rsi).toNat := by
      rcases hc with hc | hc
      · omega
      · rw [hc]; omega
    rw [ite_eq_right this, hoff]
  · simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq, not_or] at hc
    have h1 : (env.regs .rsi).toNat ≠ (env.load 1 8 8).toNat := fun h ↦ hc.2 (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_left (by omega)]

end

/-! ## Slices of `x` -/

theorem ewsOf_drop (d : DataMem) (b : BitVec 64) (n k : Nat) :
    (NativeRustcVm.ewsOf d b (k + n)).drop k =
      NativeRustcVm.ewsOf d (b + BitVec.ofNat 64 (24 * k)) n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, NativeRustcVm.getElem_ewsOf]
  rw [NativeRustcVm.addr_add_add, Nat.mul_add]

/-- The elements from `x + 24·vc`: `x`'s from `vc`. -/
theorem slice_above {m : MachineData} {a n : BitVec 64} {v : Nat} (hv : v ≤ n.toNat)
    {a' n' : BitVec 64} (ha' : a' = a + BitVec.ofNat 64 (24 * v))
    (hn' : n'.toNat = n.toNat - v) :
    slice m a' n' = (slice m a n).extract v (slice m a n).size := by
  unfold slice
  rw [ha', hn', ← ewsOf_drop m.dmem a (n.toNat - v) v, show v + (n.toNat - v) = n.toNat by omega]
  simp

/-- An empty rest when `vc > |x|`. -/
theorem slice_above_nil {m m' : MachineData} {a n : BitVec 64} {v : Nat} (hv : n.toNat < v)
    {a' n' : BitVec 64} (hn' : n'.toNat = 0) :
    slice m a' n' = (slice m' a n).extract v (slice m' a n).size := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp; omega) fun i h1 h2 ↦ by simp at h1

/-- `x.get(..vc).unwrap_or(x)`: the first `min(vc, |x|)` elements. -/
theorem slice_low {m : MachineData} {a n : BitVec 64} {v : Nat} {n' : BitVec 64}
    (hn' : n'.toNat = min v n.toNat) : slice m a n' = (slice m a n).extract 0 v := by
  unfold slice
  rw [hn']
  apply Array.ext (by simp) fun i h1 h2 ↦ by simp

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 144 := by native_decide

theorem slice_size (m : MachineData) (a n : BitVec 64) : (slice m a n).size = n.toNat := by
  simp [slice]

private theorem slots_ge : ∀ p ∈ slots, 96 ≤ p.1 := by native_decide

/-! ## The contract -/

variable [Host] {k : Nat}

private abbrev claimEnv (m d : MachineData) (ret : BitVec 64) : Env :=
  frameEnv m d 144 [(rspOf m + 8#64, 16), (reg m .rdi, 32)] (fun _ ↦ 0) ret

private theorem claimWf {m d : MachineData} (h : RingClaimWeightPre m)
    (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (claimEnv m d ret).WF := by
  obtain ⟨hst, hargs, _, _, _, _, _, ⟨ho, hoS, hoA⟩, _⟩ := h
  exact frame_wf ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hk, frame_noWrap hst (by native_decide)⟩
    (rest2_ok (args_readable hargs (by native_decide)) ho hk)
    (pairwise3 (R := fun x y : BitVec 64 × Nat ↦ Apart x.1 x.2 y.1 y.2)
      (args_apart hst hargs (by native_decide) (by native_decide))
      (Apart.symm' (apart_frame hoS hst.1 (by native_decide))) (Apart.symm' hoA))

private theorem claimAlias {m d : MachineData} (h : RingClaimWeightPre m) (ret : BitVec 64)
    (j : Nat) (hj : j < 16) :
    (Sym.ptr 0 ((152 + j : Nat) : Int)).eval (claimEnv m d ret) =
      (claimEnv m d ret).base 1 + BitVec.ofInt 64 (j : Int) := by
  have hargs := h.2.1
  have ha := hargs.2
  have hF : 144 ≤ ringClaimWeightStack := by native_decide
  have hst := h.1.1
  rw [eval_ptr0, BitVec.ofInt_natCast]
  change off (stackBelow m 144) (152 + j) = (rspOf m + 8#64) + BitVec.ofNat 64 j
  have hfb := stackBelow_toNat (m := m) (n := 144) (by omega)
  have hx := args_toNat hargs (by native_decide)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_off (by omega), NativeRustcVm.toNat_add_ofNat (by omega), hfb, hx]
  omega

private theorem claimMid {m d : MachineData} (h : RingClaimWeightPre m)
    (hf : Frame m 144 slots 8 d) (hb : reg d .rbx = reg m .rdi) (ret : BitVec 64) :
    Match (claimEnv m d ret) midS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl hb, trivial⟩
    trivial trivial ⟨claimAlias h ret 0 (by native_decide), claimAlias h ret 8 (by native_decide), trivial⟩

/-- Multiply two private frame results directly into the output payload, then store its tag. -/
private theorem finishClaim (hp : Placed code k) {m0 : MachineData} (h : RingClaimWeightPre m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st4 : MachineState} (hpc4 : st4.pc = Host.addrOf (k + b1Offset + b1.length))
    (hf4 : Frame m0 144 slots 8 st4.data) (hb : reg st4.data .rbx = reg m0 .rdi)
    (hs4' : SameOutside m0.dmem st4.data.dmem (InRange (stackBelow m0 ringClaimWeightStack) ringClaimWeightStack))
    {Q W : EW} (hEq4 : EWAt st4.data.dmem (off (stackBelow m0 144) 72) Q)
    (hw4 : OptEWAt st4.data.dmem (off (stackBelow m0 144) 40) (some W)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      OptEWAt st.data.dmem (reg m0 .rdi) (some (Q * W)) ∧
      Changes m0 st.data ringClaimWeightStack (reg m0 .rdi) 32 ∧ Saved m0 st.data) st4 := by
  have hpre := h
  obtain ⟨hst, _, _, _, _, _, _, ⟨⟨hom, hon⟩, hoS, _⟩, _⟩ := h
  let o := reg m0 .rdi
  let fb := stackBelow m0 144
  let E := claimEnv m0
  let Local (q : BitVec 64) := InRange (stackBelow m0 ringClaimWeightStack) ringClaimWeightStack q
  have hwf {d : MachineData} (hk : Kept m0.dmem d.dmem) := claimWf hpre hk
  have hmid {d : MachineData} (hf : Frame m0 144 slots 8 d) := claimMid hpre hf
  have hbound : 144 + ewMulStack ≤ ringClaimWeightStack := by native_decide
  have hstN := hst.1
  have hfbN : fb.toNat = (rspOf m0).toNat - 144 := stackBelow_toNat (by omega)
  have hno : fb.toNat + 152 ≤ 2 ^ 64 := frame_noWrap hst (by native_decide)
  have hstack : ∀ q, InRange fb 144 q → Local q := fun _ h ↦ frame_in hst (by native_decide) h
  have hoff (j : Nat) (hj : j < 152) : (off fb j).toNat = fb.toNat + j := toNat_off (by omega)
  have harg {d : MachineData} (hk : Kept m0.dmem d.dmem) (hsp : rspOf d = fb)
      {j : Nat} (hj : 8 ≤ j) (hjn : j + 24 ≤ 152) : EWArgOk d (off fb j) ewMulStack := by
    have hc : (stackBelow d ewMulStack).toNat = (rspOf m0).toNat - (144 + ewMulStack) := by
      rw [stackBelow_callee hsp (by omega), stackBelow_toNat (by omega)]
    refine ⟨Mapped.keeps (mapped_off (frame_mapped hst (by native_decide)) hjn) hk, ?_, ?_⟩
    · show (off fb j).toNat + 24 ≤ 2 ^ 64
      rw [hoff j (by omega)]; omega
    · unfold Apart
      rw [hc, hoff j (by omega), hfbN]; omega
  let ret3 := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have hwf4 := hwf hf4.kept ret3
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) exit_b2 hwf4 nofun
    (hpc4.trans (by rw [Nat.add_assoc, b1_next])) (hmid hf4 hb ret3)
    fun st5 hm5 hpc5 ↦ ?_
  have htag : (claimEnv m0 st4.data ret3).load 0 40 4 = BitVec.ofNat 64 1 :=
    load4_of_tag (Or.inr rfl) hw4.1
  simp only [PcOk] at hpc5
  sym_simp_at hpc5
  simp (config := { decide := true }) only [htag, ↓reduceIte] at hpc5
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf4 (fun _ _ ↦ rfl)
    (hpc5.trans (by rw [Nat.add_assoc, b2_next])) hm5 fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hm6ok, hw6, h6di, h6si, h6dx, h6bx, hcopy0, hcopy1, hcopy2⟩ := after_eq run_b3 ▸ ok_b3
  have hf6 : Frame m0 144 slots 0 st6.data := Frame.of_block hf4 hwf4 hm6 hm6ok slots_le
  have hsp6 : rspOf st6.data = fb := by rw [hf6.sp, off_zero]
  have hs6 : SameOutside st4.data.dmem st6.data.dmem (InRange fb 40) :=
    sameOutside_low hwf4 hm6 (r := 0) rfl (by native_decide) fun w hw ↦
      ⟨(hw6 w hw).1, (hw6 w hw).2.elim (fun h ↦ by omega) And.right⟩
  have hs6' : SameOutside m0.dmem st6.data.dmem Local :=
    same_trans hs4' hs6 fun q h ↦ hstack q (inRange_le h (by native_decide))
  have gdi : reg st6.data .rdi = off o 8 := (hm6.regs _ _ h6di).trans rfl
  have gsi : reg st6.data .rsi = off fb 72 := (hm6.regs _ _ h6si).trans (eval_ptr0 72)
  have gdx : reg st6.data .rdx = off fb 16 := (hm6.regs _ _ h6dx).trans (eval_ptr0 16)
  have gbx : reg st6.data .rbx = o := (hm6.regs _ _ h6bx).trans (eval_ptr rfl)
  have hEq6 : EWAt st6.data.dmem (off fb 72) Q := by
    refine bytesAt_congr hEq4 fun i hi ↦ hs6 _ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [off_add]
    change ¬ NativeRustcVm.InRange fb 40 (off fb (72 + i))
    rw [NativeRustcVm.inRange_iff (show fb.toNat + 40 ≤ 2 ^ 64 by omega), hoff _ (by omega)]
    omega
  have hW6 : EWAt st6.data.dmem (off fb 16) W := by
    obtain ⟨hw0, hw1, hw2⟩ := ewAt_iff.mp hw4.2
    simp only [off_off] at hw0 hw1 hw2
    have h0 := wordAt_write hm6 (r := 0) (o := 16) rfl (by native_decide) hcopy0
    have h1 := wordAt_write hm6 (r := 0) (o := 24) rfl (by native_decide) hcopy1
    have h2 := wordAt_write hm6 (r := 0) (o := 32) rfl (by native_decide) hcopy2
    simp only [ewAt_iff, off_off]
    have l0 : (claimEnv m0 st4.data ret3).load 0 48 8 = W.c0.toBitVec := load_of_wordAt hw0
    have l1 : (claimEnv m0 st4.data ret3).load 0 56 8 = W.c1.toBitVec := load_of_wordAt hw1
    have l2 : (claimEnv m0 st4.data ret3).load 0 64 8 = W.c2.toBitVec := load_of_wordAt hw2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Sym.eval, l0, UInt64.ofBitVec_toBitVec] using h0
    · simpa only [Sym.eval, l1, UInt64.ofBitVec_toBitVec] using h1
    · simpa only [Sym.eval, l2, UInt64.ofBitVec_toBitVec] using h2
  have hoN : o.toNat + 32 ≤ 2 ^ 64 := hon
  have ho8 : (off o 8).toNat = o.toNat + 8 := toNat_off (by omega)
  have hpre6 : EWMulPre st6.data := by
    unfold EWMulPre
    rw [gdi, gsi, gdx]
    have ha := apart_callee hoS hsp6 hst.1 (n' := ewMulStack) (by native_decide)
    refine ⟨stackOk_callee hst hf6.kept hsp6 (by native_decide), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact Mapped.keeps (mapped_off hom (by native_decide)) hf6.kept
    · unfold NoWrap; rw [ho8]; omega
    · change NativeRustcVm.Apart (off o 8) 24 _ _
      change NativeRustcVm.Apart o 32 _ _ at ha
      exact (ha.symm.mono_right (show o.toNat ≤ (off o 8).toNat by rw [ho8]; omega)
        (show (off o 8).toNat + 24 ≤ o.toNat + 32 by rw [ho8])).symm
    · exact harg hf6.kept hsp6 (by native_decide) (by native_decide)
    · exact harg hf6.kept hsp6 (by native_decide) (by native_decide)
  refine call_then hpc6 hmul hpre6 fun st7 hpc7 hrsp7 ⟨hprod, hs7, hsv7⟩ ↦ ?_
  rw [gdi, gsi, gdx, NativeRustcVm.ewOf_of_ewAt hEq6, NativeRustcVm.ewOf_of_ewAt hW6] at hprod
  rw [gdi] at hs7
  have hR7 (j : Nat) (hj : j < 152) :
      ¬ (InRange (off o 8) 24 (off fb j) ∨ InRange (stackBelow st6.data ewMulStack) ewMulStack (off fb j)) := by
    rintro (h | h)
    · have ha : NativeRustcVm.Apart o 32 fb 152 :=
        apart_frame hoS hst.1 (by decide : 144 ≤ ringClaimWeightStack)
      unfold NativeRustcVm.Apart at ha
      change NativeRustcVm.InRange (off o 8) 24 (off fb j) at h
      rw [NativeRustcVm.inRange_iff (show (off o 8).toNat + 24 ≤ 2 ^ 64 by omega), ho8, hoff j hj] at h
      omega
    · exact not_callee hst hsp6 (by native_decide) hj h
  have hf7 : Frame m0 144 slots 8 st7.data := Frame.call_slots hf6 hsv7 hrsp7 hs7
    (fun p hp i hi ↦ hR7 _ (by have := slots_le p hp; omega)) (fun j hj ↦ hR7 _ (by omega))
  have hwf7 := hwf hf7.kept 0
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf7 nofun
    (hpc7.trans (by rw [Nat.add_assoc, b3_next])) (hmid hf7 ((hsv7.1 .rbx rfl).trans gbx) 0)
    fun st8 hm8 hpc8 ↦ ?_
  simp only [PcOk] at hpc8
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) (exec_after run_b4 run_b6) hwf7 nofun
    (hpc8.trans (hp.label label_3_at)) hm8 fun st9 hm9 hpc9 ↦ ?_
  obtain ⟨hepi, htag9, hw9⟩ := after_eq run_b6 ▸ ok_s
  obtain ⟨hsv9, hrsp9⟩ := Frame.epilogue hf7 hwf7 hm9 hepi
  have hs9 : SameOutside st7.data.dmem st9.data.dmem (InRange o 8) :=
    sameOutside_low hwf7 hm9 (r := 2) rfl (by native_decide) fun w hw ↦ ⟨(hw9 w hw).1, (hw9 w hw).2.2⟩
  have ht := wordAt_write hm9 (r := 2) (o := 0) rfl (by native_decide)
    (fun i hi ↦ by rw [Nat.zero_add]; exact htag9 i hi)
  simp only [PcOk] at hpc9
  refine .done _ ⟨by rw [hpc9]; exact hf7.load_ret hst (by native_decide), hrsp9, ⟨?_, ?_⟩, ?_, hsv9⟩
  · have one : UInt64.ofBitVec (1#64) = 1 := by native_decide
    simpa only [off_zero, Sym.eval, one] using ht
  · refine bytesAt_congr hprod fun i hi ↦ hs9 _ ?_
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [off_add]
    change ¬ NativeRustcVm.InRange o 8 (off o (8 + i))
    rw [NativeRustcVm.inRange_iff (show o.toNat + 8 ≤ 2 ^ 64 by omega), toNat_off (by omega)]
    omega
  · intro q hq
    rw [hs9 q fun h ↦ hq (.inl (inRange_le h (by native_decide)))]
    rw [hs7 q fun h ↦ hq (h.elim (fun h ↦ .inl (inRange_of_off hon (by native_decide) h))
      (fun h ↦ .inr (callee_in hst hsp6 (by native_decide) h)))]
    exact hs6' q fun h ↦ hq (.inr h)

/-- **`ring_claim_weight` meets its contract.** -/
theorem ringClaimWeight_spec (hp : Placed code k)
    (hee : Spec (Labels.label NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre
      EqEvalFnOfProgramEvaluatePost)
    (hrw : Spec (Labels.label NativeRustcVmX64.Vm.RingWeight.entryLabel) RingWeightPre RingWeightPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.RingClaimWeight.entryLabel) RingClaimWeightPre RingClaimWeightPost := by
  intro m0 h
  have hpre := h
  obtain ⟨hst, hargs, hr36, hx64, hpt, hco, hx, _, hgot⟩ := h
  let o := reg m0 .rdi
  let fb := stackBelow m0 144
  let E := claimEnv m0
  let Local (q : BitVec 64) := InRange (stackBelow m0 ringClaimWeightStack) ringClaimWeightStack q
  have hfnw : NoWrap fb 152 := frame_noWrap hst (by native_decide)
  have hbound : 144 ≤ ringClaimWeightStack := by native_decide
  have hfbN : fb.toNat = (rspOf m0).toNat - 144 := stackBelow_toNat (by have := hst.1; omega)
  have hno : fb.toNat + 152 ≤ 2 ^ 64 := hfnw
  have hsize := hst.1
  have hstack : ∀ q, InRange fb 144 q → Local q := fun _ h ↦ frame_in hst (by native_decide) h
  have hoff (j : Nat) (hj : j < 152) : (off fb j).toNat = fb.toNat + j := toNat_off (by omega)
  have hloc (d : MachineData) (hk : Kept m0.dmem d.dmem) {j n : Nat} (hj : j < 152)
      (hjn : j + n ≤ 152) : Readable d (off fb j) n :=
    ⟨Mapped.keeps (mapped_off (frame_mapped hst (by native_decide)) hjn) hk,
      by unfold NoWrap; rw [hoff j hj]; omega⟩
  have hcbase {d : MachineData} {n : Nat} (hs : rspOf d = fb) (hn : 144 + n ≤ ringClaimWeightStack) :
      (stackBelow d n).toNat = (rspOf m0).toNat - (144 + n) := by
    rw [stackBelow_callee hs (by omega), stackBelow_toNat (by omega)]
  have hlocalApart {d : MachineData} {n j l : Nat} (hs : rspOf d = fb)
      (hn : 144 + n ≤ ringClaimWeightStack) (hj : 8 ≤ j) (hj' : j < 152) :
      OffStack d (off fb j) l n := by
    unfold OffStack Apart
    rw [hcbase hs hn, hoff j hj', hfbN]
    omega
  have hwf (d : MachineData) (ret : BitVec 64) (hk : Kept m0.dmem d.dmem) : (E d ret).WF :=
    claimWf hpre hk ret
  have hal (d : MachineData) := claimAlias (d := d) hpre
  have hmid {d : MachineData} (hf : Frame m0 144 slots 8 d) := claimMid hpre hf
  have hprotect {d : MachineData} {n j l : Nat} (hsp : rspOf d = fb)
      (hn : 144 + n ≤ ringClaimWeightStack) (hjl : j + l ≤ 144) {i : Nat} (hi : i < 152)
      (hmiss : i < j ∨ j + l ≤ i) :
      ¬ (InRange (off fb j) l (off fb i) ∨ InRange (stackBelow d n) n (off fb i)) := by
    rintro (h | h)
    · change NativeRustcVm.InRange (off fb j) l (off fb i) at h
      rw [inRange_off_iff (by omega) (by omega)] at h
      omega
    · exact not_callee hst hsp hn hi h
  have hjoin {d d' : MachineData} {n j l : Nat}
      (hsp : rspOf d = fb) (hn : 144 + n ≤ ringClaimWeightStack) (hjl : j + l ≤ 144)
      (hs : SameOutside m0.dmem d.dmem Local)
      (hc : Changes d d' n (off fb j) l) : SameOutside m0.dmem d'.dmem Local :=
    same_trans hs hc fun q h ↦ h.elim
      (fun h ↦ hstack q (inRange_of_off (N := 144) (show fb.toNat + 144 ≤ 2 ^ 64 by omega) hjl h))
      (fun h ↦ callee_in hst hsp hn h)
  let ret0 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hm0 : Match (E m0 ret0) entryS m0 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨match_rsp, known_ptr rfl rfl, trivial⟩ trivial
      trivial ⟨hal m0 ret0 0 (by native_decide), hal m0 ret0 8 (by native_decide), trivial⟩
  have hwf0 := hwf m0 ret0 fun _ h ↦ h
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 (fun _ _ ↦ rfl) hm0
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hrdi, hrsi, hr8, hrdx, hrcx, hrbx, hrbp, hr12, hr15, hr13, hr14⟩ :=
    after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 144 slots 0 st1.data := Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le (by native_decide)
  have hsp1 : rspOf st1.data = fb := by rw [hf1.sp, off_zero]
  have hs1 : SameOutside m0.dmem st1.data.dmem Local :=
    fun q hq ↦ sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hw1 q fun h ↦ hq (hstack q h)
  have hx0 : (E m0 ret0).load 1 0 8 = stackArg m0 0 :=
    argWord hst hargs (by native_decide) (fun _ _ ↦ rfl) rfl rfl (i := 0) (by native_decide)
  have hx1 : (E m0 ret0).load 1 8 8 = stackArg m0 1 :=
    argWord hst hargs (by native_decide) (fun _ _ ↦ rfl) rfl rfl (i := 1) (by native_decide)
  let v := (reg m0 .rsi).toNat
  have erdi : reg st1.data .rdi = off fb 72 := (hm1.regs _ _ hrdi).trans (eval_ptr0 72)
  have ersi : (reg st1.data .rsi).toNat = (stackArg m0 1).toNat - v := by
    rw [show reg st1.data .rsi = _ from hm1.regs _ _ hrsi, eval_sat, hx1]; rfl
  have er8 : (reg st1.data .r8).toNat = (stackArg m0 1).toNat - v := by
    rw [show reg st1.data .r8 = _ from hm1.regs _ _ hr8, eval_sat, hx1]; rfl
  have erdx : (reg st1.data .rdx).toNat = (reg m0 .rdx).toNat >>> v := by
    rw [show reg st1.data .rdx = _ from hm1.regs _ _ hrdx, eval_shr]; rfl
  have ercx : reg st1.data .rcx = if (stackArg m0 1).toNat < v then 8#64 else off (stackArg m0 0) (24 * v) := by
    rw [show reg st1.data .rcx = _ from hm1.regs _ _ hrcx, eval_above, hx0, hx1]; rfl
  have ebp : (reg st1.data .rbp).toNat = min v (stackArg m0 1).toNat := by
    rw [show reg st1.data .rbp = _ from hm1.regs _ _ hrbp, eval_min, hx1]; rfl
  have eb : reg st1.data .rbx = o := (hm1.regs _ _ hrbx).trans (eval_ptr rfl)
  have er12 : reg st1.data .r12 = reg m0 .rcx := hm1.regs _ _ hr12
  have er15 : reg st1.data .r15 = reg m0 .r8 := hm1.regs _ _ hr15
  have er13 : reg st1.data .r13 = stackArg m0 0 := (hm1.regs _ _ hr13).trans hx0
  have er14 : reg st1.data .r14 = reg m0 .r9 := hm1.regs _ _ hr14
  let x := slice m0 (stackArg m0 0) (stackArg m0 1)
  let Q := eqAbove (placementArg m0) x
  let W := ringWeight (slice m0 (reg m0 .rcx) (reg m0 .r8)) (x.extract 0 v)
    (arr m0 (reg m0 .r9) coeffCount)
  have htail : slice st1.data (reg st1.data .rcx) (reg st1.data .r8) = x.extract v x.size := by
    by_cases hlt : (stackArg m0 1).toNat < v
    · exact slice_above_nil hlt (by rw [er8]; omega)
    · rw [ite_eq_right hlt] at ercx
      dsimp only [x]
      rw [← slice_keep hst hs1 hx]
      exact slice_above (by omega) ercx er8
  have htailOk : SliceOk st1.data (reg st1.data .rcx) (reg st1.data .r8) eqEvalFnStack ∧
      Apart (off fb 72) 24 (reg st1.data .rcx) (24 * (reg st1.data .r8).toNat) := by
    unfold SliceOk Readable OffStack
    have hx' : Apart (stackArg m0 0) (24 * (stackArg m0 1).toNat) fb 152 :=
      apart_frame hx.2 hst.1 (by native_decide)
    have ha := apart_callee hx.2 hsp1 hst.1 (n' := eqEvalFnStack) (by native_decide)
    by_cases hlt : (stackArg m0 1).toNat < v
    · rw [ite_eq_left hlt] at ercx
      rw [ercx, er8, Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
      refine ⟨⟨⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim, by unfold NoWrap; decide⟩, ?_⟩, ?_⟩
      · unfold Apart
        rw [hcbase hsp1 (by native_decide)]
        left
        change 8 ≤ (rspOf m0).toNat - (144 + eqEvalFnStack)
        have hlength : 144 + eqEvalFnStack + 8 ≤ ringClaimWeightStack := by native_decide
        omega
      · unfold Apart
        rw [hoff _ (by native_decide)]
        right
        change 8 ≤ fb.toNat + 72
        omega
    · rw [ite_eq_right hlt] at ercx
      rw [ercx, er8, show 24 * ((stackArg m0 1).toNat - v) = 24 * (stackArg m0 1).toNat - 24 * v by omega]
      obtain ⟨hm, hn, hs⟩ :=
        range_rest (Mapped.keeps hx.1.1 hf1.kept) hx.1.2 ha (o := 24 * v) (by omega)
      have hframe := (range_rest (Mapped.keeps hx.1.1 hf1.kept) hx.1.2 hx'
        (o := 24 * v) (by omega)).2.2
      have hap : NativeRustcVm.Apart (off (stackArg m0 0) (24 * v)) _ (off fb 72) 24 :=
        NativeRustcVm.Apart.mono_right hframe (by rw [hoff 72 (by native_decide)]; omega)
          (by rw [hoff 72 (by native_decide)]; omega)
      exact ⟨⟨⟨hm, hn⟩, hs⟩, hap.symm⟩
  have hpre1 : EqEvalFnOfProgramEvaluatePre st1.data := by
    refine ⟨stackOk_callee hst hf1.kept hsp1 (by native_decide), by rw [ersi, er8]; omega, htailOk.1, ?_, ?_⟩
    · unfold EWResultOk; rw [erdi]
      exact ⟨hloc _ hf1.kept (by native_decide) (by native_decide), hlocalApart hsp1 (by native_decide) (by native_decide) (by native_decide)⟩
    · unfold EWResultApart; rw [erdi]; exact htailOk.2
  refine call_then hpc1 hee hpre1 fun st2 hpc2 hrsp2 ⟨hv2, hs2, hsv2⟩ ↦ ?_
  rw [erdi, erdx, ersi, htail] at hv2
  have hEq : EWAt st2.data.dmem (off fb 72) Q := by
    simpa only [Q, eqAbove, placementArg, x, slice_size] using hv2
  rw [erdi] at hs2
  have hf2 : Frame m0 144 slots 8 st2.data :=
    Frame.call_slots hf1 hsv2 hrsp2 hs2
      (fun p hp i hi ↦ hprotect hsp1 (by native_decide) (by native_decide) (by have := slots_le p hp; omega)
        (Or.inr (by have := slots_ge p hp; omega)))
      (fun j hj ↦ hprotect hsp1 (by native_decide) (by native_decide) (by omega) (by omega))
  have hs2' : SameOutside m0.dmem st2.data.dmem Local := hjoin hsp1 (by native_decide) (by native_decide) hs1 hs2
  let ret1 := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf2 := hwf st2.data ret1 hf2.kept
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf2 (fun _ _ ↦ rfl)
    (hpc2.trans (by rw [Nat.add_assoc, b0_next])) (hmid hf2 ((hsv2.1 .rbx rfl).trans eb) ret1)
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hm3ok, hw3, h3di, h3si, h3dx, h3cx, h3r8, h3r9, h3bx⟩ := after_eq run_b1 ▸ ok_b1
  have hf3 : Frame m0 144 slots 0 st3.data := Frame.of_block hf2 hwf2 hm3 hm3ok slots_le
  have hsp3 : rspOf st3.data = fb := by rw [hf3.sp, off_zero]
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (InRange fb 8) :=
    sameOutside_low hwf2 hm3 (r := 0) rfl (by native_decide) hw3
  have hs3' : SameOutside m0.dmem st3.data.dmem Local :=
    same_trans hs2' hs3 fun q h ↦ hstack q (inRange_le h (by native_decide))
  have fdi : reg st3.data .rdi = off fb 40 := (hm3.regs _ _ h3di).trans (eval_ptr0 40)
  have fsi : reg st3.data .rsi = reg m0 .rcx := (hm3.regs _ _ h3si).trans ((hsv2.1 .r12 rfl).trans er12)
  have fdx : reg st3.data .rdx = reg m0 .r8 := (hm3.regs _ _ h3dx).trans ((hsv2.1 .r15 rfl).trans er15)
  have fcx : reg st3.data .rcx = stackArg m0 0 := (hm3.regs _ _ h3cx).trans ((hsv2.1 .r13 rfl).trans er13)
  have fr8 : (reg st3.data .r8).toNat = min v (stackArg m0 1).toNat :=
    ((congrArg BitVec.toNat (hm3.regs _ _ h3r8)).trans (congrArg BitVec.toNat (hsv2.1 .rbp rfl))).trans ebp
  have fr9 : reg st3.data .r9 = reg m0 .r9 := (hm3.regs _ _ h3r9).trans ((hsv2.1 .r14 rfl).trans er14)
  have fb3 : reg st3.data .rbx = o := (hm3.regs _ _ h3bx).trans (eval_ptr rfl)
  have hxsub : 24 * (reg st3.data .r8).toNat ≤ 24 * (stackArg m0 1).toNat := by rw [fr8]; omega
  have hpre3 : RingWeightPre st3.data := by
    unfold RingWeightPre
    rw [fdi, fsi, fdx, fcx, fr9]
    have hx' := apart_callee hx.2 hsp3 hst.1 (n' := ringWeightStack) (by native_decide)
    refine ⟨stackOk_callee hst hf3.kept hsp3 (by native_decide), hr36,
      ⟨⟨Mapped.keeps hpt.1.1 hf3.kept, hpt.1.2⟩, apart_callee hpt.2 hsp3 hst.1 (by native_decide)⟩,
      ⟨⟨fun i hi ↦ hf3.kept _ (hx.1.1 _ (by omega)),
        by have := hx.1.2; unfold NoWrap at *; omega⟩,
        by exact hx'.symm.mono_right le_rfl (by omega) |>.symm⟩,
      ⟨⟨Mapped.keeps hco.1.1 hf3.kept, hco.1.2⟩, apart_callee hco.2 hsp3 hst.1 (by native_decide)⟩,
      ⟨hloc _ hf3.kept (by native_decide) (by native_decide), hlocalApart hsp3 (by native_decide) (by native_decide) (by native_decide), ?_⟩, ?_⟩
    · unfold Apart
      rw [hoff _ (by native_decide), hsp3, show fb + 8#64 = off fb 8 from rfl, hoff _ (by native_decide)]
      omega
    · have hn := hst.1
      have hN := stackBelow_toNat (n := ringClaimWeightStack) hn
      have hsub : 144 + ringWeightStack ≤ ringClaimWeightStack := by native_decide
      have hc := hcbase hsp3 (n := ringWeightStack) hsub
      refine GotAt.callee hgot (GotAt.unchanged_stack hgot hst hs3') (by rw [hN, hc]; omega)
        (by rw [hN, hc]; omega) ?_
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact ⟨_, .head _, by rw [hN, hoff 40 (by native_decide), hfbN]; omega,
          by rw [hN, hoff 40 (by native_decide), hfbN]; omega⟩
      · exact ⟨(reg m0 .rcx, 24 * (reg m0 .r8).toNat), .tail _ (.tail _ (.head _)), le_rfl, le_rfl⟩
      · exact ⟨(stackArg m0 0, 24 * (stackArg m0 1).toNat),
          .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), le_rfl, Nat.add_le_add_left hxsub _⟩
      · exact ⟨(reg m0 .r9, 24 * coeffCount), .tail _ (.tail _ (.tail _ (.head _))), le_rfl, le_rfl⟩
  refine call_then hpc3 hrw hpre3 fun st4 hpc4 hrsp4 ⟨hw4, hs4, hsv4⟩ ↦ ?_
  rw [fdi, fsi, fdx, fcx, fr9, slice_keep hst hs3' hpt, arr_keep hst hs3' hco,
    slice_low (a := stackArg m0 0) (n := stackArg m0 1) fr8, slice_keep hst hs3' hx] at hw4
  change OptEWAt st4.data.dmem (off fb 40) (some W) at hw4
  rw [fdi] at hs4
  have hf4 : Frame m0 144 slots 8 st4.data :=
    Frame.call_slots hf3 hsv4 hrsp4 hs4
      (fun p hp i hi ↦ hprotect hsp3 (by native_decide) (by native_decide) (by have := slots_le p hp; omega)
        (Or.inr (by have := slots_ge p hp; omega)))
      (fun j hj ↦ hprotect hsp3 (by native_decide) (by native_decide) (by omega) (by omega))
  have hs4' : SameOutside m0.dmem st4.data.dmem Local := hjoin hsp3 (by native_decide) (by native_decide) hs3' hs4
  have hEq4 : EWAt st4.data.dmem (off fb 72) Q := by
    refine bytesAt_congr hEq (fun i hi ↦ ?_)
    rw [NativeRustcVm.length_ewBytes] at hi
    rw [off_add, hs4 _ (hprotect hsp3 (by native_decide) (by native_decide) (by omega) (Or.inr (by omega)))]
    exact hs3 _ (by
      change ¬ NativeRustcVm.InRange fb 8 (off fb (72 + i))
      rw [NativeRustcVm.inRange_iff (show fb.toNat + 8 ≤ 2 ^ 64 by omega),
        hoff _ (by omega)]
      omega)
  exact finishClaim hp hpre hmul hpc4 hf4 ((hsv4.1 .rbx rfl).trans fb3) hs4' hEq4 hw4

end

end NativeRustcVmX64.Ring.Claim
