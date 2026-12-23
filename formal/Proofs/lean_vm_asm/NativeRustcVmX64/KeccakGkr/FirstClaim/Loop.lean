module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Keep
public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.KeccakGkr.FirstClaim.InnerExec

/-! Each inner loop adds the weighted bit monomials of one table window. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero off_off Mapped.keeps toNat_off Touch)
open NativeVm.Math.Keccak (windowPrefix_getD ofK_shift_eq_ofNat)

@[expose] public section

/-- The window has written its first `j` contributions to the weight row. -/
structure InnerInv [Labels] (q : InnerKind) (m0 : MachineData) (row : Array EW)
    (base outBit len j : Nat) (scale : EW) (st : MachineData) : Prop where
  body : Body m0 st
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit j scale).getD · 0) 1600
  cursor : reg st q.cursor = off (wA m0) (24 * (base + j))
  stop : NativeRustcVm.WordAt st.dmem (off (fbA m0) q.stopOff) (UInt64.ofBitVec (off (wA m0) (24 * (base + len))))
  bit : reg st .rcx = BitVec.ofNat 64 (outBit + j)
  scaleLo : reg st .r8 = scale.c0.toBitVec
  scaleHi : reg st .rbp = scale.c1.toBitVec
  scaleTop : (q.scaleTop.eval (frameEnv m0 st 1328 [] (fun _ ↦ 0) 0)) = scale.c2.toBitVec
  spill0 : NativeRustcVm.WordAt st.dmem (off (fbA m0) 88) scale.c0
  spill1 : NativeRustcVm.WordAt st.dmem (off (fbA m0) 80) scale.c1

/-- A window preserves every live outer spill outside the inner loop workspace. -/
structure InnerKeeps (m0 : MachineData) (before after : DataMem) : Prop where
  byte : ∀ i, 16 ≤ i → i < 1336 → (i < 32 ∨ 56 ≤ i) →
    after.get? (off (fbA m0) i) = before.get? (off (fbA m0) i)

/-- The window is complete, with its coefficient saved across the last multiplication. -/
structure InnerDone [Labels] (q : InnerKind) (m0 : MachineData) (row : Array EW) (base outBit len : Nat) (scale : EW)
    (before st : MachineData) : Prop where
  body : Body m0 st
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit len scale).getD · 0) 1600
  keep : InnerKeeps m0 before.dmem st.dmem
  scaleLo : reg st .r8 = scale.c0.toBitVec
  scaleHi : reg st .rbp = scale.c1.toBitVec
  scaleTop : q.scaleTop.eval (frameEnv m0 st 1328 [] (fun _ ↦ 0) 0) = scale.c2.toBitVec


end

public section

theorem InnerKeeps.bytes {m0 : MachineData} {before after : DataMem} (h : InnerKeeps m0 before after)
    {o : Nat} {bs : List UInt8} (hlo : 16 ≤ o) (hhi : o + bs.length ≤ 1336)
    (hap : o + bs.length ≤ 32 ∨ 56 ≤ o)
    (hb : NativeRustcVm.BytesAt before (off (fbA m0) o) bs) :
    NativeRustcVm.BytesAt after (off (fbA m0) o) bs :=
  NativeRustcVm.Transcript.bytesAt_congr hb fun i hi ↦ by
    rw [NativeRustcVm.Transcript.off_add]
    exact h.byte _ (by omega) (by omega) (by omega)

end

private theorem keep_trans {m0 : MachineData} {d₀ d₁ d₂ : DataMem}
    (h₁ : InnerKeeps m0 d₀ d₁) (h₂ : InnerKeeps m0 d₁ d₂) : InnerKeeps m0 d₀ d₂ :=
  ⟨fun i hlo hhi hap ↦ (h₂.byte i hlo hhi hap).trans (h₁.byte i hlo hhi hap)⟩

private theorem monomial_word : ∀ n < 64,
    UInt64.ofBitVec (BinOp.apply .shl .W64 (1#64) (BitVec.ofNat 64 n)) =
      (1 : UInt64) <<< n.toUInt64 := by
  native_decide

private theorem update_prefix (row : Array EW) (base outBit j : Nat) (scale : EW) {i : Nat}
    (hi : i < row.size) :
    (windowPrefix row base outBit (j + 1) scale).getD i 0 =
      if i = base + j then (windowPrefix row base outBit j scale).getD (base + j) 0 +
        scale * EW.ofNat (2 ^ (outBit + j)) else (windowPrefix row base outBit j scale).getD i 0 := by
  by_cases he : i = base + j
  · subst i
    rw [ite_eq_left rfl, windowPrefix_getD row base outBit (j + 1) scale hi,
      windowPrefix_getD row base outBit j scale hi]
    have hin : base ≤ base + j ∧ base + j < base + (j + 1) := by omega
    have hout : ¬ (base ≤ base + j ∧ base + j < base + j) := by omega
    rw [ite_eq_left hin, ite_eq_right hout, Nat.add_sub_cancel_left]
  · rw [ite_eq_right he, windowPrefix_getD row base outBit (j + 1) scale hi,
      windowPrefix_getD row base outBit j scale hi]
    by_cases hw : base ≤ i ∧ i < base + j
    · rw [ite_eq_left hw, ite_eq_left (show base ≤ i ∧ i < base + (j + 1) by omega)]
    · rw [ite_eq_right hw, ite_eq_right (show ¬ (base ≤ i ∧ i < base + (j + 1)) by omega)]

section
variable [Labels] {inst segment outputWeights : Array EW} {m0 : MachineData}

private abbrev innerEnv (m0 st : MachineData) (i : Nat) (ret : BitVec 64) : Env :=
  frameEnv m0 st 1328 [(off (wA m0) (24 * i), 24)] (fun _ ↦ 0) ret

private theorem inner_wf (h : PreOk inst segment outputWeights m0) {st : MachineData}
    (hb : Body m0 st) {i : Nat} (hi : i < 1600) {ret : BitVec 64} : (innerEnv m0 st i ret).WF := by
  have hn := nums h
  have hw := hn.w
  have hr := hn.r1
  have hws := hn.ws
  have hfb := fbA_toNat h
  have hwi : (off (wA m0) (24 * i)).toNat = (wA m0).toNat + 24 * i := toNat_off (by omega)
  have hwm : NativeRustcVm.Mapped m0.dmem (wA m0) 38400 :=
    (Areas.ok h.areas (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; native_decide)) hb.frame.kept,
    frame_noWrap h.st (by rw [stack_eq]; native_decide)⟩ (fun x hx ↦ ?_) (List.pairwise_pair.mpr ?_)
  · rw [List.mem_singleton] at hx
    subst x
    exact ⟨Mapped.keeps (mapped_off hwm (by omega)) hb.frame.kept,
      by show (off (wA m0) (24 * i)).toNat + 24 ≤ 2 ^ 64; omega⟩
  · show (fbA m0).toNat + (1328 + 8) ≤ (off (wA m0) (24 * i)).toNat ∨
      (off (wA m0) (24 * i)).toNat + 24 ≤ (fbA m0).toNat
    rw [hwi, hfb]
    omega

private theorem inner_match {st : MachineData} (hb : Body m0 st) {i : Nat}
    {ret : BitVec 64} (hc : reg st .r14 = off (wA m0) (24 * i)) :
    Match (innerEnv m0 st i ret) innerS st :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.frame.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st .r14 = off (wA m0) (24 * i) + 0#64; rw [BitVec.add_zero, hc], trivial⟩

private theorem keep_low (h : PreOk inst segment outputWeights m0) {d₁ d₂ : DataMem} {o : Nat}
    {bs : List UInt8} (hs : NativeRustcVm.SameOutside d₁ d₂ (fun q ↦ False ∨ Low m0 q))
    (hle : o + bs.length ≤ 1336) (hb : NativeRustcVm.BytesAt d₁ (off (fbA m0) o) bs) :
    NativeRustcVm.BytesAt d₂ (off (fbA m0) o) bs :=
  keep_loc hs (fun i hi hq ↦ by
    rcases hq with hq | hq
    · exact hq
    · rw [low_iff h, fb_off h (by omega)] at hq
      omega) hb

private theorem same_window_weights {R : BitVec 64 → Prop} (h : PreOk inst segment outputWeights m0)
    {before after : DataMem} {f : Nat → EW} (hW : ElemsAt before (wA m0) f 1600)
    (hs : NativeRustcVm.SameOutside before after R) (hR : ∀ a, R a → Stk m0 a) :
    ElemsAt after (wA m0) f 1600 :=
  hW.keep hs (fun a ha hq ↦ w_not_stk h ha (hR a hq)) (nums h).w

end

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

private abbrev KSpec [Labels] := Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost

private abbrev LoadWrites (q : InnerKind) (o : Nat) : Prop :=
  (o < 8 ∨ 32 ≤ o ∧ o < 56) ∧ (o < q.stopOff ∨ q.stopOff + 8 ≤ o)

omit [Host] in
private theorem saved_window_regs (q : InnerKind) {r : Reg64} (hr : r ∈ q.kept) :
    calleeSaved r = true := by
  cases q
  · change r ∈ [Reg64.r14, .rbx, .r15, .r13] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  · change r ∈ [Reg64.r14, .r12, .r13, .r15] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem keep_local (h : PreOk inst segment outputWeights m0) {d d' : MachineData}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (fun p ↦
      Low m0 p ∨ Touch (fbA m0) 1336 (· < 8) p)) {o : Nat} {v : UInt64}
    (ho : 8 ≤ o) (hi : o + 8 ≤ 1336)
    (hv : NativeRustcVm.WordAt d.dmem (off (fbA m0) o) v) :
    NativeRustcVm.WordAt d'.dmem (off (fbA m0) o) v := by
  refine keep_loc hs (fun j hj hq ↦ ?_) hv
  rw [NativeRustcVm.length_wordBytes] at hj
  rcases hq with hq | ⟨p, hp, hp', he⟩
  · rw [low_iff h, fb_off h (by omega)] at hq
    omega
  · have := NativeRustcVm.Transcript.off_inj (frame_noWrap h.st (by rw [stack_eq]; native_decide))
      hp (show o + j < 1336 by omega) he
    omega
private theorem topSpill (h : StackOk m0 firstClaimStack) {d : MachineData} {v : UInt64}
    (hk : Kept m0.dmem d.dmem)
    (hv : InnerKind.second.scaleTop.eval (frameEnv m0 d 1328 [] (fun _ ↦ 0) 0) = v.toBitVec) :
    NativeRustcVm.WordAt d.dmem (off (fbA m0) 24) v := by
  have hm : NativeRustcVm.Mapped m0.dmem (fbA m0) 1336 := frame_mapped h (by rw [stack_eq]; native_decide)
  have hload : (frameEnv m0 d 1328 [] (fun _ ↦ 0) 0).load 0 24 8 = v.toBitVec := hv
  rw [NativeRustcVmX64.Arrays.load8_eq] at hload
  change (NativeRustcVm.wordOf d.dmem (off (fbA m0) 24)).toBitVec = v.toBitVec at hload
  rw [← UInt64.toBitVec_inj.mp hload]
  exact NativeRustcVm.wordAt_of_mapped (Mapped.keeps (mapped_off hm (by native_decide)) hk)

omit [Host] in
private theorem scaled_bit (scale : EW) {n : Nat} (hn : n < 64) :
    EW.scale ((1 : UInt64) <<< n.toUInt64) scale = scale * EW.ofNat (2 ^ n) := by
  rw [← ofK_shift_eq_ofNat hn]
  have hz (x : UInt64) : kmul x 0 = 0 := by
    rw [kmul, show LeanVM.Parameters.K.ofLane 0 = 0 from rfl, mul_zero]
    rfl
  cases scale
  simp [EW.scale, EW.ofK, HMul.hMul, Mul.mul, EW.mul, kmul_comm, hz]


private theorem kmul_local (h : PreOk inst segment outputWeights m0)
    (hmul : KSpec) {offt : Nat} {block : List Directive}
    (hp : block.IsInfixAt Host.prog offt) {st : MachineState} (hb : Body m0 st.data)
    (hpc : st.pc = Host.addrOf offt) {a b : Sym} {dst : Reg64} {rs : List Reg64}
    (hdst : calleeSaved dst = true) (hcs : ∀ r ∈ rs, calleeSaved r = true)
    (he : exec block localS = some (after block localS, .call NativeRustcVmX64.Vm.Kmul.entryLabel))
    (hok : CallOk (after block localS) a b dst rs) :
    Eventually (step1 Host.exe) (fun u ↦
      u.pc = Host.addrOf (offt + block.length) ∧ Body m0 u.data ∧
      reg u.data .rax = (kmul (UInt64.ofBitVec (a.eval (frameEnv m0 st.data 1328 [] (fun _ ↦ 0)
          (Host.addrOf (offt + block.length)).toBitVec)))
        (UInt64.ofBitVec (b.eval (frameEnv m0 st.data 1328 [] (fun _ ↦ 0)
          (Host.addrOf (offt + block.length)).toBitVec)))).toBitVec ∧
      reg u.data dst = reg st.data .rax ∧
      (∀ r ∈ rs, reg u.data r = reg st.data r) ∧
      NativeRustcVm.SameOutside st.data.dmem u.data.dmem
        (fun p ↦ Low m0 p ∨ Touch (fbA m0) 1336 (· < 8) p)) st := by
  let env := frameEnv m0 st.data 1328 [] (fun _ ↦ 0) (Host.addrOf (offt + block.length)).toBitVec
  have hwf : env.WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; native_decide)) hb.frame.kept,
      frame_noWrap h.st (by rw [stack_eq]; native_decide)⟩ (by simp) (List.pairwise_singleton _ _)
  have hm : Match env localS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.frame.rsp_eval, trivial⟩ trivial trivial trivial
  rcases hok with ⟨hmid, hwi, hdi, hsi, hdst', hregs⟩
  refine exec_at hp he hwf (fun _ _ ↦ rfl) hpc hm fun t ht hpt ↦ ?_
  have hf := Frame.of_block hb.frame hwf ht hmid slots_le'
  have hs : NativeRustcVm.SameOutside st.data.dmem t.data.dmem
      (Touch (fbA m0) 1336 (· < 8)) :=
    sameOutside_W hwf ht (r := 0) rfl fun w hw ↦ by
      obtain ⟨hr, -, hhi⟩ := within_spec hwi w hw
      exact ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
  have hout : NativeRustcVm.SameOutside m0.dmem t.data.dmem (Out m0) :=
    fun p hp' ↦ (hs p (fun hq ↦ hp' (touch_out h (by omega) hq))).trans (hb.same p hp')
  have hsp : rspOf t.data = fbA m0 := by rw [hf.sp, off_zero]
  refine call_then hpt hmul (stackOk_callee h.st hf.kept hsp (by rw [stack_eq]; native_decide))
    fun u hu hsu ⟨hv, hchanges, hsv⟩ ↦ .done _ ?_
  obtain ⟨hb', hcs'⟩ := call_body h hf hout hsv hsu (s := kmulStack) (by native_decide)
    (D := fun _ ↦ False) (NativeRustcVm.Transcript.SameOutside.mono hchanges fun _ hp ↦ .inr hp) nofun
  rw [show reg t.data .rdi = a.eval env from ht.regs _ _ hdi,
    show reg t.data .rsi = b.eval env from ht.regs _ _ hsi] at hv
  exact ⟨hu, hb', by exact hv,
    (hsv.1 dst hdst).trans (ht.regs _ _ hdst'),
    fun r hr ↦ (hsv.1 r (hcs r hr)).trans (atoms_eq ht hregs hr),
    fun p hp ↦ (hcs' p fun hh ↦ hh.elim False.elim (fun hq ↦ hp (.inl hq))).trans
      (hs p fun hh ↦ hp (.inr hh))⟩

private structure InnerMul [Labels] (q : InnerKind) (m0 : MachineData) (row : Array EW)
    (base outBit len j : Nat) (scale : EW) (before st : MachineData) : Prop where
  body : Body m0 st
  keep : InnerKeeps m0 before.dmem st.dmem
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit j scale).getD · 0) 1600
  cursor : reg st .r14 = off (wA m0) (24 * (base + j))
  stop : NativeRustcVm.WordAt st.dmem (off (fbA m0) q.stopOff)
    (UInt64.ofBitVec (off (wA m0) (24 * (base + len))))
  oldLo : reg st q.oldLo = ((windowPrefix row base outBit j scale).getD (base + j) 0).c0.toBitVec
  oldHi : q.oldHi.eval (frameEnv m0 st 1328 [] (fun _ ↦ 0) 0) =
    ((windowPrefix row base outBit j scale).getD (base + j) 0).c1.toBitVec
  oldTop : NativeRustcVm.WordAt st.dmem (off (fbA m0) 40)
    ((windowPrefix row base outBit j scale).getD (base + j) 0).c2
  prodLo : reg st q.prodLo = (kmul ((1 : UInt64) <<< (outBit + j).toUInt64) scale.c0).toBitVec
  prodHi : reg st .rbp = (kmul ((1 : UInt64) <<< (outBit + j).toUInt64) scale.c1).toBitVec
  prodTop : reg st .rax = (kmul ((1 : UInt64) <<< (outBit + j).toUInt64) scale.c2).toBitVec
  bit : NativeRustcVm.WordAt st.dmem (off (fbA m0) 48) (outBit + (j + 1)).toUInt64
  spill0 : NativeRustcVm.WordAt st.dmem (off (fbA m0) 88) scale.c0
  spill1 : NativeRustcVm.WordAt st.dmem (off (fbA m0) 80) scale.c1
  scaleTop : q.scaleTop.eval (frameEnv m0 st 1328 [] (fun _ ↦ 0) 0) = scale.c2.toBitVec

private theorem inner_mul (q : InnerKind) (hp : Placed code k)
    (h : PreOk inst segment outputWeights m0) (hmul : KSpec)
    {row : Array EW} {base outBit len j : Nat} {scale : EW} {st : MachineState}
    (hi : base + j < 1600) (hbit : outBit + j < 64)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset))
    (hI : InnerInv q m0 row base outBit len j scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + q.storeOffset) ∧
      InnerMul q m0 row base outBit len j scale st.data s'.data) st := by
  let i := base + j
  let cell := off (wA m0) (24 * i)
  let old := (windowPrefix row base outBit j scale).getD i 0
  let m := (1 : UInt64) <<< (outBit + j).toUInt64
  have hold := NativeRustcVm.ewAt_iff.mp (hI.w i hi)
  let env := innerEnv m0 st.data i (Host.addrOf (k + q.loadOffset + q.loadBlock.length)).toBitVec
  have hwf : env.WF := inner_wf h hI.body hi
  have he := inner_load_ok q
  refine exec_at (infix_of q.load_in_code q.load_nonempty hp) (inner_load_exit q) hwf
    (fun _ _ ↦ rfl) hpc (inner_match hI.body hI.cursor) fun t hm hpt ↦ ?_
  have hf := Frame.of_block hI.body.frame hwf hm he.frame slots_le'
  have hs : NativeRustcVm.SameOutside st.data.dmem t.data.dmem (Touch (fbA m0) 1336 (LoadWrites q)) :=
    sameOutside_W hwf hm (r := 0) rfl fun w hw ↦ by
      obtain ⟨hr, hlim, hstop⟩ := he.writes w hw
      exact ⟨hr, by omega, fun o hlo hhi ↦ ⟨by omega, by omega⟩⟩
  have hout : NativeRustcVm.SameOutside m0.dmem t.data.dmem (Out m0) :=
    fun p hp ↦ (hs p (fun ht ↦ hp (touch_out h (by intro o ho; have := ho.1; omega) ht))).trans
      (hI.body.same p hp)
  have hsp : rspOf t.data = fbA m0 := by rw [hf.sp, off_zero]
  have hmval : UInt64.ofBitVec (monomial.eval env) = m := by
    change UInt64.ofBitVec (BinOp.apply .shl .W64 (1#64) (reg st.data .rcx)) = m
    rw [hI.bit, monomial_word _ hbit]
  have hd : UInt64.ofBitVec (reg t.data .rdi) = m := by rw [show reg t.data .rdi = _ from hm.regs _ _ he.arg0, hmval]
  have hsi : reg t.data .rsi = scale.c0.toBitVec := (hm.regs _ _ he.arg1).trans hI.scaleLo
  have hl0 : env.load 1 0 8 = old.c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt st.data.dmem (cell + 0#64) old.c0
    rw [BitVec.add_zero]
    exact hold.1
  have hl1 : env.load 1 8 8 = old.c1.toBitVec := load_of_wordAt hold.2.1
  have hl2 : env.load 1 16 8 = old.c2.toBitVec := load_of_wordAt hold.2.2
  have hbit' : NativeRustcVm.WordAt t.data.dmem (off (fbA m0) 48) (outBit + (j + 1)).toUInt64 := by
    have hv := wordAt_write hm (r := 0) (o := 48) rfl (by native_decide) he.bit
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg st.data .rcx + 1#64)) at hv
    rw [hI.bit, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat', Nat.add_assoc] at hv
    exact hv
  have hwrite {o : Nat} {v : UInt64} (ho : o + 8 ≤ 1336) (hmv : ∀ j < 8, ¬ LoadWrites q (o+j))
      (hv : NativeRustcVm.WordAt st.data.dmem (off (fbA m0) o) v) :
      NativeRustcVm.WordAt t.data.dmem (off (fbA m0) o) v :=
    keep_W h hs (by rwa [NativeRustcVm.length_wordBytes]) (by simpa only [NativeRustcVm.length_wordBytes] using hmv) hv
  refine call_then hpt hmul (stackOk_callee h.st hf.kept hsp (by rw [stack_eq]; native_decide))
    fun u hpu hsup ⟨hmul0, hchanges, hsv⟩ ↦ ?_
  obtain ⟨hb, hlow⟩ := call_body h hf hout hsv hsup (s := kmulStack) (by native_decide)
    (D := fun _ ↦ False) (NativeRustcVm.Transcript.SameOutside.mono hchanges fun _ hp ↦ .inr hp) nofun
  have hmul0' : reg u.data .rax = (kmul m scale.c0).toBitVec := by
    rwa [hd, hsi, UInt64.ofBitVec_toBitVec] at hmul0
  have hu : u.pc = Host.addrOf (k + q.mulHiOffset) := by rwa [Nat.add_assoc, q.load_next] at hpu
  have hmono : reg u.data q.monoReg = m.toBitVec := by
    exact (hsv.1 q.monoReg (by cases q <;> rfl)).trans ((hm.regs _ _ he.mono).trans
      (congrArg UInt64.toBitVec hmval))
  have hmid : reg u.data .rbp = scale.c1.toBitVec := (hsv.1 _ rfl).trans
    ((atoms_eq hm he.keep (by cases q <;> simp)).trans hI.scaleHi)
  have hcs : ∀ r ∈ q.kept, calleeSaved r = true := fun _ hr ↦ saved_window_regs q hr
  have hok := inner_hi_ok q
  refine (kmul_local h hmul (infix_of q.mulHi_in_code q.mulHi_nonempty hp) hb hu
    (by cases q <;> rfl) hcs (inner_hi_exit q) hok).bind fun u1 ⟨hpc1, hb1, hmul1, hlo, hreg1, hmem1⟩ ↦ ?_
  have hpc1' : u1.pc = Host.addrOf (k + q.mulTopOffset) := by rwa [Nat.add_assoc, q.mulHi_next] at hpc1
  refine (kmul_local h hmul (infix_of q.mulTop_in_code q.mulTop_nonempty hp) hb1 hpc1'
    (by native_decide) (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · cases q <;> rfl
      · exact hcs _ hr) (inner_top_exit q) (inner_top_ok q)).mono fun u2
        ⟨hpc2, hb2, hmul2, hhi, hreg2, hmem2⟩ ↦ ?_
  have hpc2' : u2.pc = Host.addrOf (k + q.storeOffset) := by rwa [Nat.add_assoc, q.mulTop_next] at hpc2
  have hreg {r : Reg64} (hr : r ∈ q.kept) : reg u2.data r = reg u.data r :=
    (hreg2 r (.tail _ hr)).trans (hreg1 r hr)
  have hword {o : Nat} {v : UInt64} (ho : 8 ≤ o) (hi : o + 8 ≤ 1336)
      (hv : NativeRustcVm.WordAt t.data.dmem (off (fbA m0) o) v) :
      NativeRustcVm.WordAt u2.data.dmem (off (fbA m0) o) v :=
    keep_local h hmem2 ho hi (keep_local h hmem1 ho hi
      (keep_low h hlow (by rwa [NativeRustcVm.length_wordBytes]) hv))
  have top1 : q.scaleTop.eval (frameEnv m0 u1.data 1328 [] (fun _ ↦ 0) 0) = scale.c2.toBitVec := by
    cases q with
    | first =>
      change reg u1.data .r13 = _
      exact (hreg1 _ (by simp [InnerKind.kept])).trans ((hsv.1 _ rfl).trans
        ((atoms_eq hm he.keep (by simp)).trans hI.scaleTop))
    | second =>
      change (frameEnv m0 u1.data 1328 [] (fun _ ↦ 0) 0).load 0 24 8 = _
      have hv := topSpill h.st hI.body.frame.kept hI.scaleTop
      exact load_of_wordAt (keep_local h hmem1 (by native_decide) (by native_decide)
        (keep_low h hlow (by simp [NativeRustcVm.length_wordBytes]) (hwrite (by native_decide) (by native_decide) hv)))
  have top2 : q.scaleTop.eval (frameEnv m0 u2.data 1328 [] (fun _ ↦ 0) 0) = scale.c2.toBitVec := by
    cases q with
    | first =>
      change reg u2.data .r13 = _
      exact (hreg2 _ (by simp [InnerKind.kept])).trans top1
    | second =>
      change (frameEnv m0 u2.data 1328 [] (fun _ ↦ 0) 0).load 0 24 8 = _
      have hv := topSpill h.st hb1.frame.kept top1
      exact load_of_wordAt (keep_local h hmem2 (by native_decide) (by native_decide) hv)
  have hwm := same_window_weights h hI.w hs fun _ hh ↦ touch_stk h (by
    intro o ho; have := ho.1; omega) hh
  have hw := same_window_weights h hwm hlow fun _ hh ↦ hh.elim False.elim (low_stk h)
  have keeps (a b : MachineData) (hw : NativeRustcVm.SameOutside a.dmem b.dmem
      (fun p ↦ Low m0 p ∨ Touch (fbA m0) 1336 (· < 8) p)) :
      InnerKeeps m0 a.dmem b.dmem := by
    refine ⟨fun o ho hb _ ↦ hw _ ?_⟩
    rintro (hh | ⟨p, hp, hp', he⟩)
    · rw [low_iff h, fb_off h hb.le] at hh
      omega
    · have := NativeRustcVm.Transcript.off_inj (frame_noWrap h.st (by rw [stack_eq]; native_decide)) hp hb he
      omega
  have hkept : InnerKeeps m0 st.data.dmem u.data.dmem := by
    refine ⟨fun o ho ob hop ↦ (hlow _ ?_).trans (hs _ ?_)⟩
    · rintro (hh | hh)
      · exact hh
      rw [low_iff h, fb_off h ob.le] at hh
      omega
    · rintro ⟨p, hp', hpw, ep⟩
      have := NativeRustcVm.Transcript.off_inj (frame_noWrap h.st (by rw [stack_eq]; native_decide)) hp' ob ep
      have := hpw.1
      omega
  have weightKeep {a b : MachineData} {f : Nat → EW} (ha : ElemsAt a.dmem (wA m0) f 1600)
      (hmem : NativeRustcVm.SameOutside a.dmem b.dmem (fun p ↦ Low m0 p ∨ Touch (fbA m0) 1336 (· < 8) p)) :
      ElemsAt b.dmem (wA m0) f 1600 :=
    same_window_weights h ha hmem fun _ hp ↦ hp.elim (low_stk h) (touch_stk h (by omega))
  refine ⟨hpc2', hb2, keep_trans (keep_trans hkept (keeps _ _ hmem1)) (keeps _ _ hmem2),
    weightKeep (weightKeep hw hmem1) hmem2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hword (by native_decide) (by native_decide) hbit', ?_, ?_, top2⟩
  · exact (hreg (r := .r14) (by simp [InnerKind.kept])).trans ((hsv.1 _ rfl).trans
      ((atoms_eq hm he.keep (by cases q <;> simp)).trans hI.cursor))
  · exact hword (by cases q <;> native_decide) (by cases q <;> native_decide)
      (hwrite (by cases q <;> native_decide) (fun j hj hh ↦ by have := hh.2; omega) hI.stop)
  · exact (hreg (r := q.oldLo) (by simp [InnerKind.kept])).trans
      ((hsv.1 _ (by cases q <;> rfl)).trans ((hm.regs _ _ he.oldLo).trans hl0))
  · cases q with
    | first =>
      change (frameEnv m0 u2.data 1328 [] (fun _ ↦ 0) 0).load 0 32 8 = _
      apply load_of_wordAt
      have hw := wordAt_write hm (r := 0) (o := 32) rfl (by native_decide) (he.oldMid rfl)
      rw [show (Sym.load 1 8 8).eval env = _ from hl1, UInt64.ofBitVec_toBitVec] at hw
      exact hword (by native_decide) (by native_decide) hw
    | second =>
      change reg u2.data .r15 = _
      exact (hreg (r := .r15) (by simp [InnerKind.kept])).trans ((hsv.1 _ rfl).trans ((hm.regs _ _ (he.oldMidReg rfl)).trans hl1))
  · have hw := wordAt_write hm (r := 0) (o := 40) rfl (by native_decide) he.oldTop
    rw [show (Sym.load 1 16 8).eval env = _ from hl2, UInt64.ofBitVec_toBitVec] at hw
    exact hword (by native_decide) (by native_decide) hw
  · exact (hreg2 _ (by simp)).trans (hlo.trans hmul0')
  · rw [hhi, hmul1]
    change (kmul (UInt64.ofBitVec (reg u.data q.monoReg)) (UInt64.ofBitVec (reg u.data .rbp))).toBitVec = _
    rw [hmono, hmid, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  · have htop : q.scaleTop.eval (frameEnv m0 u1.data 1328 [] (fun _ ↦ 0)
        (Host.addrOf (k + q.mulTopOffset + q.mulTopBlock.length)).toBitVec) = scale.c2.toBitVec := by
      cases q <;> exact top1
    rw [hmul2, htop]
    change (kmul (UInt64.ofBitVec (reg u1.data q.monoReg)) scale.c2).toBitVec = _
    rw [hreg1 _ (by simp [InnerKind.kept]), hmono, UInt64.ofBitVec_toBitVec]
  · exact hword (by native_decide) (by native_decide) (hwrite (by native_decide) (by intro; omega) hI.spill0)
  · exact hword (by native_decide) (by native_decide) (hwrite (by native_decide) (by intro; omega) hI.spill1)

private theorem inner_step (q : InnerKind) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment outputWeights m0) (hmul : KSpec)
    {row : Array EW} {base outBit len j : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hj : j < len)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset))
    (hI : InnerInv q m0 row base outBit len j scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ InnerKeeps m0 st.data.dmem s'.data.dmem ∧
      ((j + 1 < len ∧ s'.pc = Host.addrOf (k + q.loadOffset) ∧
        InnerInv q m0 row base outBit len (j + 1) scale s'.data) ∨
       (j + 1 = len ∧ s'.pc = Host.addrOf (k + q.exitOffset) ∧
        InnerDone q m0 row base outBit len scale st.data s'.data))) st := by
  have h := preOk hpre
  have hw := (nums h).w
  let i := base + j
  have hi : i < 1600 := by dsimp [i]; omega
  let cell := off (wA m0) (24 * i)
  let old := (windowPrefix row base outBit j scale).getD i 0
  let m := (1 : UInt64) <<< (outBit + j).toUInt64
  refine (inner_mul q hp h hmul hi (by omega) hpc hI).bind fun u ⟨hpu, hM⟩ ↦ ?_
  let env := innerEnv m0 u.data i 0
  have hwf : env.WF := inner_wf h hM.body hi
  have he := inner_store_ok q
  refine exec_at (infix_of q.store_in_code q.store_nonempty hp) (inner_store_exit q) hwf nofun
    hpu (inner_match hM.body hM.cursor) fun st3 hm hpc3 ↦ ?_
  have hf := Frame.of_block hM.body.frame hwf hm he.frame slots_le'
  have hs : NativeRustcVm.SameOutside u.data.dmem st3.data.dmem (NativeRustcVm.InRange cell 24) :=
    sameOutside_region hwf hm (r := 1) rfl fun w hm ↦
      ⟨(he.writes w hm).1, Nat.zero_le _, (he.writes w hm).2⟩
  have hcell : ∀ a, NativeRustcVm.InRange cell 24 a → NativeRustcVm.InRange (wA m0) 38400 a :=
    fun _ ha ↦ off_in hw (by omega) ha
  have hb : Body m0 st3.data := ⟨hf, fun a ha ↦
    (hs a fun hc ↦ ha (Or.inr (Or.inl (hcell a hc)))).trans (hM.body.same a ha)⟩
  have hkeep {o : Nat} (ho : o < 1336) :
      st3.data.dmem.get? (off (fbA m0) o) = u.data.dmem.get? (off (fbA m0) o) :=
    hs _ fun hh ↦ w_not_stk h (hcell _ hh) (by
      have e := fb_off h ho.le
      have hr := (nums h).r1
      rw [Stk, e]; omega)
  have hkept : InnerKeeps m0 st.data.dmem st3.data.dmem :=
    ⟨fun o ho ob hop ↦ (hkeep ob).trans (hM.keep.byte o ho ob hop)⟩
  have keepWord {o : Nat} {v : UInt64} (ho : o + 8 ≤ 1336)
      (hv : NativeRustcVm.WordAt u.data.dmem (off (fbA m0) o) v) :
      NativeRustcVm.WordAt st3.data.dmem (off (fbA m0) o) v := by
    refine NativeRustcVm.Transcript.bytesAt_congr hv fun j hj ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hj
    rw [NativeRustcVm.Transcript.off_add]
    exact hkeep (by omega)
  have hnew : NativeRustcVm.EWAt st3.data.dmem cell (old + scale * EW.ofNat (2 ^ (outBit+j))) := by
    have hew := Match.ewAt_write hm (r := 1) (o := 0)
      (v0 := updateLo q) (v1 := updateHi q) (v2 := updateTop) rfl (by native_decide)
      he.lo he.hi
      he.top
    rw [off_zero] at hew
    change NativeRustcVm.EWAt _ _ ⟨UInt64.ofBitVec (reg u.data q.prodLo ^^^ reg u.data q.oldLo),
      UInt64.ofBitVec (reg u.data .rbp ^^^ q.oldHi.eval env),
      UInt64.ofBitVec (reg u.data .rax ^^^ env.load 0 40 8)⟩ at hew
    have hmid : q.oldHi.eval env = old.c1.toBitVec := by cases q <;> exact hM.oldHi
    have htop : env.load 0 40 8 = old.c2.toBitVec := load_of_wordAt hM.oldTop
    rw [hM.prodLo, hM.prodHi, hM.prodTop, hM.oldLo, hmid, htop,
      BitVec.xor_comm (kmul m scale.c0).toBitVec, BitVec.xor_comm (kmul m scale.c1).toBitVec,
      BitVec.xor_comm (kmul m scale.c2).toBitVec, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec,
      UInt64.ofBitVec_toBitVec] at hew
    rw [← scaled_bit scale (show outBit+j < 64 by omega)]
    exact hew
  have hwu := hM.w.update (n := i) hw hi hs hnew
  have hw3 : ElemsAt st3.data.dmem (wA m0) ((windowPrefix row base outBit (j + 1) scale).getD · 0) 1600 := by
    intro p hp
    show NativeRustcVm.EWAt st3.data.dmem (off (wA m0) (24 * p))
      ((windowPrefix row base outBit (j + 1) scale).getD p 0)
    rw [update_prefix row base outBit j scale (i := p) (by omega)]
    exact hwu p hp
  have hs0 : reg st3.data .r8 = scale.c0.toBitVec := (hm.regs _ _ he.scaleLo).trans (load_of_wordAt hM.spill0)
  have hs1 : reg st3.data .rbp = scale.c1.toBitVec := (hm.regs _ _ he.scaleHi).trans (load_of_wordAt hM.spill1)
  have hs2 : q.scaleTop.eval (frameEnv m0 st3.data 1328 [] (fun _ ↦ 0) 0) = scale.c2.toBitVec := by
    cases q with
    | first => exact (hm.regs _ _ (he.keep rfl)).trans hM.scaleTop
    | second =>
      change (frameEnv m0 st3.data 1328 [] (fun _ ↦ 0) 0).load 0 24 8 = _
      have hv := topSpill h.st hM.body.frame.kept hM.scaleTop
      exact load_of_wordAt (keepWord (by native_decide) hv)
  have hnext : nextCursor.eval env = off (wA m0) (24 * (base + (j + 1))) := by
    show 24#64 + reg u.data .r14 = _
    rw [hM.cursor, BitVec.add_comm (24#64)]
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.Transcript.off_add,
      show 24 * (base + j) + 24 = 24 * (base + (j + 1)) by omega]
  have htest : (again q).eval env = !(decide (j + 1 = len)) := by
    show Bool.not (nextCursor.eval env == env.load 0 q.stopOff 8) = _
    rw [hnext, load_of_wordAt hM.stop, UInt64.toBitVec_ofBitVec]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    unfold off
    rw [bv_add_left_cancel, BitVec.toNat_eq, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  by_cases hlast : j + 1 = len
  · have hfall : st3.pc = Host.addrOf (k + q.exitOffset) := by
      simpa only [PcOk, htest, hlast, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
        Nat.add_assoc, q.store_next] using hpc3
    exact .done _ ⟨hkept, Or.inr ⟨hlast, hfall, hb, hlast ▸ hw3, hkept, hs0, hs1, hs2⟩⟩



  · have hback : st3.pc = Labels.label q.headLabel := by
      simpa only [PcOk, htest, hlast, decide_false, Bool.not_false, ite_true] using hpc3
    exact .done _ ⟨hkept, Or.inl ⟨by omega, hback.trans (label_of_infix hp q.load_in_code q.head_label),
      hb, hw3, (hm.regs _ _ he.cursor).trans hnext, keepWord (by cases q <;> native_decide) hM.stop,
      (hm.regs _ _ he.bit).trans (load_of_wordAt hM.bit), hs0, hs1, hs2,
      keepWord (by native_decide) hM.spill0, keepWord (by native_decide) hM.spill1⟩⟩

private theorem run_window (q : InnerKind) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : KSpec)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset)) (hI : InnerInv q m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + q.exitOffset) ∧
      InnerDone q m0 row base outBit len scale st.data s'.data) st :=
  loop (fun n s ↦ ∃ j, n = len - j ∧ j < len ∧ s.pc = Host.addrOf (k + q.loadOffset) ∧
      InnerInv q m0 row base outBit len j scale s.data ∧ InnerKeeps m0 st.data.dmem s.data.dmem)
    (fun n s ⟨j, hn, hj, hpc, hI, hk⟩ ↦
      (inner_step q hp hpre hmul hsize hbase hbit hj hpc hI).mono fun s' ⟨hk', hout⟩ ↦ by
        have hk'' := keep_trans hk hk'
        rcases hout with ⟨hj', hback, hI'⟩ | ⟨-, hfall, hD⟩
        · exact Or.inr ⟨len - (j + 1), by omega, j + 1, rfl, hj', hback, hI', hk''⟩
        · exact Or.inl ⟨hfall, hD.body, hD.w, hk'', hD.scaleLo, hD.scaleHi, hD.scaleTop⟩)
    ⟨0, rfl, hlen, hpc, hI, ⟨fun _ _ _ _ ↦ rfl⟩⟩

public section

/-- Execute the first window and reach the second-window checks. -/
theorem firstWindow (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (hI : InnerInv .first m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b12Offset) ∧
      InnerDone .first m0 row base outBit len scale st.data s'.data) st :=
  run_window .first hp hpre hmul hsize hbase hbit hlen hpc hI

/-- Execute the second window and reach the next-word jump. -/
theorem secondWindow (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + b16Offset)) (hI : InnerInv .second m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b20Offset) ∧
      InnerDone .second m0 row base outBit len scale st.data s'.data) st :=
  run_window .second hp hpre hmul hsize hbase hbit hlen hpc hI

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
