module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Defs
public import NativeRustcVmX64.KeccakGkr.FirstClaim.InnerExec

/-! Each inner loop adds the weighted bit monomials of one table window. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero off_off Mapped.keeps toNat_off Touch)
open NativeVm.Math.Keccak (windowPrefix_getD ofK_shift_eq_ofNat)

@[expose] public section

/-- The window has written its first `j` contributions to the weight row. -/
structure InnerInv (q : InnerKind) (m0 : MachineData) (row : Array EW)
    (base outBit len j : Nat) (scale : EW) (st : MachineData) : Prop where
  body : Body m0 st
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit j scale).getD · 0) 1600
  cursor : reg st q.cursor = off (wA m0) (16 * (base + j))
  stop : reg st q.stop = off (wA m0) (16 * (base + len))
  bit : reg st .rcx = BitVec.ofNat 64 (outBit + j)
  scaleLo : reg st q.scaleLo = scale.c0.toBitVec
  scaleHi : reg st q.scaleHi = scale.c1.toBitVec
  argHi : reg st .rsi = scale.c1.toBitVec

/-- A window preserves the frame except the call slot and its saved bit cursor at offset 24. -/
structure InnerKeeps (m0 : MachineData) (before after : DataMem) : Prop where
  byte : ∀ i, 16 ≤ i → i < 904 → (i < 24 ∨ 32 ≤ i) →
    after.get? (off (fbA m0) i) = before.get? (off (fbA m0) i)

/-- The window is complete, with its coefficient saved across the last multiplication. -/
structure InnerDone (m0 : MachineData) (row : Array EW) (base outBit len : Nat) (scale : EW)
    (before st : MachineData) : Prop where
  body : Body m0 st
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit len scale).getD · 0) 1600
  keep : InnerKeeps m0 before.dmem st.dmem
  scaleLo : reg st .r15 = scale.c0.toBitVec
  scaleHi : reg st .rbp = scale.c1.toBitVec
  argHi : reg st .rsi = scale.c1.toBitVec

end

public section

theorem InnerKeeps.bytes {m0 : MachineData} {before after : DataMem} (h : InnerKeeps m0 before after)
    {o : Nat} {bs : List UInt8} (hlo : 16 ≤ o) (hhi : o + bs.length ≤ 904)
    (hap : o + bs.length ≤ 24 ∨ 32 ≤ o)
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
  decide +kernel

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
  frameEnv m0 st 896 [(off (wA m0) (16 * i), 16)] (fun _ ↦ 0) ret

private theorem inner_wf (h : PreOk inst segment outputWeights m0) {st : MachineData}
    (hb : Body m0 st) {i : Nat} (hi : i < 1600) {ret : BitVec 64} : (innerEnv m0 st i ret).WF := by
  have hn := nums h
  have hw := hn.w
  have hr := hn.r1
  have hws := hn.ws
  have hfb := fbA_toNat h
  have hwi : (off (wA m0) (16 * i)).toNat = (wA m0).toNat + 16 * i := toNat_off (by omega)
  have hwm : NativeRustcVm.Mapped m0.dmem (wA m0) 25600 :=
    (Areas.ok h.areas (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))).1
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; decide)) hb.frame.kept,
    frame_noWrap h.st (by rw [stack_eq]; decide)⟩ (fun x hx ↦ ?_) (List.pairwise_pair.mpr ?_)
  · rw [List.mem_singleton] at hx
    subst x
    exact ⟨Mapped.keeps (mapped_off hwm (by omega)) hb.frame.kept,
      by show (off (wA m0) (16 * i)).toNat + 16 ≤ 2 ^ 64; omega⟩
  · show (fbA m0).toNat + (896 + 8) ≤ (off (wA m0) (16 * i)).toNat ∨
      (off (wA m0) (16 * i)).toNat + 16 ≤ (fbA m0).toNat
    rw [hwi, hfb]
    omega

private theorem inner_match {st : MachineData} (hb : Body m0 st) {q : InnerKind} {i : Nat}
    {ret : BitVec 64} (hc : reg st q.cursor = off (wA m0) (16 * i)) :
    Match (innerEnv m0 st i ret) (innerS q) st :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.frame.rsp_eval, trivial⟩ trivial trivial
    ⟨by show reg st q.cursor = off (wA m0) (16 * i) + 0#64; rw [BitVec.add_zero, hc], trivial⟩

private theorem keep_low (h : PreOk inst segment outputWeights m0) {d₁ d₂ : DataMem} {o : Nat}
    {bs : List UInt8} (hs : NativeRustcVm.SameOutside d₁ d₂ (fun q ↦ False ∨ Low m0 q))
    (hle : o + bs.length ≤ 904) (hb : NativeRustcVm.BytesAt d₁ (off (fbA m0) o) bs) :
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

private def innerProduct (scale : EW) (bit : Nat) : EW :=
  scale * EW.ofNat (2 ^ bit)

private structure InnerMul (q : InnerKind) (m0 : MachineData) (row : Array EW)
    (base outBit len j : Nat) (scale : EW) (before st : MachineData) : Prop where
  body : Body m0 st
  keep : InnerKeeps m0 before.dmem st.dmem
  w : ElemsAt st.dmem (wA m0) ((windowPrefix row base outBit j scale).getD · 0) 1600
  cursor : reg st q.cursor = off (wA m0) (16 * (base + j))
  stop : reg st q.stop = off (wA m0) (16 * (base + len))
  oldLo : reg st q.oldLo = ((windowPrefix row base outBit j scale).getD (base + j) 0).c0.toBitVec
  oldHi : reg st q.oldHi = ((windowPrefix row base outBit j scale).getD (base + j) 0).c1.toBitVec
  prodLo : reg st .rax = (innerProduct scale (outBit + j)).c0.toBitVec
  prodHi : reg st .rdx = (innerProduct scale (outBit + j)).c1.toBitVec
  savedLo : reg st .r15 = scale.c0.toBitVec
  savedHi : reg st .rbp = scale.c1.toBitVec
  bit : NativeRustcVm.WordAt st.dmem (off (fbA m0) 24) (outBit + (j + 1)).toUInt64

private theorem inner_mul (q : InnerKind) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {row : Array EW} {base outBit len j : Nat} {scale : EW} {st : MachineState}
    (hi : base + j < 1600) (hbit : outBit + j < 64)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset))
    (hI : InnerInv q m0 row base outBit len j scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + q.storeOffset) ∧
      InnerMul q m0 row base outBit len j scale st.data s'.data) st := by
  have h := preOk hpre
  let i := base + j
  let cell := off (wA m0) (16 * i)
  let old := (windowPrefix row base outBit j scale).getD i 0
  let prod := innerProduct scale (outBit + j)
  have hold := NativeRustcVm.ewAt_iff.mp (hI.w i hi)
  let ret := Host.addrOf (k + q.loadOffset + q.loadBlock.length)
  let env := innerEnv m0 st.data i ret.toBitVec
  have hwf : env.WF := inner_wf h hI.body hi
  have he := inner_load_ok q
  refine exec_at (infix_of q.load_in_code q.load_nonempty hp) (inner_load_exit q) hwf
    (fun _ _ ↦ rfl) hpc (inner_match hI.body hI.cursor) fun st1 hm1 hpc1 ↦ ?_
  have hf1 : Frame m0 896 slots 0 st1.data := Frame.of_block hI.body.frame hwf hm1 he.frame slots_le'
  have hs1 : NativeRustcVm.SameOutside st.data.dmem st1.data.dmem
      (fun a ↦ Touch (fbA m0) 904 (fun o ↦ o < 8 ∨ 24 ≤ o ∧ o < 32) a) :=
    sameOutside_W hwf hm1 (r := 0) rfl fun w hm ↦ by
      obtain ⟨hr, hlim⟩ := he.writes w hm
      exact ⟨hr, by omega, fun _ _ _ ↦ by omega⟩
  have hsmall : ∀ o : Nat, (o < 8 ∨ 24 ≤ o ∧ o < 32) → o < 896 := fun _ h ↦ by omega
  have hso1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (Out m0) := fun a ha ↦
    (hs1 a fun ht ↦ ha (touch_out h hsmall ht)).trans (hI.body.same a ha)
  have hsp1 : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hpre1 : EWMulPre st1.data := stackOk_callee h.st hf1.kept hsp1 (by rw [stack_eq]; decide)
  have harg0 : reg st1.data .rdi = scale.c0.toBitVec := (hm1.regs _ _ he.arg0).trans hI.scaleLo
  have harg1 : reg st1.data .rsi = scale.c1.toBitVec := (hm1.regs _ _ he.arg1).trans hI.argHi
  have harg2 : UInt64.ofBitVec (reg st1.data .rdx) = (1 : UInt64) <<< (outBit + j).toUInt64 := by
    rw [show reg st1.data .rdx = monomial.eval env from hm1.regs _ _ he.arg2]
    show UInt64.ofBitVec (BinOp.apply .shl .W64 (1#64) (reg st.data .rcx)) = _
    rw [hI.bit]
    exact monomial_word _ hbit
  have harg3 : reg st1.data .rcx = 0#64 := hm1.regs _ _ he.arg3
  have hprod : EW.mul ⟨UInt64.ofBitVec (reg st1.data .rdi), UInt64.ofBitVec (reg st1.data .rsi)⟩
      ⟨UInt64.ofBitVec (reg st1.data .rdx), UInt64.ofBitVec (reg st1.data .rcx)⟩ = prod := by
    rw [harg0, harg1, harg2, harg3, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
    have hmono := ofK_shift_eq_ofNat hbit
    have hscale : (⟨scale.c0, scale.c1⟩ : EW) = scale := by cases scale; rfl
    rw [hscale]
    exact congrArg (scale * ·) hmono
  have hbit1 : NativeRustcVm.WordAt st1.data.dmem (off (fbA m0) 24) (outBit + (j + 1)).toUInt64 := by
    have hb := wordAt_write hm1 (r := 0) (o := 24) rfl (by decide) he.bit
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg st.data .rcx + 1#64)) at hb
    rw [hI.bit, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_ofNat', Nat.add_assoc] at hb
    exact hb
  refine call_then hpc1 hmul hpre1 fun st2 hpc2 hrsp2 ⟨hrax, hrdx, hch, hsv⟩ ↦ ?_
  rw [hprod] at hrax hrdx
  obtain ⟨hb2, hs2⟩ := call_body h hf1 hso1 hsv hrsp2 (s := ewMulStack) (by decide)
    (D := fun _ ↦ False) (NativeRustcVm.Transcript.SameOutside.mono hch fun _ hq ↦ Or.inr hq)
    (fun _ hq ↦ hq.elim)
  have hcursor : reg st2.data q.cursor = cell :=
    (hsv.1 _ q.saved_cursor).trans ((atoms_eq hm1 he.keep (by simp)).trans hI.cursor)
  have hstop : reg st2.data q.stop = off (wA m0) (16 * (base + len)) :=
    (hsv.1 _ q.saved_stop).trans ((atoms_eq hm1 he.keep (by simp)).trans hI.stop)
  have hl0 : env.load 1 0 8 = old.c0.toBitVec := load_of_wordAt (env := env) (r := 1) (o := 0) (by
    show NativeRustcVm.WordAt st.data.dmem (cell + 0#64) old.c0
    rw [BitVec.add_zero]
    exact hold.1)
  have hl1 : env.load 1 8 8 = old.c1.toBitVec :=
    load_of_wordAt (env := env) (r := 1) (o := 8) hold.2
  have hlo : reg st2.data q.oldLo = old.c0.toBitVec :=
    (hsv.1 _ q.saved_oldLo).trans ((hm1.regs _ _ he.oldLo).trans hl0)
  have hhi : reg st2.data q.oldHi = old.c1.toBitVec :=
    (hsv.1 _ q.saved_oldHi).trans ((hm1.regs _ _ he.oldHi).trans hl1)
  have hsave0 : reg st2.data .r15 = scale.c0.toBitVec :=
    (hsv.1 _ rfl).trans ((hm1.regs _ _ he.savedLo).trans hI.scaleLo)
  have hsave1 : reg st2.data .rbp = scale.c1.toBitVec :=
    (hsv.1 _ rfl).trans ((hm1.regs _ _ he.savedHi).trans hI.scaleHi)
  have hbit2 := keep_low h hs2 (by rw [NativeRustcVm.length_wordBytes]; decide) hbit1
  have hkeep : InnerKeeps m0 st.data.dmem st2.data.dmem := by
    refine ⟨fun o ho hb hap ↦ ?_⟩
    have e := fb_off h hb.le
    have hne2 := hs2 (off (fbA m0) o) fun ht ↦ ht.elim id fun hl ↦ by
      rw [low_iff h, e] at hl
      omega
    have hne1 := hs1 (off (fbA m0) o) fun ⟨p, hp, hpt, heq⟩ ↦ by
      have := NativeRustcVm.Transcript.off_inj (frame_noWrap h.st (by rw [stack_eq]; decide)) hp hb heq
      omega
    exact hne2.trans hne1
  have hw1 := same_window_weights h hI.w hs1 fun _ hq ↦ touch_stk h hsmall hq
  have hw2 := same_window_weights h hw1 hs2 fun _ hq ↦ hq.elim False.elim (low_stk h)
  have hpc2' : st2.pc = Host.addrOf (k + q.storeOffset) := by
    rw [hpc2, Nat.add_assoc, q.load_next]
  exact .done _ ⟨hpc2', hb2, hkeep, hw2, hcursor, hstop, hlo, hhi, hrax, hrdx, hsave0, hsave1, hbit2⟩

private theorem inner_step (q : InnerKind) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {row : Array EW} {base outBit len j : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hj : j < len)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset))
    (hI : InnerInv q m0 row base outBit len j scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ InnerKeeps m0 st.data.dmem s'.data.dmem ∧
      ((j + 1 < len ∧ s'.pc = Host.addrOf (k + q.loadOffset) ∧
        InnerInv q m0 row base outBit len (j + 1) scale s'.data) ∨
       (j + 1 = len ∧ s'.pc = Host.addrOf (k + q.exitOffset) ∧
        InnerDone m0 row base outBit len scale st.data s'.data))) st := by
  have h := preOk hpre
  have hw := (nums h).w
  let i := base + j
  have hi : i < 1600 := by dsimp [i]; omega
  let cell := off (wA m0) (16 * i)
  let old := (windowPrefix row base outBit j scale).getD i 0
  let prod := innerProduct scale (outBit + j)
  refine (inner_mul q hp hpre hmul hi (by omega) hpc hI).bind fun st2 ⟨hpc2, hM⟩ ↦ ?_
  obtain ⟨hb2, hk2, hw2, hcursor, hstop, hlo, hhi, hrax, hrdx, hsave0, hsave1, hbit2⟩ := hM
  let env2 := innerEnv m0 st2.data i 0
  have hwf2 : env2.WF := inner_wf h hb2 hi
  have he2 := inner_store_ok q
  refine exec_at (infix_of q.store_in_code q.store_nonempty hp) (inner_store_exit q) hwf2 nofun
    hpc2 (inner_match hb2 hcursor) fun st3 hm3 hpc3 ↦ ?_
  have hf3 : Frame m0 896 slots 8 st3.data := Frame.of_block hb2.frame hwf2 hm3 he2.frame slots_le'
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem (NativeRustcVm.InRange cell 16) :=
    sameOutside_region hwf2 hm3 (r := 1) rfl fun w hm ↦
      ⟨(he2.writes w hm).1, Nat.zero_le _, (he2.writes w hm).2⟩
  have hcell : ∀ a, NativeRustcVm.InRange cell 16 a → NativeRustcVm.InRange (wA m0) 25600 a :=
    fun _ ha ↦ off_in hw (by omega) ha
  have hb3 : Body m0 st3.data := ⟨hf3, fun a ha ↦
    (hs3 a fun hc ↦ ha (Or.inr (Or.inl (hcell a hc)))).trans (hb2.same a ha)⟩
  have hkeep : InnerKeeps m0 st.data.dmem st3.data.dmem := by
    refine ⟨fun o ho hb hap ↦ ?_⟩
    have e := fb_off h hb.le
    have hr := (nums h).r1
    exact (hs3 (off (fbA m0) o) fun ht ↦ w_not_stk h (hcell _ ht) (by rw [Stk, e]; omega)).trans
      (hk2.byte o ho hb hap)
  have hnew : NativeRustcVm.EWAt st3.data.dmem cell (old + prod) := by
    have hew := Match.ewAt_write hm3 (r := 1) (o := 0) rfl (by decide)
      (by simpa only [Nat.zero_add] using he2.lo) (by simpa only [Nat.zero_add] using he2.hi)
    rw [off_zero] at hew
    change NativeRustcVm.EWAt _ _ ⟨UInt64.ofBitVec (reg st2.data .rax ^^^ reg st2.data q.oldLo),
      UInt64.ofBitVec (reg st2.data .rdx ^^^ reg st2.data q.oldHi)⟩ at hew
    rw [hrax, hrdx, hlo, hhi, BitVec.xor_comm prod.c0.toBitVec, BitVec.xor_comm prod.c1.toBitVec,
      ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hew
    exact hew
  have hwu := hw2.update (n := i) hw hi hs3 hnew
  have hw3 : ElemsAt st3.data.dmem (wA m0) ((windowPrefix row base outBit (j + 1) scale).getD · 0) 1600 := by
    intro p hp
    show NativeRustcVm.EWAt st3.data.dmem (off (wA m0) (16 * p))
      ((windowPrefix row base outBit (j + 1) scale).getD p 0)
    rw [update_prefix row base outBit j scale (i := p) (by omega)]
    exact hwu p hp
  have hs0 : reg st3.data .r15 = scale.c0.toBitVec := (atoms_eq hm3 he2.keep (by simp)).trans hsave0
  have hsH : reg st3.data .rbp = scale.c1.toBitVec := (atoms_eq hm3 he2.keep (by simp)).trans hsave1
  have hsA : reg st3.data .rsi = scale.c1.toBitVec := (hm3.regs _ _ he2.argHi).trans hsave1
  have hnext : (nextCursor q).eval env2 = off (wA m0) (16 * (base + (j + 1))) := by
    show 16#64 + reg st2.data q.cursor = _
    rw [hcursor, BitVec.add_comm (16#64)]
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, NativeRustcVm.Transcript.off_add,
      show 16 * (base + j) + 16 = 16 * (base + (j + 1)) by omega]
  have htest : (again q).eval env2 = !(decide (j + 1 = len)) := by
    show Bool.not ((nextCursor q).eval env2 == reg st2.data q.stop) = _
    rw [hnext, hstop]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    unfold off
    rw [bv_add_left_cancel, BitVec.toNat_eq, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  by_cases hlast : j + 1 = len
  · have hfall : st3.pc = Host.addrOf (k + q.exitOffset) := by
      simpa only [PcOk, htest, hlast, decide_true, Bool.not_true, Bool.false_eq_true, ite_false,
        Nat.add_assoc, q.store_next] using hpc3
    refine .done _ ⟨hkeep, Or.inr ⟨hlast, hfall, hb3, ?_, hkeep, hs0, hsH, hsA⟩⟩
    rwa [hlast] at hw3
  · have hback : st3.pc = Labels.label q.headLabel := by
      simpa only [PcOk, htest, hlast, decide_false, Bool.not_false, ite_true] using hpc3
    refine .done _ ⟨hkeep, Or.inl ⟨by omega, hback.trans (label_of_infix hp q.load_in_code q.head_label),
      hb3, hw3, (hm3.regs _ _ he2.cursor).trans hnext,
      (atoms_eq hm3 he2.keep (by simp)).trans hstop, ?_,
      (hm3.regs _ _ he2.scaleLo).trans hsave0, (hm3.regs _ _ he2.scaleHi).trans hsave1, hsA⟩⟩
    have hload : env2.load 0 24 8 = (BitVec.ofNat 64 (outBit + (j + 1))) :=
      load_of_wordAt (env := env2) (r := 0) (o := 24) hbit2
    exact (hm3.regs _ _ he2.bit).trans hload

private theorem run_window (q : InnerKind) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + q.loadOffset)) (hI : InnerInv q m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + q.exitOffset) ∧
      InnerDone m0 row base outBit len scale st.data s'.data) st :=
  loop (fun n s ↦ ∃ j, n = len - j ∧ j < len ∧ s.pc = Host.addrOf (k + q.loadOffset) ∧
      InnerInv q m0 row base outBit len j scale s.data ∧ InnerKeeps m0 st.data.dmem s.data.dmem)
    (fun n s ⟨j, hn, hj, hpc, hI, hk⟩ ↦
      (inner_step q hp hpre hmul hsize hbase hbit hj hpc hI).mono fun s' ⟨hk', hout⟩ ↦ by
        have hk'' := keep_trans hk hk'
        rcases hout with ⟨hj', hback, hI'⟩ | ⟨-, hfall, hD⟩
        · exact Or.inr ⟨len - (j + 1), by omega, j + 1, rfl, hj', hback, hI', hk''⟩
        · exact Or.inl ⟨hfall, hD.body, hD.w, hk'', hD.scaleLo, hD.scaleHi, hD.argHi⟩)
    ⟨0, rfl, hlen, hpc, hI, ⟨fun _ _ _ _ ↦ rfl⟩⟩

public section

/-- Execute the first window (blocks `b8` and `b9`) and reach the second-window checks. -/
theorem firstWindow (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (hI : InnerInv .first m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b10Offset) ∧
      InnerDone m0 row base outBit len scale st.data s'.data) st :=
  run_window .first hp hpre hmul hsize hbase hbit hlen hpc hI

/-- Execute the second window (blocks `b14` and `b15`) and reach the next-word jump. -/
theorem secondWindow (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {row : Array EW} {base outBit len : Nat} {scale : EW} {st : MachineState}
    (hsize : row.size = 1600) (hbase : base + len ≤ 1600) (hbit : outBit + len ≤ 64) (hlen : 0 < len)
    (hpc : st.pc = Host.addrOf (k + b14Offset)) (hI : InnerInv .second m0 row base outBit len 0 scale st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b16Offset) ∧
      InnerDone m0 row base outBit len scale st.data s'.data) st :=
  run_window .second hp hpre hmul hsize hbase hbit hlen hpc hI

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
