module

public import NativeRustcVmX64.Whir.FinalLevel.Steps
public import NativeRustcVm.Top.Phases
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmX64.Whir.Levels
open NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt)

@[expose] public section

private abbrev nα (w : WhirStateW) (m : MachineData) := w.alphas.size + mu m
private abbrev tailOff (w : WhirStateW) := 32 + 24 * w.alphas.size
private abbrev tailA (w : WhirStateW) (m : MachineData) := off (pA m) (tailOff w)

private def newLen : Sym := .bin .add .W64 (.load 1 24 8) (.reg .rbx)
private def tooLong : SBool :=
  .and (.not (.cmp .ult .W64 newLen (.lit 30))) (.not (.cmp .eq .W64 newLen (.lit 30)))
private def wrapped : SBool := .cmp .ult .W64 (.reg .rbp) (.reg .rax)
private def failed : SBool := .cmp .eq .W8 (.load 0 208 1) (.lit 0)

private theorem exec17 : exec b17 workSi = some (after b17 workSi, .cond tooLong label_25) :=
  run_b17.trans (by rw [after_eq run_b17]; rfl)
private theorem exec18 : exec b18 workSi = some (after b18 workSi, .cond wrapped label_25) :=
  run_b18.trans (by rw [after_eq run_b18]; rfl)
private theorem exec19 : exec b19 body = some (after b19 body, .call NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel) :=
  run_b19.trans (by rw [after_eq run_b19])
private theorem exec20 : exec b20 body = some (after b20 body, .cond failed label_25) :=
  run_b20.trans (by rw [after_eq run_b20]; rfl)

private def kept : List Reg64 := [.r12, .rbx, .rbp]
private def keeps (S : SState) : Prop := ∀ r ∈ kept, S.reg r = some (.reg r)
private instance (S : SState) : Decidable (keeps S) := by unfold keeps; infer_instance
private def tailExpr : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rsi) (.lit 32))
  (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))

private theorem ok17 : MidOk 2256 8 slots (after b17 workSi) = true ∧
    (after b17 workSi).mem = [] ∧ (after b17 workSi).reg .rax = some (.load 1 24 8) ∧
    (after b17 workSi).reg .rbp = some newLen ∧
    (after b17 workSi).reg .r12 = some (.reg .r12) ∧ (after b17 workSi).reg .rbx = some (.reg .rbx) ∧
    (after b17 workSi).reg .rsi = some (.ptr 1 0) := by native_decide
private theorem ok18 : MidOk 2256 8 slots (after b18 workSi) = true ∧
    (∀ x ∈ (after b18 workSi).mem, (x.r = 0 ∧ x.off + x.n ≤ 72) ∨
      (x.r = 1 ∧ 24 ≤ x.off ∧ x.off + x.n ≤ 32)) ∧
    WordW 0 48 (.load 1 0 8) (after b18 workSi) ∧
    WordW 0 56 (.load 1 8 8) (after b18 workSi) ∧
    WordW 0 64 (.load 1 16 8) (after b18 workSi) ∧
    WordW 1 24 (.reg .rbp) (after b18 workSi) ∧
    (after b18 workSi).reg .rax = some (.reg .rax) ∧
    (after b18 workSi).reg .rsi = some (.ptr 1 0) ∧ keeps (after b18 workSi) := by native_decide
private theorem ok19 : MidOk 2256 0 slots (after b19 body) = true ∧
    (∀ x ∈ (after b19 body).mem, x.r = 0 ∧ x.off + x.n ≤ 8) ∧
    (after b19 body).reg .rdi = some (.ptr 0 208) ∧ (after b19 body).reg .rdx = some (.ptr 0 48) ∧
    (after b19 body).reg .rsi = some (.reg .r12) ∧ (after b19 body).reg .rcx = some (.lit 3) ∧
    (after b19 body).reg .r8 = some tailExpr ∧ (after b19 body).reg .r15 = some tailExpr ∧
    (after b19 body).reg .r9 = some (.reg .rbx) ∧ keeps (after b19 body) := by native_decide
private theorem ok20 : (after b20 body).mem = [] ∧ (after b20 body).regs = body.regs := by native_decide

variable [Host] {a : NativeRustcVm.Region} {s : TState} {level : Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {alphas : Array EW} {m : MachineData} {k : Nat}

private theorem workNat (c : Ctx a s level ba b w alphas m) {i : Nat} (hi : i < whirBytes) :
    (off (pA m) i).toNat = (pA m).toNat + i := toNat_off (by have := c.geo.pW; unfold whirBytes at hi; omega)

private theorem wfWork (c : Ctx a s level ba b w alphas m) {d : MachineData} (hf : Fr m 8 d) :
    (argEnv m d 2256 24 [(pA m, whirBytes)]).WF := by
  have hN := c.geo.hN
  have hp := c.geo.pS
  refine c.wf1 hf.frame.kept (Mapped.keeps c.pout.1.1 hf.frame.kept) c.pout.1.2.1 ?_
  exact hp.elim (fun h ↦ .inl (h.trans (Nat.sub_le_sub_left (by native_decide) _))) Or.inr

private theorem matchWork {d : MachineData} (hf : Fr m 8 d) (hp : reg d .rsi = pA m) :
    Match (argEnv m d 2256 24 [(pA m, whirBytes)]) workSi d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨Frame.rsp_evalA hf.frame, hp.trans
    (eval_ptr (i := 1) (regions := [(fa m, 2288), (pA m, whirBytes)]) rfl).symm, trivial⟩ trivial trivial trivial

omit [Host] in
private theorem loadWork {d : MachineData} {j : Nat} {u : UInt64} (h : WordAt d.dmem (off (pA m) j) u) :
    (argEnv m d 2256 24 [(pA m, whirBytes)]).load 1 j 8 = u.toBitVec :=
  load_ofMachine (r := 1) (o := j) rfl h

omit [Host] in
private theorem sumcheckPlain_size {claim : EW} {n : Nat} {t t' : TState} {xs : Array EW} {c : EW}
    (h : (sumcheckPlain claim 3 n).run t = some ((xs, c), t')) : xs.size = n := by
  have := (NativeRustcVm.Top.sumcheck_size claim 3 (Array.replicate n none)).gives t _ t' h
  simpa using this

/-- The state after resizing α and copying the claim into the local in-out slot. -/
private structure SumArgs (a : NativeRustcVm.Region) (m d d₀ : MachineData) (w : WhirStateW)
    (folded : Array EW) (t : TState) : Prop where
  frame : Fr m 8 d
  work : reg d .rsi = pA m
  transcript : reg d .r12 = tA m
  muReg : reg d .rbx = reg m .r9
  oldLen : (reg d .rax).toNat = w.alphas.size
  newLen : (reg d .rbp).toNat = nα w m
  claim : EWAt d.dmem (loc m 48) w.claim
  alphaLen : WordAt d.dmem (off (pA m) 24) (nα w m).toUInt64
  workKeep : ∀ i < stateBytes, (i < 24 ∨ 32 ≤ i) →
    d.dmem.get? (off (pA m) i) = d₀.dmem.get? (off (pA m) i)
  foldedLen : WordAt d.dmem (loc m 80) (2 ^ mu m).toUInt64
  base : WordAt d.dmem (loc m 128) (UInt64.ofBitVec (off (pA m) 32))
  foldAt : EWsAt d.dmem (loc m 936) folded.toList
  ts : TStateAt d.dmem (tA m) a t

private theorem setArgs (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    {st : MachineState} {folded : Array EW} {t : TState} (h : RowsChecked a m st.data w folded t)
    (hpc : st.pc = Host.addrOf (k + b17Offset)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + b19Offset) → SumArgs a m st'.data st.data w folded t →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let E := argEnv m st.data 2256 24 [(pA m, whirBytes)]
  have hwf : E.WF := wfWork c h.fr
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exec17 hwf nofun hpc
    (matchWork h.fr h.workReg) fun st1 hm1 hc1 ↦ ?_
  obtain ⟨hmid, hmem, ha, hp', ht, hb, hsi⟩ := ok17
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hf1 : Fr m 8 st1.data :=
    ⟨Frame.of_blockA h.fr.frame hwf hm1 hmid slots_le, by rw [Sm, hd1]; exact h.fr.same⟩
  have hload : E.load 1 24 8 = BitVec.ofNat 64 w.alphas.size := loadWork h.whir.alphas.2.1
  have hsum : (newLen.eval E).toNat = nα w m := by
    simp only [newLen, Sym.eval, BinOp.apply, low_W64, ext_W64, hload, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    change (w.alphas.size % 2 ^ 64 + (reg st.data .rbx).toNat) % 2 ^ 64 = w.alphas.size + mu m
    rw [h.residual]
    have hbnd := c.alphas
    unfold stackCap at hbnd
    rw [Nat.mod_eq_of_lt (by omega : w.alphas.size < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by change w.alphas.size + mu m < 2 ^ 64; omega)
  have htest : tooLong.eval E = false := by
    have hbnd : (newLen.eval E).toNat ≤ 30 := hsum ▸ c.alphas
    simp only [tooLong, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult]
    change (!(decide ((newLen.eval E).toNat < 30)) && !((newLen.eval E) == 30#64)) = false
    by_cases hlt : (newLen.eval E).toNat < 30
    · simp [hlt]
    · rw [show newLen.eval E = 30#64 from BitVec.eq_of_toNat_eq (by change _ = 30; omega)]
      native_decide
  simp only [PcOk, htest, Bool.false_eq_true, ite_false] at hc1
  have hc18 : st1.pc = Host.addrOf (k + b18Offset) := hc1.trans (by rw [Nat.add_assoc]; rfl)
  have hsi1 : reg st1.data .rsi = pA m := (hm1.regs .rsi _ hsi).trans
    (eval_ptr (i := 1) (regions := [(fa m, 2288), (pA m, whirBytes)]) rfl)
  have hb1 : reg st1.data .rbx = reg m .r9 := (hm1.regs .rbx _ hb).trans h.residual
  have ht1 : reg st1.data .r12 = tA m := (hm1.regs .r12 _ ht).trans h.transcriptReg
  have ha1 : (reg st1.data .rax).toNat = w.alphas.size := by
    have := congrArg BitVec.toNat (hm1.regs .rax _ ha)
    change (reg st1.data .rax).toNat = (E.load 1 24 8).toNat at this
    rw [this, hload, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := c.alphas; unfold stackCap at this; omega
  have hp1 : (reg st1.data .rbp).toNat = nα w m :=
    (congrArg BitVec.toNat (hm1.regs .rbp _ hp')).trans hsum
  let E' := argEnv m st1.data 2256 24 [(pA m, whirBytes)]
  have hwf' : E'.WF := wfWork c hf1
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exec18 hwf' nofun hc18
    (matchWork hf1 hsi1) fun st2 hm2 hc2 ↦ ?_
  obtain ⟨hmid2, hmem2, hx0, hx1, hx2, hlen, har, hsr, hkeep⟩ := ok18
  have hs2 := sameOutside_W2 hwf' hm2 (r := 0) (r' := 1) (b := fa m) (b' := pA m)
    (N := 2288) (N' := whirBytes) rfl rfl (W := fun j ↦ j < 72) (W' := fun j ↦ 24 ≤ j ∧ j < 32)
    (fun x hx ↦ by
      rcases hmem2 x hx with ⟨hr, hn⟩ | ⟨hr, hlo, hhi⟩
      · exact .inl ⟨hr, by omega, fun j _ hj ↦ by omega⟩
      · exact .inr ⟨hr, hhi.trans (by native_decide), fun j hj1 hj2 ↦ ⟨by omega, by omega⟩⟩)
  have hmod : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      NativeRustcVm.InRange (fa m) 72 q ∨ NativeRustcVm.InRange (off (pA m) 24) 8 q) := by
    apply hs2.mono
    rintro q (⟨j, hj, hj', rfl⟩ | ⟨j, hj, ⟨hl, hh⟩, rfl⟩)
    · exact .inl (inRange_off_self hj' (by native_decide))
    · right
      rw [show j = 24 + (j - 24) by omega, ← off_off]
      exact inRange_off_self (by omega) (by native_decide)
  have hpw := c.geo.pW
  have hcountIn {q} (hq : NativeRustcVm.InRange (off (pA m) 24) 8 q) :
      NativeRustcVm.InRange (pA m) whirBytes q := NativeRustcVm.InRange.of_sub hq hpw (by native_decide)
  have hF2 : Fr m 8 st2.data :=
    ⟨Frame.of_blockA hf1.frame hwf' hm2 hmid2 slots_le, (hf1.same.trans hmod).mono fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact hq
      · obtain ⟨j, hj, rfl⟩ := NativeRustcVm.InRange.exists hq
        exact .inl (c.loc_stk (by omega : j < 2256))
      · exact .inr (.inl (hcountIn hq))⟩
  have hwrap : wrapped.eval E' = false := by
    simp only [wrapped, SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult]
    change decide ((reg st1.data .rbp).toNat < (reg st1.data .rax).toNat) = false
    rw [hp1, ha1]
    simp
  simp only [PcOk, hwrap, Bool.false_eq_true, ite_false] at hc2
  have hc19 : st2.pc = Host.addrOf (k + b19Offset) := hc2.trans (by rw [Nat.add_assoc]; rfl)
  have hclaim1 : EWAt st1.data.dmem (pA m) w.claim := by rw [hd1]; exact h.whir.claim
  have hclaim : EWAt st2.data.dmem (loc m 48) w.claim := by
    rw [NativeRustcVm.ewAt_iff]
    have hx0' : WordAt st2.data.dmem (loc m 48) (UInt64.ofBitVec (E'.load 1 0 8)) :=
      wordAt_write hm2 (r := 0) (o := 48) (v := .load 1 0 8) rfl (by native_decide) hx0
    have hx1' : WordAt st2.data.dmem (loc m 56) (UInt64.ofBitVec (E'.load 1 8 8)) :=
      wordAt_write hm2 (r := 0) (o := 56) (v := .load 1 8 8) rfl (by native_decide) hx1
    have hx2' : WordAt st2.data.dmem (loc m 64) (UInt64.ofBitVec (E'.load 1 16 8)) :=
      wordAt_write hm2 (r := 0) (o := 64) (v := .load 1 16 8) rfl (by native_decide) hx2
    rw [loadWork (by simpa only [off_zero] using hclaim1.limb0), UInt64.ofBitVec_toBitVec] at hx0'
    rw [loadWork hclaim1.limb1, UInt64.ofBitVec_toBitVec] at hx1'
    rw [loadWork hclaim1.limb2, UInt64.ofBitVec_toBitVec] at hx2'
    exact ⟨hx0', by rw [off_add]; exact hx1', by rw [off_add]; exact hx2'⟩
  have hlen2 : WordAt st2.data.dmem (off (pA m) 24) (nα w m).toUInt64 := by
    have hword := wordAt_write hm2 (r := 1) (o := 24) (v := .reg .rbp) rfl (by native_decide) hlen
    have he : UInt64.ofBitVec (reg st1.data .rbp) = (nα w m).toUInt64 := by
      apply UInt64.toBitVec_inj.mp
      change reg st1.data .rbp = BitVec.ofNat 64 (nα w m)
      apply BitVec.eq_of_toNat_eq
      rw [hp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have hb := c.alphas; unfold stackCap at hb; omega
    change WordAt st2.data.dmem (off (pA m) 24) (UInt64.ofBitVec (reg st1.data .rbp)) at hword
    rwa [he] at hword
  have hWork (i : Nat) (hi : i < stateBytes) (hr : i < 24 ∨ 32 ≤ i) :
      st2.data.dmem.get? (off (pA m) i) = st.data.dmem.get? (off (pA m) i) := by
    rw [← hd1]
    apply hmod
    intro hq
    have hi' : i < whirBytes := by unfold stateBytes whirBytes at *; omega
    rcases hq with hq | hq
    · exact c.loc_not_work (j := 0) (n := 72) (by native_decide) (by simpa only [loc, off_zero] using hq)
        (inRange_off_self hi' (by native_decide))
    · rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [workNat c (by decide : 24 < whirBytes)]; omega),
        workNat c hi', workNat c (by decide : 24 < whirBytes)] at hq
      omega
  have hKeep {j : Nat} {bs : List UInt8} (hj : 72 ≤ j) (hle : j + bs.length ≤ 2288)
      (hbytes : NativeRustcVm.BytesAt st.data.dmem (loc m j) bs) :
      NativeRustcVm.BytesAt st2.data.dmem (loc m j) bs := by
    refine bytesAt_congr hbytes fun i hi ↦ ?_
    rw [← hd1]
    apply hmod
    intro hq
    rw [off_add] at hq
    rcases hq with hq | hq
    · have hq' := (c.inLc (j := 0) (n := 72) (q := loc m (j + i)) (by native_decide) (by native_decide)).mp
        (by simpa only [loc, off_zero] using hq)
      rw [c.loc_toNat (by omega : j + i < 2288)] at hq'
      omega
    · exact c.loc_not_outs (by omega : j + i < 2288) (.inl (hcountIn hq))
  have ht2 : TStateAt st2.data.dmem (tA m) a t := by
    refine (show TStateAt st1.data.dmem (tA m) a t by rw [hd1]; exact h.ts).frame
      (hm2.kept hwf') (fun q hq ↦ ?_) hmod
    rcases hq with hq | hq
    · exact c.loc_not_t (j := 0) (n := 72) (by native_decide) (by simpa only [loc, off_zero] using hq)
    · exact c.out_not_t (hcountIn hq)
  have hfoldLen : 936 + (folded.toList.flatMap NativeRustcVm.ewBytes).length ≤ 2288 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.foldSize]
    have := c.folded; unfold foldedCap at this; omega
  exact cont st2 hc19 ⟨hF2, (hm2.regs .rsi _ hsr).trans
      (eval_ptr (i := 1) (regions := [(fa m, 2288), (pA m, whirBytes)]) rfl),
    (hm2.regs .r12 _ (hkeep .r12 (by simp [kept]))).trans ht1,
    (hm2.regs .rbx _ (hkeep .rbx (by simp [kept]))).trans hb1,
    (congrArg BitVec.toNat (hm2.regs .rax _ har)).trans ha1,
    (congrArg BitVec.toNat (hm2.regs .rbp _ (hkeep .rbp (by simp [kept])))).trans hp1,
    hclaim, hlen2, hWork, hKeep (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) h.len,
    hKeep (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) h.base,
    hKeep (by native_decide) hfoldLen h.foldAt, ht2⟩

private theorem tailBounds (c : Ctx a s level ba b w alphas m) :
    tailOff w + 24 * mu m ≤ gluedOff := by
  have h := c.alphas
  unfold tailOff stackCap gluedOff at *
  omega

omit [Host] in
private theorem evalTail [Labels] (E : Env) {x p : BitVec 64} {n : Nat}
    (hx : E.regs .rax = x) (hp : E.regs .rsi = p) (hn : x.toNat = n) :
    tailExpr.eval E = off p (32 + 24 * n) := by
  simp only [tailExpr, Sym.eval, BinOp.apply, low_W64, ext_W64, hx, hp]
  have hx' : x = BitVec.ofNat 64 n := by
    rw [← hn]
    simp
  rw [hx']
  change p + 32#64 + (BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64) * 8#64 =
    p + BitVec.ofNat 64 (32 + 24 * n)
  rw [← BitVec.ofNat_mul n 2, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

private theorem preservePoint (c : Ctx a s level ba b w alphas m)
    {d d0 d1 : Mem 64} {tail : Array EW} (h : WhirAt d (pA m) w) (ht : tail.size = mu m)
    (hlen : WordAt d0 (off (pA m) 24) (nα w m).toUInt64)
    (htailAt : EWsAt d1 (tailA w m) tail.toList)
    (hkeep : ∀ i < stateBytes, (i < 24 ∨ 32 ≤ i) → d0.get? (off (pA m) i) = d.get? (off (pA m) i))
    (hkeep1 : ∀ i < stateBytes, (i < tailOff w ∨ tailOff w + 24 * mu m ≤ i) →
      d1.get? (off (pA m) i) = d0.get? (off (pA m) i)) :
    BufEWAt d1 (off (pA m) alphasOff) stackCap (w.alphas ++ tail).toList ∧
      WordAt d1 (off (pA m) gluedOff) w.glued.size.toUInt64 ∧
      ∀ i (hi : i < w.glued.size), GluedAt d1 (off (pA m) (gluedOff + 8 + gluedBytes * i)) w.glued[i] := by
  have hTail := tailBounds c
  have hlen2 : WordAt d1 (off (pA m) 24) (nα w m).toUInt64 := by
    refine bytesAt_congr hlen fun j hj ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hj
    rw [off_add]
    exact hkeep1 (24 + j) (by unfold stateBytes; omega) (.inl (by unfold tailOff; omega))
  have hs : EWsAt d (off (pA m) 32) w.alphas.toList := by
    have hb := h.alphas.2.2
    change EWsAt d (off (pA m) 24 + 8#64) _ at hb
    rwa [off_add] at hb
  have hpref : EWsAt d1 (off (pA m) 32) w.alphas.toList := by
    refine bytesAt_congr hs fun j hj ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hj
    rw [off_add]
    have hj' : 32 + j < stateBytes := by unfold stateBytes tailOff gluedOff at *; omega
    exact (hkeep1 (32 + j) hj' (.inl (by unfold tailOff; omega))).trans
      (hkeep (32 + j) hj' (.inr (by omega)))
  have hpt : BufEWAt d1 (off (pA m) alphasOff) stackCap (w.alphas ++ tail).toList := by
    refine ⟨by rw [Array.length_toList, Array.size_append, ht]; exact c.alphas, ?_, ?_⟩
    · rw [Array.length_toList, Array.size_append, ht]
      exact hlen2
    · change EWsAt d1 (off (pA m) 24 + 8#64) _
      rw [off_add, Array.toList_append, NativeRustcVm.ewsAt_append_iff]
      refine ⟨hpref, ?_⟩
      rw [Array.length_toList, off_add]
      exact htailAt
  have hgl : NativeRustcVm.Layout.Same d d1 (off (pA m) gluedOff) (stateBytes - gluedOff) := by
    intro j hj
    rw [off_add]
    have hj' : gluedOff + j < stateBytes := by unfold gluedOff stateBytes at *; omega
    exact (hkeep1 (gluedOff + j) hj' (.inr (by omega))).trans
      (hkeep (gluedOff + j) hj' (.inr (by unfold gluedOff; omega)))
  refine ⟨hpt, NativeRustcVm.Layout.WordAt.of_same h.glued_len hgl (by native_decide), fun i hi ↦ ?_⟩
  have hcap := h.glued_le
  exact gluedAt_of_same (h.glued i hi) (by
    rw [show gluedOff + 8 + gluedBytes * i = gluedOff + (8 + gluedBytes * i) by omega, ← off_off]
    exact hgl.sub (by unfold gluedBytes gluedOff stateBytes gluedCap at *; omega))

/-- Sumcheck receives the old cubic claim by mutable pointer, writes challenges in the resized
alpha suffix, and returns a distinct `Option<EW>` verdict slot. -/
theorem sum (hp : Placed code k) (c : Ctx a s level ba b w alphas m)
    (hsc : ∀ a s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    {st : MachineState} {folded : Array EW} {t : TState}
    (hpc : st.pc = Host.addrOf (k + b17Offset)) (h : RowsChecked a m st.data w folded t)
    (hrun : runF level b w alphas m s = (C5 (mu m) (laneFolds m) b w folded).run t)
    (cont : ∀ st' tail claim t', st'.pc = Host.addrOf (k + b21Offset) →
      TailDone a m st'.data w folded tail claim t' →
      runF level b w alphas m s = (C6 (laneFolds m) b w folded (tail, claim)).run t' →
      Eventually (step1 Host.exe) (Goal a s level b w alphas m) st') :
    Eventually (step1 Host.exe) (Goal a s level b w alphas m) st := by
  refine setArgs hp c h hpc fun st0 pc0 h0 ↦ ?_
  let E := argEnv m st0.data 2256 24 [] (fun _ ↦ 0) (Host.addrOf (k + b19Offset + b19.length)).toBitVec
  have hwf : E.WF := c.wf0 h0.frame.frame.kept
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) exec19 hwf (fun _ _ ↦ rfl)
    pc0 (match_body h0.frame) fun st1 hm1 hc1 ↦ ?_
  obtain ⟨mid1, mem1, di1, dx1, si1, cx1, r81, r151, r91, keep1⟩ := ok19
  obtain ⟨hf1, hs1⟩ := c.blk h0.frame hwf hm1 mid1 (by native_decide) mem1
  have hdi : reg st1.data .rdi = loc m 208 := (hm1.regs .rdi _ di1).trans (eval_ptr0A 208)
  have hdx : reg st1.data .rdx = loc m 48 := (hm1.regs .rdx _ dx1).trans (eval_ptr0A 48)
  have hsi : reg st1.data .rsi = tA m := (hm1.regs .rsi _ si1).trans h0.transcript
  have hcx : (reg st1.data .rcx).toNat = 3 := congrArg BitVec.toNat (hm1.regs .rcx _ cx1)
  have he : tailExpr.eval E = tailA w m := evalTail E rfl h0.work h0.oldLen
  have h8 : reg st1.data .r8 = tailA w m := (hm1.regs .r8 _ r81).trans he
  have h15 : reg st1.data .r15 = tailA w m := (hm1.regs .r15 _ r151).trans he
  have h9 : (reg st1.data .r9).toNat = mu m := congrArg BitVec.toNat ((hm1.regs .r9 _ r91).trans h0.muReg)
  have hle : 2256 + sumcheckPlainStack ≤ finalLevelStack := by native_decide
  have hat := c.at_call (by native_decide) hf1
  have htr := c.whirT hat hf1.same hle
  have hTail := tailBounds c
  have hTw : tailOff w + 24 * mu m ≤ whirBytes := hTail.trans (by native_decide)
  have hTi : tailOff w < whirBytes := lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hTail) (by native_decide)
  have hc : EWAt st1.data.dmem (loc m 48) w.claim :=
    c.keepAbove hs1 (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) h0.claim
  have hpre : SumcheckPlainPre a t w.claim st1.data := by
    dsimp only [SumcheckPlainPre, SumcheckOk, SumcheckClaimOk]
    rw [hdi, hdx, hsi, hcx, h8, h9]
    refine ⟨⟨htr.1, htr.2.1, c.ts_frame (by native_decide) (hm1.kept hwf) hs1 h0.ts, htr.2.2.2.1,
      by native_decide, by native_decide, c.outLoc (by native_decide) hf1 hle (by native_decide) (by native_decide), ?_,
      c.apartLocWork (by native_decide) (by native_decide) hTi hTw,
      c.got_call hf1 (by native_decide) hle (by native_decide) ?_⟩,
      hc, c.outLoc (by native_decide) hf1 hle (by native_decide) (by native_decide),
      c.apartLoc (by native_decide) (by native_decide) (by native_decide), c.apartLocWork (by native_decide) (by native_decide) hTi hTw⟩
    · exact (c.whirOut hat hle (WL.whirOut_sub c.pout hTw)).1
    · intro ar har
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at har
      rcases har with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact ⟨_, by simp, le_rfl, le_rfl⟩
      · exact c.got_loc (j := 208) (n := 32) (by native_decide) (by native_decide)
      · refine ⟨(pA m, whirBytes), by simp, ?_, ?_⟩
        · change (pA m).toNat ≤ (tailA w m).toNat
          rw [workNat c hTi]; exact Nat.le_add_right _ _
        · change (tailA w m).toNat + 24 * mu m ≤ (pA m).toNat + whirBytes
          rw [workNat c hTi, Nat.add_assoc]; exact Nat.add_le_add_left hTw _
      · exact c.got_loc (j := 48) (n := 24) (by native_decide) (by native_decide)
      · exact c.got_rc
  refine call_then hc1 (hsc a t w.claim) hpre fun st2 pc2 sp2 hp2 ↦ ?_
  dsimp only [SumcheckPlainPost] at hp2
  rw [hdi, hdx, hsi, hcx, h8, h9] at hp2
  obtain ⟨hsum, hs2, hsv⟩ := hp2
  have hs2' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (fun q ↦
      (NativeRustcVm.InRange (loc m 208) 32 q ∨ NativeRustcVm.InRange (tailA w m) (24 * mu m) q ∨
        NativeRustcVm.InRange (tA m) tstateBytes q ∨ NativeRustcVm.InRange (loc m 48) 24 q) ∨
      NativeRustcVm.InRange (stackBelow st1.data sumcheckPlainStack) sumcheckPlainStack q) := by
    simpa only [sameOutside_iff, inRange_iff, or_assoc] using hs2
  have hR {q} (hq : NativeRustcVm.InRange (tailA w m) (24 * mu m) q) :
      NativeRustcVm.InRange (pA m) whirBytes q := NativeRustcVm.InRange.of_sub hq c.geo.pW hTw
  have hs1Loc : NativeRustcVm.NoWrap (fa m) 2288 := (c.region_ok hf1.frame.kept).2
  obtain ⟨hf2, hk2⟩ := c.call (by native_decide) hf1 hle hsv sp2 (lo := 48) (n := 192)
    (by native_decide) (by native_decide) (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · right
        have e : loc m 208 = off (loc m 48) 160 := (off_off (fa m) 48 160).symm
        rw [e] at hq
        exact NativeRustcVm.InRange.of_sub hq (by
          unfold NativeRustcVm.NoWrap; rw [c.loc_toNat (by decide : 48 < 2288)]
          have := c.geo.hA; have := c.geo.hN; omega) (by native_decide)
      · exact .inl (.inl (hR hq))
      · exact .inl (.inr hq)
      · exact .inr (inRange_mono hq (by native_decide))) hs2'
  have hbFold : 936 + (folded.toList.flatMap NativeRustcVm.ewBytes).length ≤ 2288 := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.foldSize]
    have := c.folded; unfold foldedCap at this; omega
  have hfFold := bytes_call hk2 (j := 936) (by native_decide) hbFold (by omega)
    (c.keepAbove hs1 (by native_decide) hbFold h0.foldAt)
  have wordKeep {j : Nat} {u : UInt64} (hj : 72 ≤ j) (hjn : j + 8 ≤ 208)
      (hw : WordAt st0.data.dmem (loc m j) u) : WordAt st2.data.dmem (loc m j) u := by
    have hN := c.geo.hN
    have hA := c.geo.hA
    have hw1 := c.keepAbove hs1 (by omega : 8 ≤ j)
      (by rw [NativeRustcVm.length_wordBytes]; omega : j + (NativeRustcVm.wordBytes u).length ≤ 2288) hw
    refine bytesAt_congr hw1 fun i hi ↦
      c.same_call (by native_decide) hf1 hle hs2' (x := loc m j) (n := 8)
        (by rw [c.loc_toNat (by omega)]; omega)
        (by right; rw [c.loc_toNat (by omega)]; omega) (fun u' hu' hq ↦ ?_) i
        (by simpa only [NativeRustcVm.length_wordBytes] using hi)
    rw [off_add] at hq
    rcases hq with hq | hq | hq | hq
    · rw [c.inLc (j := 208) (by native_decide) (by native_decide), c.loc_toNat (by omega : j + u' < 2288)] at hq
      omega
    · exact c.loc_not_outs (by omega : j + u' < 2288) (.inl (hR hq))
    · exact c.loc_not_outs (by omega : j + u' < 2288) (.inr hq)
    · rw [c.inLc (j := 48) (by native_decide) (by native_decide), c.loc_toNat (by omega : j + u' < 2288)] at hq
      omega
  have hWork2 (i : Nat) (hi : i < stateBytes)
      (hg : i < tailOff w ∨ tailOff w + 24 * mu m ≤ i) :
      st2.data.dmem.get? (off (pA m) i) = st0.data.dmem.get? (off (pA m) i) := by
    have hi' : i < whirBytes := by unfold stateBytes whirBytes at *; omega
    have hip : NativeRustcVm.InRange (pA m) whirBytes (off (pA m) i) := inRange_off_self hi' (by native_decide)
    have hn := workNat c hi'
    have hpn := workNat c hTi
    have hpw := c.geo.pW
    have hg0 := c.geo
    rw [hs2' _ ?_, hs1 _ ?_]
    · intro hf
      exact c.loc_not_work (j := 0) (n := 8) (by native_decide) (by simpa only [loc, off_zero] using hf) hip
    · intro hmem'
      rcases hmem' with (hc0 | hc0 | hc0 | hc0) | hstk
      · exact c.loc_not_work (by native_decide) hc0 hip
      · rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hpn]; have := hTw; unfold whirBytes at this; omega), hn, hpn] at hc0
        omega
      · exact c.work_not_t hc0 hip
      · exact c.loc_not_work (by native_decide) hc0 hip
      · have hb := (c.sctx (by native_decide)).inRange_callee hat hle hstk
        have hn' := c.stk_nat hb.1
        rw [c.inP] at hip
        have := hg0.pS
        omega
  have hpc20 : st2.pc = Host.addrOf (k + b20Offset) := pc2.trans (by rw [Nat.add_assoc]; rfl)
  have hcond := cond_spec hp c b20_in_code (by simp [b20]) exec20 ok20 hf2 hpc20
  refine hcond.bind fun st3 ⟨hr3, hd3, pc3⟩ ↦ ?_
  have hf3 := hf2.congr hr3 hd3
  change runF level b w alphas m s = (sumcheckPlain w.claim 3 (mu m) >>= C6 (laneFolds m) b w folded).run t at hrun
  cases heq : (sumcheckPlain w.claim 3 (mu m)).run t with
  | none =>
    have htag : WordAt st2.data.dmem (loc m 208) 0 := by
      simpa only [heq, Option.map_none, OptEWAt] using hsum.1
    have htag' := load1_of_tag (env := argEnv m st2.data 2256 24 []) (r := 0) (o := 208)
      (Or.inl rfl) htag
    simp only [failed, SBool.eval, Sym.eval, CmpOp.apply, htag'] at pc3
    exact none41 hp c hf3 (pc3.trans (l25 hp)) (hrun.trans (run_bind_none heq))
  | some p =>
    obtain ⟨⟨tail, claim⟩, t'⟩ := p
    have hopt : OptEWAt st2.data.dmem (loc m 208) (some claim) := by simpa [heq] using hsum.1
    have ht := sumcheckPlain_size heq
    have htag' := load1_of_tag (env := argEnv m st2.data 2256 24 []) (r := 0) (o := 208)
      (Or.inr rfl) hopt.1
    simp only [failed, SBool.eval, Sym.eval, CmpOp.apply, htag'] at pc3
    have hc21 : st3.pc = Host.addrOf (k + b21Offset) := pc3.trans (by rw [Nat.add_assoc]; rfl)
    have htailAt : EWsAt st2.data.dmem (tailA w m) tail.toList := hsum.2.1 _ _ _ heq
    obtain ⟨hpt, hgLen, hgAt⟩ := preservePoint c h.whir ht h0.alphaLen htailAt h0.workKeep hWork2
    have hBP : (reg st3.data .rbp).toNat = nα w m :=
      (congrArg BitVec.toNat ((hr3 .rbp).trans ((hsv.1 .rbp rfl).trans
        (hm1.regs .rbp _ (keep1 .rbp (by simp [kept])))))).trans h0.newLen
    have hBX : reg st3.data .rbx = reg m .r9 :=
      (hr3 .rbx).trans ((hsv.1 .rbx rfl).trans
        ((hm1.regs .rbx _ (keep1 .rbx (by simp [kept]))).trans h0.muReg))
    refine cont st3 tail claim t' hc21 ⟨hf3, by rw [hd3]; exact hpt, by rw [hd3]; exact hgLen,
      fun i hi ↦ by rw [hd3]; exact hgAt i hi, h.whir.glued_le, by rw [hd3]; exact hopt, ht,
      (hr3 .r15).trans ((hsv.1 .r15 rfl).trans h15), hBP, hBX, ?_, ?_, h.foldSize,
      by rw [hd3]; exact hfFold, by rw [hd3]; exact hsum.2.2 _ _ heq⟩
      (hrun.trans (run_bind_some heq))
    · rw [hd3]
      exact wordKeep (by native_decide) (by native_decide) h0.foldedLen
    · rw [hd3]
      exact wordKeep (by native_decide) (by native_decide) h0.base

end
end NativeRustcVmX64.Whir.Levels.FL
