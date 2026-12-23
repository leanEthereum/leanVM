module

public import Bridge.NativeRustcVmArm.Code.Vm.SumcheckOfSumcheckPlain.Names
public import NativeRustcVmArm.Whir.FinalLevel.Core
public import NativeRustcVm.Top.Phases

/-! Append the residual sumcheck's challenges in-place and recover its tagged claim. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (WordAt EWAt EWsAt)
open NativeRustcVmArm.Transcript (known_ptr eval_ptr load_ofMachine load_of_wordAt)

public section

theorem sumcheckPlain_size {claim : EW} {count n : Nat} {s s' : TState} {xs : Array EW} {c : EW}
    (h : (sumcheckPlain claim count n).run s = some ((xs, c), s')) : xs.size = n := by
  have := (NativeRustcVm.Top.sumcheck_size claim count (Array.replicate n none)).gives s _ s' h
  simpa using this

end

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : Whir.Level} {ba : BasisAddrs} {b : BasisW}
  {w : WhirStateW} {m0 : MachineData} {k : Nat}

private abbrev tailPtr (m0 : MachineData) (w : WhirStateW) := off (pA m0) (32 + 24 * w.alphas.size)
private abbrev countSize (m0 : MachineData) (w : WhirStateW) := w.alphas.size + mu m0

omit [Host] in
private theorem word_keep {d d' : Mem 64} {p : BitVec 64} {v : UInt64}
    (h : WordAt d p v) (hs : NativeRustcVm.Layout.Same d d' p 8) : WordAt d' p v :=
  NativeRustcVm.Layout.BytesAt.of_same h hs (by rw [NativeRustcVm.length_wordBytes])

private theorem local_range (c : Ctx a s0 level ba b w m0) {o n o' n' : Nat}
    (hl : o + n ≤ frameBytes) (hr : o' + n' ≤ frameBytes) (hlt : o' ≤ o) (hle : o + n ≤ o' + n')
    {q : BitVec 64} (h : InRange (loc m0 o) n q) : InRange (loc m0 o') n' q := by
  have hn := c.hN'
  have hs := m0.regs.SP.toNat_lt
  have hf : frameBytes ≤ 5488 := by native_decide
  have hp := c.loc_nat (o := o) (by omega)
  have hp' := c.loc_nat (o := o') (by omega)
  exact NativeRustcVm.InRange.mono h (by unfold NativeRustcVm.NoWrap; rw [hp]; omega)
    (by unfold NativeRustcVm.NoWrap; rw [hp']; omega) (by rw [hp, hp']; omega) (by rw [hp, hp']; omega)

private theorem alpha_range (c : Ctx a s0 level ba b w m0) {q : BitVec 64}
    (h : InRange (tailPtr m0 w) (24 * mu m0) q) : InRange (alphaArea m0) alphaBytes q := by
  have hcap : w.alphas.size + mu m0 ≤ 30 := c.alphas
  have hs : 8 + 24 * w.alphas.size + 24 * mu m0 ≤ alphaBytes := by unfold alphaBytes; omega
  rw [show tailPtr m0 w = off (alphaArea m0) (8 + 24 * w.alphas.size) by
    rw [off_off, show alphasOff = 24 from rfl, ← Nat.add_assoc]] at h
  exact NativeRustcVm.InRange.of_sub h c.anw hs

private theorem option_tag {d : MachineData} {o : Nat} {v : UInt64}
    (h : WordAt d.dmem (loc m0 o) v) (hv : v = 0 ∨ v = 1) :
    SBool.eval (fenv m0 d []) (.not (.bit .W32 (.load 0 o 4) 0)) = (v == 0) := by
  have hbytes := NativeRustcVm.BytesAt.take h 4
  have hload : (fenv m0 d []).load 0 o 4 = BitVec.ofInt 64 (Int.ofBytes ((NativeRustcVm.wordBytes v).take 4)) :=
    Env.load_of_bytesAt (by rw [List.length_take, NativeRustcVm.length_wordBytes]; native_decide) hbytes
  sym_simp
  rw [hload]
  rcases hv with rfl | rfl <;> native_decide

private theorem prefix_after_call (c : Ctx a s0 level ba b w m0) {d d' : Mem 64}
    (hs : SameOutside d d' (fun q ↦ Ctx.Stk m0 q ∨ InRange (tailPtr m0 w) (24 * mu m0) q ∨
      InRange (tA m0) tstateBytes q))
    (h : EWsAt d (off (pA m0) 32) w.alphas.toList) : EWsAt d' (off (pA m0) 32) w.alphas.toList := by
  have hcap : w.alphas.size + mu m0 ≤ 30 := c.alphas
  have ho : 32 + 24 * w.alphas.size ≤ whirBytes := by unfold whirBytes; omega
  have hin := WhirLevels.whirIn_sub c.pIn ho
  have ht := WhirLevels.apart_sub c.pout.1.2.2.1 c.pnw ho
  refine ewsAt_same h (NativeRustcVm.Layout.Same.of_sameOutside hs ?_) (by rw [Array.length_toList])
  intro j hj hw
  rcases hw with hw | hw | hw
  · exact NativeRustcVm.Apart.not_inRange_add hin.2 hin.1.2 (base_noWrap c.hN) hj hw
  · have hb := c.pnw
    unfold NoWrap whirBytes at hb
    have hl : (off (pA m0) 32).toNat = (pA m0).toNat + 32 := toNat_off (by omega)
    have hr : (tailPtr m0 w).toNat = (pA m0).toNat + (32 + 24 * w.alphas.size) := toNat_off (by omega)
    refine NativeRustcVm.Apart.not_inRange_add ?_ hin.1.2 ?_ hj hw
    · unfold NativeRustcVm.Apart
      exact Or.inl (by rw [hl, hr]; omega)
    · unfold NativeRustcVm.NoWrap; rw [hr]; omega
  · exact NativeRustcVm.Apart.not_inRange_add ht hin.1.2 c.tnw hj hw

private theorem runSum (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hsc : ∀ a s cc, Spec (label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s cc) (SumcheckPlainPost a s cc))
    {st : MachineState} {folded : Array EW} {s4 : TState}
    (hpc : st.pc = Host.addrOf (k + b20Offset)) (hl : Live m0 st.data folded)
    (h8 : st.data.regs.X8.toNat = w.alphas.size) (hx26 : st.data.regs.X26.toNat = countSize m0 w)
    (hx29 : st.data.regs.X29.toBitVec = pA m0)
    (hcopy : EWAt st.data.dmem (loc m0 2104) w.claim)
    (hprefix : EWsAt st.data.dmem (off (pA m0) 32) w.alphas.toList)
    (hptr : WordAt st.data.dmem (loc m0 16) (UInt64.ofBitVec (off (pA m0) 32)))
    (hts : TStateAt st.data.dmem (tA m0) a s4)
    (hrun : runF s0 level b w m0 = (C5 (mu m0) m0.regs.X6.toNat b w folded).run s4)
    (cont : ∀ st' tail claim s5, st'.pc = Host.addrOf (k + b22Offset) →
      AfterSum m0 st'.data w folded tail claim → TStateAt st'.data.dmem (tA m0) a s5 →
      runF s0 level b w m0 = (C6 m0.regs.X6.toNat b w folded (tail, claim)).run s5 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  refine c.fblock hp b20_in_code (by simp [b20]) run_b20 rfl rfl hpc hl.fr
    fun st0 hm0 hpc0 hf0 hd0 hk0 ↦ ?_
  rw [Nat.add_assoc, b20_next] at hpc0
  have x0 : st0.data.regs.X0.toBitVec = loc m0 1352 := reg_val hm0 (r := .X0) (v := .ptr 0 1352) rfl
  have x1 : st0.data.regs.X1.toBitVec = tA m0 :=
    (reg_val hm0 (r := .X1) (v := .reg .X24) rfl).trans (congrArg UInt64.toBitVec hl.x24)
  have x2 : st0.data.regs.X2.toBitVec = loc m0 2104 := reg_val hm0 (r := .X2) (v := .ptr 0 2104) rfl
  have x3 : st0.data.regs.X3.toNat = 3 := congrArg UInt64.toNat (reg_of hm0 (r := .X3) (v := .lit 3) rfl rfl)
  let addr : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X8) (.lit 24))
    (.bin .add .W64 (.reg .X29) (.lit 32))
  have ha : addr.eval (fenv m0 st.data []) = tailPtr m0 w := by
    dsimp only [addr]
    sym_simp
    change st.data.regs.X8.toBitVec * 24#64 + (st.data.regs.X29.toBitVec + 32#64) = _
    have he : st.data.regs.X8.toBitVec = BitVec.ofNat 64 w.alphas.size := by
      rw [← h8, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [he, hx29, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul]
    rw [BitVec.add_comm (BitVec.ofNat 64 (w.alphas.size * 24)), BitVec.add_assoc,
      ← BitVec.ofNat_add, Nat.mul_comm w.alphas.size]
  have x4 : st0.data.regs.X4.toBitVec = tailPtr m0 w := (reg_val hm0 (r := .X4) (v := addr) rfl).trans ha
  have x5 : st0.data.regs.X5.toNat = mu m0 := congrArg UInt64.toNat
    ((reg_of hm0 (r := .X5) (v := .reg .X19) rfl rfl).trans hl.x19)
  have hle : frameBytes + sumcheckPlainStack ≤ finalLevelStack := by native_decide
  have hc : countSize m0 w ≤ 30 := c.alphas
  have htail : 32 + 24 * w.alphas.size + 24 * mu m0 ≤ whirBytes := by
    unfold countSize at hc; unfold whirBytes; omega
  have htailIn := WhirLevels.whirIn_sub c.pIn htail
  have tailOk := (WhirLevels.whirOut_sub c.pout htail).1
  have hP : SumcheckPlainPre a s4 w.claim st0.data := by
    unfold SumcheckPlainPre SumcheckOk
    rw [x0, x1, x2, x3, x4, x5]
    refine ⟨c.stackOk' hf0 hle, c.rcAt' hf0 hle, ?_, c.tstateOk' hf0 hle, by native_decide, by native_decide,
      c.localOk' hf0 hle (by native_decide), c.tctx.outOk hf0 hle tailOk, ?_, ?_,
      c.localOk' hf0 hle (by native_decide), ?_, ?_⟩
    · simpa only [hd0] using hts
    · exact (c.apart_loc htailIn (by native_decide)).symm
    · simpa only [hd0] using hcopy
    · exact (c.apart_locs (by native_decide) (by native_decide)).symm
    · exact (c.apart_loc htailIn (by native_decide)).symm
  have hso : ∀ m', SumcheckPlainPost a s4 w.claim st0.data m' →
      SameOutside st0.data.dmem m'.dmem fun q ↦
        InRange (stackBelow st0.data sumcheckPlainStack) sumcheckPlainStack q ∨
        InRange (loc m0 1352) 776 q ∨ InRange (tailPtr m0 w) (24 * mu m0) q ∨ InRange (tA m0) tstateBytes q := by
    intro m' hq
    unfold SumcheckPlainPost SumcheckFrame at hq
    refine NativeRustcVm.SameOutside.mono hq.2.1 fun _ h ↦ ?_
    rw [x0, x1, x2, x4, x5] at h
    rcases h with h | h | h | h | h
    · exact .inr (.inl (local_range c (by native_decide) (by native_decide) (by native_decide) (by native_decide) h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl (local_range c (by native_decide) (by native_decide) (by native_decide) (by native_decide) h))
    · exact .inr (.inr (.inr h))
    · exact .inl h
  have safe : ∀ m', SumcheckPlainPost a s4 w.claim st0.data m' →
      SameOutside st0.data.dmem m'.dmem fun q ↦ InRange (stackBelow st0.data sumcheckPlainStack) sumcheckPlainStack q ∨
        InRange (loc m0 1352) 776 q ∨ outs m0 q := fun m' hq ↦
    NativeRustcVm.SameOutside.mono (hso m' hq) fun _ h ↦ by
      rcases h with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inr (alpha_range c h))))
      · exact .inr (.inr (.inr h))
  refine c.call hf0 hle (by native_decide) (hsc a s4 w.claim) hpc0 hP (fun m' hq ↦ ⟨safe m' hq, hq.2.2⟩)
    fun m1 hf1 hq hcs ↦ ?_
  have hfold1 := ewsAt_same (by simpa only [hd0] using hl.fold)
    (c.same_call hf0 hle (safe m1 hq) (o := 32) (len := 768) (by native_decide) (by native_decide) (by native_decide))
    (by rw [Array.length_toList, hl.size]; have := c.foldedCap; omega)
  have hptr1 := word_keep (by simpa only [hd0] using hptr)
    (c.same_call hf0 hle (safe m1 hq) (by native_decide) (by native_decide) (by native_decide))
  have hprefix1 := prefix_after_call c (NativeRustcVm.SameOutside.mono (hso m1 hq) fun _ h ↦ by
    rcases h with h | h | h | h
    · exact .inl (c.in_stack hf0 hle (lo := 1352) (n := 776) (by native_decide) (.inl h))
    · exact .inl (c.in_stack hf0 hle (by native_decide) (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)) (by simpa only [hd0] using hprefix)
  obtain ⟨⟨hopt, hslots, hnext⟩, -, -⟩ := hq
  rw [x0, x3, x5] at hopt
  rw [x4, x3, x5] at hslots
  rw [x1, x3, x5] at hnext
  refine c.fblock hp b21_in_code (by simp [b21]) run_b21 rfl rfl rfl hf1
    fun st1 _ hpc1 hf1' hd1 hk1 ↦ ?_
  simp only [PcOk] at hpc1
  cases hr : (sumcheckPlain w.claim 3 (mu m0)).run s4 with
  | none =>
    rw [hr] at hopt
    rw [option_tag (hopt : WordAt _ _ 0) (.inl rfl)] at hpc1
    simp only [beq_self_eq_true, ↓reduceIte, hp.label label_25_at] at hpc1
    exact exit2 hp c hpc1 hf1' (by rw [hrun, C5]; exact run_bind_none hr)
  | some p =>
    obtain ⟨⟨tail, claim⟩, s5⟩ := p
    rw [hr] at hopt
    have htag : WordAt m1.dmem (loc m0 1352) 1 := hopt.1
    rw [option_tag htag (.inr rfl)] at hpc1
    simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      Nat.add_assoc, b21_next] at hpc1
    have kr (r : XReg) (h : calleeSaved r = true) (h' : (after b21 fS).reg r = some (.reg r)) :
        st1.data.regs.getXReg r = st0.data.regs.getXReg r :=
      (hk1 r h').trans (hcs r h)
    have kr' (r : XReg) (h : calleeSaved r = true) (h' : (after b20 fS).reg r = some (.reg r))
        (h'' : (after b21 fS).reg r = some (.reg r)) :
        st1.data.regs.getXReg r = st.data.regs.getXReg r := (kr r h h'').trans (hk0 r h')
    have htailMem := hslots tail claim s5 hr
    have hp : EWsAt m1.dmem (off (pA m0) 32) (w.alphas ++ tail).toList := by
      rw [Array.toList_append, NativeRustcVm.ewsAt_append_iff, Array.length_toList,
        show off (pA m0) 32 + BitVec.ofNat 64 (24 * w.alphas.size) = tailPtr m0 w from off_off _ _ _]
      exact ⟨hprefix1, htailMem⟩
    refine cont st1 tail claim s5 hpc1 ⟨hf1', (kr' .X19 rfl rfl rfl).trans hl.x19,
      (congrArg UInt64.toNat (kr' .X20 rfl rfl rfl)).trans hl.x20, (kr' .X21 rfl rfl rfl).trans hl.x21,
      (kr' .X22 rfl rfl rfl).trans hl.x22,
      (congrArg UInt64.toBitVec (kr .X23 rfl rfl)).trans ((reg_val hm0 (r := .X23) (v := addr) rfl).trans ha),
      (congrArg UInt64.toBitVec (kr .X24 rfl rfl)).trans (reg_val hm0 (r := .X24) (v := .ptr 0 1352) rfl),
      (congrArg UInt64.toNat (kr' .X26 rfl rfl rfl)).trans hx26,
      (congrArg UInt64.toBitVec (kr' .X29 rfl rfl rfl)).trans hx29, hl.size,
      by simpa only [hd1] using hfold1, by simpa only [hd1] using hp,
      by simpa only [hd1] using hptr1, sumcheckPlain_size hr, by rw [hd1]; exact hopt⟩
      (by rw [hd1]; exact hnext (tail, claim) s5 hr) (by rw [hrun, C5]; exact run_bind_some hr)

private theorem match_workspace (c : Ctx a s0 level ba b w m0) {st : MachineData} (hf : FFr m0 st)
    (hr : st.regs.X29.toBitVec = pA m0) :
    Match (fenv m0 st [(pA m0, 32)]) (wS 32) st :=
  match_ofMachine ⟨rfl, fun _ ↦ c.aligned, rfl, fun h ↦ absurd h (by native_decide), trivial⟩
    (by rw [hf.sp]; simp [Sym.eval]) ⟨known_ptr (i := 1) rfl hr, trivial⟩ trivial trivial trivial

private def ResizeWrites (S : SState) : Prop :=
  ∀ wr ∈ S.mem,
    (wr.r = 0 ∧ 2104 ≤ wr.off ∧ wr.off + wr.n ≤ 2128) ∨ (wr.r = 1 ∧ wr.off = 24 ∧ wr.n = 8)

omit [Host] in
private theorem resize_writes : ResizeWrites (after b19 (wS 32)) := by
  unfold ResizeWrites
  rw [after_eq run_b19]
  native_decide

private theorem writableResize (c : Ctx a s0 level ba b w m0) {st st' : MachineData} {S : SState}
    (hm : Match (fenv m0 st [(pA m0, 32)]) S st')
    (hwf : (fenv m0 st [(pA m0, 32)]).WF) (hshape : ResizeWrites S) :
    SameOutside st.dmem st'.dmem (fun q ↦ InRange (loc m0 2104) 24 q ∨ InRange (alphaArea m0) 8 q) := by
  refine NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hw ↦ ?_
  obtain ⟨wr, hwr, adr, sz, hr, h1, h2⟩ := hw
  have hn := c.hN'
  have hF : frameBytes ≤ 5488 := by native_decide
  have hsp := m0.regs.SP.toNat_lt
  rcases hshape wr hwr with ⟨h0, hlo, hhi⟩ | ⟨h1r, hlo, hhi⟩
  · have hh : (fenv m0 st [(pA m0, 32)]).regions[0]? = some (base m0 frameBytes, frameBytes) := rfl
    rw [h0, hh] at hr
    obtain ⟨hb, hsz⟩ := Prod.mk.inj (Option.some.inj hr)
    subst adr
    subst sz
    left
    have hloc := c.loc_nat (o := 2104) (by native_decide)
    have hF' : frameBytes = 2256 := rfl
    rw [Sym.inRange_iff (by rw [hloc, hF']; omega), hloc]
    rw [base_toNat (Nat.le_trans hF hn)] at h1 h2
    omega
  · have hh : (fenv m0 st [(pA m0, 32)]).regions[1]? = some (pA m0, 32) := rfl
    rw [h1r, hh] at hr
    obtain ⟨hb, hsz⟩ := Prod.mk.inj (Option.some.inj hr)
    subst adr
    subst sz
    right
    have hn := c.anw
    unfold NoWrap at hn
    have hp := c.pnw
    unfold NoWrap whirBytes at hp
    have hloc : (alphaArea m0).toNat = (pA m0).toNat + 24 :=
      toNat_off (by unfold alphasOff; omega)
    rw [Sym.inRange_iff (NativeRustcVm.NoWrap.mono c.anw (by decide : 8 ≤ alphaBytes)), hloc]
    omega

private def ClaimWrites (S : SState) : Prop :=
  (∀ i < 8, findWrite 0 (2104 + i) S.mem = some (.load 1 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (2112 + i) S.mem = some (.load 1 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (2120 + i) S.mem = some (.load 1 16 8, i))

omit [Host] in
private theorem claim_writes : ClaimWrites (after b19 (wS 32)) := by
  unfold ClaimWrites
  rw [after_eq run_b19]
  native_decide

private theorem copiedClaim (c : Ctx a s0 level ba b w m0) {st18 st19 : MachineData} {S : SState}
    (hf18 : FFr m0 st18) (hm19' : Match (fenv m0 st18 [(pA m0, 32)]) S st19)
    (writes : ClaimWrites S) : EWAt st19.dmem (loc m0 2104) w.claim := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp (c.claim_at hf18)
  refine NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_, ?_⟩
  · have hval : (fenv m0 st18 [(pA m0, 32)]).load 1 0 8 = w.claim.c0.toBitVec :=
      load_ofMachine (r := 1) (o := 0) rfl (by simpa only [off_zero] using h0)
    have hw := Match.wordAt_write hm19' (r := 0) (o := 2104) rfl (by native_decide) (v := .load 1 0 8) writes.1
    change WordAt _ _ (UInt64.ofBitVec ((fenv m0 st18 [(pA m0, 32)]).load 1 0 8)) at hw
    rw [hval] at hw
    exact hw
  · have hval : (fenv m0 st18 [(pA m0, 32)]).load 1 8 8 = w.claim.c1.toBitVec :=
      load_ofMachine (r := 1) (o := 8) rfl h1
    have hw := Match.wordAt_write hm19' (r := 0) (o := 2112) rfl (by native_decide) (v := .load 1 8 8) writes.2.1
    change WordAt st19.dmem (off (loc m0 2104) 8) w.claim.c1
    rw [loc_off]
    change WordAt _ _ (UInt64.ofBitVec ((fenv m0 st18 [(pA m0, 32)]).load 1 8 8)) at hw
    rw [hval] at hw
    exact hw
  · have hval : (fenv m0 st18 [(pA m0, 32)]).load 1 16 8 = w.claim.c2.toBitVec :=
      load_ofMachine (r := 1) (o := 16) rfl h2
    have hw := Match.wordAt_write hm19' (r := 0) (o := 2120) rfl (by native_decide) (v := .load 1 16 8) writes.2.2
    change WordAt st19.dmem (off (loc m0 2104) 16) w.claim.c2
    rw [loc_off]
    change WordAt _ _ (UInt64.ofBitVec ((fenv m0 st18 [(pA m0, 32)]).load 1 16 8)) at hw
    rw [hval] at hw
    exact hw

public theorem sum (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hsc : ∀ a s cc, Spec (label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s cc) (SumcheckPlainPost a s cc))
    {st : MachineState} {folded : Array EW} {s4 : TState}
    (hpc : st.pc = Host.addrOf (k + b18Offset)) (hl : Live m0 st.data folded)
    (hx29 : st.data.regs.X29.toBitVec = pA m0) (hal : Ctx.AlphaAt m0 st.data.dmem w)
    (hptr : WordAt st.data.dmem (loc m0 16) (UInt64.ofBitVec (off (pA m0) 32)))
    (hts : TStateAt st.data.dmem (tA m0) a s4)
    (hrun : runF s0 level b w m0 = (C5 (mu m0) m0.regs.X6.toNat b w folded).run s4)
    (cont : ∀ st' tail claim s5, st'.pc = Host.addrOf (k + b22Offset) →
      AfterSum m0 st'.data w folded tail claim → TStateAt st'.data.dmem (tA m0) a s5 →
      runF s0 level b w m0 = (C6 m0.regs.X6.toNat b w folded (tail, claim)).run s5 →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) st') :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hpIn : WhirIn m0 (pA m0) 32 finalLevelStack := whirIn_pre c.pIn (by native_decide)
  have hwf := c.wf1 hl.fr hpIn
  have hm := match_workspace c hl.fr hx29
  refine exec_at (inf hp b18_in_code (by simp [b18])) run_b18 hwf hpc hm fun st18 hm18 hpc18 ↦ ?_
  have hf18 := Fr.ofBlock hl.fr hm hm18 hwf rfl rfl rfl (fun _ h ↦ by cases h)
  have hd18 : st18.data.dmem = st.data.dmem := hm18.dmem_eq hwf rfl
  let env := fenv m0 st.data [(pA m0, 32)]
  have hload : env.load 1 24 8 = w.alphas.size.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 24) rfl (by
      have hh := hal.2.1
      change WordAt _ (off (pA m0) alphasOff) _ at hh
      simpa only [show alphasOff = 24 from rfl, Array.length_toList] using hh)
  have hcap : countSize m0 w ≤ 30 := c.alphas
  have h8 : ((Sym.load 1 24 8).eval env).toNat = w.alphas.size := by
    change (env.load 1 24 8).toNat = _
    rw [hload, UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold countSize at hcap; omega)
  have h26 : ((Sym.bin .add .W64 (.load 1 24 8) (.reg .X19)).eval env).toNat = countSize m0 w := by
    sym_simp
    change (env.load 1 24 8 + st.data.regs.X19.toBitVec).toNat = _
    rw [BitVec.toNat_add, show (env.load 1 24 8).toNat = _ from h8, hl.x19, UInt64.toNat_toBitVec]
    exact Nat.mod_eq_of_lt (by unfold countSize mu at hcap; omega)
  simp only [PcOk] at hpc18
  have hcountLe : ((Sym.bin .add .W64 (.load 1 24 8) (.reg .X19)).eval env).toNat ≤ 30 := by
    rw [h26]
    exact hcap
  have hguard := above_false (by decide : 30 < 2 ^ 64) hcountLe
  rw [hguard] at hpc18
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b18_next] at hpc18
  have x8 : st18.data.regs.X8.toNat = w.alphas.size := by
    rw [← UInt64.toNat_toBitVec, show st18.data.regs.X8.toBitVec = _ from reg_val hm18 (r := .X8) rfl]
    exact h8
  have x26 : st18.data.regs.X26.toNat = countSize m0 w := by
    rw [← UInt64.toNat_toBitVec, show st18.data.regs.X26.toBitVec = _ from reg_val hm18 (r := .X26) rfl]
    exact h26
  have x29 : st18.data.regs.X29.toBitVec = pA m0 :=
    (reg_val hm18 (r := .X29) (v := .ptr 1 0) rfl).trans (eval_ptr (i := 1) rfl)
  have hwf19 := c.wf1 hf18 hpIn
  have hm19 := match_workspace c hf18 x29
  refine exec_at (inf hp b19_in_code (by simp [b19])) run_b19 hwf19 hpc18 hm19 fun st19 hm19' hpc19 ↦ ?_
  have hs19 := writableResize c hm19' hwf19 (after_eq run_b19 ▸ resize_writes)
  have hn := c.hN'
  have hF : frameBytes ≤ 5488 := by native_decide
  have hfn : NoWrap (base m0 frameBytes) frameBytes := base_noWrap (by omega)
  have hLoc : NoWrap (loc m0 2104) 24 :=
    (c.locIn hf18 (N' := 0) (o := 2104) (n := 24) (by native_decide) (by native_decide)).1.2
  have hA8 : NoWrap (alphaArea m0) 8 := NativeRustcVm.NoWrap.mono c.anw (by native_decide)
  have hframe (q : BitVec 64) (h : InRange (loc m0 2104) 24 q) : InRange (base m0 frameBytes) frameBytes q :=
    NativeRustcVm.InRange.of_sub h hfn (by native_decide)
  have hf19 : FFr m0 st19.data := hl.fr.step (W := fun q ↦ InRange (loc m0 2104) 24 q ∨ InRange (alphaArea m0) 8 q)
    ((Match.sp_eq hm19 hm19' rfl).trans (UInt64.toBitVec_inj.mp (hf18.sp.trans hl.fr.sp.symm)))
    (fun _ h ↦ by cases h)
    (fun p h ↦ hm19'.kept hwf19 p (by change (st18.data.dmem.get? p).isSome = true; simpa only [hd18] using h))
    (by simpa only [hd18] using hs19)
    (fun q h ↦ h.elim (fun h ↦ .inl (frame_sub c.hN (by native_decide) (hframe q h)))
      (fun h ↦ .inr (.inl (.inr (NativeRustcVm.InRange.mono h hA8 c.anw le_rfl (Nat.add_le_add_left (by native_decide) _))))))
    (by
      intro p hp i hi h
      have hp8 := slots_le p hp
      have hp2160 := slots_ge p hp
      rw [NativeRustcVm.addr_add_add] at h
      rcases h with h | h
      · have he := c.loc_nat (o := p.1 + i) (by omega)
        have hl := c.loc_nat (o := 2104) (by native_decide)
        rw [show base m0 frameBytes + BitVec.ofNat 64 (p.1 + i) = loc m0 (p.1 + i) from rfl,
          Sym.inRange_iff hLoc, he, hl] at h
        unfold savedOff at hp2160
        omega
      · exact c.outs_not_frame (by native_decide) (.inl (.inr
          (NativeRustcVm.InRange.mono h hA8 c.anw le_rfl (Nat.add_le_add_left (by native_decide) _))))
          (NativeRustcVm.inRange_add (by omega) (by native_decide)))
  have hsense : SBool.eval (fenv m0 st18.data [(pA m0, 32)]) (.cmp .ult .W64 (.reg .X26) (.reg .X8)) = false := by
    sym_simp
    rw [bv_ult_toNat]
    change decide (st18.data.regs.X26.toBitVec.toNat < st18.data.regs.X8.toBitVec.toNat) = false
    rw [UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, x26, x8]
    exact decide_eq_false (by unfold countSize; omega)
  simp only [PcOk] at hpc19
  rw [hsense] at hpc19
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b19_next] at hpc19
  have hkeep {o n : Nat} (hb : o + n ≤ 2104) : NativeRustcVm.Layout.Same st18.data.dmem st19.data.dmem (loc m0 o) n := by
    have hin := c.locIn hf18 (N' := 0) (o := o) (n := n) (by native_decide)
      (Nat.le_trans hb (by native_decide))
    refine NativeRustcVm.Layout.Same.of_sameOutside hs19 fun _ hj hq ↦ ?_
    rcases hq with hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add (c.apart_locs hb (by native_decide)) hin.1.2 hLoc hj hq
    · refine c.outs_not_frame (F := frameBytes) (by native_decide) (.inl (.inr
        (NativeRustcVm.InRange.mono hq hA8 c.anw le_rfl (Nat.add_le_add_left (by native_decide) _)))) ?_
      rw [show loc m0 o = base m0 frameBytes + BitVec.ofNat 64 o from rfl, NativeRustcVm.addr_add_add]
      have hF' : 2104 < frameBytes := by native_decide
      exact NativeRustcVm.inRange_add (by omega) (by native_decide)
  have hprefix : EWsAt st19.data.dmem (off (pA m0) 32) w.alphas.toList := by
    have hin := WhirLevels.whirIn_sub c.pIn (o := 32) (k := 24 * w.alphas.size) (by
      unfold countSize at hcap; unfold whirBytes; omega)
    refine ewsAt_same (n := 24 * w.alphas.size) (d := st18.data.dmem) ?_
      (NativeRustcVm.Layout.Same.of_sameOutside hs19 ?_) (by rw [Array.length_toList])
    · rw [hd18]
      have ha := hal.2.2
      change EWsAt st.data.dmem (off (off (pA m0) alphasOff) 8) w.alphas.toList at ha
      rwa [off_off, show alphasOff + 8 = 32 from rfl] at ha
    · intro i hi h
      rcases h with h | h
      · exact NativeRustcVm.Apart.not_inRange_add (c.apart_loc hin (by native_decide)) hin.1.2 hLoc hi h
      · refine NativeRustcVm.Apart.not_inRange_add ?_ hin.1.2 hA8 hi h
        have hn := c.pnw
        unfold NoWrap whirBytes at hn
        have e24 : (alphaArea m0).toNat = (pA m0).toNat + 24 := toNat_off (by unfold alphasOff; omega)
        have e32 : (off (pA m0) 32).toNat = (pA m0).toNat + 32 := toNat_off (by omega)
        exact Or.inr (by rw [e24, e32])
  have hcopy := copiedClaim c hf18 hm19' (after_eq run_b19 ▸ claim_writes)
  have hts19 := hts.frame
    (R := fun q ↦ InRange (loc m0 2104) 24 q ∨ InRange (alphaArea m0) 8 q)
    (fun p h ↦ hm19'.kept hwf19 p
      (by change (st18.data.dmem.get? p).isSome = true; simpa only [hd18] using h)) (fun p h ↦ by
    have hps := c.pout.1
    rcases h with h | h
    · have hp' := frame_sub c.hN (by native_decide) (hframe p h)
      exact ⟨fun ht ↦ NativeRustcVm.Apart.not_inRange c.tok.1 c.tnw (base_noWrap c.hN) ht hp',
        fun hd ↦ NativeRustcVm.Apart.not_inRange c.tok.2.1 c.ts0.footprint.2.1.2
          (base_noWrap c.hN) hd hp'⟩
    · have hp' := c.alpha_sub (NativeRustcVm.InRange.mono h hA8 c.anw le_rfl (Nat.add_le_add_left (by native_decide) _))
      exact ⟨NativeRustcVm.Apart.not_inRange hps.2.2.1 c.pnw c.tnw hp',
        NativeRustcVm.Apart.not_inRange hps.2.2.2.1 c.pnw c.ts0.footprint.2.1.2 hp'⟩)
    (fun p h ↦ by rw [← hd18]; exact hs19 p h)
  have hregs (r : XReg) (hr : r ∈ baseRegs) : st19.data.regs.getXReg r = st.data.regs.getXReg r :=
    (reg_of hm19' (kept_of (by native_decide) r hr) rfl).trans (reg_of hm18 (kept_of (by native_decide) r hr) rfl)
  have hl19 := hl.saved hf19 hregs (fun i hi ↦ (hkeep (o := 32) (n := 768) (by native_decide) i hi).trans
    (by rw [hd18])) c.foldedCap
  exact runSum hp c hsc hpc19 hl19 ((congrArg UInt64.toNat (reg_of hm19' (r := .X8) rfl rfl)).trans x8)
    ((congrArg UInt64.toNat (reg_of hm19' (r := .X26) rfl rfl)).trans x26)
    ((reg_val hm19' (r := .X29) (v := .ptr 1 0) rfl).trans (eval_ptr (i := 1) rfl)) hcopy hprefix
    (word_keep (by simpa only [hd18] using hptr) (hkeep (by native_decide))) hts19 hrun cont

end NativeRustcVmArm.Whir.FinalLevel
