module

public import X86.Pilot.WhirCommitPDKit
public import X86.Pilot.WhirCommitPBA
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the codeword's block

`pdAlloc`: from `D206`, the division `msg.len() / n_lanes`, then `v207`: the asserts (whole rows, a power of two
rows: refuted), `fill`'s and the lane closure's captures stored, the size test (refuted), and
`__rust_alloc(items << 15, 8)` (the zero-size path refuted), to `P256`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDWalks

@[expose] public section

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt

section
variable [XHost] [AllocModel]

/-- `log_inv_rate` above the return address, as at the entry. -/
theorem lirWord {SX : Nat} {m d : MachineData} (hpre : Pre SX m) (hSX : 296 ≤ SX) (hfx : Fx SX m d) :
    word d.dmem (B0 m + BitVec.ofNat 64 1152) = BitVec.ofNat 64 (argsOf m).lir := by
  have g := geo hpre (by omega)
  have e1 : B0 m + BitVec.ofNat 64 1152 = rspOf m + BitVec.ofNat 64 8 := by unfold B0; bv_omega
  rw [e1]
  show _ = BitVec.ofNat 64 (word m.dmem (rspOf m + BitVec.ofNat 64 8)).toNat
  rw [ofNat_toNat64]
  have hq : (rspOf m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat + 8 :=
    toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp])
  refine hfx.fr.word fun j hj hx => ?_
  have e : (rspOf m + BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + 8 + j := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g.w0, g.hW, g.sp, hj])]; omega
  rcases hx with hx | hx | hx
  · rw [inW hpre (by omega), e] at hx
    omega_only [hx, g.hW, g.sp, hj]
  · rw [inRange_iff g.b0, e] at hx
    omega_only [hx, g.wG, g.hW, g.sp, g.w0, hj]
  · have := hpre.wMap (SX + 1136 + j) (by omega)
    have e2 : W SX m + BitVec.ofNat 64 (SX + 1136 + j) = rspOf m + BitVec.ofNat 64 8 + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [e, toNat_add_ofNat _ _ (by omega_only [g.w0, hj]), g.hW]
      omega_only [g.sp, hj]
    rw [e2, hx] at this
    exact absurd this (by decide)

/-- **The codeword's block**: the division, `v207` and `__rust_alloc(items << 15, 8)`. -/
theorem pdAlloc {SX k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hSX : 296 ≤ SX)
    (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {st : MachineState} (hD : D206 SX k m st) :
    Eventually stepX (P256 SX k m) st := by
  obtain ⟨d0, pc0⟩ := st
  have g := geo hpre (by omega)
  have hk : Kept m.dmem d0.dmem := hD.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf d0 = B0 m + BitVec.ofNat 64 16 := hD.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have an := argN hpre
  have hmf0 : MFix m d0.dmem := mfix_of hD
  have hpc0 : pc0 = Host.addrOf (k + 206) := hD.pc
  subst hpc0
  -- the division
  let E0 := Env.ofMachine d0 [(B0 m, 1168)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm0 : Match E0 T207 d0 := by match_with using [T207] [hrsp] [hz0]
  have hdp : (divD .W64 .rsi :: b24.drop 14).IsInfixAt Host.prog (k + 206) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rsi :: b24.drop 14).IsInfixAt b24 13 from
      ⟨[], by rfl⟩) b24_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have hml : (reg m .rdx).toNat = (argsOf m).ml := rfl
  have hrw : (reg m .rcx).toNat = (argsOf m).rw := rfl
  have hdx : (d0.regs.get (.low .rdx .W64)).toNat = 0 := by
    rw [get_low, low_W64, show d0.regs.get64 .rdx = 0 from hD.rdx]; rfl
  have hsi : (d0.regs.get (.low .rsi .W64)).toNat ≠ 0 := by
    rw [get_low, low_W64, show d0.regs.get64 .rsi = reg m .rcx from hD.rsi, hrw]; exact Nat.pos_iff_ne_zero.mp an.rw0
  refine Eventually.bind (div_ok rfl hdp hwf0 hm0 sd_eq hdx hsi) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => ?_
  ok_split sd_ok with sax ssp skp sww srg
  obtain ⟨hfx2, hf2⟩ := Fx.walk hpre (by omega) hD.fx hm2 hwf0 sww rfl rfl rfl rfl rfl
  have hk2 : Kept d0.dmem d2.dmem := hm2.kept hwf0
  obtain ⟨hmf2, hlv2⟩ := mframeKeep hpre (by omega) hmf0 hf2 hk2 rfl
  have kw2 : ∀ o, o + 8 ≤ 1152 → fw m d2.dmem o = fw m d0.dmem o := fun o ho =>
    fw_lim hBn hf2 ho rfl
  have hb2 : d2.dmem.get? (G m + BitVec.ofNat 64 7) = d0.dmem.get? (G m + BitVec.ofNat 64 7) :=
    hf2 _ fun ⟨_, hp', _⟩ => by simp at hp'
  -- the registers after it
  have rax2 : d2.regs.get64 .rax = BitVec.ofNat 64 (argsOf m).mr := by
    rw [reg_of hm2 sax]
    show BinOp.apply .udiv .W64 (d0.regs.get64 .rax) (d0.regs.get64 .rsi) = _
    rw [show d0.regs.get64 .rax = reg m .rdx from hD.rax, show d0.regs.get64 .rsi = reg m .rcx from hD.rsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv, hml, hrw]
    rw [tnl (a := (argsOf m).mr) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← hml]; exact BitVec.isLt _))]
    rfl
  have hkp2 : ∀ r, r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
      d2.regs.get64 r = d0.regs.get64 r := fun r hr => reg_all hm2 skp hr
  have rsi2 : d2.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).rw := by
    rw [hkp2 .rsi (by simp), show d0.regs.get64 .rsi = reg m .rcx from hD.rsi, ← hrw, ofNat_toNat64]
  have r82 : d2.regs.get64 .r8 = BitVec.ofNat 64 (argsOf m).ml := by
    rw [hkp2 .r8 (by simp), show d0.regs.get64 .r8 = reg m .rdx from hD.r8, ← hml, ofNat_toNat64]
  have rsp2 : rspOf d2 = B0 m + BitVec.ofNat 64 16 := (reg_of hm2 ssp).trans (eval_ptr (sz := 1168) rfl 16)
  have hpc2' : (⟨d2, pc2⟩ : MachineState).pc = Host.addrOf (k + 207) := hpc2
  -- the walk
  obtain ⟨hBm2, -⟩ := frame_ok hpre (by omega) hfx2.cf.kept
  let E := Env.ofMachine d2 [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 256)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm2, hBn⟩] [hBn']
  have hm : Match E T207 d2 := by match_with using [T207] [rsp2] [hz0]
  have r8E : E.regs .r8 = BitVec.ofNat 64 (argsOf m).ml := r82
  have raxE : E.regs .rax = BitVec.ofNat 64 (argsOf m).mr := rax2
  have rsiE : E.regs .rsi = BitVec.ofNat 64 (argsOf m).rw := rsi2
  have hlir : E.load 0 1152 8 = BitVec.ofNat 64 (argsOf m).lir :=
    (load_eq rfl hBm2 (by omega)).trans (lirWord hpre hSX hfx2)
  have hcw : cwS.eval E = BitVec.ofNat 64 (argsOf m).cwLen :=
    cwS_eval E r8E hlir cn.lir (by have := cn.cb; unfold Args.cwLen at this; omega)
  have hit : itS.eval E = BitVec.ofNat 64 (argsOf m).items := itS_eval E hcw (by have := cn.cb; omega)
  have hsh : (BinOp.apply .shl .W64 (BitVec.ofNat 64 (argsOf m).items) (BitVec.ofNat 64 15)) =
      BitVec.ofNat 64 (32768 * (argsOf m).items) := by
    rw [shl_eval _ _ (by decide) (by rw [tnl (by decide)]; have := cn.ib; omega), tnl (by decide), Nat.mul_comm]
  have hi0 := cn.it
  have hc0 := cn.c0
  have hib := cn.ib
  ok_split v207_ok with k4 rbx4 rbp4 rdi4 rsi4 rsp4 r144 ret4 m392 m384 m376 m368 m360 m352 m872 m864 m856 m344
    m312 ww4 rg4
  wc_open hp v207 hwf hpc2' hm [] as st1 hm1 hc1 hpc1
  · -- `msg.len() == n_lanes * msg_rows`: refuted
    exfalso
    have h : (SBool.not (.cmp .eq .W64 (.reg .r8) (.bin .mul .W64 (.reg .rax) (.reg .rsi)))).eval E = true := hc1.1
    have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (argsOf m).mr) (BitVec.ofNat 64 (argsOf m).rw) =
        BitVec.ofNat 64 (argsOf m).ml := by
      simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_mul, cn.ml, Nat.mul_comm]
    simp only [SBool.eval, Sym.eval, r8E, raxE, rsiE, hmul] at h
    have hc : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (argsOf m).ml) (BitVec.ofNat 64 (argsOf m).ml) = true := by
      simp [CmpOp.apply]
    rw [hc] at h
    exact absurd h (by decide)
  · -- `msg_rows.is_power_of_two()`: refuted
    exfalso
    have h : (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.reg .rax)) (.lit 1))).eval E = true := hc1.1
    have := cn.ld
    simp only [SBool.eval, Sym.eval, raxE, cn.mr] at h
    rw [pop2W _ (by omega)] at h
    exact absurd h (by decide)
  · -- the size test: refuted
    exfalso
    have h : (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.ptr 0 344) (.ite (.and (.not (.cmp .ult .W64
      (.bin .shl .W64 itS (.lit 15)) (.lit 9223372036854775800))) (.not (.cmp .eq .W64 (.bin .shl .W64 itS (.lit 15))
      (.lit 9223372036854775800)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 itS (.lit 49)) (.ite (.not
      (.cmp .eq .W64 (.bin .shr .W64 itS (.lit 49)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, hit, hsh] at h
    rw [AllocZeroed.orflags] at h
    have hu : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (32768 * (argsOf m).items))
        (BitVec.ofNat 64 9223372036854775800) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, tnl (show 32768 * (argsOf m).items < 2 ^ 64 by omega),
        tnl (show 9223372036854775800 < 2 ^ 64 by decide), decide_eq_true_eq]
      omega
    have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 (argsOf m).items) (BitVec.ofNat 64 49))
        (BitVec.ofNat 64 0) = true := by
      have hs : shiftCount .W64 (BitVec.ofNat 64 49) = 49 := rfl
      simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [show (BitVec.ofNat 64 (argsOf m).items).ushiftRight 49 = BitVec.ofNat 64 (argsOf m).items >>> 49 from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, tnl (by omega)]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp [hu, hv] at h
  · -- the zero-size path: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 itS (.lit 15)) (.bin .shl .W64 itS (.lit 15)))
      (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, hit] at h
    rw [hsh] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the call
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hfx2 hm1 hwf ww4 rfl rfl rfl rfl rfl
    have hk1 := hfx1.cf.kept
    have hks : Kept d2.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hmf2 hf1 hks rfl
    have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym v207.S4.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg4]; rfl) rfl ho
    have kw1 : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 312 ∨ 320 ≤ o + 16) → (o + 24 ≤ 344 ∨ 400 ≤ o + 16) →
        (o + 24 ≤ 856 ∨ 880 ≤ o + 16) → 8 ≤ o → fw m st1.data.dmem o = fw m d2.dmem o := fun o h1 h2 h3 h4 h5 =>
      fw_lim hBn hf1 h1 (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]; omega)
    have hb1 : st1.data.dmem.get? (G m + BitVec.ofNat 64 7) = d2.dmem.get? (G m + BitVec.ofNat 64 7) := by
      refine hf1 _ fun ⟨p, hp', h1, h2⟩ => ?_
      rw [G_off, frame_nat hBn (by omega)] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl <;> (dsimp only at h1 h2; omega)
    have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp4).trans (eval_ptr (sz := 1168) rfl 8)
    have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
    have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32)).toNat = (B0 m).toNat + 8 - (stack + 32) := by
      rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
    have eWA : RustAlloc.W st1.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32) := by
      unfold RustAlloc.W; rw [hs1]
    obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32))
      (n := stack + 40) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
    have hP : RustAlloc.Pre st1.data := by
      refine ⟨?_, by rw [hs1, e8]; omega_only [g.hB, g.sp, hS], by rw [eWA]; exact wM, by rw [eWA]; exact wN, ?_,
        hfx1.cf.df.trans hpre.df⟩
      · unfold RustAlloc.alignOf; rw [reg, reg_of hm1 rsi4]
        exact (by decide : (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2)
      · rw [eWA]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
    have hsz : RustAlloc.sizeOf st1.data = 32768 * (argsOf m).items := by
      unfold RustAlloc.sizeOf
      rw [reg, reg_of hm1 rdi4]
      show (BinOp.apply .shl .W64 (itS.eval E) (BitVec.ofNat 64 15)).toNat = _
      rw [hit, hsh, tnl (by omega)]
    have hXq : ∀ d' : MachineData, RustAlloc.Post st1.data d' → reg d' .rax ≠ 0 →
        SameOutside st1.data.dmem d'.dmem (LoW SX m st1.data.dmem) := by
      intro d' hq h0
      obtain ⟨-, hok, -⟩ := hq
      obtain ⟨hF, -, -, hfr⟩ := hok h0
      refine hfr.mono fun q hq => ?_
      rcases hq with hq | hq | hq
      · left
        cases hs : st1.data.dmem.get? q with
        | none => rfl
        | some x => exact absurd hq (RustAlloc.not_fresh hF (by rw [hs]; rfl))
      · exact .inr (.inl hq)
      · rw [eWA, inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq
        exact .inr (.inr ⟨by omega_only [hq, g.hB, g.hW, g.sp, hS], by omega_only [hq, g.hB, g.hG, g.sp, hS]⟩)
    refine CallFrame.step hfx1.cf hpc1 hra hP (X := LoW SX m st1.data.dmem)
      (fun d' hq => ⟨hXq d' hq.1 hq.2, hq.1.2.2⟩) (lo_ws hpre (by omega) hk1 fun _ h => h)
      fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
    have hf' := hXq _ hq.1 hq.2
    obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF, -, hadd, -⟩ := hok h0
    rw [hsz] at hF hadd
    have hpos : 0 < 32768 * (argsOf m).items := by omega
    have hlv : ∀ q, (m.dmem.get? q).isSome → live st'.data.dmem q = live st1.data.dmem q := fun q hq' =>
      hadd.2 q fun e => by
        have h1 := hk1 q hq'
        rw [e, ← BitVec.add_zero (reg st'.data .rax), hF.2.1 0 hpos] at h1
        exact absurd h1 (by decide)
    obtain ⟨hfx', kw'⟩ := loKeep hpre (by omega) hfx1 hcf' hf' (fun _ h => h) hlv
      fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd
    have hblk : Blk m.dmem st'.data.dmem (reg st'.data .rax) (32768 * (argsOf m).items) := by
      refine ⟨h0, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => ?_, hadd.1⟩
      cases hq : m.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 i) with
      | none => rfl
      | some x =>
        have := hk1 _ (by rw [hq]; rfl)
        rw [hF.2.1 i hi] at this
        exact absurd this (by decide)
    have hmf' : MFix m st'.data.dmem :=
      hmf1.keep hf' hsv.2.1 (fun q hq => hadd.2 q fun e => by
          rw [e, ← BitVec.add_zero (reg st'.data .rax), hF.2.1 0 hpos] at hq; exact absurd hq (by decide))
        (fun o ho j hj hx => lo_fw hpre (by omega) hk1 (by unfold mfO at ho; omega) j hj hx)
        (fun i hi hx => lo_blk hpre (by omega) hmf1.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi hx)
        fun h0' i hi hx => lo_blk hpre (by omega) (hmf1.rbk h0') (by omega) i hi hx
    have fwE : ∀ o, o + 8 ≤ 1152 → fw m st'.data.dmem o = word st1.data.dmem (B0 m + BitVec.ofNat 64 (o + 16)) :=
      fun o ho => by rw [kw' o ho, fwB]
    have hrdi : byteOf (d2.regs.get64 .rdi) 0 = (m.dmem.get? (rspOf m + BitVec.ofNat 64 16)).getD 0 := by
      rw [hkp2 .rdi (by simp)]; exact hD.dil
    refine ⟨hpc', hfx', hmf', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hblk, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kw' 200 (by omega), kw1 200 (by omega) (by omega) (by omega) (by omega) (by omega), kw2 200 (by omega),
        show fw m d0.dmem 200 = reg m .rcx from hD.nl, ← hrw, ofNat_toNat64]
    · rw [fwE 296 (by omega), hW 312 (by omega), m312]; exact rax2
    · rw [fwE 328 (by omega), hW 344 (by omega), m344]
      show (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (d2.regs.get64 .rdi) (d2.regs.get64 .rdi))
        (BitVec.ofNat 64 0) = true then d2.regs.get64 .rsi else BitVec.ofNat 64 1) = _
      rw [eq8_self, hrdi, rsi2]
      have key : ∀ (b : UInt8) (r : Nat), (if decide (b = 0) = true then BitVec.ofNat 64 r else BitVec.ofNat 64 1) =
          BitVec.ofNat 64 (if (b != 0) = true then 1 else r) := fun b r => by
        by_cases h : b = 0 <;> simp [h]
      exact key _ _
    · rw [fwE 336 (by omega), hW 352 (by omega), m352]; exact (eval_ptr (sz := 1168) rfl 216).trans (G_off m 200).symm
    · rw [fwE 344 (by omega), hW 360 (by omega), m360]; exact (eval_ptr (sz := 1168) rfl 856).trans (G_off m 840).symm
    · rw [fwE 352 (by omega), hW 368 (by omega), m368]
      show E.load 0 72 8 = _
      have he : (56, msgP m) ∈ etbl m := by unfold etbl; simp
      rw [load_eq rfl hBm2 (by omega), show (72 : Nat) = 56 + 16 from rfl, ← G_off]
      exact hfx2.ew _ he
    · rw [fwE 360 (by omega), hW 376 (by omega), m376]; exact r82
    · rw [fwE 368 (by omega), hW 384 (by omega), m384]; exact (eval_ptr (sz := 1168) rfl 312).trans (G_off m 296).symm
    · rw [fwE 376 (by omega), hW 392 (by omega), m392]; exact (eval_ptr (sz := 1168) rfl 344).trans (G_off m 328).symm
    · rw [fwE 840 (by omega), hW 856 (by omega), m856]; exact (eval_ptr (sz := 1168) rfl 23).trans (G_off m 7).symm
    · rw [fwE 848 (by omega), hW 864 (by omega), m864]; exact (eval_ptr (sz := 1168) rfl 216).trans (G_off m 200).symm
    · rw [fwE 856 (by omega), hW 872 (by omega), m872]; exact (eval_ptr (sz := 1168) rfl 312).trans (G_off m 296).symm
    · have h7 : st'.data.dmem.get? (G m + BitVec.ofNat 64 7) = st1.data.dmem.get? (G m + BitVec.ofNat 64 7) := by
        have := lo_fw hpre (by omega) hk1 (o := 0) (by omega) 7 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
        exact hf' _ this
      rw [h7, hb1, hb2]; exact hD.lm
    · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
    · rw [kw' 176 (by omega)]
      have hl := hmf1.lb
      exact fresh_apart hl.map hl.nw hF.2.1 (by have := Nat.two_pow_pos (argsOf m).ld; omega) hpos
    · intro h0'
      rw [kw' 112 (by omega)] at h0'
      rw [kw' 120 (by omega), kw' 112 (by omega)]
      have hr := hmf1.rbk h0'
      exact fresh_apart hr.map hr.nw hF.2.1 (by omega) hpos
    · rw [hcs .rbx rfl, reg_of hm1 rbx4]; exact hcw
    · rw [hcs .rbp rfl, reg_of hm1 rbp4]; exact hit
    · rw [hcs .r14 rfl, reg_of hm1 r144]; rfl

end

end

end X86.Pilot.WhirCommit
