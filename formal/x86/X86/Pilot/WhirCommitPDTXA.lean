module

public import X86.Pilot.WhirCommitPDTXDefs
public import X86.Pilot.WhirCommitPDTXWalks
public import X86.Pilot.WhirCommitPDTA2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the blocks' count

`XNum`: the blocks' numbers (`split ≤ log_d`, `len = slab nbk`). `nb_tab`: `(-2^58 - 2^bR) & 2^log_d = 2^log_d`.
`xq_alloc`: `__rust_alloc(n, 8)` from a cut keeping `TQ0`. `xA` (`XAOk`): from `L421`, `x421` (a zero `slab`
refuted) and the division `len / slab`, to `Y435`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- The blocks' numbers. -/
structure XNum (a : Args) : Prop where
  sp : a.split ≤ a.ld
  ld : a.ld ≤ 56
  sl0 : 0 < a.slab
  cl : a.slab * a.nbk = a.cwLen
  cs : a.cwLen / a.slab = a.nbk
  nb1 : 1 ≤ a.nbk
  cw57 : a.cwLen < 2 ^ 57
  nbl : a.nbk ≤ a.cwLen
  slc : a.slab ≤ a.cwLen

theorem nb_tab : ∀ ld < 57, ∀ R ≤ ld, BinOp.apply .and .W64 (BinOp.apply .sub .W64
    (BitVec.ofNat 64 18158513697557839872) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 R)))
    (BitVec.ofNat 64 (2 ^ ld)) = BitVec.ofNat 64 (2 ^ ld) := by
  decide +kernel

section
variable [XHost] [AllocModel]

theorem xnum {SX : Nat} {m : MachineData} (hpre : Pre SX m) : XNum (argsOf m) := by
  have cn := cwN hpre
  have hl := hpre.lirl
  have hrw := hpre.rw0
  have hsp : (argsOf m).split ≤ (argsOf m).ld := by unfold Args.split; split <;> omega
  have hsl0 : 0 < (argsOf m).slab := by unfold Args.slab; exact Nat.mul_pos hrw (Nat.two_pow_pos _)
  have hcl : (argsOf m).slab * (argsOf m).nbk = (argsOf m).cwLen := by
    unfold Args.slab Args.nbk
    rw [cn.cl, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have hnb1 : 1 ≤ (argsOf m).nbk := Nat.one_le_two_pow
  have hcb := cn.cb
  have h1 : (argsOf m).nbk ≤ (argsOf m).slab * (argsOf m).nbk := Nat.le_mul_of_pos_left _ hsl0
  have h2 : (argsOf m).slab ≤ (argsOf m).slab * (argsOf m).nbk := Nat.le_mul_of_pos_right _ hnb1
  exact ⟨hsp, cn.ld, hsl0, hcl, by rw [← hcl, Nat.mul_div_cancel_left _ hsl0], hnb1, by omega, by omega, by omega⟩

/-- **`__rust_alloc(n, 8)`** from a cut keeping `TQ0`. -/
theorem xq_alloc {SX k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {p : BitVec 64} {n : Nat} (hpre : Pre SX m) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hq : TQ0 SX m p st.data)
    (hpc : Stop.Ok env k st (.call raL i)) (hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 8)
    (hal : st.data.regs.get64 .rsi = BitVec.ofNat 64 8) (hsz : (st.data.regs.get64 .rdi).toNat = n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m → TQ0 SX m p st'.data →
      Blk m.dmem st'.data.dmem (st'.data.regs.get64 .rax) n →
      (∀ a N, Mapped st.data.dmem a N → NoWrap a N → 0 < N → Apart (st'.data.regs.get64 .rax) n a N) →
      SameOutside st.data.dmem st'.data.dmem (LoW SX m st.data.dmem) → Kept st.data.dmem st'.data.dmem →
      (∀ x, (st.data.dmem.get? x).isSome → live st'.data.dmem x = live st.data.dmem x) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (RegInv st.data.dmem → RegInv st'.data.dmem) → Eventually stepX R st') :
    Eventually stepX R st := by
  have g := geo hpre (by omega)
  have hk1 := hq.fx.cf.kept
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) hk1
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32)).toNat = (B0 m).toNat + 8 - (stack + 32) := by
    rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
  have eWA : RustAlloc.W st.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32) := by
    unfold RustAlloc.W; rw [hrsp]
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32))
    (n := stack + 40) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
  have hP : RustAlloc.Pre st.data := by
    refine ⟨?_, by rw [hrsp, e8]; omega_only [g.hB, g.sp, hS], by rw [eWA]; exact wM, by rw [eWA]; exact wN, ?_,
      hq.fx.cf.df.trans hpre.df⟩
    · unfold RustAlloc.alignOf; rw [reg, hal]
      exact (by decide : (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2)
    · rw [eWA]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
  have hXq : ∀ d' : MachineData, RustAlloc.Post st.data d' → reg d' .rax ≠ 0 →
      SameOutside st.data.dmem d'.dmem (LoW SX m st.data.dmem) := by
    intro d' hq' h0
    obtain ⟨-, hok, -⟩ := hq'
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine hfr.mono fun q hq'' => ?_
    rcases hq'' with hq'' | hq'' | hq''
    · left
      cases hs : st.data.dmem.get? q with
      | none => rfl
      | some x => exact absurd hq'' (RustAlloc.not_fresh hF (by rw [hs]; rfl))
    · exact .inr (.inl hq'')
    · rw [eWA, inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq''
      exact .inr (.inr ⟨by omega_only [hq'', g.hB, g.hW, g.sp, hS], by omega_only [hq'', g.hB, g.hG, g.sp, hS]⟩)
  refine CallFrame.step hq.fx.cf hpc hra hP (X := LoW SX m st.data.dmem)
    (fun d' hq' => ⟨hXq d' hq'.1 hq'.2, hq'.1.2.2⟩) (lo_ws hpre (by omega) hk1 fun _ h => h)
    fun st' hpc' hsp' hq' hcf' hcs => ?_
  have hf' := hXq _ hq'.1 hq'.2
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq'
  obtain ⟨hF, -, hadd, -⟩ := hok h0
  have hsz' : RustAlloc.sizeOf st.data = n := hsz
  rw [hsz'] at hF hadd
  have hlv : ∀ x, (st.data.dmem.get? x).isSome → live st'.data.dmem x = live st.data.dmem x := fun x hx =>
    hadd.2 x fun e => by
      rw [e, ← BitVec.add_zero (reg st'.data .rax), hF.2.1 0 hn] at hx
      exact absurd hx (by decide)
  have hq2 := hq.keep hpre (by omega) hcf' hf' hsv.2.1 hlv
    (fun x hx => notTQ_lo hpre (by omega) hk1 hq.mf (by decide) hx)
    fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd
  refine cont st' hpc' ?_ hq2 ?_ (fun a N hm hnw hN => fresh_apart hm hnw hF.2.1 hN hn) hf' hsv.2.1 hlv hcs
    (fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd)
  · rw [hsp', hrsp, G_B0, BitVec.add_assoc]; rfl
  · refine ⟨h0, hF.1, hF.2.2.1, hF.2.2.2, fun j hj => ?_, hadd.1⟩
    cases hm' : m.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 j) with
    | none => rfl
    | some x =>
      have := hk1 _ (by rw [hm']; rfl)
      rw [hF.2.1 j hj] at this
      exact absurd this (by decide)

/-- **The blocks' count and `len / slab`**: `x421` and the division. -/
theorem xA {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : XAOk SX k := by
  intro m hpre st hL
  have g := geo hpre (by omega)
  have hq := hL.qf
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hq.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have xn := xnum hpre
  have hsl0 := xn.sl0
  have hcw := xn.cw57
  have hslc := xn.slc
  have hnbl := xn.nbl
  have hld := xn.ld
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  have r8E : E.regs .r8 = BitVec.ofNat 64 (argsOf m).slab := hL.r8
  have rdiE : E.regs .rdi = BitVec.ofNat 64 (argsOf m).bR := hL.rdi
  ok_split x421_ok with k1 rax1 rcx1 rdx1 rsi1 rsp1 r141 m56 m112 ww1 rg1
  wc_open hp x421 hwf hL.pc hm [] as st1 hm1 hc1 hpc1
  · -- `slab == 0`: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r8) (.reg .r8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, r8E,
      beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the division
    obtain ⟨d1, p1⟩ := st1
    have hp1 : p1 = Host.addrOf (k + 434) := hpc1
    subst hp1
    have hdp : (divD .W64 .r8 :: b60.drop 9).IsInfixAt Host.prog (k + 434) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .r8 :: b60.drop 9).IsInfixAt b60 8 from
        ⟨[], by rfl⟩) b60_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
    have hm1' : Match E x421.S1 d1 := hm1
    have hdx : (d1.regs.get (.low .rdx .W64)).toNat = 0 := by
      rw [get_low, low_W64, reg_of hm1' rdx1]; rfl
    have hr8 : (d1.regs.get (.low .r8 .W64)).toNat ≠ 0 := by
      rw [get_low, low_W64, reg_all hm1' k1 (by simp), r8E, tnl (by omega)]
      omega
    refine Eventually.bind (div_ok rfl hdp hwf hm1' sd434_eq hdx hr8) fun ⟨d2, p2⟩ ⟨hm2, hpc2⟩ => .done _ ?_
    ok_split sd434_ok with skp sax scx ssi ssp sr14 sm56 sm112 sww srg
    obtain ⟨hq2, hf2⟩ := TQ0.walk hpre (by omega) ⟨hq.fx, hq.mf, hq.nl, hq.cb⟩ hm2 hwf sww rfl rfl rfl rfl
    have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 56 ∨ 64 ≤ o + 16) → (o + 24 ≤ 112 ∨ 120 ≤ o + 16) →
        fw m d2.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 h3 => fw_lim hBn hf2 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]; omega)
    have hW : ∀ o, o + 8 ≤ 1168 → word d2.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym SD434.mem 0 o 8).eval E := fun o ho => hm2.word hwf (r := 0) (sz := 1168) (by rw [srg]; rfl) rfl ho
    have hbk := blkKeep hpre (by omega) hf2 (by decide) hq.cb.db (by have := cn.c0; have := cn.it; omega)
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] →
        d2.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm2 skp hr
    have l200 : E.load 0 200 8 = BitVec.ofNat 64 (2 ^ (argsOf m).ld) :=
      (load_eq rfl hBm (by omega)).trans ((fwB m _ 184).symm.trans hq.mf.ln)
    have e40 : fw m d2.dmem 40 = word d2.dmem (B0 m + BitVec.ofNat 64 56) := fwB m _ 40
    have e96 : fw m d2.dmem 96 = word d2.dmem (B0 m + BitVec.ofNat 64 112) := fwB m _ 96
    refine ⟨hpc2, ⟨hq2, ?_, ?_, ?_, ?_, fun w hw => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kw 304 (by omega) (by omega) (by omega)]; exact hL.n304
    · rw [kw 208 (by omega) (by omega) (by omega)]; exact hL.n208
    · rw [e40, hW 56 (by omega), sm56]; rfl
    · rw [e96, hW 112 (by omega), sm112]; exact hq.r12
    · rw [← hL.cw w hw]
      exact word_congr fun i hi => by
        rw [← add_ofNat_add]
        have := cn.it
        exact hbk (8 * w + i) (by omega)
    · exact (reg_of hm2 ssp).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [reg_of hm2 sax]
      show BinOp.apply .udiv .W64 (E.regs .rbp) (E.regs .r8) = _
      rw [show E.regs .rbp = _ from hL.rbp, r8E, ← xn.cs]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv]
      rw [tnl (show (argsOf m).cwLen < 2 ^ 64 by omega), tnl (show (argsOf m).slab < 2 ^ 64 by omega),
        tnl (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (show (argsOf m).cwLen < 2 ^ 64 by omega))]
    · rw [reg_of hm2 scx]
      show BinOp.apply .and .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 18158513697557839872)
        (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (E.regs .rdi))) (E.load 0 200 8) = _
      rw [rdiE, l200, nb_tab _ (by omega) _ (by unfold Args.bR; omega)]
    · rw [reg_of hm2 ssi]; exact hq.r14
    · rw [hkp .rdi (by simp)]; exact hL.rdi
    · rw [hkp .r8 (by simp)]; exact hL.r8
    · rw [reg_of hm2 sr14]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (E.regs .rdi) = _
      have hb : (argsOf m).bR < 64 := by unfold Args.bR; omega
      have hp2 : 2 ^ (argsOf m).bR < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
      rw [rdiE, shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega)]; omega), tnl (by omega),
        Nat.one_mul]
    · rw [hkp .rbp (by simp)]; exact hL.rbp
    · rw [hkp .r13 (by simp), kw 176 (by omega) (by omega) (by omega)]; exact hL.r13

end

end

end X86.Pilot.WhirCommit
