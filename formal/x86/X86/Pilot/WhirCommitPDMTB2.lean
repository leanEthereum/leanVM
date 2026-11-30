module

public import X86.Pilot.WhirCommitPDMTB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a turn's dispatch

`tB` (`TBOk`): from `F549`, `w549` and `dispatch` of `New_call_24` over the level's chunks, to `D564`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMTWalks
open X86.Pilot.DispatchKit X86.Pilot.HashManyCall
open X86.End (stackWin)
open X86.Pilot.KeccakF (tbl rcL)
open X86.Pilot.NC24Walks (zL)
open X86.Pilot.WhirCommitWalks (t24L)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- Bytes data memory at the entry, apart from the window and the registry, are outside `Xf`. -/
theorem notXf_of {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {a : BitVec 64} {N : Nat}
    (hm : Mapped m.dmem a N) (hW : Apart a N (W SX m) (SX + 1152)) (hG : Apart a N base size) (hn : NoWrap a N) :
    ∀ i < N, ¬Xf SX m (a + BitVec.ofNat 64 i) := by
  have g := geo hpre hSX
  intro i hi hx
  have hnw := hn
  unfold NoWrap at hnw
  unfold Apart at hW hG
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx
  · rw [inW hpre (by omega), e] at hx; omega
  · rw [inRange_iff g.b0, e] at hx; omega
  · have := hm i hi
    rw [hx] at this
    exact absurd this (by decide)

omit [XHost] [AllocModel] in
theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

/-- **A turn's dispatch.** -/
theorem tB {SX k D : Nat} (hp : Placed code k) (hd : DispatchSpec D)
    (h24 : Spec (Labels.label t24L) NC24.R.PreR NC24.Post) (hz : (Labels.label t24L).toBitVec.toNat < 2 ^ 32)
    (hzL : (tbl zL).toNat < 2 ^ 32) (hSX : 296 ≤ SX) (hD : D + 3120 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {n : Nat} {st : MachineState} (hF : F549 SX k m n st) : Eventually stepX (D564 SX k m n) st := by
  have g := geo hpre (by omega)
  have hPar := hF.par
  have hL := hPar.lv
  have hrg := hF.rg
  have hk := hL.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hrg.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have hn1 := hL.n1
  have hnl := hPar.nld
  have hpw : 2 ^ ((argsOf m).ld - (n - 1)) = 2 * 2 ^ ((argsOf m).ld - n) := pow_pred hn1 hnl
  have hhl : 2 ^ ((argsOf m).ld - n) ≤ 2 ^ (argsOf m).ld := Nat.pow_le_pow_right (by decide) (by omega)
  have hh57 : 2 ^ ((argsOf m).ld - n) < 2 ^ 57 := by
    have h1 : 2 ^ (argsOf m).ld ≤ (argsOf m).rw * 2 ^ (argsOf m).ld := Nat.le_mul_of_pos_left _ hpre.rw0
    have := cn.cb
    have := cn.cl
    omega
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 564)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by rw [hrg.r12, G_off]
  have hr13 : st.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by rw [hrg.r13, G_off]
  have hm : Match E Z549 st.data := by match_with using [Z549] [hr12, hr13, hrsp] [hz0]
  have fwE : ∀ o, o + 8 ≤ 1152 → E.load 0 (o + 16) 8 = fw m st.data.dmem o := fun o ho =>
    (load_eq rfl hBm (by omega)).trans (fwB m _ o).symm
  ok_split w549_ok with k0 dx0 si0 di0 sp0 r120 r130 ret0 m352 m360 m368 m376 ww0 rg0
  wc_open hp w549 hwf hF.pc hm [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl rfl
  have hcf1 := cf_walk0 hL.fx.cf hm1 hwf ww0 rfl rfl rfl
  have hlv1 := lim_live hpre (by omega) (lim := [(0, 8, 16), (0, 352, 392)]) rfl hf1
  have hX1 : ∀ q, (∃ p ∈ [(0, 8, 16), (0, 352, 392)], (B0 m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (B0 m).toNat + p.2.2) → Xf SX m q ∧ NotLv SX m n st.data.dmem q ∧ NotPar m q := fun q hq => by
    obtain ⟨h1, h2⟩ := lim_notLv hpre (by omega) hL (lim := [(0, 8, 16), (0, 352, 392)]) rfl hq
    refine ⟨h1, h2, fun o ho hx => ?_⟩
    obtain ⟨p, hp', a1, a2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' ho
    rcases hp' with rfl | rfl <;> rcases ho with rfl | rfl | rfl <;> (dsimp only at a1 a2; omega)
  have hP1 : Par SX m n st1.data := hPar.keep hpre (by omega) hcf1 hf1 hk1 (fun q _ => hlv1 q) hX1
    (rgOf hlv1 hk1)
  have hL1 := hP1.lv
  have fK1 := fwK hBn hf1 fun q hq => (hX1 q hq).2.1.fws
  have f24 : fw m st1.data.dmem 24 = fw m st.data.dmem 24 := fK1 24 (by simp [lvW])
  have f120 : fw m st1.data.dmem 120 = fw m st.data.dmem 120 := fw_lim hBn hf1 (by omega) rfl
  have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym w549.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp0).trans (eval_ptr (sz := 1168) rfl 8)
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have aB : ∀ o j : Nat, B0 m + BitVec.ofNat 64 o + BitVec.ofNat 64 j = B0 m + BitVec.ofNat 64 (o + j) :=
    fun o j => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- the closure
  have hdt : dataOf st1.data = B0 m + BitVec.ofNat 64 352 := by
    unfold dataOf; rw [reg, reg_of hm1 dx0]; exact eval_ptr (sz := 1168) rfl 352
  have hhd : MFam.hdA st1.data = fw m st1.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1)) := by
    unfold MFam.hdA; rw [hdt, hW 352 (by omega), m352, f24, ← hrg.rbx]; rfl
  have hpp : MFam.ppA st1.data = fw m st1.data.dmem 120 := by
    unfold MFam.ppA; rw [hdt, aB, hW 360 (by omega), m360, f120]; exact fwE 120 (by omega)
  have hpl : MFam.plA st1.data = 2 ^ ((argsOf m).ld - n) := by
    unfold MFam.plA; rw [hdt, aB, hW 376 (by omega), m376]
    show (E.load 0 (128 + 16) 8).toNat = _
    rw [fwE 128 (by omega), hPar.w128, tnl (by omega)]
  have hlv' := hL1.lv (n - 1) (by omega)
  have aL : ∀ j : Nat, fw m st1.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1)) + BitVec.ofNat 64 j =
      fw m st1.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1) + j) := fun j => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcp : MFam.cpA st1.data = lvP st1.data.dmem (fw m st1.data.dmem 24) (n - 1) := by
    unfold MFam.cpA lvP; rw [hhd, aL]
  have hcl : MFam.clA st1.data = 2 * 2 ^ ((argsOf m).ld - n) := by
    unfold MFam.clA; rw [hhd, aL, hlv'.len, hpw, tnl (by omega)]
  have hlb := hL1.lb
  have lnw := hlb.nw
  unfold NoWrap at lnw
  have hcap := hL1.cap
  have hpb := hP1.pb
  have hpos : 0 < 32 * 2 ^ ((argsOf m).ld - n) := by have := Nat.two_pow_pos ((argsOf m).ld - n); omega
  have ho := blk_out hpre hpb hpos
  have pnw := hpb.nw
  unfold NoWrap at pnw
  have hfr : ∀ (a : BitVec 64) (N : Nat), Mapped m.dmem a N → NoWrap a N → 0 < N →
      Apart a N (fw m st1.data.dmem 120) (32 * 2 ^ ((argsOf m).ld - n)) := fun a N hma hna hN =>
    Or.symm (fresh_apart hma hna hpb.fresh hN hpos)
  have zM : Mapped m.dmem (tbl zL) 200 := by
    have := mapped_of_bytes hpre.zAt; rwa [List.length_replicate] at this
  have ht := hpre.tabs
  have rcM : Mapped m.dmem (tbl rcL) 192 := by have := mapped_of_bytes ht.rcAt; rwa [rc_len] at this
  have m0M : Mapped m.dmem (tbl X86.Pilot.PermuteAvx2.m0L) 32 := by
    have := mapped_of_bytes ht.m0At; rwa [m0_len] at this
  have m1M : Mapped m.dmem (tbl X86.Pilot.PermuteAvx2.m1L) 32 := by
    have := mapped_of_bytes ht.m1At; rwa [m1_len] at this
  have eM : Mapped m.dmem (tbl X86.Pilot.HashMany.endL) 8 := by have := mapped_of_bytes ht.eAt; rwa [e_len] at this
  have hfx1 := hL1.fx
  have f352 := frame_part (frame_ok hpre (by omega) hfx1.cf.kept).1 hBn (Kept.refl _) (o := 352) (n := 32)
    (by omega) (by omega)
  have e352 : (B0 m + BitVec.ofNat 64 352).toNat = (B0 m).toNat + 352 := frame_nat hBn (by decide)
  have eHd : (fw m st1.data.dmem 24 + BitVec.ofNat 64 (24 * (n - 1))).toNat =
      (fw m st1.data.dmem 24).toNat + 24 * (n - 1) := toNat_add_ofNat _ _ (by omega)
  have hnch : nOf st1.data = (2 ^ ((argsOf m).ld - n) + 1023) / 1024 := by
    unfold nOf; rw [reg, reg_of hm1 di0, nch_eval E (x := 2 ^ ((argsOf m).ld - n)) ?_ (by omega), tnl (by omega)]
    show E.load 0 (128 + 16) 8 = _
    rw [fwE 128 (by omega), hPar.w128]
  have hA : MFam.At st1.data := by
    refine ⟨by rw [hdt]; exact f352.1, by rw [hdt]; exact f352.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.zNw,
      hzL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdt, aB, hW 368 (by omega), m368]; rfl
    · rw [hhd]; exact hlb.map.shift (by omega)
    · rw [hhd]; unfold NoWrap; rw [eHd]; omega
    · rw [hcp, hcl, ← hpw]; exact hlv'.blk.map
    · rw [hcp, hcl, ← hpw]; exact hlv'.blk.nw
    · rw [hcp, hcl, ← hpw]; exact hL1.lt (n - 1) (by omega)
    · rw [hpp, hpl]; exact hpb.map
    · rw [hpp, hpl]; exact hpb.nw
    · rw [hpl]; omega
    · exact BytesAt.keep hpre.zAt hfx1.fr fun i hi => notXf_of hpre (by omega) zM hpre.zW hpre.zG hpre.zNw i
        (by rw [List.length_replicate] at hi; exact hi)
    · exact ht.keep hfx1.fr (notXf_of hpre (by omega) rcM hpre.tW.rc hpre.tG.rc ht.rcNw)
        (notXf_of hpre (by omega) m0M hpre.tW.m0 hpre.tG.m0 ht.m0Nw)
        (notXf_of hpre (by omega) m1M hpre.tW.m1 hpre.tG.m1 ht.m1Nw)
        (notXf_of hpre (by omega) eM hpre.tW.e hpre.tG.e ht.eNw)
    · rw [hdt, hpp, hpl]; unfold Apart; rw [e352]; omega_only [ho, g.hB, g.hW, g.sp, hSX]
    · rw [hhd, hpp, hpl]
      have := hP1.pL
      unfold Apart at this ⊢
      rw [eHd]
      omega
    · rw [hcp, hcl, hpp, hpl, ← hpw]; exact hP1.pP (n - 1) (by omega)
    · rw [hpp, hpl]; exact hfr _ _ zM hpre.zNw (by decide)
    · rw [hpp, hpl]
      exact ⟨hfr _ _ rcM ht.rcNw (by decide), hfr _ _ m0M ht.m0Nw (by decide), hfr _ _ m1M ht.m1Nw (by decide),
        hfr _ _ eM ht.eNw (by decide)⟩
    · rw [hnch, hpl]
    · rw [hpl, hcl]; exact Nat.le_refl _
  have hcall : callOf st1.data = Labels.label t24L := by
    unfold callOf
    rw [reg, reg_of hm1 si0]
    have e : (Sym.un .trunc .W32 (.label t24L)).eval E = (Labels.label t24L).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label t24L).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e]
    rfl
  have hwin : (stackWin (D + 3104) st1.data).toNat = (B0 m).toNat + 8 - (D + 3104) := by
    unfold stackWin; rw [hs1, toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hD]), e8]
  have hst : StackOk st1.data (D + 3104) := by
    refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hD], by rw [hs1, e8]; omega_only [g.hB, g.w0, g.hW, g.sp], ?_⟩
    exact (part_ok hpre.wMap hpre.wNw hfx1.cf.kept (b := stackWin (D + 3104) st1.data) (n := D + 3104 + 8)
      (by omega_only [hwin, g.hB, g.hW, g.sp, hD]) (by omega_only [hwin, g.hB, g.hW, g.sp, hD])).1
  have winN : ∀ q, InRange (stackWin (D + 3104) st1.data) (D + 3104 + 8) q →
      (B0 m).toNat + 8 - (D + 3104) ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16 := fun q hq => by
    rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hq
    omega_only [hq, g.hB, g.sp, hD]
  have hpP : MFam.ppA st1.data = fw m st1.data.dmem 120 := hpp
  have outP : ∀ q, MFam.outR st1.data 0 (nOf st1.data) q →
      (fw m st1.data.dmem 120).toNat ≤ q.toNat ∧ q.toNat < (fw m st1.data.dmem 120).toNat + 32 * 2 ^ ((argsOf m).ld -
        n) :=
    fun q hq => by
      have := MFam.out_nat hA hq
      rw [hpP, hpl] at this
      omega
  have notW : ∀ (a : BitVec 64) (N : Nat), Apart a N (W SX m) (SX + 1152) → NoWrap a N →
      ∀ q, InRange a N q → (B0 m).toNat + 8 - (D + 3104) ≤ q.toNat → q.toNat < (B0 m).toNat + 16 → False :=
    fun a N hap han q hq h1 h2 => by
      unfold Apart at hap
      unfold NoWrap at han
      rw [inRange_iff han] at hq
      omega_only [hap, hq, h1, h2, g.hB, g.hW, g.sp, hD]
  have outBlk : ∀ (a : BitVec 64) (N : Nat), Blk m.dmem st1.data.dmem a N → 0 < N →
      ∀ q, InRange a N q → (B0 m).toNat + 8 - (D + 3104) ≤ q.toNat → q.toNat < (B0 m).toNat + 16 → False :=
    fun a N hb hN q hq h1 h2 => by
      have hob := blk_out hpre hb hN
      have hnw := hb.nw
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hq
      omega_only [hob, hq, h1, h2, g.hB, g.hW, g.sp, hD]
  have hPre : DispatchKit.Pre D MFam.fam st1.data := by
    refine MFam.preF hA hst ?_ (hfx1.cf.df.trans hpre.df) (fun q hq hx => ?_) (MFam.tasks h24 hcall hA)
    · rw [hs1, e8]; omega_only [hz0]
    · have hq' := winN q hq
      rcases hx with (hx | hx | hx | hx | hx | hx | hx | hx) | ⟨-, hx⟩
      · rw [hdt, inRange_iff f352.2, e352] at hx; omega
      · rw [hhd] at hx
        exact outBlk _ _ hlb (by omega) q (by
          rw [inRange_iff (by rw [eHd]; omega), eHd] at hx
          rw [inRange_iff lnw]; omega) hq'.1 hq'.2
      · rw [hcp, hcl, ← hpw] at hx
        exact outBlk _ _ hlv'.blk (by have := Nat.two_pow_pos ((argsOf m).ld - (n - 1)); omega) q hx hq'.1 hq'.2
      · exact notW _ _ hpre.zW hpre.zNw q hx hq'.1 hq'.2
      · exact notW _ _ hpre.tW.rc ht.rcNw q hx hq'.1 hq'.2
      · exact notW _ _ hpre.tW.m0 ht.m0Nw q hx hq'.1 hq'.2
      · exact notW _ _ hpre.tW.m1 ht.m1Nw q hx hq'.1 hq'.2
      · exact notW _ _ hpre.tW.e ht.eNw q hx hq'.1 hq'.2
      · have := outP q hx
        omega_only [this, ho, hq', g.hB, g.hW, g.sp, hD, hSX]
  have hXd : ∀ q, (MFam.fam.out st1.data 0 (nOf st1.data) q ∨ Win D MFam.fam st1.data q) →
      HiW SX m (fw m st1.data.dmem 120) (32 * 2 ^ ((argsOf m).ld - n)) q := fun q hx => by
    rcases hx with ⟨-, hx⟩ | hx
    · left; rw [inRange_iff pnw]; exact outP q hx
    · change InRange (stackWin (D + 3104) st1.data) (D + 3104) q at hx
      rw [inRange_iff (by omega_only [hwin, g.hB, g.w0, g.hW, g.sp, hD]), hwin] at hx
      exact .inr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hD], by omega_only [hx, g.hB, g.hG, g.sp, hSX, hD]⟩
  refine dispatch_step hd MFam.fam hfx1.cf hpc1 hPre (fun w hw j hj hx => ?_)
    fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
  · have hol : w.1 + 8 ≤ 1152 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hi_fw hpre (by omega) hpb hol j hj (hXd _ hx)
  obtain ⟨hjn, hf', hsv'⟩ := hq
  have hf'' := hf'.mono hXd
  have hlv2 : ∀ q, live st'.data.dmem q = live st1.data.dmem q := MallocKit.live_eq hf'' fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rcases hx with hx | hx
    · have hr := hpb.rg
      unfold Apart at hr
      rw [inRange_iff pnw, e] at hx
      omega
    · rw [e] at hx
      omega_only [hx, hi, g.w0, g.wG, g.hG, g.hW, g.sp]
  have hX2 := fun q hq => hiw_ok hpre (by omega) hP1 (q := q) hq
  have hP2 : Par SX m n st'.data := hP1.keep hpre (by omega) hcf' hf'' hsv'.2.1 (fun q _ => hlv2 q) hX2
    (rgOf hlv2 hsv'.2.1)
  have fK2 := fwK hBn hf'' fun q hq => (hX2 q hq).2.1.fws
  have f120' : fw m st'.data.dmem 120 = fw m st1.data.dmem 120 := by
    have hol : 120 + 8 ≤ 1152 := by omega
    exact hf''.word fun j hj hx => (hX2 _ hx).2.2 120 (by simp) (by rw [frame_word_nat hBn hol hj]; omega)
  have hnodes : Nodes m n st'.data.dmem := by
    intro u hu j hj
    rw [f120', ← hpp, MFam.parents hA hjn u (by rw [hpl]; exact hu) j hj]
    unfold MFam.parW
    rw [node_fin (argsOf m) (n - 1) u hA.zAt (hA.cMap.shift (by rw [hcl]; omega)) fun t ht j hj => ?_]
    · rw [show n - 1 + 1 = n by omega]; rfl
    · rw [hcp, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * u + (32 * t + 8 * j) = 32 * (2 * u + t) + 8 * j by
        omega]
      exact hlv'.nodes (2 * u + t) (by rw [hpw]; omega) j hj
  have hkr : ∀ r, r ∈ [Reg64.rbx, .rbp, .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 k0 hr
  have hfw : fw m st'.data.dmem 24 = fw m st.data.dmem 24 := (fK2 24 (by simp [lvW])).trans f24
  refine ⟨hpc', hP2, hnodes, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · rw [hcs .rbx rfl, hkr .rbx (by simp), hrg.rbx, hfw]
  · rw [hcs .r14 rfl, hkr .r14 (by simp), hrg.r14]
  · rw [hcs .rbp rfl, hkr .rbp (by simp), hrg.rbp]
  · rw [hcs .r12 rfl, reg_of hm1 r120]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
  · rw [hcs .r13 rfl, reg_of hm1 r130]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
  · rw [hcs .r15 rfl, hkr .r15 (by simp), hrg.r15, hfw]

end

end

end X86.Pilot.WhirCommit
