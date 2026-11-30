module

public import X86.Pilot.ExecScalarsSetupS131
public import X86.Pilot.ExecScalarsSetupBKeep
public import X86.Pilot.FromElemUsize
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: `vec![0; n]` (`S142Ok`)

`w131` (its error leaf refuted by RAX zero) calls `from_elem(Fr + 912, 0, n)` with R12 `&Program`, EBP `main_frame`,
R13 zero, R15 `Fr + 912`. `FromElemUsize`'s contract gives `next`: `Vec { cap n, ptr, len n }`, zero words in a fresh
block; `bkeep` the `Mem` and the `GPow`, `own_add` the block.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall X86.Pilot.ZeroedKit

@[expose] public section

variable [AllocModel]

/-- **`from_elem`'s stack** at a call from `F8`. -/
theorem zstk {m : MachineData} (hs : Stk (1736 + cStk) m) (hal : (rspOf m).toNat % 16 = 8) {d1 : MachineData}
    (hk : Kept m.dmem d1.dmem) (hdf : d1.df = m.df) (hr : rspOf d1 = F8 m) : ZStk 48 d1 := by
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have eW : (WZ 48 d1).toNat = (F8 m).toNat - (stack + 80) := by
    unfold WZ; rw [hr, toNat_below (by omega_only [e1, hsp, hc])]
  have eZ : (ZZ 48 d1).toNat = (F8 m).toNat - 120 := by
    unfold ZZ; rw [hr, toNat_below (by omega_only [e1, hsp, hc])]
  obtain ⟨w1, w2, w3⟩ := win_part hs (a := WZ 48 d1) (n := stack + 40 + 48) (by rw [eW]; omega_only [e1, e3, hsp, hc])
    (by rw [eW]; omega_only [e1, hsp, hc])
  obtain ⟨z1, z2, z3⟩ := win_part hs (a := ZZ 48 d1) (n := 48) (by rw [eZ]; omega_only [e1, e3, hsp, hc])
    (by rw [eZ]; omega_only [e1, hsp, hc])
  exact ⟨by rw [hr]; omega_only [e1, hsp, hc], by rw [hr]; omega_only [e1, hsp, hc], call_al hs hal hr,
    w1.of_kept hk, w2, w3, z1.of_kept hk, z2, z3, hdf.trans hs.df⟩

variable [XHost]

/-- The `Program`'s bytes as the entry has them. -/
theorem prog_byte {m : MachineData} {st : MachineState} {L : List (BitVec 64 × Nat)} (hbp : SetBP m) (sc : SC m st L)
    {i : Nat} (hi : i < 100) :
    st.data.dmem.get? (progP m + BitVec.ofNat 64 i) = m.dmem.get? (progP m + BitVec.ofNat 64 i) :=
  sc.keep _ (not_inRange_of_apart hbp.ep.pW hbp.ep.pNw (win_facts hbp.ep.stk).1 hi)
    (not_inRange_of_apart hbp.pG hbp.ep.pNw base_nw hi) (hbp.ep.pMap _ hi)

/-- `main_frame` as a walk with the `Program` its region 1 loads it. -/
theorem mf_load {m : MachineData} {st : MachineState} {L : List (BitVec 64 × Nat)} (hbp : SetBP m) (sc : SC m st L)
    {R : List (BitVec 64 × Nat)} {v : Nat → BitVec 64} {r : BitVec 64} (hR : R[1]? = some (progP m, 100)) :
    (Env.ofMachine st.data R v r).load 1 96 4 = BitVec.ofNat 64 (mfOf m) := by
  rw [load_eqN (r := 1) hR (hbp.ep.pMap.of_kept sc.cf.kept) (by decide)]
  have e : wordN st.data.dmem (progP m + BitVec.ofNat 64 96) 4 = wordN m.dmem (progP m + BitVec.ofNat 64 96) 4 :=
    wordN_congr fun i hi => by rw [add2]; exact prog_byte hbp sc (by omega)
  rw [e]
  show _ = BitVec.ofNat 64 (wordN m.dmem (at' (progP m) 96) 4).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

omit [XHost] in
/-- Frame word 24 (`&Program`) as a walk from `F8` loads it. -/
theorem p_load {m : MachineData} {st : MachineState} {L : List (BitVec 64 × Nat)} (hs : Stk (1736 + cStk) m)
    (sc : SC m st L) {R : List (BitVec 64 × Nat)} {v : Nat → BitVec 64} {r : BitVec 64}
    (hR : R[0]? = some (F8 m, 1752)) : (Env.ofMachine st.data R v r).load 0 32 8 = progP m := by
  rw [load_eq (r := 0) hR ((f8_ok hs).1.of_kept sc.cf.kept) (by decide)]
  have h := fr_f8 hs 24
  simp only [Nat.reduceAdd] at h
  rw [← h]
  exact sc.w24

/-- **`vec![0; n]`** (`S142Ok`). -/
theorem s142Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k)
    (hfe : Spec (Labels.label "_RINvNtCsaWpKMZoDXGk_5alloc3vec16from_elem_globaljECskJOmfFTGJj7_8verifier")
      FromElemUsize.Pre FromElemUsize.Post) : S142Ok GR k := by
  intro m s0 st hbp c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hnF' := hnF
  unfold NoWrap at hnF'
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hfo : ∀ o, o < 1752 → (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := fun o ho => f8o hs ho
  have hA0 : aA m = F8 m + BitVec.ofNat 64 920 := by
    have h := fr_f8 hs 912
    simp only [Nat.reduceAdd] at h
    exact h
  have eA : (aA m).toNat = (F8 m).toNat + 920 := by rw [hA0, hfo 920 (by decide)]
  have hpW := he.pW
  unfold Apart nWn at hpW
  have hpN := he.pNw
  unfold NoWrap at hpN
  have aFP : Apart (F8 m) 1752 (progP m) 100 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F8 m, 1752), (progP m, 100)] (fun _ => 0) (Host.addrOf (k + 142)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨he.pMap.of_kept hkm, he.pNw⟩, trivial⟩
    (List.pairwise_pair.mpr aFP)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hl32 : E.load 0 32 8 = progP m := p_load hs sc rfl
  have hm : Match E (SP (.load 0 32 8)) st.data := by
    match_with using [SP] [hrsp8] []
  walk_open hp w131 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h1
    rw [show E.regs .rax = reg st.data .rax from rfl, c.rax] at h1
    exact absurd h1 (by decide)
  have f := w131_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := f
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F8 m) 8) :=
    slot_only hs (frR hm1 hwf g2 (r := 0) rfl (by decide))
  have hrdi : reg st1.data .rdi = aA m := by
    rw [reg, reg_of hm1 g3]; exact (eval_ptr (env := E) rfl 920).trans hA0.symm
  have hrsi : reg st1.data .rsi = 0#64 := by rw [reg, reg_of hm1 g4]; rfl
  have hrdx : reg st1.data .rdx = reg m .rcx := by rw [reg, reg_of hm1 g5]; exact c.rs.rbx
  have hns := hbp.ns
  have hnL : (reg m .rcx).toNat = nStreams m := rfl
  have hr12 : reg st1.data .r12 = progP m := by rw [reg, reg_of hm1 g7]; exact hl32
  have hrbp : reg st1.data .rbp = BitVec.ofNat 64 (mfOf m) := by rw [reg, reg_of hm1 g6]; exact mf_load hbp sc rfl
  have hr13 : reg st1.data .r13 = 0#64 := by rw [reg, reg_of hm1 g8]; rfl
  have hr15 : reg st1.data .r15 = aA m := by
    rw [reg, reg_of hm1 g9]; exact (eval_ptr (env := E) rfl 920).trans hA0.symm
  have hkp : ∀ q ∈ [Reg64.rbx, .r14], reg st1.data q = reg st.data q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g10 q hq))
  have hdf1 : st1.data.df = st.data.df := hm1.df
  have hzs := zstk hs hbp.al hkm1 (hdf1.trans sc.cf.df) hr1
  obtain ⟨hWZ, -, hZZ⟩ := hzs.nat
  rw [hr1] at hWZ hZZ
  have hAm : Mapped m.dmem (aA m) 24 := by rw [hA0]; exact hmF.shift (by decide)
  have hAn : NoWrap (aA m) 24 := by unfold NoWrap; rw [eA]; omega_only [hnF']
  have hPre : FromElemUsize.Pre st1.data := by
    refine ⟨hzs, .inl hrsi, ?_, by unfold FromElemUsize.outOf; rw [hrdi]; exact hAm.of_kept hkm1,
      by unfold FromElemUsize.outOf; rw [hrdi]; exact hAn, ?_, ?_, ?_⟩
    · unfold FromElemUsize.nOf; rw [hrdx]; exact hns
    · unfold FromElemUsize.outOf Apart; rw [hrdi, eA, hWZ]; omega_only [e1, hsp, hc]
    · unfold FromElemUsize.outOf Apart; rw [hrdi, eA, hZZ]; omega_only [e1, hsp, hc]
    · unfold FromElemUsize.outOf Apart; rw [hrdi, eA]; omega_only [hWg, e1, e3, hsp, hc, hnF']
  refine call_leaf hpc1 hfe hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hcap, hlen, h0, hn, hso, hsv⟩ := hq
  have hnO : FromElemUsize.nOf st1.data = nStreams m := by unfold FromElemUsize.nOf; rw [hrdx]; rfl
  have hO : FromElemUsize.outOf st1.data = aA m := hrdi
  have hP : FromElemUsize.blk st1.data st2.data = ptrAt st2.data.dmem (aA m) := by
    unfold FromElemUsize.blk; rw [hO]; rfl
  rw [hO] at hcap hlen hso
  rw [hnO, hP] at h0 hn
  rw [hnO, hP] at hso
  have hcN : capAt st2.data.dmem (aA m) = nStreams m := by unfold capAt; rw [hcap, hrdx]; rfl
  have hlN : lenAt st2.data.dmem (aA m) = nStreams m := by unfold lenAt; rw [hlen, hrdx]; rfl
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    MallocKit.live_eq hf1 fun i hi hx => by
      rw [X86.Sym.inRange_iff (by omega_only [hnF']), X86.Sym.toNat_add_ofNat _ _ (by omega)] at hx
      omega_only [hx, hWg, e1, e3, hsp, hc, hi]
  -- the new block, when `n ≠ 0`
  have hfr : nStreams m ≠ 0 → (∀ i < 8 * nStreams m,
      st.data.dmem.get? (ptrAt st2.data.dmem (aA m) + BitVec.ofNat 64 i) = none) ∧
      Mapped st2.data.dmem (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) ∧
      NoWrap (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) ∧
      Apart (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) base size :=
    fun hz => by
      obtain ⟨f1, f2, f3, f4⟩ := (hn hz).2.2.1
      exact ⟨fun i hi => nk hk1 (f2 i hi), f3, f1, f4⟩
  have hlive : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    rw [← hlv1 q]
    by_cases hz : nStreams m = 0
    · exact (h0 hz).2 q
    · refine (hn hz).2.2.2.2.keep q fun he => ?_
      have := (hn hz).2.2.1.2.1 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      have h1 := hk1 q hq
      rw [this] at h1
      exact absurd h1 (by decide)
  have eM : (mM m).toNat = (F8 m).toNat + 280 := by
    rw [show mM m = F8 m + BitVec.ofNat 64 280 from by
      have h := fr_f8 hs 272; simp only [Nat.reduceAdd] at h; exact h, hfo 280 (by decide)]
  have eG : (gG m).toNat = (F8 m).toNat + 648 := by
    rw [show gG m = F8 m + BitVec.ofNat 64 648 from by
      have h := fr_f8 hs 640; simp only [Nat.reduceAdd] at h; exact h, hfo 648 (by decide)]
  have hMn : NoWrap (mM m) 144 := by unfold NoWrap; rw [eM]; omega_only [hnF']
  have hGn : NoWrap (gG m) 96 := by unfold NoWrap; rw [eG]; omega_only [hnF']
  -- a byte of the frame or the window, away from both headers
  have fw : ∀ q, (Wn m).toNat ≤ q.toNat → q.toNat < (F8 m).toNat + 1752 →
      (q.toNat < (F8 m).toNat + 280 ∨ (F8 m).toNat + 744 ≤ q.toNat) →
      ((m.dmem.get? q).isSome ∧ ¬InRange (mM m) 144 q ∧ ¬InRange (gG m) 96 q) ∧ InRange (Wn m) nWn q :=
    fun q h1 h2 h3 => by
    have hw : InRange (Wn m) nWn q := by
      rw [X86.Sym.inRange_iff (by unfold nWn; omega_only [hWn])]; unfold nWn; omega_only [h1, h2, e1, e3, hsp, hc]
    refine ⟨⟨win_some hs hw, fun hq => ?_, fun hq => ?_⟩, hw⟩
    · rw [X86.Sym.inRange_iff hMn, eM] at hq; omega_only [hq, h3]
    · rw [X86.Sym.inRange_iff hGn, eG] at hq; omega_only [hq, h3]
  have hF8r : ∀ q, InRange (F8 m) 8 q → (F8 m).toNat ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 8 := fun q h => by
    rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at h; exact h
  have hAr : ∀ q, InRange (aA m) 24 q → (F8 m).toNat + 920 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 944 := fun q h => by
    rw [X86.Sym.inRange_iff hAn, eA] at h; omega_only [h]
  have hWZr : ∀ q, InRange (WZ 48 st1.data) (stack + 80) q →
      (F8 m).toNat - (stack + 80) ≤ q.toNat ∧ q.toNat < (F8 m).toNat := fun q h => by
    rw [X86.Sym.inRange_iff (by rw [hWZ]; omega_only [e1, hsp, hc, hnF']), hWZ] at h; omega_only [h, e1, hsp, hc]
  have hZZr : ∀ q, InRange (ZZ 48 st1.data) 40 q → (F8 m).toNat - 120 ≤ q.toNat ∧ q.toNat < (F8 m).toNat :=
    fun q h => by
    rw [X86.Sym.inRange_iff (by rw [hZZ]; omega_only [e1, hsp, hc, hnF']), hZZ] at h; omega_only [h, e1, hsp, hc]
  have hPn : ∀ q, InRange (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) q → st.data.dmem.get? q = none :=
    fun q h => inF (hfr (by have := inRange_pos h; omega)).1 h
  have hfX : SameOutside st.data.dmem st2.data.dmem fun q => InRange (F8 m) 8 q ∨ (InRange (aA m) 24 q ∨
      InRange (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) q ∨ InRange base size q ∨
      InRange (WZ 48 st1.data) (stack + 80) q ∨ InRange (ZZ 48 st1.data) 40 q) :=
    fun q hq => (hso q fun h => hq (.inr h)).trans (hf1 q fun h => hq (.inl h))
  have own0 : Own m st.data.dmem (mgBlk GR st.data.dmem m ++ []) := by rw [List.append_nil]; exact sc.own
  obtain ⟨mi2, md2, mb2, gi2, gd2, gb2⟩ := bkeep hs hkm own0 (fun q hx => by
      rcases hx with hx | hx | hx | hx | hx | hx
      · have := hF8r q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1
      · have := hAr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1
      · exact .inr (.inr (.inl (hPn q hx)))
      · exact .inr (.inl hx)
      · have := hWZr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1
      · have := hZZr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).1)
    c.inv c.mi hfX hlive
  have hbk : blkAt st2.data.dmem (aA m) 8 = 8 * nStreams m := by
    unfold blkAt
    rw [hcN]
    by_cases hz : nStreams m = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]; exact Nat.mul_comm _ _
  have hown : Own m st2.data.dmem (aBlk GR st2.data.dmem m) := by
    unfold aBlk mgBlk
    rw [mb2, gb2]
    show Own m _ (_ ++ [(ptrAt st2.data.dmem (aA m), blkAt st2.data.dmem (aA m) 8)])
    rw [hbk]
    exact own_add sc.own (hk1.trans hk2) hkm fun hz => hfr (by omega)
  have hPh : nStreams m ≠ 0 → Apart (ptrAt st2.data.dmem (aA m)) (8 * nStreams m) (aA m) 24 := fun hz =>
    apF (hfr hz).2.2.1 (by omega) (by decide) (hfr hz).1 (hAm.of_kept hkm)
  have hnext : VecAt st2.data.dmem (aA m) 8 := by
    refine ⟨by rw [hcN, hlN]; exact Nat.le_refl _, by rw [hcN]; omega_only [hns], fun hz => ?_⟩
    rw [hcN] at hz ⊢
    rw [Nat.mul_comm]
    obtain ⟨f1, f2, f3, f4⟩ := hfr hz
    exact ⟨(hn hz).1, (hn hz).2.2.2.2.new, f2, f3, f4, hPh hz⟩
  refine ⟨hpc2, SC.chg sc hfX (fun q hx => ?_) (fun o ho hx => ?_) (hkm.trans (hk1.trans hk2)) (hsv.2.2.trans hdf1)
    (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown,
    ⟨gi2, gd2.trans c.dec, mi2, md2.trans c.mem, hnext, hlN, fun i hi => ?_, gi2.live⟩,
    (hcs .rbx rfl).trans ((hkp .rbx (by simp)).trans c.rs.rbx),
    (hcs .r14 rfl).trans ((hkp .r14 (by simp)).trans c.rs.r14), (hcs .r15 rfl).trans hr15,
    (hcs .r12 rfl).trans hr12, ?_, (hcs .r13 rfl).trans hr13⟩
  · rcases hx with hx | hx | hx | hx | hx | hx
    · have := hF8r q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
    · have := hAr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
    · exact .inr (.inr (nk hkm (hPn q hx)))
    · exact .inr (.inl hx)
    · have := hWZr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
    · have := hZZr q hx; exact .inl (fw q (by omega_only [this, e1, e3, hsp, hc]) (by omega) (by omega)).2
  · have e := hfo (8 + o) (by omega)
    rw [← fr_f8 hs] at e
    have hb := fb_ok hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at hb
    rcases hx with hx | hx | hx | hx | hx | hx
    · have := hF8r _ hx; rw [e] at this; omega_only [this, ho]
    · have := hAr _ hx; rw [e] at this; omega_only [this, ho]
    · have := hkm _ hb.1; rw [hPn _ hx] at this; exact absurd this (by decide)
    · exact hb.2 hx
    · have := hWZr _ hx; rw [e] at this; omega_only [this, ho]
    · have := hZZr _ hx; rw [e] at this; omega_only [this, ho]
  · have hz : nStreams m ≠ 0 := by omega_only [hi]
    exact ((hn hz).2.2.2.1 i hi).trans hrsi
  · rw [hcs .rbp rfl, hrbp, BitVec.toNat_ofNat]
    have hmf : mfOf m < 2 ^ 28 := he.mf
    exact Nat.mod_eq_of_lt (by omega_only [hmf])

end

end X86.Pilot.ExecScalarsSetup
