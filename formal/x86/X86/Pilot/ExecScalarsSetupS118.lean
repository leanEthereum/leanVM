module

public import X86.Pilot.ExecScalarsSetupMemE
public import X86.Pilot.ExecGrowDefs
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the move, the `Mem`, `Mem::grow` (`S118Ok`)

`w84` from `GPow::extend`'s return: the `GPow`'s twelve words to frame 640 (`GMoveLaw`), the `Mem`'s header at 272
(`MemE`), `Mem::grow(Fr + 272, max(main_frame, 2) - 1)`; after it (`Bump.at_eff`) the `Mem`'s invariant and
`MemW.empty.ensure`, the `GPow` kept (`GInv.keepL`).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] in
theorem idx_eval {E : Env} {f : Nat} (hl : E.load 1 96 4 = BitVec.ofNat 64 f) (hf : f < 2 ^ 28) :
    idxS.eval E = BitVec.ofNat 64 (max f 2 - 1) := by
  have t1 : (BitVec.ofNat 64 f).toNat = f := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hu : BitVec.ult (low .W32 (BitVec.ofNat 64 f)) (low .W32 3#64) = decide (f < 3) := by
    simp only [BitVec.ult, low, Width.bits, BitVec.toNat_setWidth, t1]
    have : f % 2 ^ 32 = f := Nat.mod_eq_of_lt (by omega)
    rw [this]
    rfl
  simp only [idxS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, hl, low_W64, ext_W64, hu]
  by_cases h3 : f < 3
  · rw [show max f 2 = 2 by omega]
    simp [h3]
  · simp only [h3, decide_false, Bool.not_false, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have e1 : (max f 2 - 1) % 2 ^ 64 = f - 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, e1]
    omega

/-- **The move, the `Mem`, `Mem::grow`** (`S118Ok`). -/
theorem s118Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label ExecAt.growL) ExecGrow.Pre ExecGrow.Post) (hmv : GMoveLaw GR) : S118Ok GR k := by
  intro m st hbp c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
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
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have hfo : ∀ o, o < 1752 → (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := fun o ho => f8o hs ho
  have hg0 : gF m = F8 m + BitVec.ofNat 64 72 := by
    have h := fr_f8 hs 64
    simp only [Nat.reduceAdd] at h
    exact h
  have hG0 : gG m = F8 m + BitVec.ofNat 64 648 := by
    have h := fr_f8 hs 640
    simp only [Nat.reduceAdd] at h
    exact h
  have hM0 : mM m = F8 m + BitVec.ofNat 64 280 := by
    have h := fr_f8 hs 272
    simp only [Nat.reduceAdd] at h
    exact h
  have bfr : ∀ b ∈ GR.blk st.data.dmem (gF m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none :=
    sc.own.fresh
  have hpM : Mapped st.data.dmem (progP m) 100 := he.pMap.of_kept hkm
  have hpW := he.pW
  unfold Apart nWn at hpW
  have hpN := he.pNw
  unfold NoWrap at hpN
  have aFP : Apart (F8 m) 1752 (progP m) 100 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F8 m, 1752), (progP m, 100)] (fun _ => 0) (Host.addrOf (k + 118)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨hpM, he.pNw⟩, trivial⟩ (List.pairwise_pair.mpr aFP)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hl32 : E.load 0 32 8 = progP m := by
    rw [load_eq (r := 0) rfl (hmF.of_kept hkm) (by decide)]
    have h := fr_f8 hs 24
    simp only [Nat.reduceAdd] at h
    rw [← h]
    exact sc.w24
  have hm : Match E (SP (.load 0 32 8)) st.data := by
    match_with using [SP] [hrsp8] []
  walk_open hp w84 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  have f := w84_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := f
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hmF1 : Mapped st1.data.dmem (F8 m) 1752 := hmF.of_kept hkm1
  have hfw : SameOutside st.data.dmem st1.data.dmem fun q => InRange (F8 m) 8 q ∨
      InRange (F8 m + BitVec.ofNat 64 280) 144 q ∨ InRange (F8 m + BitVec.ofNat 64 648) 96 q := by
    refine (frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q hq => ?_
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only at h1 h2
    · exact .inl (by rw [X86.Sym.inRange_iff (by omega)]; omega)
    · refine .inr (.inl ?_)
      have e := hfo 280 (by decide)
      rw [X86.Sym.inRange_iff (by rw [e]; omega_only [hnF']), e]
      omega_only [h1, h2]
    · refine .inr (.inr ?_)
      have e := hfo 648 (by decide)
      rw [X86.Sym.inRange_iff (by rw [e]; omega_only [hnF']), e]
      omega_only [h1, h2]
  have hw0 : ∀ o, o + 8 ≤ 1752 →
      word st1.data.dmem (F8 m + BitVec.ofNat 64 o) = (loadSym w84.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl ho
  have hvM : ∀ p ∈ hdrM, loadSym w84.S0.mem 0 p.1 8 = p.2 := fun p hp => beq_iff_eq.mp (List.all_eq_true.mp g7 p hp)
  have hvV : ∀ p ∈ mvW, loadSym w84.S0.mem 0 p.1 8 = p.2 := fun p hp => beq_iff_eq.mp (List.all_eq_true.mp g9 p hp)
  have hMw : ∀ o v, (280 + o, v) ∈ hdrM → o + 8 ≤ 144 → word st1.data.dmem (at' (mM m) o) = v.eval E :=
    fun o v hov ho => by
    show word st1.data.dmem (mM m + BitVec.ofNat 64 o) = _
    rw [hM0, add2, hw0 _ (by omega), hvM _ hov]
  have hME : MemE st1.data.dmem (mM m) := by
    refine ⟨?_, hMw 16 (.lit 0) (by simp [hdrM]) (by decide), hMw 24 (.lit 0) (by simp [hdrM]) (by decide),
      hMw 40 (.lit 0) (by simp [hdrM]) (by decide), hMw 48 (.lit 0) (by simp [hdrM]) (by decide),
      hMw 56 (.lit 0) (by simp [hdrM]) (by decide), hMw 72 (.lit 0) (by simp [hdrM]) (by decide),
      hMw 80 (.lit 0) (by simp [hdrM]) (by decide), hMw 96 (.lit 0) (by simp [hdrM]) (by decide),
      hMw 104 (.lit 0) (by simp [hdrM]) (by decide), hMw 120 (.lit 0) (by simp [hdrM]) (by decide),
      hMw 128 (.lit 0) (by simp [hdrM]) (by decide), ?_⟩
    · have h := hMw 0 (.lit 0) (by simp [hdrM]) (by decide)
      rwa [at0] at h
    · unfold u32
      show (wordN st1.data.dmem (mM m + BitVec.ofNat 64 136) 4).toNat = 0
      rw [hM0, add2, match_wordN hm1 hwf (r := 0) (by rw [g1]; rfl) rfl (by decide) (by decide), g8]
      rfl
  have hF8in : ∀ q, (InRange (F8 m) 8 q ∨ InRange (F8 m + BitVec.ofNat 64 280) 144 q ∨
      InRange (F8 m + BitVec.ofNat 64 648) 96 q) → InRange (F8 m) 1752 q := fun q hq => by
    rw [X86.Sym.inRange_iff hnF']
    rcases hq with hq | hq | hq
    · rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at hq
      omega_only [hq]
    · have e := hfo 280 (by decide)
      rw [X86.Sym.inRange_iff (by rw [e]; omega_only [hnF']), e] at hq
      omega_only [hq]
    · have e := hfo 648 (by decide)
      rw [X86.Sym.inRange_iff (by rw [e]; omega_only [hnF']), e] at hq
      omega_only [hq]
  have hbk : ∀ b ∈ GR.blk st.data.dmem (gF m), ∀ i < b.2,
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => hfw _ fun hx => by
      have h1 := mapped_in hmF (hF8in _ hx)
      rw [bfr b hb i hi] at h1
      exact absurd h1 (by decide)
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hfw fun i hi hx => by
    have hx := hF8in _ hx
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := X86.Sym.toNat_add_ofNat _ _ (by omega)
    rw [X86.Sym.inRange_iff hnF', hq] at hx
    omega
  have hgGm : Mapped m.dmem (gG m) 96 := by rw [hG0]; exact hmF.shift (by decide)
  have hhdr : ∀ b ∈ GR.blk st.data.dmem (gF m), b.2 ≠ 0 → Apart b.1 b.2 (gG m) 96 := fun b hb h0 =>
    apF (GR.own _ _ c.inv.ok b hb).2 (Nat.pos_of_ne_zero h0) (by decide) (bfr b hb) hgGm
  obtain ⟨d1, ok1, b1⟩ := hmv st.data.dmem st1.data.dmem (gF m) (gG m) c.inv.ok (fun j hj => by
      rw [hG0, hg0, add2, add2, hw0 _ (by omega),
        hvV (648 + 8 * j, .load 0 (72 + 8 * j) 8) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
      exact load_eq (r := 0) rfl (hmF.of_kept hkm) (by omega)) hbk (fun b _ => hlv1 b.1)
    (hgGm.of_kept hkm1) (by rw [hG0]; unfold NoWrap; rw [hfo 648 (by decide)]; omega_only [hnF'])
    (by rw [hG0]; unfold Apart; rw [hfo 648 (by decide)]; omega_only [hWg, e1, e3, hsp, hc, hnF']) hhdr
  have gi1 : GInv GR st1.data.dmem (gG m) :=
    ⟨ok1, b1 ▸ c.inv.apart, fun b hb h0 => c.inv.gh b (b1 ▸ hb) h0, fun b hb h0 => hhdr b (b1 ▸ hb) h0,
      fun b hb h0 => (hlv1 b.1).trans (c.inv.live b (b1 ▸ hb) h0)⟩
  -- `Mem::grow`
  have hMm : Mapped st1.data.dmem (mM m) 144 := by rw [hM0]; exact hmF1.shift (by decide)
  have hMn : NoWrap (mM m) 144 := by rw [hM0]; unfold NoWrap; rw [hfo 280 (by decide)]; omega_only [hnF']
  have hMG : Apart (mM m) 144 base size := by
    rw [hM0]; unfold Apart; rw [hfo 280 (by decide)]; omega_only [hWg, e1, e3, hsp, hc, hnF']
  obtain ⟨mi1, ha1⟩ := memInv_empty hME hMm hMn hMG
  have hz1 := me_blk hME
  have hrdi : reg st1.data .rdi = mM m := by
    rw [reg, reg_of hm1 g3]
    exact (eval_ptr (env := E) rfl 280).trans hM0.symm
  have hmfl : E.load 1 96 4 = BitVec.ofNat 64 (mfOf m) := by
    rw [load_eqN (r := 1) rfl hpM (by decide)]
    have e : wordN st.data.dmem (progP m + BitVec.ofNat 64 96) 4 = wordN m.dmem (progP m + BitVec.ofNat 64 96) 4 :=
      wordN_congr fun i hi => by
        have hpG := hbp.pG
        unfold Apart at hpG
        rw [add2]
        refine sc.keep _ (fun hw => ?_) (fun hb => ?_) (he.pMap _ (by omega))
        · unfold nWn at hw
          rw [X86.Sym.inRange_iff hWn, X86.Sym.toNat_add_ofNat _ _ (by omega)] at hw
          omega
        · rw [X86.Sym.inRange_iff bn, X86.Sym.toNat_add_ofNat _ _ (by omega)] at hb
          omega
    rw [e]
    show _ = BitVec.ofNat 64 (wordN m.dmem (at' (progP m) 96) 4).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hmf28 : mfOf m < 2 ^ 28 := he.mf
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (max (mfOf m) 2 - 1) := by
    rw [reg, reg_of hm1 g4]
    exact idx_eval hmfl hmf28
  have hix : ExecGrow.idxOf st1.data = max (mfOf m) 2 - 1 := by
    unfold ExecGrow.idxOf
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hstk := callStk hs hkm1 (hm1.df.trans sc.cf.df) hr1
  have hs296 : Stk 296 st1.data := ExecScalarsRead.stk_le hstk (by decide)
  have ew : (W 296 st1.data).toNat = (F8 m).toNat - (stack + 296) := by
    unfold W; rw [hr1, toNat_below (by omega_only [e1, hsp, hc])]
  have hpre : ExecGrow.Pre st1.data := by
    have hMO : ExecGrow.MOf st1.data = mM m := hrdi
    refine ⟨hs296, call_al hs hbp.al hr1, by rw [hix]; omega, by rw [hMO]; exact hMm, by rw [hMO]; exact hMn,
      by rw [hMO]; exact hMG, ?_, by rw [hMO]; exact mi1.pages, fun h0 => absurd (by rw [hMO]; exact me_cap hME) h0,
      fun j hj => absurd hj (by rw [hMO, me_len hME]; omega)⟩
    rw [hMO, hM0]
    unfold Apart
    rw [hfo 280 (by decide), ew]
    omega_only [e1, hsp, hc, hnF']
  refine call_leaf hpc1 hgr hpre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hGr, hu, hl, hext, hsv⟩ := hq
  have hMO : ExecGrow.MOf st1.data = mM m := hrdi
  rw [hMO] at hGr hu hl hsv
  rw [hix] at hu
  have hl' : lenAt st2.data.dmem (mM m) = (max (mfOf m) 2 - 1) / 65536 + 1 := by
    rw [hl]
    unfold ExecGrow.tgt
    rw [hMO, hix, me_len hME]
    omega
  have hext' : Ext st1.data.dmem st2.data.dmem (Bump.AtFr st1.data.dmem (mM m) (InRange (W 296 st1.data)
      (stack + 296))) := by
    unfold ExecGrow.Fr at hext
    rw [hMO] at hext
    exact hext
  have hu0 : usedAt st1.data.dmem (mM m) = 0 := by
    unfold usedAt; rw [show mM m + BitVec.ofNat 64 128 = at' (mM m) 128 from rfl, hME.w128]; rfl
  have hInArr : ∀ q, ¬InArr st1.data.dmem (mM m) q := fun q h => by
    unfold InArr blkAt at h
    rw [me_cap hME] at h
    unfold InRange at h
    simp at h
  have hInMem : ∀ q, ¬InMem st1.data.dmem (mM m) q := fun q ⟨b, hb, h⟩ => by
    rw [hz1 b hb] at h
    unfold InRange at h
    omega
  have hYw : ∀ q, InRange (W 296 st1.data) (stack + 296) q → InRange (Wn m) nWn q ∧ q.toNat < (F8 m).toNat + 8 :=
    fun q h => by
    rw [X86.Sym.inRange_iff (by rw [ew]; omega_only [e1, hsp, hc, hnF'])] at h
    rw [ew] at h
    exact ⟨win_of hs (by omega_only [h, e1, e3, hsp, hc]) (by omega_only [h, e1, hsp, hc]),
      by omega_only [h, e1, hsp, hc]⟩
  obtain ⟨mi2, -, hmem2, heff⟩ := Bump.at_eff mi1 ha1 hMm hMn hMG hGr (c := max (mfOf m) 2 - 1)
    (by rw [hu, hu0]; omega)
    (by unfold UsedOk; rw [hu, hl']; omega) hext'
    (Y := InRange (W 296 st1.data) (stack + 296)) (X := InRange (W 296 st1.data) (stack + 296))
    (fun q hq hN => by
      obtain ⟨hw, hq8⟩ := hYw q hq
      rcases hN with hN | hN | hN
      · rw [hM0, X86.Sym.inRange_iff (by rw [hfo 280 (by decide)]; omega_only [hnF']), hfo 280 (by decide)] at hN
        omega_only [hN, hq8]
      · exact hInMem q hN
      · unfold nWn at hw
        rw [X86.Sym.inRange_iff hWn] at hw
        rw [X86.Sym.inRange_iff bn] at hN
        omega_only [hw, hN, hWg])
    (fun _ h => h)
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq => heff.kept q (hInMem q) (hkm1 q hq)
  -- the `GPow` through `grow`
  have hAt : ∀ q, (st1.data.dmem.get? q).isSome → (m.dmem.get? q = none ∨ InRange (gG m) 96 q) →
      ¬InRange base size q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 h3 => hext' q (fun hx => by
    rcases hx with hx | hx | hx | hx | hx
    · have hx' : InRange (F8 m) 1752 q := by
        rw [hM0, X86.Sym.inRange_iff (by rw [hfo 280 (by decide)]; omega_only [hnF']), hfo 280 (by decide)] at hx
        rw [X86.Sym.inRange_iff hnF']
        omega_only [hx]
      rcases h2 with h2 | h2
      · have := mapped_in hmF hx'
        rw [h2] at this
        exact absurd this (by decide)
      · rw [hG0, X86.Sym.inRange_iff (by rw [hfo 648 (by decide)]; omega_only [hnF']), hfo 648 (by decide)] at h2
        rw [hM0, X86.Sym.inRange_iff (by rw [hfo 280 (by decide)]; omega_only [hnF']), hfo 280 (by decide)] at hx
        omega_only [hx, h2]
    · have hx' : InRange (F8 m) 1752 q := by
        rw [hM0, add2, X86.Sym.inRange_iff (by rw [hfo 408 (by decide)]; omega_only [hnF']),
          hfo 408 (by decide)] at hx
        rw [X86.Sym.inRange_iff hnF']
        omega_only [hx]
      rcases h2 with h2 | h2
      · have := mapped_in hmF hx'
        rw [h2] at this
        exact absurd this (by decide)
      · rw [hG0, X86.Sym.inRange_iff (by rw [hfo 648 (by decide)]; omega_only [hnF']), hfo 648 (by decide)] at h2
        rw [hM0, add2, X86.Sym.inRange_iff (by rw [hfo 408 (by decide)]; omega_only [hnF']),
          hfo 408 (by decide)] at hx
        omega_only [hx, h2]
    · exact hInArr q hx
    · exact h3 hx
    · obtain ⟨hw, hq8⟩ := hYw q hx
      rcases h2 with h2 | h2
      · have := win_some hs hw
        rw [h2] at this
        exact absurd this (by decide)
      · rw [hG0, X86.Sym.inRange_iff (by rw [hfo 648 (by decide)]; omega_only [hnF']), hfo 648 (by decide)] at h2
        omega_only [hq8, h2]) h1
  obtain ⟨gi2, gd2, gb2⟩ := GInv.keepL gi1 (fun i hi => by
      have hgN : (gG m + BitVec.ofNat 64 i).toNat = (F8 m).toNat + 648 + i := by
        rw [hG0, add2, hfo _ (by omega)]; omega
      refine hAt _ (by rw [hG0, add2]; exact hmF1 _ (by omega)) (.inr ?_) (fun hb => ?_)
      · rw [X86.Sym.inRange_iff (by rw [hG0, hfo 648 (by decide)]; omega_only [hnF']), hgN]
        rw [hG0, hfo 648 (by decide)]
        omega
      · rw [X86.Sym.inRange_iff bn, hgN] at hb
        omega_only [hb, hWg, e1, e3, hsp, hc, hi])
    (fun b hb i hi => by
      have hb' : b ∈ GR.blk st.data.dmem (gF m) := b1 ▸ hb
      exact hAt _ ((GR.own _ _ gi1.ok b hb).1 i hi) (.inl (bfr b hb' i hi))
        (not_inRange_of_apart (gi1.gh b hb (by omega)) (GR.own _ _ gi1.ok b hb).2 base_nw hi))
    (fun b hb h0 hlv => hGr.live b.1 b.2 (Nat.pos_of_ne_zero h0) hlv
      ((GR.own _ _ gi1.ok b hb).1) fun i _ => hInArr _)
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have kp : ∀ q ∈ [Reg64.r15, .rbx, .r14], reg st2.data q = reg st.data q := fun q hq => by
    rw [hcs q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)]
    exact hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g6 q hq))
  have hMin : ∀ q, InRange (mM m) 144 q → (F8 m).toNat + 280 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + 424 :=
    fun q h => by
    rw [hM0, X86.Sym.inRange_iff (by rw [hfo 280 (by decide)]; omega_only [hnF']), hfo 280 (by decide)] at h
    omega_only [h]
  have hX : ∀ q, ((InRange (F8 m) 8 q ∨ InRange (F8 m + BitVec.ofNat 64 280) 144 q ∨
      InRange (F8 m + BitVec.ofNat 64 648) 96 q) ∨ (InRange (mM m) 144 q ∨ InMem st1.data.dmem (mM m) q ∨
      InRange (W 296 st1.data) (stack + 296) q ∨ st1.data.dmem.get? q = none ∨ InRange base size q)) →
      InRange (Wn m) nWn q ∨ InRange base size q ∨ m.dmem.get? q = none := by
    intro q hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact .inl (f8_win hs (hF8in q hx))
    · refine .inl (f8_win hs ?_)
      have := hMin q hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [this]
    · exact absurd hx (hInMem q)
    · exact .inl (hYw q hx).1
    · exact .inr (.inr (nk hkm1 hx))
    · exact .inr (.inl hx)
  have hw : ∀ o, (24 ≤ o ∧ o < 48 ∨ 1688 ≤ o ∧ o < 1744) → ¬(((InRange (F8 m) 8 (at' (Fr m) o) ∨
      InRange (F8 m + BitVec.ofNat 64 280) 144 (at' (Fr m) o) ∨
      InRange (F8 m + BitVec.ofNat 64 648) 96 (at' (Fr m) o)) ∨ (InRange (mM m) 144 (at' (Fr m) o) ∨
      InMem st1.data.dmem (mM m) (at' (Fr m) o) ∨ InRange (W 296 st1.data) (stack + 296) (at' (Fr m) o) ∨
      st1.data.dmem.get? (at' (Fr m) o) = none ∨ InRange base size (at' (Fr m) o)))) := by
    intro o ho hx
    have hb := fb_ok hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at hb
    have hm1o : (st1.data.dmem.get? (at' (Fr m) o)).isSome := hkm1 _ hb.1
    have e := hfo (8 + o) (by omega)
    rw [← fr_f8 hs] at e
    rcases hx with (hx | hx | hx) | hx | hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by omega_only [hnF']), e] at hx
      omega_only [hx, ho]
    · rw [X86.Sym.inRange_iff (by rw [hfo 280 (by decide)]; omega_only [hnF']), e, hfo 280 (by decide)] at hx
      omega_only [hx, ho]
    · rw [X86.Sym.inRange_iff (by rw [hfo 648 (by decide)]; omega_only [hnF']), e, hfo 648 (by decide)] at hx
      omega_only [hx, ho]
    · have := hMin _ hx
      rw [e] at this
      omega_only [this, ho]
    · exact hInMem _ hx
    · have := (hYw _ hx).2
      rw [e] at this
      omega_only [this]
    · rw [hx] at hm1o
      exact absurd hm1o (by decide)
    · exact hb.2 hx
  have hown : Own m st2.data.dmem (mgBlk GR st2.data.dmem m) := by
    unfold mgBlk
    rw [gb2, b1]
    refine ⟨List.pairwise_append.mpr ⟨mi2.apart, c.inv.apart, fun a ha b hb h0a h0b => ?_⟩, fun b hb => ?_,
      fun b hb h0 => ?_, fun b hb h0 => ?_⟩
    · exact apF (mi2.own a ha h0a).2 (Nat.pos_of_ne_zero h0a) (Nat.pos_of_ne_zero h0b)
        (fun i hi => (heff.new a ha i hi).resolve_left (hInMem _)) ((GR.own _ _ c.inv.ok b hb).1.of_kept hk1)
    · rcases List.mem_append.mp hb with hb | hb
      · exact fun i hi => nk hkm1 ((heff.new b hb i hi).resolve_left (hInMem _))
      · exact bfr b hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact mi2.own b hb h0
      · exact GR.own _ _ gi2.ok b (by rw [gb2, b1]; exact hb)
    · rcases List.mem_append.mp hb with hb | hb
      · exact mi2.gh b hb h0
      · exact c.inv.gh b hb h0
  refine ⟨hpc2, SC.chg sc (fun q hq => (heff.same q fun h => hq (.inr h)).trans (hfw q fun h => hq (.inl h))) hX hw
    hkm2 (hsv.2.2.trans hm1.df) (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown,
    ⟨(kp .r15 (by simp)).trans c.rs.r15, (kp .rbx (by simp)).trans c.rs.rbx, (kp .r14 (by simp)).trans c.rs.r14⟩,
    gi2, gd2.trans (d1.trans c.dec), mi2, by rw [hmem2, memOf_empty hME]; rfl, ?_⟩
  rw [hcs .r12 rfl, reg, reg_of hm1 g5]
  exact (eval_ptr (env := E) rfl 280).trans hM0.symm

end

end X86.Pilot.ExecScalarsSetup
