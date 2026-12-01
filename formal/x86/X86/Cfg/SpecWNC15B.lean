module

public import X86.Cfg.SpecWNC15A

/-!
# `combine_rows`' fold block task, every step's writes confined: the rows

The pilot's `istep`, `tstep`, `cstep`, `ostep` over `wstepX Alloc.Reg (Wt m)`: the walks write the frame's words
(`covG`), a slot of the block's vector (`covS`) and the output slot (`covO`).
-/

@[expose] public section

namespace X86.Pilot.NC15Steps7

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **A row's head**: its bounds checks pass; its first slot turn, or past the row when it updates no slot. -/
theorem istepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} {p : BitVec 64}
    (st : MachineState) (hI : I48 k m b i p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => T74 k m b i 0 p st' ∨ C103 k m b i p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hR := hI.rw
  have hBk := hR.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hwl, hrl⟩ := hpre.inb b hBk.ge hBk.lt hR.lohi
  have hi1 := hI.i1
  have hi2 := hI.i2
  have hwi : 16 * i + 16 ≤ 16 * wlen m := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmW := ro_map hB hpre.wC
  have hmT : Mapped st.data.dmem (wP m + BitVec.ofNat 64 (16 * i)) 16 := (ro_map hB hpre.wtC).shift hwi
  have hnT : NoWrap (wP m + BitVec.ofNat 64 (16 * i)) 16 := hpre.wtC.nw.shift hwi (by decide)
  have a01 := ro_apartG hpre hpre.fC
  have a02 := ro_apartG hpre hpre.wC
  have a03 : Apart (G m) 240 (wP m + BitVec.ofNat 64 (16 * i)) 16 :=
    (ro_apartG hpre hpre.wtC).part hnG hpre.wtC.nw hwi (by decide) (by decide)
  have a12 := hpre.fwc
  have a13 : Apart (fc m) 40 (wP m + BitVec.ofNat 64 (16 * i)) 16 :=
    hpre.fwt.part hpre.fC.nw hpre.wtC.nw hwi (by decide) (by decide)
  have a23 : Apart (wFP m) 8 (wP m + BitVec.ofNat 64 (16 * i)) 16 :=
    hpre.wwt.part hpre.wC.nw hpre.wtC.nw hwi (by decide) (by decide)
  let E := Env.ofMachine st.data
    [(G m, 240), (fc m, 40), (wFP m, 8), (wP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmW, hpre.wC.nw⟩, ⟨hmT, hnT⟩, trivial⟩
      (by simp [E, a01, a02, a03, a12, a13, a23])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = fw m o := fun o ho =>
    (load_eq (r := 1) rfl hmF ho).trans (ro_wd hpre hb hB hpre.fC ho)
  have hl2 : (Sym.load 2 0 8).eval E = wFW m := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl hmW (by decide), BitVec.add_zero, ro_wd0 hpre hb hB hpre.wC (by decide)]
    rfl
  have hl3 : ∀ h, h < 2 → (Sym.load 3 (8 * h) 8).eval E = wt m i h := fun h hh => by
    show E.load 3 (8 * h) 8 = _
    rw [load_eq (r := 3) rfl hmT (by omega), add_off, ro_wd hpre hb hB hpre.wtC (by omega)]
    rfl
  have hrax : (Sym.reg .rax).eval E = BitVec.ofNat 64 i := hI.rax
  have hrdi : (Sym.reg .rdi).eval E = wAW m := hR.rdi
  have h72 : (Sym.load 0 72 8).eval E = fw m 8 := (load_eq (r := 0) rfl hmG (by decide)).trans hR.w72
  have hi64 : i < 2 ^ 64 := by have := (fw m 8).isLt; unfold wlen at hwl; omega
  have hwF : wF m * i + wF m ≤ rlen m := by
    have : wF m * (i + 1) ≤ wF m * hiT m b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm] at hrl
    omega
  have hr64 : rlen m < 2 ^ 64 := (fw m 24).isLt
  have hwiS : wiS.eval E = BitVec.ofNat 64 (wF m * i) := by
    show BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval E) ((Sym.reg .rax).eval E) = _
    rw [hl2, hrax, mul_nat, ofNat_toNat_lt hi64]
    rfl
  have hm : Match E S48 st.data := by
    have h0 : Match E (init [240, 40, 8, 16] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp,
        .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := fc m) (n := 40) rfl, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl,
        load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 16) (v := fc m) (by simp [ws])]
      simp
    · rw [Env.base_eq (b := wFP m) (n := 8) rfl, hl1 32 (by decide)]
      simp
      rfl
    · rw [Env.base_eq (b := wP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl]
      show BinOp.apply .add .W64 ((Sym.load 1 0 8).eval E) (BinOp.apply .shl .W64 ((Sym.reg .rax).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hl1 0 (by decide), hrax, shl4, add_eq, ofNat_toNat_lt hi64]
      simp
      rfl
  have hwi64 : wF m * i < 2 ^ 64 := by omega
  have hn64 : nT m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (wAW m).isLt
  have hmn : (Sym.bin .and .W64 mnS mnS).eval E = BitVec.ofNat 64 (nT m) := by
    show BinOp.apply .and .W64 (mnS.eval E) (mnS.eval E) = _
    rw [mn_eval hrdi hl2]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rfl
  have hz : ∀ c : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 mnS mnS) (.lit 0)).eval E = c →
      (c = true ↔ nT m = 0) := by
    intro c hc
    simp only [SBool.eval] at hc
    rw [hmn] at hc
    rw [← hc]
    simp only [CmpOp.apply, low_W64, Sym.eval, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [ofNat_toNat_lt hn64, ofNat_toNat_lt (by decide)] at this
    · intro h; rw [h]
  have after : ∀ st1 : MachineState, Match E w48.S3 st1.data ∨ Match E w48.S4 st1.data →
      Rw m b p st1.data ∧ st1.data.dmem = st.data.dmem := by
    intro st1 h
    ok_split w48_3 with hkp3 hpt3 hrg3 hmem3 hrr3
    ok_split w48_4 with hkp4 hpt4 hrg4 hmem4 hrr4
    rcases h with hm1 | hm1
    · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem3
      exact ⟨rw_eqd hR hd hm1.df (rg_of hm1 rfl hpt3) (hm1.regs .rsi _ (kp_of hkp3 (by simp)))
        (hm1.regs .rdi _ (kp_of hkp3 (by simp))), hd⟩
    · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem4
      exact ⟨rw_eqd hR hd hm1.df (rg_of hm1 rfl hpt4) (hm1.regs .rsi _ (kp_of hkp4 (by simp)))
        (hm1.regs .rdi _ (kp_of hkp4 (by simp))), hd⟩
  refine walk_thenWX hp w48 hwf (by walk_ret)
    (allWithin_box w48 w48_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) hI.pc hm ⟨fun _ ⟨_, hc, _⟩ =>
        ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have h := hc.1
    simp only [SBool.eval] at h
    rw [hrax, h72] at h
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [ofNat_toNat_lt hi64] at this
    unfold wlen at hwl
    omega
  · exfalso
    have h := hc.1
    simp only [SBool.eval] at h
    rw [hl1 24 (by decide), show (Sym.bin .mul .W64 (.load 2 0 8) (.reg .rax)).eval E = _ from hwiS] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, ofNat_toNat_lt hwi64] at h
    unfold rlen at hwF
    omega
  · exfalso
    have h := hc.1
    have hsub : (Sym.bin .sub .W64 (.load 1 24 8) wiS).eval E = BitVec.ofNat 64 (rlen m - wF m * i) := by
      show BinOp.apply .sub .W64 ((Sym.load 1 24 8).eval E) (wiS.eval E) = _
      rw [hl1 24 (by decide), hwiS]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, ofNat_toNat_lt hwi64, ofNat_toNat_lt (by omega)]
      simp only [Width.bits, Nat.reducePow]
      unfold rlen at hwF ⊢
      omega
    simp only [SBool.eval, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [hl2, show (Sym.bin .sub .W64 (.load 1 24 8) (.bin .mul .W64 (.load 2 0 8) (.reg .rax))).eval E = _
      from hsub] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, beq_eq_false_iff_ne,
      ofNat_toNat_lt (show rlen m - wF m * i < 2 ^ 64 by omega)] at h
    have h1 : ¬wF m < rlen m - wF m * i := h.1
    apply h.2
    rw [toN (wFW m)]
    congr 1
    show wF m = rlen m - wF m * i
    omega
  · have hn0 := (hz _ hc.1).mp rfl
    obtain ⟨hR1, hd⟩ := after st1 (.inl hm1)
    ok_split w48_3 with hkp3 hpt3 hrg3 hmem3 hrr3
    refine ⟨hpc1, hR1, hi1, hi2, (hm1.regs .rax _ (kp_of hkp3 (by simp))).trans hI.rax, fun t ht j hj => ?_⟩
    have : ¬t < wF m := by unfold nT at hn0; omega
    have ht0 : termW m (loT m b + (i - loT m b)) t j = 0 := by
      unfold termW
      simp only [this, ↓reduceIte]
    rw [hd, show i + 1 - loT m b = (i - loT m b) + 1 by omega, accV_succ, ht0]
    exact (hI.vals t ht j hj).trans BitVec.xor_zero.symm
  · have hn0 : nT m ≠ 0 := fun h => by
      have := (hz _ hc.1).mpr h
      exact absurd this (by decide)
    obtain ⟨hR1, hd⟩ := after st1 (.inr hm1)
    ok_split w48_4 with hkp4 hpt4 hrg4 hmem4 hrr4
    refine ⟨hpc1, hR1, hi1, hi2, by omega, (hm1.regs .rax _ (kp_of hkp4 (by simp))).trans hI.rax,
      (hm1.regs .r8 _ (regs_of hrg4 (s := mnS) (by simp))).trans (mn_eval hrdi hl2), ?_, ?_, ?_, ?_,
      fun t ht j hj => ?_⟩
    · rw [hm1.regs .r9 _ (regs_of hrg4 (s := .bin .add .W64 (.load 1 16 8) (.bin .shl .W64 wiS (.lit 3)))
        (by simp))]
      show BinOp.apply .add .W64 ((Sym.load 1 16 8).eval E) (BinOp.apply .shl .W64 (wiS.eval E)
        (BitVec.ofNat 64 3)) = _
      rw [hl1 16 (by decide), hwiS, shl3, add_eq, ofNat_toNat_lt hwi64]
      rfl
    · rw [hm1.regs .r10 _ (regs_of hrg4 (s := .load 3 0 8) (by simp))]
      exact hl3 0 (by decide)
    · rw [hm1.regs .r11 _ (regs_of hrg4 (s := .load 3 8 8) (by simp))]
      exact hl3 1 (by decide)
    · rw [hm1.regs .r12 _ (regs_of hrg4 (s := .lit 0) (by simp))]
      rfl
    · simp only [Nat.not_lt_zero, ↓reduceIte]
      rw [hd]
      exact hI.vals t ht j hj

end

end X86.Pilot.NC15Steps7

namespace X86.Pilot.NC15Steps9

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps8
open X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **A slot turn**: slot `t` past row `i`; the next slot's turn, or past the row. -/
theorem tstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i t : Nat} {p : BitVec 64}
    (st : MachineState) (hT : T74 k m b i t p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => T74 k m b i (t + 1) p st' ∨ C103 k m b i p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hR := hT.rw
  have hBk := hR.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hwl, hrl⟩ := hpre.inb b hBk.ge hBk.lt hR.lohi
  have hi1 := hT.i1
  have hi2 := hT.i2
  have ht2 := hT.t2
  have htA : t < wA m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
  have htF : t < wF m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_right _ _)
  have hw : wA m ≠ 0 := by omega
  have hBl := hBk.acc.blk hw
  have hwF : wF m * i + wF m ≤ rlen m := by
    have : wF m * (i + 1) ≤ wF m * hiT m b := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm] at hrl
    omega
  have hrw : 8 * (wF m * i + t) + 8 ≤ 8 * rlen m := by omega
  have hst : 32 * t + 32 ≤ 32 * wA m := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmR : Mapped st.data.dmem (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 := (ro_map hB hpre.rC).shift hrw
  have hnR : NoWrap (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 := hpre.rC.nw.shift hrw (by decide)
  have hmS : Mapped st.data.dmem (p + BitVec.ofNat 64 (32 * t)) 32 := hBl.map.shift hst
  have hnS : NoWrap (p + BitVec.ofNat 64 (32 * t)) 32 := hBl.nw.shift hst (by decide)
  have aGR : Apart (G m) 240 (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 :=
    (ro_apartG hpre hpre.rC).part hnG hpre.rC.nw hrw (by decide) (by decide)
  have aGS : Apart (G m) 240 (p + BitVec.ofNat 64 (32 * t)) 32 :=
    (blk_apartM hBl (by omega) (mapG hpre (Kept.refl _)).1 (by decide) hnG).symm.part hnG hBl.nw hst (by decide)
      (by decide)
  have aRS : Apart (rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) 8 (p + BitVec.ofNat 64 (32 * t)) 32 :=
    (blk_apartM hBl (by omega) hpre.rC.map (by omega) hpre.rC.nw).symm.shift hpre.rC.nw hBl.nw hrw hst
      (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 240), (rP m + BitVec.ofNat 64 (8 * (wF m * i + t)), 8),
    (p + BitVec.ofNat 64 (32 * t), 32)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmR, hnR⟩, ⟨hmS, hnS⟩, trivial⟩ (by simp [E, aGR, aGS, aRS])
  have ht64 : t < 2 ^ 64 := by have := (wAW m).isLt; unfold wA at htA; omega
  have hm : Match E S74 st.data := by
    have h0 : Match E (init [240, 8, 32] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlign (r := 2) (k := 4) ?_
    · rw [Env.base_eq (b := rP m + BitVec.ofNat 64 (8 * (wF m * i + t))) (n := 8) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hT.r9, hT.r12, add_eq, mul_nat, ofNat_toNat_lt ht64, ofNat_toNat_lt (by decide)]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (32 * t)) (n := 32) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 5)) = _
      rw [hR.rsi, hT.r12, shl5, add_eq, ofNat_toNat_lt ht64]
      simp
    · rw [Env.base_eq (b := p + BitVec.ofNat 64 (32 * t)) (n := 32) rfl]
      have hn := hBl.nw
      unfold NoWrap at hn
      have := hBl.al
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hr10 : (Sym.reg .r10).eval E = wt m i 0 := hT.r10
  have hr11 : (Sym.reg .r11).eval E = wt m i 1 := hT.r11
  have hrow : (Sym.load 1 0 8).eval E = row m i t := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hmR (by decide), BitVec.add_zero, ro_wd hpre hb hB hpre.rC hrw]
    rfl
  have hold : ∀ o, o + 8 ≤ 32 → (Sym.load 2 o 8).eval E =
      word st.data.dmem (p + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl hmS ho
  have hv0 : ∀ j < 4, word st.data.dmem (p + BitVec.ofNat 64 (32 * t + 8 * j)) = accV m b (i - loT m b) t j :=
    fun j hj => by
      have := hT.vals t htA j hj
      simp only [Nat.lt_irrefl, ↓reduceIte] at this
      exact this
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.reg .r8))).eval E =
      c → (c = true ↔ t + 1 ≠ nT m) := by
    intro c hc
    have hn64 : nT m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (wAW m).isLt
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show E.regs .r12 = _ from hT.r12, show E.regs .r8 = _ from hT.r8, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h'])
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega), ofNat_toNat_lt hn64] at this
  ok_split w74_0 with hkp hpt hrg hmi hww hrr
  have after : ∀ st1 : MachineState, Match E w74.S0 st1.data → Rw m b p st1.data ∧
      (∀ t' < wA m, ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) =
        accV m b (if t' < t + 1 then i + 1 - loT m b else i - loT m b) t' j) ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 i ∧ st1.data.regs.get64 .r8 = BitVec.ofNat 64 (nT m) ∧
      st1.data.regs.get64 .r9 = rP m + BitVec.ofNat 64 (8 * (wF m * i)) ∧ st1.data.regs.get64 .r10 = wt m i 0 ∧
      st1.data.regs.get64 .r11 = wt m i 1 ∧ st1.data.regs.get64 .r12 = BitVec.ofNat 64 (t + 1) := by
    intro st1 hm1
    have hfS : SameOutside st.data.dmem st1.data.dmem
        (fun q => FrL m [(112, 144), (160, 176)] q ∨ InRange (p + BitVec.ofNat 64 (32 * t)) 32 q) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(112, 144), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(160, 176), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          unfold NoWrap at hnS
          rw [inRange_iff hnS]
          simp only at h1 h2
          omega
    have hR1 := rw_keepS hpre hR htA hfS (by decide) (by decide) (by decide) hm1.df (hm1.kept hwf)
      (rg_of hm1 rfl hpt) (hm1.regs .rsi _ (kp_of hkp (by simp))) (hm1.regs .rdi _ (kp_of hkp (by simp)))
    have hnew : ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t + 8 * j)) =
        accV m b (i + 1 - loT m b) t j := fun j hj => by
      rw [show i + 1 - loT m b = (i - loT m b) + 1 by omega, accV_succ, term_eq hi1 htF, ← hv0 j hj, ← add_off,
        hm1.word hwf (r := 2) (o := 8 * j) (sz := 32) (by rw [hrr]; rfl) rfl (by omega)]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      all_goals simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod]
      · rw [mem_of hmi (s := slotS (.reg .r10) 0 0) (by simp), slot0, cS0, hr10, hrow, hold 0 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r10) 0 1) (by simp), slot1, cS1, hr10, hrow, hold 8 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r11) 16 0) (by simp), slot0, cS0, hr11, hrow, hold 16 (by decide),
          BitVec.xor_comm]
      · rw [mem_of hmi (s := slotS (.reg .r11) 16 1) (by simp), slot1, cS1, hr11, hrow, hold 24 (by decide),
          BitVec.xor_comm]
    have hkeep : ∀ t' < wA m, t' ≠ t → ∀ j < 4, word st1.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) =
        word st.data.dmem (p + BitVec.ofNat 64 (32 * t' + 8 * j)) := fun t' ht' hne j hj =>
      hfS.word fun i' hi' hx => by
        rw [add_off] at hx
        have hn := hBl.nw
        have hn2 := hnS
        unfold NoWrap at hn hn2
        rcases hx with hx | hx
        · exact T_notBlk hpre hBl (frL_T hpre (by decide) hx)
            (by rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]; omega)
        · rw [inRange_iff hn2, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
          omega
    refine ⟨hR1, fun t' ht' j hj => ?_, (hm1.regs .rax _ (kp_of hkp (by simp))).trans hT.rax,
      (hm1.regs .r8 _ (kp_of hkp (by simp))).trans hT.r8, (hm1.regs .r9 _ (kp_of hkp (by simp))).trans hT.r9,
      (hm1.regs .r10 _ (kp_of hkp (by simp))).trans hT.r10, (hm1.regs .r11 _ (kp_of hkp (by simp))).trans hT.r11,
      ?_⟩
    · rcases Nat.lt_trichotomy t' t with h | rfl | h
      · simp only [show t' < t + 1 from by omega, ↓reduceIte]
        rw [hkeep t' ht' (by omega) j hj]
        have := hT.vals t' ht' j hj
        simp only [show t' < t from h, ↓reduceIte] at this
        exact this
      · simp only [show t' < t' + 1 from by omega, ↓reduceIte]
        exact hnew j hj
      · simp only [show ¬t' < t + 1 from by omega, ↓reduceIte]
        rw [hkeep t' ht' (by omega) j hj]
        have := hT.vals t' ht' j hj
        simp only [show ¬t' < t from by omega, ↓reduceIte] at this
        exact this
    · rw [hm1.regs .r12 _ (regs_of hrg (s := .bin .add .W64 (.reg .r12) (.lit 1)) (by simp))]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hT.r12, add_eq, ← BitVec.ofNat_add]
  refine walk_thenWX hp w74 hwf (by walk_ret)
    (cov2 w74 w74_w rfl rfl (covG hpre) (covS hBl htA)) hT.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    obtain ⟨hR1, hv, hax, h8, h9, h10, h11, h12⟩ := after st1 hm1
    exact ⟨hpc1, hR1, hi1, hi2, by omega, hax, h8, h9, h10, h11, h12, hv⟩
  · have he : t + 1 = nT m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hR1, hv, hax, -, -, -, -, -⟩ := after st1 hm1
    refine ⟨hpc1, hR1, hi1, hi2, hax, fun t' ht' j hj => ?_⟩
    have := hv t' ht' j hj
    by_cases h : t' < t + 1
    · simp only [h, ↓reduceIte] at this
      exact this
    · simp only [h, ↓reduceIte] at this
      rw [this, show i + 1 - loT m b = (i - loT m b) + 1 by omega, accV_succ, term_zero ht' (by omega)]
      exact BitVec.xor_zero.symm
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagC.eval E = false := hc.2.1
    rw [flag_set] at h
    exact absurd h (by decide)

end

end X86.Pilot.NC15Steps9

namespace X86.Pilot.NC15Steps10

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **Past row `i`**: the next row's head, or the store of the block's vector. -/
theorem cstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} {p : BitVec 64}
    (st : MachineState) (hC : C103 k m b i p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => I48 k m b (i + 1) p st' ∨ O107 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hR := hC.rw
  have hBk := hR.bk
  obtain ⟨hmG, hnG⟩ := mapG hpre hBk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S103 st.data := by
    have h0 : Match E (init [240] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)
  have hi64 : i + 1 < 2 ^ 64 := by have := (hiW m b).isLt; have := hC.i2; unfold hiT at this; omega
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.load 0 80 8))).eval E = c →
      (c = true ↔ i + 1 ≠ hiT m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, show E.regs .rax = _ from hC.rax, show E.load 0 80 8 = _ from
      (load_eq (r := 0) rfl hmG (by decide)).trans hR.w80, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt hi64] at this
  ok_split w103_0 with hkp hpt hrg hmem hrr
  have after : ∀ st1 : MachineState, Match E w103.S0 st1.data →
      Rw m b p st1.data ∧ st1.data.dmem = st.data.dmem ∧ st1.data.regs.get64 .rax = BitVec.ofNat 64 (i + 1) := by
    intro st1 hm1
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    refine ⟨rw_eqd hR hd hm1.df (rg_of hm1 rfl hpt) (hm1.regs .rsi _ (kp_of hkp (by simp)))
      (hm1.regs .rdi _ (kp_of hkp (by simp))), hd, ?_⟩
    rw [hm1.regs .rax _ (regs_of hrg (s := .bin .add .W64 (.reg .rax) (.lit 1)) (by simp))]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
    rw [hC.rax, add_eq, ← BitVec.ofNat_add]
  refine walk_thenWX hp w103 hwf (by walk_ret)
    (allWithin_box w103 w103_w (r := 0) (lo := 8) (hi := 232) rfl (by decide) (covG hpre)) hC.pc hm ⟨fun st1 ⟨hm1, hc,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc.1).mp rfl
    obtain ⟨hR1, hd, hax⟩ := after st1 hm1
    exact ⟨hpc1, hR1, by have := hC.i1; omega, by have := hC.i2; omega, hax, hd ▸ hC.vals⟩
  · have he : i + 1 = hiT m b := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hR1, hd, -⟩ := after st1 hm1
    refine ⟨hpc1, hR1.bk, ?_⟩
    rw [← he, hd]
    exact hC.vals

end

end X86.Pilot.NC15Steps10

namespace X86.Pilot.NC15Steps12

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Pilot.NC15Steps7 X86.Pilot.NC15Steps11
open X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **The store of `out[b]`**: the next block's head, or the return. -/
theorem ostepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64}
    (st : MachineState) (hO : O107 k m b p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H25 k m (b + 1) st' ∨ Ret m st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hO.bk
  have hs := hBk.ge
  have hb := hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have o0 := hpre.oNw
  have oK := hpre.oK
  have k0 := hpre.kNw
  unfold NoWrap at o0 k0
  unfold Apart at oK
  simp only [← Nat.add_assoc] at oK k0
  have hO0 := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO0
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m b) 24 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m b) (n' := 24) (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m b) 24 := by unfold NoWrap; omega
  have aGO : Apart (G m) 240 (outE m b) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 240), (outE m b, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aGO)
  have hld : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hb64 : b < 2 ^ 64 := by omega
  have hm : Match E S107 st.data := by
    have h0 : Match E (init [240, 24] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := outE m b) (n := 24) rfl]
    show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 0 64 8)
      (BinOp.apply .mul .W64 (E.load 0 64 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hld 24 (by decide), hld 64 (by decide), hB.cf.word_at (o := 24) (v := outP m) (by simp [ws]), hBk.w64,
      oA_val, ofNat_toNat_lt hb64]
    simp [outE]
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 64 8) (.lit 1)) (.load 0 56 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, hld 64 (by decide), hld 56 (by decide), hBk.w64,
      hB.cf.word_at (o := 56) (v := m.regs.get64 .rdx) (by simp [ws]), ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega)] at this
  have after : ∀ (S : SState) (st1 : MachineState), Match E S st1.data →
      writesWithin S [(0, 128, 152), (1, 0, 24)] = true → S.regions = [240, 24] →
      memIs S 1 [(0, .load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] = true → Bs m (b + 1) st1.data := by
    intro S st1 hm1 hww hrr hmi
    have hf : SameOutside st.data.dmem st1.data.dmem (fun q => FrL m [(128, 152)] q ∨ InRange (outE m b) 24 q) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          exact .inl ⟨(128, 152), by simp, h1, h2⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          refine .inr ?_
          rw [inRange_iff hnO]
          simp only at h1 h2
          omega
    have hw1 : ∀ o v, o + 8 ≤ 24 → (o, v) ∈ [(0, Sym.load 0 88 8), (8, .load 0 96 8), (16, .load 0 104 8)] →
        word st1.data.dmem (outE m b + BitVec.ofNat 64 o) = v.eval E := fun o v ho hov => by
      rw [hm1.word hwf (r := 1) (o := o) (sz := 24) (by rw [hrr]; rfl) rfl ho, mem_of hmi hov]
    refine bs_store hpre hBk hO.vals hf ?_ ?_ ?_ hm1.df (hm1.kept hwf)
    · have := hw1 0 (.load 0 88 8) (by decide) (by simp)
      rw [BitVec.add_zero] at this
      rw [this]
      exact (hld 88 (by decide)).trans hBk.acc.cap
    · rw [hw1 8 (.load 0 96 8) (by decide) (by simp)]
      exact (hld 96 (by decide)).trans hBk.acc.ptr
    · rw [hw1 16 (.load 0 104 8) (by decide) (by simp)]
      exact (hld 104 (by decide)).trans hBk.acc.len
  refine walk_thenWX hp w107 hwf (by walk_ret)
    (cov2 w107 w107_w rfl rfl (covG hpre) (covO hpre hO.bk.ge hO.bk.lt)) hO.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _
        (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w107_0 with hpt hkp hrg hmi hww hrr
    have hne := (hcond _ hc.1).mp rfl
    refine ⟨hpc1, by omega, by omega, after _ st1 hm1 hww hrr hmi, rg_of hm1 rfl hpt, ?_⟩
    rw [hm1.regs .rbx _ (regs_of hrg (s := .bin .add .W64 (.load 0 64 8) (.lit 1)) (by simp))]
    show BinOp.apply .add .W64 (E.load 0 64 8) (BitVec.ofNat 64 1) = _
    rw [hld 64 (by decide), hBk.w64, add_eq, ← BitVec.ofNat_add]
  · ok_split w107_1 with hsp1 hpop hmi1 hww1 hrr1
    have he : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hBs := after _ st1 hm1 hww1 hrr1 hmi1
    rw [he] at hBs
    refine ⟨exit_ret (r := 0) rfl hmG (o := 232) (by decide)
      (hB.cf.word_at (o := 232) (v := word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 240) (by rw [← g_add m, BitVec.add_assoc]; rfl), hBs.done, hBs.frame, hBs.lv,
      exit_saved hm1 rfl hmG hpop (fun q hq => ?_) (fun q hq hn => ?_), hBs.cf.kept, hBs.cf.df⟩
    · simp only [pushL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pushL]) hn

end

end X86.Pilot.NC15Steps12

end
