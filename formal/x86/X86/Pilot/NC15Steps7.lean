module

public import X86.Pilot.NC15Steps6

/-!
# `combine_rows`' fold block task: a row's head

Row `i`'s bounds checks (`weights[i]`, `rows[width i..][..width]`) pass; to its first slot turn, or past the row when
it updates no slot (`istep`).
-/

namespace X86.Pilot.NC15Steps7

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Alloc X86.AllocModel

@[expose] public section

theorem accV_succ [AllocModel] (m : MachineData) (b n t j : Nat) :
    accV m b (n + 1) t j = accV m b n t j ^^^ termW m (loT m b + n) t j := rfl

/-- `min(acc.len(), width)`. -/
theorem mn_eval [Labels] {E : Env} {x y : BitVec 64} (hx : E.regs .rdi = x) (hy : E.load 2 0 8 = y) :
    mnS.eval E = BitVec.ofNat 64 (min x.toNat y.toNat) := by
  show (if CmpOp.apply .ult .W64 (E.regs .rdi) (E.load 2 0 8) = true then E.regs .rdi else E.load 2 0 8) = _
  rw [hx, hy]
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
  split
  · rw [Nat.min_eq_left (by omega)]; exact toN x
  · rw [Nat.min_eq_right (by omega)]; exact toN y

/-- A row point through a walk that writes nothing. -/
theorem rw_eqd [AllocModel] {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Rw m b p d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hrg : Rg m d') (hsi : d'.regs.get64 .rsi = d.regs.get64 .rsi)
    (hdi : d'.regs.get64 .rdi = d.regs.get64 .rdi) : Rw m b p d' :=
  ⟨⟨h.bk.ge, h.bk.lt, ⟨⟨fun q hq => by rw [hd]; exact h.bk.bs.cf.words q hq, hdf.trans h.bk.bs.cf.df,
    hd ▸ h.bk.bs.cf.kept⟩, hd ▸ h.bk.bs.done, hd ▸ h.bk.bs.frame, hd ▸ h.bk.bs.lv⟩, hrg, hd ▸ h.bk.acc,
    hd ▸ h.bk.w64⟩,
    h.lohi, hd ▸ h.w72, hd ▸ h.w80, hsi.trans h.rsi, hdi.trans h.rdi⟩

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem shl3 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

/-- A product that does not wrap. -/
theorem mul_nat (x y : BitVec 64) :
    BinOp.apply .mul .W64 x y = BitVec.ofNat 64 (x.toNat * y.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable [AllocModel] [XHostV]

/-- **A row's head**: its bounds checks pass; its first slot turn, or past the row when it updates no slot. -/
theorem istep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i : Nat} {p : BitVec 64}
    (st : MachineState) (hI : I48 k m b i p st) :
    Eventually (stepX) (fun st' => T74 k m b i 0 p st' ∨ C103 k m b i p st') st := by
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
  refine walk_then hp w48 hwf (by walk_ret) hI.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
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
