module

public import X86.Pilot.NC39BA68
public import X86.Pilot.NC39BE79
public import X86.Pilot.NC39BI83
public import X86.Pilot.NC39BO254
public import X86.Cfg.SpecWNC39Kit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWBlock
public import X86.Cfg.SpecWFieldMul

/-!
# `eq_sums`' fold block task, every step's writes confined: back from `block`, the fold indices, the store

The pilot's `a68Ok`, `e79Ok`, `i83Ok`, `o254Ok` over `wstepX Alloc.Reg (NC39Iface.Wt m)`: the walks write the frame's
words (`wtG`), the store output slot `b` (`wtOut`).
-/

namespace X86.Pilot.NC39BA68

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w68_w : allWithin (run code jumps cuts 68 S68) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **Back from `block`**: the store of an empty block, else the first fold index's head. -/
theorem a68OkW {k : Nat} (hp : Placed code k) : NC39Iface.A68OkW k := by
  intro m hpre b p st hA
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF : Mapped st.data.dmem (fc m) 16 := (hpre.fC.map.of_kept hB.cf.kept).mono (by decide)
  have hnF : NoWrap (fc m) 16 := hpre.fC.nw.mono (by decide)
  have a1 := (ro_apartG hpre hpre.fC).mono (Nat.le_refl 336) (show 16 ≤ 40 by decide)
  let E := Env.ofMachine st.data [(G m, 336), (fc m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hnF⟩, trivial⟩ (List.pairwise_pair.mpr a1)
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hlF : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = fw m o := fun o ho =>
    (load_eq (r := 1) rfl hmF ho).trans (ro_word hpre hb hB.frame hpre.fC (by omega))
  have hm : Match E S68 st.data := by
    have h0 : Match E (init [336, 16] ptrs) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ (ptrs_ok rfl hBk.rg)
      trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])).withAlias ?_
    rw [Env.base_eq (b := fc m) (n := 16) rfl, show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl,
      hld 40 (by decide), hB.cf.word_at (o := 40) (v := fc m) (by simp [ws])]
    simp
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = c →
      (c = true ↔ hiB m b ≤ loB m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hc
    rw [← hc, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_thenWX hp w68 hwf (by walk_ret)
    (allWithin_box w68 w68_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hA.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w68_0 with hpt hkp hrg hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, bk_keepF hpre hBk hf (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      (word_keepL g4 hf (by decide) (by decide)).trans hA.w112, ?_, fun t ht => ?_⟩
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 24 8) (by simp))]
      exact (hld 24 (by decide)).trans hBk.acc.len
    · rw [vi_keepF hpre hBk.acc.blk hA.vals hf (by decide) t ht]
      show 0 = isv m b (hiB m b) t
      simp only [isv, show hiB m b - loB m b = 0 by omega, xv]
  · ok_split w68_1 with hpt hkp hrg hmi hww hrr
    have hlt : loB m b < hiB m b := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 336 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w68.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
    refine ⟨hpc1, ⟨bk_keepF hpre hBk hf (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      (word_keepL g4 hf (by decide) (by decide)).trans hA.w112, hlt, ?_, ?_, ?_⟩, Nat.le_refl _, hlt, ?_, ?_, ?_,
      fun t ht => ?_⟩
    · rw [fwd, hw 152 (by decide), mem_of hmi (s := .load 1 0 8) (by simp)]
      exact hlF 0 (by decide)
    · rw [fwd, hw 160 (by decide), mem_of hmi (s := .reg .rdx) (by simp)]
      exact hA.rdx
    · rw [fwd, hw 176 (by decide), mem_of hmi (s := .load 1 8 8) (by simp)]
      exact hlF 8 (by decide)
    · rw [hm1.regs .rax _ (kp_of hkp (by simp))]
      exact hA.rax.trans (toN _)
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 24 8) (by simp))]
      exact (hld 24 (by decide)).trans hBk.acc.len
    · rw [hm1.regs .r14 _ (regs_of hrg (s := .load 1 8 8) (by simp))]
      exact hlF 8 (by decide)
    · rw [vi_keepF hpre hBk.acc.blk hA.vals hf (by decide) t ht, isv_lo]

end

end X86.Pilot.NC39BA68

namespace X86.Pilot.NC39BE79

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w79_w : allWithin (run code jumps cuts 79 S79) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **A fold index's end**: the store after the last fold index, else the next one's head. -/
theorem e79OkW {k : Nat} (hp : Placed code k) : NC39Iface.E79OkW k := by
  intro m hpre b i p st hE
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hRw := hE.rw
  have hBk := hRw.bk
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  let E := Env.ofMachine st.data [(G m, 336)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S79 st.data := by
    have h0 : Match E (init [336] ptrs) st.data := match_ofMachine ⟨rfl, trivial⟩ (ptrs_ok rfl hBk.rg) trivial
      trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hi2 := hE.i2
  have hhi : hiB m b < 2 ^ 64 := (hiBW m b).isLt
  have hcond : ∀ c : Bool, (SBool.cmp .eq .W64 (.load 0 168 8) (.load 0 160 8)).eval E = c →
      (c = true ↔ i + 1 = hiB m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64] at hc
    rw [← hc, show (Sym.load 0 168 8).eval E = E.load 0 168 8 from rfl,
      show (Sym.load 0 160 8).eval E = E.load 0 160 8 from rfl, hld 168 (by decide), hld 160 (by decide),
      show word st.data.dmem (G m + BitVec.ofNat 64 168) = _ from hE.w168,
      show word st.data.dmem (G m + BitVec.ofNat 64 160) = _ from hRw.w160, beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [ofNat_toNat_lt (by omega)] at this
    · intro h
      rw [h]
      exact (toN _).symm
  ok_split w79_0 with hpt hkp hrg hww hrr
  refine walk_thenWX hp w79 hwf (by walk_ret)
    (allWithin_box w79 w79_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hE.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have he := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, bk_keepF hpre hBk hf (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      (word_keepL g4 hf (by decide) (by decide)).trans hRw.w112, ?_, ?_⟩
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hE.rsi
    · have hv := vi_keepF hpre hBk.acc.blk hE.vals hf (by decide)
      rw [he] at hv
      exact hv
  · have hne : i + 1 ≠ hiB m b := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, rw_keepF hpre hRw hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1 (rg_of hm1 rfl hpt),
      by have := hE.i1; omega, by omega, ?_, ?_, ?_, vi_keepF hpre hBk.acc.blk hE.vals hf (by decide)⟩
    · rw [hm1.regs .rax _ (regs_of hrg (s := .load 0 168 8) (by simp))]
      exact (hld 168 (by decide)).trans hE.w168
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hE.rsi
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hE.r14

end

end X86.Pilot.NC39BE79

namespace X86.Pilot.NC39BI83

open X86.Sym X86.Model X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w83_w : allWithin (run code jumps cuts 83 S83) [(0, 8, 328)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **A fold index's head**: its end when it has no rows, else its first row's head. -/
theorem i83OkW {k : Nat} (hp : Placed code k) : NC39Iface.I83OkW k := by
  intro m hpre b i p st hI
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hRw := hI.rw
  have hBk := hRw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmR := hpre.rC.map.of_kept hB.cf.kept
  have hmH := hpre.hC.map.of_kept hB.cf.kept
  have hmF := hpre.fC.map.of_kept hB.cf.kept
  have a01 := ro_apartG hpre hpre.rC
  have a02 := ro_apartG hpre hpre.hC
  have a03 := ro_apartG hpre hpre.fC
  have a12 := hpre.rh
  have a13 := hpre.rf
  have a23 := hpre.hf
  let E := Env.ofMachine st.data [(G m, 336), (rowsP m, 8), (hP m, 24), (fc m, 40)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmR, hpre.rC.nw⟩, ⟨hmH, hpre.hC.nw⟩, ⟨hmF, hpre.fC.nw⟩, trivial⟩
      (by simp [E, a01, a02, a03, a12, a13, a23])
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hlR : E.load 1 0 8 = rowsW m := by
    rw [load_eq (r := 1) rfl hmR (by decide), BitVec.add_zero, ro_word0 hpre hb hB.frame hpre.rC (by decide)]
    rfl
  have hlH : E.load 2 16 8 = hiLW m :=
    (load_eq (r := 2) rfl hmH (by decide)).trans (ro_word hpre hb hB.frame hpre.hC (by decide))
  have hlF : ∀ o, o + 8 ≤ 40 → E.load 3 o 8 = fw m o := fun o ho =>
    (load_eq (r := 3) rfl hmF ho).trans (ro_word hpre hb hB.frame hpre.fC ho)
  have hm : Match E S83 st.data := by
    have h0 : Match E (init [336, 8, 24, 40] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ (ptrs_ok rfl hBk.rg) trivial trivial trivial
    refine (((h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := rowsP m) (n := 8) rfl, show (Sym.load 0 152 8).eval E = E.load 0 152 8 from rfl,
        hld 152 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 152) = _ from hRw.w152]
      simp
    · rw [Env.base_eq (b := hP m) (n := 24) rfl, show (Sym.reg .r14).eval E = _ from hI.r14]
      simp
    · rw [Env.base_eq (b := fc m) (n := 40) rfl, show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl,
        hld 40 (by decide), hB.cf.word_at (o := 40) (v := fc m) (by simp [ws])]
      simp
  have hrax : E.regs .rax = BitVec.ofNat 64 i := hI.rax
  have hh0 := h0S_eval hlR hrax
  have hh1 := h1S_eval hlR hlH hrax
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 h0S h1S)).eval E = c →
      (c = true ↔ h1 m i ≤ h0 m i) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hc
    rw [← hc, hh0, hh1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hi1 := hI.i1
  refine walk_thenWX hp w83 hwf (by walk_ret)
    (allWithin_box w83 w83_w (r := 0) (lo := 8) (hi := 328) rfl (by decide) (wtG hpre)) hI.pc hm ⟨fun st1 ⟨hm1, hc1,
        hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w83_0 with hpt hkp hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 336 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w83.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
    refine ⟨hpc1, rw_keepF hpre hRw hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), hi1, hI.i2, ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [fwd, hw 168 (by decide), mem_of hmi (s := i1S) (by simp)]
      exact i1S_eval hrax
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hI.rsi
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hI.r14
    · rw [vi_keepF hpre hBk.acc.blk hI.vals hf (by decide) t ht, isv_succ m hi1, hs_empty m hle, xz]
  · ok_split w83_1 with hpt hkp hrg hmi hww hrr
    have hlt : h0 m i < h1 m i := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 336 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w83.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 336) (by rw [hrr]; rfl) rfl ho
    refine ⟨hpc1, ⟨rw_keepF hpre hRw hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), hi1, hI.i2, ?_, ?_, ?_, ?_, ?_, Nat.le_refl _, hlt⟩, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [fwd, hw 168 (by decide), mem_of hmi (s := i1S) (by simp)]
      exact i1S_eval hrax
    · rw [fwd, hw 184 (by decide), mem_of hmi (s := .load 3 32 8) (by simp)]
      exact hlF 32 (by decide)
    · rw [fwd, hw 192 (by decide), mem_of hmi (s := .load 3 24 8) (by simp)]
      exact hlF 24 (by decide)
    · rw [fwd, hw 200 (by decide), mem_of hmi (s := .load 3 16 8) (by simp)]
      exact hlF 16 (by decide)
    · rw [fwd, hw 208 (by decide), mem_of hmi (s := h1S) (by simp)]
      exact hh1
    · rw [hm1.regs .rdi _ (regs_of hrg (s := h0S) (by simp)), hh0]
      exact toN _
    · rw [hm1.regs .r8 _ (regs_of hrg (s := .load 3 32 8) (by simp))]
      exact hlF 32 (by decide)
    · exact (hm1.regs .rsi _ (kp_of hkp (by simp))).trans hI.rsi
    · exact (hm1.regs .r14 _ (kp_of hkp (by simp))).trans hI.r14
    · rw [vi_keepF hpre hBk.acc.blk hI.vals hf (by decide) t ht, hs_h0,
        ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt_zero t)), xz, xz]

end

end X86.Pilot.NC39BI83

namespace X86.Pilot.NC39BO254

open X86.Sym X86.Model X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel
open X86.Pilot.NC39Model

@[expose] public section

theorem w254_w : allWithin (run code jumps cuts 254 S254) [(1, 0, 24)] = true := by decide +kernel

variable [AllocModel] [XHostV]

/-- **The store of `out[b]`**: the next block's head, or the return. -/
theorem o254OkW {k : Nat} (hp : Placed code k) : NC39Iface.O254OkW k := by
  intro m hpre b p st hO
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
  have hO0 := out_nat hpre hs hb (o := 0) (by decide)
  rw [BitVec.add_zero] at hO0
  have hie : 24 * (b - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by omega
  have hmO : Mapped st.data.dmem (outE m b) 24 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m b) (n' := 24) (by omega) (by omega)).of_kept hB.cf.kept
  have hnO : NoWrap (outE m b) 24 := by unfold NoWrap; omega
  have aGO : Apart (G m) 336 (outE m b) 24 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(G m, 336), (outE m b, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aGO)
  have hld : ∀ o, o + 8 ≤ 336 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hb64 : b < 2 ^ 64 := by omega
  have hm : Match E S254 st.data := by
    have h0 : Match E (init [336, 24] ptrs) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ (ptrs_ok rfl hBk.rg)
      trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega_only [g3])).withAlias ?_
    rw [Env.base_eq (b := outE m b) (n := 24) rfl]
    show BinOp.apply .add .W64 (E.load 0 104 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.load 0 112 8)
      (BinOp.apply .mul .W64 (E.load 0 112 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [hld 104 (by decide), hld 112 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 104) = _ from
      hBk.w104, show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from hO.w112, oA_val,
      ofNat_toNat_lt hb64]
    simp [outE]
  have hcond : ∀ c : Bool,
      (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 112 8) (.lit 1)) (.load 0 120 8))).eval E = c →
      (c = true ↔ b + 1 ≠ eOf m) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64] at hc
    rw [← hc, hld 112 (by decide), hld 120 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from
      hO.w112, show word st.data.dmem (G m + BitVec.ofNat 64 120) = _ from hBk.w120, ← BitVec.ofNat_add]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    constructor
    · intro h h'; exact h (by rw [h']; exact (toN _).symm)
    · intro h h'
      apply h
      have := congrArg BitVec.toNat h'
      rwa [ofNat_toNat_lt (by omega)] at this
  have after : ∀ (S : SState) (st1 : MachineState), Match E S st1.data →
      writesWithin S [(1, 0, 24)] = true → S.regions = [336, 24] → memIs S 1 outW = true →
      Bs m (b + 1) st1.data := by
    intro S st1 hm1 hww hrr hmi
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (outE m b) 24) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨w, hw', b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        subst hw'
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        rw [inRange_iff hnO]
        simp only at h1 h2
        omega
    have hw1 : ∀ o v, o + 8 ≤ 24 → (o, v) ∈ outW →
        word st1.data.dmem (outE m b + BitVec.ofNat 64 o) = v.eval E := fun o v ho hov => by
      rw [hm1.word hwf (r := 1) (o := o) (sz := 24) (by rw [hrr]; rfl) rfl ho, mem_of hmi hov]
    refine bs_store hpre hBk hO.vals hf ?_ ?_ ?_ hm1.df (hm1.kept hwf)
    · have := hw1 0 (.load 0 32 8) (by decide) (by simp [outW])
      rw [BitVec.add_zero] at this
      rw [this]
      exact (hld 32 (by decide)).trans hBk.acc.cap
    · rw [hw1 8 (.load 0 16 8) (by decide) (by simp [outW])]
      exact (hld 16 (by decide)).trans hBk.acc.ptr
    · rw [hw1 16 (.reg .rsi) (by decide) (by simp [outW])]
      exact hO.rsi
  refine walk_thenWX hp w254 hwf (by walk_ret)
    (allWithin_box w254 w254_w (r := 1) (lo := 0) (hi := 24) rfl (by decide) (wtOut hpre hs hb)) hO.pc hm ⟨fun st1
        ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split w254_0 with hpt hrg hmi hww hrr
    have hne := (hcond _ hc.1).mp rfl
    refine ⟨hpc1, by omega, by omega, after _ st1 hm1 hww hrr hmi, rg_of hm1 rfl hpt, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm1.regs .r14 _ (regs_of hrg (s := .bin .add .W64 (.load 0 112 8) (.lit 1)) (by simp))]
      show BinOp.apply .add .W64 (E.load 0 112 8) (BitVec.ofNat 64 1) = _
      rw [hld 112 (by decide), show word st.data.dmem (G m + BitVec.ofNat 64 112) = _ from hO.w112]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 128 8) (by simp))]
      exact (hld 128 (by decide)).trans hBk.w128
    · rw [hm1.regs .rdx _ (regs_of hrg (s := .load 0 120 8) (by simp))]
      exact (hld 120 (by decide)).trans hBk.w120
    · rw [hm1.regs .r15 _ (regs_of hrg (s := .load 0 104 8) (by simp))]
      exact (hld 104 (by decide)).trans hBk.w104
    · rw [hm1.regs .rcx _ (regs_of hrg (s := .lit 9223372036854775801) (by simp))]
      rfl
  · ok_split w254_1 with hsp1 hpop hmi1 hww1 hrr1
    have he : b + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hBs := after _ st1 hm1 hww1 hrr1 hmi1
    rw [he] at hBs
    refine ⟨exit_ret (r := 0) rfl hmG (o := 328) (by decide)
      (hB.cf.word_at (o := 328) (v := word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 336) (by rw [← g_add m, BitVec.add_assoc]; rfl), hBs.done, hBs.frame,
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

end X86.Pilot.NC39BO254
