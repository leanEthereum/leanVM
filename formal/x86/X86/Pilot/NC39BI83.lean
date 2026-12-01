module

public import X86.Pilot.NC39BE79

/-!
# `eq_sums`' fold block task: a fold index's head

Its rows `rows i..min(hi.len(), rows (i + 1))` (`h0S_eval`, `h1S_eval`); none, its end; else its first row's head
with `&lo`, `&columns`, `&lo_bits` and the rows' end stored (`i83Ok`).
-/

namespace X86.Pilot.NC39BI83

open X86.Sym X86.Model X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel

@[expose] public section

theorem h0S_eval [Labels] {E : Env} {m : MachineData} {i : Nat} (hr : E.load 1 0 8 = rowsW m)
    (hx : E.regs .rax = BitVec.ofNat 64 i) : h0S.eval E = h0W m i := by
  show BinOp.apply .mul .W64 (E.load 1 0 8) (E.regs .rax) = _
  rw [hr, hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

theorem i1S_eval [Labels] {E : Env} {i : Nat} (hx : E.regs .rax = BitVec.ofNat 64 i) :
    i1S.eval E = BitVec.ofNat 64 (i + 1) := by
  show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 1) = _
  rw [hx]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem h1S_eval [Labels] {E : Env} {m : MachineData} {i : Nat} (hr : E.load 1 0 8 = rowsW m)
    (hl : E.load 2 16 8 = hiLW m) (hx : E.regs .rax = BitVec.ofNat 64 i) : h1S.eval E = h1W m i := by
  have e : r1S.eval E = rowsW m * (BitVec.ofNat 64 i + 1) := by
    show BinOp.apply .mul .W64 (E.load 1 0 8) (BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 1)) = _
    rw [hr, hx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  show (if (SBool.cmp .ult .W64 (.load 2 16 8) r1S).eval E = true then E.load 2 16 8 else r1S.eval E) = _
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [show (Sym.load 2 16 8).eval E = E.load 2 16 8 from rfl, hl, e]
  unfold h1W
  by_cases hc : hiLW m < rowsW m * (BitVec.ofNat 64 i + 1)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp only [BitVec.ult, decide_eq_true_eq, ite_eq_left_iff]
    intro h
    exact absurd ((BitVec.lt_def).mp hc) h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp only [BitVec.ult, decide_eq_true_eq, ite_eq_right_iff]
    intro h
    exact absurd ((BitVec.lt_def).mpr h) hc

theorem xz (x : V) : x ^^^ 0 = x := BitVec.xor_zero

section
variable [XHostV]

/-- One more fold index folded. -/
theorem isv_succ (m : MachineData) {b i : Nat} (hi : loB m b ≤ i) (t : Nat) :
    isv m b (i + 1) t = isv m b i t ^^^ hs m i (h1 m i) t := by
  unfold isv
  rw [show i + 1 - loB m b = (i - loB m b) + 1 by omega, xv, show loB m b + (i - loB m b) = i by omega]

/-- No row of `i` folded. -/
theorem hs_h0 (m : MachineData) (i t : Nat) : hs m i (h0 m i) t = 0 := by
  simp only [hs, Nat.sub_self, xv]

/-- A fold index with no rows adds nothing. -/
theorem hs_empty (m : MachineData) {i : Nat} (h : h1 m i ≤ h0 m i) (t : Nat) : hs m i (h1 m i) t = 0 := by
  simp only [hs, show h1 m i - h0 m i = 0 by omega, xv]

end

variable [AllocModel] [XHostV]

/-- **A fold index's head**: its end when it has no rows, else its first row's head. -/
theorem i83Ok {k : Nat} (hp : Placed code k) : NC39Iface.I83Ok k := by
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
  refine walk_then hp w83 hwf (by walk_ret) hI.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · ok_split w83_0 with hpt hkp hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    refine ⟨.inl ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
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
    refine ⟨.inr ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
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
