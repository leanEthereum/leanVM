module

public import X86.Pilot.NC39BE79

/-!
# `eq_sums`' fold block task: back from `block`

The store of an empty block, else the first fold index's head with `&rows`, `hi` and `&hi` stored (`a68Ok`).
-/

namespace X86.Pilot.NC39BA68

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39BKit
open X86.Pilot.NC39BW X86.Pilot.NC39BE79 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- No fold index folded: every slot zero. -/
theorem isv_lo (m : MachineData) (b t : Nat) : isv m b (loB m b) t = 0 := by
  simp only [isv, Nat.sub_self, xv]

/-- **Back from `block`**: the store of an empty block, else the first fold index's head. -/
theorem a68Ok {k : Nat} (hp : Placed code k) : NC39Iface.A68Ok k := by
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
  refine walk_then hp w68 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · ok_split w68_0 with hpt hkp hrg hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf := frL_walk (m := m) hm1 hwf hww rfl rfl
    refine ⟨.inl ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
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
    refine ⟨.inr ?_, NC39Iface.Lv.all (live_frL hpre hf (by decide))⟩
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
