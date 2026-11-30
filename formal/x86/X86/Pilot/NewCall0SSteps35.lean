module

public import X86.Pilot.NewCall0SSteps33
import all X86.Pilot.NewCall0SW654
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): back from a FORS node

`s740`: the next height (682), or after the tree's top its root stored at the tree's slot `1216 + 16 c` (the walk
`w740b`, the tree bounded) and the next tree (654) or, after the last, the roots' copy to 2240 (`memcpy`, 761).
-/

namespace X86.Pilot.NewCall0SSteps35

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.NewCall0SKit4
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit19 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps4
  X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps33 X86.Pilot.NewCall0SW654

@[expose] public section

theorem addC_lit : ∀ n < 11,
    CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n) = decide (n ≠ 0) := by
  decide +kernel

theorem fpA_add (T : BitVec 64) (c z a : Nat) :
    BitVec.ofNat 64 a + fpA T c z = T + BitVec.ofNat 64 (64 + 176 * c + 16 * z + a) := by
  rw [fpA, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
theorem hsF_succ (d : DataMem) (T : BitVec 64) (c : Nat) : hsF d T (c + 1) = hsNode d T c 10 (hsF d T c) := by
  simp only [hsF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]


/-- **Back from a FORS node** (740 to 682, 654 or 761). -/
theorem s740 {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    S740 k := by
  intro m hpre hP i d0 ⟨c, z⟩ st hX
  dsimp only at hX ⊢
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc := hX.fz.ft.lt
  have hz1 := hX.fz.lo
  have hz10 := hX.fz.hi
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 761)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have Ws : ∀ p ∈ [(16, BitVec.ofNat 64 (10 - z)), (24, BitVec.ofNat 64 (leafS m.dmem (sT m i) c)),
      (48, BitVec.ofNat 64 c), (72, fpA (sT m i) c 0)], word st.data.dmem (R m + BitVec.ofNat 64 (16 + p.1)) = p.2 :=
    fun p hp => by rw [← sp_r]; exact hX.fz.ws p hp
  have h64 : E.load 0 64 8 = BitVec.ofNat 64 c :=
    (L 64 (by decide)).trans (Ws (48, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h88 : E.load 0 88 8 = fpA (sT m i) c 0 :=
    (L 88 (by decide)).trans (Ws (72, _)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (10 - z) := hX.r15
  have hm : Match E S740b st.data := by
    have h0 : Match E (init [3392] [(.r13, .ptr 0 912), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 896)).trans (eval_ptr rfl 912).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withBound ?_
    show (E.load 0 64 8).toNat < 24
    rw [h64, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc
  ok_split w740b_ok with k0 bx0 sp0 r120 r130 r140 r150 l320 ww0 rg0 k1 bx1 dx1 sp1 r121 r131 r151 so1 ww1 rg1
    k2 bx2 dx2 si2 di2 sp2 r122 r132 r152 ra2 so2 ww2 rg2
  walk_open hp w740b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, h64, hr15, NewCall0XSteps5.add_lit,
    addC_lit (10 - z) (by omega), eqN, BitVec.toNat_ofNat, Nat.reducePow, Bool.not_eq_true', Bool.not_eq_false',
    decide_eq_false_iff_not, decide_eq_true_eq] at hc1
  all_goals have hmR1 := (mapR hpre (hkm.trans (hm1.kept hwf))).1
  · -- The next height.
    have hz : z < 10 := by omega_only [hc1, hz10]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 32, 40)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 32, 40)]) :=
      hf1.mono fun q hq => wz_of_wy (by decide) hq
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w740b.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg0]; rfl) rfl ho
    have hFm := ftm_wz hpre hfz hX.fz.ft (by decide) (by decide) (by decide) (by decide)
    refine .done _ (.inl ⟨hpc1, by rw [Nat.add_sub_cancel]; exact sh_walk hpre hX.sh hm1 hwf ww0 (by decide) hsp,
      ⟨⟨⟨hFm.ws, hFm.lv, (reg_all hm1 k0 (q := .rbp) (by simp)).trans hX.rbp,
        (reg_of hm1 r130).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩, hFm.lt, hFm.tr, hFm.lf, hFm.rt,
        (reg_of hm1 bx0).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
        (reg_of hm1 r150).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)⟩, by omega, by omega, ?_, ?_, ?_⟩,
      by rw [Nat.add_sub_cancel, bytes_wz hpre hfz (by decide)]; exact hX.cur,
      (reg_of hm1 r130).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩)
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp only
      · rw [sp_r, W 32 (by decide), l320]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) (E.regs .r15) = _
        rw [hr15]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [word_wz hpre hfz (by decide), sp_r]
        exact Ws (24, _) (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [word_wz hpre hfz (by decide), sp_r]
        exact Ws (48, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [word_wz hpre hfz (by decide), sp_r]
        exact Ws (72, _) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · rw [reg_of hm1 r140]
      show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r14 = BitVec.ofNat 64 z from hX.fz.r14, NewCall0XSteps5.add_lit]
    · rw [reg_of hm1 r120]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .r12) = _
      rw [show E.regs .r12 = fpA (sT m i) c (z - 1) from hX.fz.r12]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [fpA_add, fpA, show 64 + 176 * c + 16 * (z - 1) + 16 = 64 + 176 * c + 16 * (z + 1 - 1) by omega]
  · -- The tree's root stored, the next tree.
    have hz : z = 10 := by omega_only [hc1, hz10]
    have hc2 : c + 1 < 24 := by omega_only [hc1, hc]
    subst hz
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 32, 40), (0, 1232, 1616)]) :=
      frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 32, 40), (0, 1232, 1616)]) :=
      hf1.mono fun q hq => wz_of_wy (by decide) hq
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp1).trans (eval_ptr rfl 16)
    have hft := hX.fz.ft
    have hrt : RtAt m i st1.data.dmem (SP m + BitVec.ofNat 64 1216) (c + 1) := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes_ld hm1 hwf (by rw [rg1]; rfl) hmR hmR1 so1 h64 hc (by decide) (by decide) (k := c') (by omega)]
      split
      · rename_i h
        subst h
        rw [show R m + BitVec.ofNat 64 912 = SP m + BitVec.ofNat 64 896 from (sp_r m 896).symm]
        exact hX.cur
      · rename_i h
        rw [← e]
        exact hft.rt c' (by omega)
    refine .done _ (.inr (.inl ⟨hpc1, by rw [hsF_succ]; exact sh_walk hpre hX.sh hm1 hwf ww1 (by decide) hsp,
      ⟨⟨ws_wz hpre hfz hft.ws (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide),
        lv_wz hpre hfz (by decide) hft.lv,
        (reg_all hm1 k1 (q := .rbp) (by simp)).trans hX.rbp,
        (reg_of hm1 r131).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm)⟩, hc2,
        by rw [bytes_wz hpre hfz (by decide)]; exact hft.tr, by rw [bytes_wz hpre hfz (by decide)]; exact hft.lf, hrt,
        (reg_of hm1 bx1).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm),
        (reg_of hm1 r151).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm)⟩, ?_, ?_⟩))
    · rw [reg_of hm1 dx1]
      show BinOp.apply .add .W64 (E.load 0 64 8) (BitVec.ofNat 64 1) = _
      rw [h64, NewCall0XSteps5.add_lit]
    · rw [reg_of hm1 r121]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 176) (E.load 0 88 8) = _
      rw [h88]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [fpA_add, fpA, show 64 + 176 * c + 16 * 0 + 176 = 64 + 176 * (c + 1) + 16 * 0 by omega]
  · -- The last tree's root stored, the roots' copy.
    have hz : z = 10 := by omega_only [hc1, hz10]
    have hc23 : c = 23 := by omega_only [hc1, hc]
    subst hz hc23
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 32, 40), (0, 1232, 1616)]) :=
      frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hft := hX.fz.ft
    have hrt : RtAt m i st1.data.dmem (SP m + BitVec.ofNat 64 1216) 24 := fun c' hc' => by
      have e : SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * c') = R m + BitVec.ofNat 64 (1232 + 16 * c') := by
        rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, slot_bytes_ld hm1 hwf (by rw [rg2]; rfl) hmR hmR1 so2 h64 hc (by decide) (by decide) (k := c') hc']
      split
      · rename_i h
        subst h
        rw [show R m + BitVec.ofNat 64 912 = SP m + BitVec.ofNat 64 896 from (sp_r m 896).symm]
        exact hX.cur
      · rename_i h
        rw [← e]
        exact hft.rt c' (by omega)
    refine cpy_call (od := 2240) (os := 1216) (n := 384) hpre hX.sh hf1
      (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp2).trans (eval_ptr rfl 8))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ((reg_of hm1 di2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
      ((reg_of hm1 si2).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) (by rw [reg_of hm1 dx2]; rfl) hmc hpc1
      fun st2 hpc2 _ hsh hb hcs hfn _ => .done _ (.inr (.inr ?_))
    have hf2 : SameOutside st1.data.dmem st2.data.dmem (WZ m [(0, 2256, 2640)]) := hfn.mono fun q hq => by
      rcases hq with hq | hq
      · exact .inl ⟨(0, 2256, 2640), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact .inr (.inl (by omega))
    have hfA : SameOutside st.data.dmem st2.data.dmem
        (WZ m [(0, 8, 16), (0, 32, 40), (0, 1232, 1616), (0, 2256, 2640)]) := (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
    exact ⟨hpc2, by rw [hsF_succ]; exact hsh, ⟨ws_wz hpre hfA hft.ws
      (by simp only [tF, List.all_cons, List.all_nil, Bool.and_true]; decide), lv_wz hpre hfA (by decide) hft.lv,
      (hcs .rbp rfl).trans ((reg_all hm1 k2 (q := .rbp) (by simp)).trans hX.rbp),
      (hcs .r13 rfl).trans ((reg_of hm1 r132).trans ((eval_ptr rfl 912).trans (sp_r m 896).symm))⟩,
      by rw [bytes_wz hpre hfA (by decide)]; exact hft.tr, by rw [bytes_wz hpre hfA (by decide)]; exact hft.lf,
      rt_wz hpre hf2 (Nat.le_refl _) (by decide) hrt,
      fun c' hc' => by
        rw [bytes_sub_eq hb (j := 16 * c') (w := 16) (by omega)]
        exact hrt c' hc',
      (hcs .rbx rfl).trans ((reg_of hm1 bx2).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
      (hcs .r12 rfl).trans ((reg_of hm1 r122).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
      (hcs .r15 rfl).trans ((reg_of hm1 r152).trans ((eval_ptr rfl 272).trans (sp_r m 256).symm))⟩

end

end X86.Pilot.NewCall0SSteps35
