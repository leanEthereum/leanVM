module

public import X86.Pilot.NewCall0CSteps15
public import X86.Pilot.NewCall0CLyK
import all X86.Pilot.NewCall0CW1612
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's layers started (1652)

`s1652`: `skip_scalars(2)` failed, to the heights' free with the replay failed; below two rows refuted (`bsum_ge`);
else the point empty (frame 480 to 504), the layers' loop at `t = 0` with all `busDepth` layers left (`lc_pos`).
-/

namespace X86.Pilot.NewCall0CSteps16

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1612 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12

@[expose] public section

variable [AllocModel] [XHost]

/-- **Back from `skip_scalars(2)`** (1652 to 1615 or 1661). -/
theorem s1652 {k : Nat} (hp : Placed code k) : S1652 k := by
  intro m hpre hc i d0 _ st h0 hX
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1743)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1652c st.data := m0 hpre hX.cb hX.r13 hX.r14 _
  have hmR := (mapR hpre hX.cb.cf.kept).1
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  have hs := hX.hs
  have hb6 := bsum_le hs.lm.2 hs.lb.2 hs.ck (c := 6) (Nat.le_refl 6)
  have hlt : bsum (cIn m i) 6 < 2 ^ 64 := by omega
  have h3 := NewCall0CSteps14.bsum_ge (cIn m i)
  have hdp : busDepth (szOf m i) = lc (bsum (cIn m i) 6) := by rw [busDepth, busRows_szOf]
  obtain ⟨y, hy⟩ := hX.y4
  ok_split w1652c_ok with kp0 di0 bp0 mem0 sp0 r130 r140 rg0 kp1 ax1 si1 r141 sp1 r131 rg1 ra1 ww1 di1 kp2 ax2 r142
    sp2 r132 rg2 w480 w488 w496 ww2
  walk_open hp w1652c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- an error: the heights' free
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : rp7 m i = none := by
      cases e : rp7 m i with
      | none => rfl
      | some y7 => exact absurd (hX.ok y7 e).1 hax
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    exact .done _ (.inl (x1615_nr hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) ((reg_of hm1 bp0).trans hX.rbp.symm)
      (reg_all hm1 kp0 (q := .rbx) (by simp)) ((reg_of hm1 di0).trans (load_eq (r := 0) rfl hmR (by decide)))
      (chRes_none (hs.rpl7_none hy hX.dp hn))))
  · -- below two rows: refuted
    have h := hc1.1
    change CmpOp.apply .ult .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 2) = true at h
    rw [hX.r15] at h
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 2 < 2 ^ Width.W64.bits by decide)] at h
    omega
  · -- the layers' loop
    have h := hc1.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨x7, h7⟩ : ∃ y, rp7 m i = some y := by
      cases e : rp7 m i with
      | none => exact absurd (hax.symm.trans (hX.er e)) (by decide)
      | some y => exact ⟨y, rfl⟩
    have hT := (hX.ok x7 h7).2
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 : live st1.data.dmem = live st.data.dmem := fw_lv hpre (lim := [(0, 480, 504)]) (by decide) hf1
    have hr0 : w1652c.S2.regions[0]? = some 3392 := by rw [rg2]; rfl
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp2 (q := .rbx) (by simp)
    have hdpos : 0 < busDepth (szOf m i) := by rw [hdp]; exact lc_pos (by omega)
    refine .done _ (.inr (.inr ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww2 rfl (by decide)
      ((reg_of hm1 sp2).trans (eval_ptr rfl 16)), by omega,
      ⟨busDepth (szOf m i), [], x7, ⟨x7, h7, hdpos, by omega, Nat.le_refl _, rfl⟩, ?_,
        hT.keep hpre hf1 fun q hq => .inl (by have := limL_in (lim := [(0, 480, 504)]) (by decide) hq; omega),
        VF.nil ?_ ?_⟩,
      ⟨y, hy⟩, hX.dp, hs.toL.keepF hpre hX.cb (lim := [(0, 480, 504)]) (by decide) hf1 hk1 hlv1 hbx
        (reg_all hm1 kp2 (q := .r12) (by simp))⟩))
    · rw [(reg_of hm1 r142).trans (load_eq (r := 0) rfl hmR (by decide)), hX.w80]
    · unfold vA
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w480]
      rfl
    · unfold vA
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Sym.Match.word hm1 hwf hr0 rfl (by decide), w496]
      rfl

end

end X86.Pilot.NewCall0CSteps16
