module

public import X86.Pilot.NewCall0CSteps33
import all X86.Pilot.NewCall0CW1788
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: back from a table's columns (1825)

`s1825`: an error to 1790 (`nr_tq`), the next table (1820), or past the last the public input's `sample` (1833).
-/

namespace X86.Pilot.NewCall0CSteps34

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1788 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12
  X86.Pilot.NewCall0CSteps17

@[expose] public section

variable [AllocModel] [XHost]

/-- **Back from table `w - 2`'s columns** (1825 to 1790, 1820 or 1833). -/
theorem s1825 {k : Nat} (hp : Placed code k)
    (hsm : Spec (Labels.label X86.Code.F.Sample_2.sym) SpongeSample.PreImg SpongeSample.Post) : S1825 k := by
  intro m hpre hc i d0 w st h0 hX
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1833)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1825c st.data := mS hpre hX.cb _
  obtain ⟨r, v, hTQ, hok, her⟩ := hX.tq
  have hw := hX.w8
  have h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 w := hX.r15
  ok_split w1825c_ok with kp0 sp0 mem0 rg0 kp1 r151 sp1 mem1 rg1 kp2 di2 r122 r152 sp2 ra2 rg2 ww2
  walk_open hp w1825c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- an error
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = true at h
    rw [Bool.not_eq_true'] at h
    have hax := neM h
    have hn : tqW m i v (w - 1) = none := by
      cases e : tqW m i v (w - 1) with
      | none => rfl
      | some y => exact absurd (hok y e).1 hax
    have he := hm1.dmem_eq hwf mem0
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp0 (q := .rbx) (by simp)
    exact .done _ (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)),
      nr_tq hTQ (tqW_none hn (by omega)), by rw [he, hbx]; exact hTQ.hs.blk, by rw [he]; exact hTQ.hs.hb,
      by rw [he, hbx]; exact hTQ.hs.ap, ⟨_, hTQ.vf.toVH.same he hbx⟩,
      by rw [he, reg_all hm1 kp0 (q := .r14) (by simp)]; exact hTQ.r14, by rw [he]; exact hTQ.w56⟩)
  · -- the next table
    have h := hc1.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, tqW m i v (w - 1) = some y := by
      cases e : tqW m i v (w - 1) with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hj := hc1.1
    change (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 8))) = true at hj
    rw [h15, add_ofNat] at hj
    have hw7 : w ≠ 7 := fun e => by
      subst e
      exact absurd hj (by decide)
    have he := hm1.dmem_eq hwf mem1
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp1 (q := .rbx) (by simp)
    refine .done _ (.inr (.inl ⟨hpc1, cb_dmem hX.cb he hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 16)),
      by omega, (reg_all hm1 kp1 (q := .r13) (by simp)).trans hX.r13, by omega, ?_,
      ⟨r, v, y, hTQ.same hpre hX.cb he hbx (reg_all hm1 kp1 (q := .r14) (by simp))
        (reg_all hm1 kp1 (q := .rbp) (by simp)), by rw [show w + 1 - 2 = w - 1 by omega]; exact hy,
        by rw [he]; exact (hok y hy).2⟩, by rw [he]; exact hX.tw⟩))
    refine (reg_of hm1 r151).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
    rw [h15, add_ofNat]
  · -- past the last: the public input's `sample`
    have h := hc1.2.1
    change (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 18446744073709551615))) = false at h
    rw [Bool.not_eq_false'] at h
    have hax := eqM h
    obtain ⟨y, hy⟩ : ∃ y, tqW m i v (w - 1) = some y := by
      cases e : tqW m i v (w - 1) with
      | none => exact absurd hax (her e)
      | some y => exact ⟨y, rfl⟩
    have hj := hc1.1
    change (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 8))) = false at hj
    rw [h15, add_ofNat] at hj
    have hw7 : w = 7 := by
      rcases (show w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hj (by decide)
    subst hw7
    have hf1 := frR hm1 hwf ww2 (r := 0) rfl (by decide)
    have hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := reg_all hm1 kp2 (q := .rbx) (by simp)
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := reg_all hm1 kp2 (q := .r14) (by simp)
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp2 (q := .rbp) (by simp)
    exact smp_call hsm hpre hc h0 hX.cb (hok y hy).2 (lim := [(0, 8, 16)]) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) ((reg_of hm1 di2).trans (eval_ptr rfl 1232)) hpc1
      fun st2 hpc2 hB2 hcs hf2 _ hk2 hlv2 hT2 _ => .done _ (.inr (.inr ⟨hpc2, hB2,
        (hcs .r12 rfl).trans ((reg_of hm1 r122).trans (eval_ptr rfl 1232)),
        (hcs .r13 rfl).trans ((reg_all hm1 kp2 (q := .r13) (by simp)).trans hX.r13),
        ⟨r, v, smp1 y, hTQ.keep hpre hX.cb hf2 (fun q hq => .inl (hq.elim
          (tqok_lim hpre (lim := [(0, 8, 16)]) (by decide)) (tqok_skw hpre))) hk2 hlv2 ((hcs .rbx rfl).trans hbx)
          ((hcs .r14 rfl).trans h14) ((hcs .rbp rfl).trans hbp), by rw [tq1, show (6 : Nat) = 7 - 1 from rfl, hy]; rfl,
          hT2⟩⟩))

end

end X86.Pilot.NewCall0CSteps34
