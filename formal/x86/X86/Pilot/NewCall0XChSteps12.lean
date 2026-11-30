module

public import X86.Pilot.NewCall0XChSteps11
public import X86.Pilot.NewCall0XChAl2
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the digests' copy

`t334`: hash `k`'s first 16 bytes to the digests' block, the next, or `free` of the hashes.
-/

namespace X86.Pilot.NewCall0XChSteps12

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XChSteps5 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChSteps11
  X86.Pilot.NewCall0XChAl2

@[expose] public section

theorem w334_rg0 : w334.S0.regions = [3392, 16, 16] := by decide +kernel

variable [AllocModel] [XHost]

/-- **A digest's copy** (334 to 334 or 367). -/
theorem t334 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : T334 k := by
  intro m hpre _ i d0 ⟨f, k'⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hY := hX.yh
  have hB := hY.yr.yb.xh.xb
  have hFh := hY.blk.1
  have hFg := hX.gblk.1
  have hnh := hFh.nw
  unfold NoWrap at hnh
  have hng := hFg.nw
  unfold NoWrap at hng
  have hlt := hX.lt
  have hn58 := nR_le m i f
  have ha : (st.data.regs.get64 .r15 + BitVec.ofNat 64 (32 * k')).toNat =
      (st.data.regs.get64 .r15).toNat + 32 * k' := toNat_add_ofNat _ _ (by omega)
  have ha' : (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')).toNat =
      (st.data.regs.get64 .rbx).toNat + 16 * k' := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .r15 + BitVec.ofNat 64 (32 * k'), 16),
    (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k'), 16)] (fun _ => 0) (Host.addrOf (k + 367)).toBitVec
  have hwf : E.WF := env2 hpre hB hFh ha (by omega) (by decide) hFg ha' (by omega) (by decide) hX.sepH.symm _ _
  have hm : Match E I334 st.data := by
    have h0 : Match E (init [3392, 16, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias ?_).withAlias ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .mul .W64 (st.data.regs.get64 .rax)
        (BitVec.ofNat 64 2)) = _
      rw [hX.rax, Env.base_eq (b := st.data.regs.get64 .r15 + BitVec.ofNat 64 (32 * k')) (n := 16) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, show 16 * k' * 2 = 32 * k' by omega]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rax) = _
      rw [hX.rax, Env.base_eq (b := st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')) (n := 16) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
  ok_split w334_ok with kp0 ax0 cx0 sp0 m20 m28 ww0 kp2 di2 bp2 sp2 ra2 m22 m282 ww2 rg2
  have hsub : (E.regs .rcx - 1#64).toNat = nR m i f - k' - 1 := by
    show (st.data.regs.get64 .rcx - 1#64).toNat = _
    rw [hX.rcx, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
    omega
  have hnw' : NoWrap (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')) 16 := (sub_ok hFg ha' (by omega)).2.1
  have hma : Mapped st.data.dmem (st.data.regs.get64 .r15 + BitVec.ofNat 64 (32 * k')) 16 :=
    (sub_ok hFh ha (by omega)).1
  have hrb := hY.yr.rb
  -- the first `k'` digests kept, digest `k'` copied
  have hcp : ∀ {S : SState} {st1 : MachineState} {lim0 : List (Nat × Nat × Nat)},
      Match E S st1.data → S.regions = [3392, 16, 16] → NewCall0XKit2.inF lim0 = true →
      SameOutside st.data.dmem st1.data.dmem (fun q => WW m lim0 q ∨
        InRange (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * k')) 16 q) →
      loadSym S.mem 2 0 8 = .load 1 0 8 → loadSym S.mem 2 8 8 = .load 1 8 8 →
      Mapped st1.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f) →
      DgAt m i f st1.data.dmem (st.data.regs.get64 .rbx) 16 (k' + 1) := by
    intro S st1 lim0 hm1 hrg hl hf1 h0 h8 hM1 t ht
    rcases Nat.lt_or_ge t k' with htk | htk
    · refine Eq.trans ?_ (hX.cp t htk)
      unfold bytesOf
      refine List.map_congr_left fun u hu => congrArg (fun o => Option.getD o 0) (hf1 _ fun hy => ?_)
      have hu := List.mem_range.mp hu
      have e1 : (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 u).toNat =
          (st.data.regs.get64 .rbx).toNat + (16 * t + u) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rcases hy with ⟨x, hx, h1, h2⟩ | hy
      · have := fresh_out hpre hB hFg.fresh (q := st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * t) +
          BitVec.ofNat 64 u) (by rw [inRange_iff hng, e1]; omega)
        have := List.all_eq_true.mp hl x hx
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        omega
      · rw [inRange_iff hnw', ha', e1] at hy
        omega
    · have htk' : t = k' := by omega
      subst htk'
      have hwf' := hwf
      have hM1' : Mapped st1.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (16 * t)) 16 := fun u hu => by
        rw [sub_eq hFg.nw ha' (by omega)]
        exact hM1 _ (by omega)
      rw [bytes16 hM1' hma (by
          have := hm1.word hwf (r := 2) (o := 0) (sz := 16) (by rw [hrg]; rfl) rfl (by omega)
          rw [BitVec.add_zero, h0] at this
          rw [this]
          exact (load_eq (r := 1) rfl hma (by decide)).trans (by rw [BitVec.add_zero]))
        (by
          have := hm1.word hwf (r := 2) (o := 8) (sz := 16) (by rw [hrg]; rfl) rfl (by omega)
          rw [h8] at this
          rw [this]
          exact load_eq (r := 1) rfl hma (by decide))]
      exact hY.dg t hlt
  walk_open0 hp w334 hwf hX.pc hm as st1 hm1 hc1 hpc1
  all_goals walk_conds at hc1
  · -- the next digest
    have hne : nR m i f - k' - 1 ≠ 0 := fun h0 => hc1 (BitVec.eq_of_toNat_eq (by rw [hsub, h0]; rfl))
    have hf1 := fr02 hm1 hwf (lim0 := []) (lim2 := [(2, 0, 16)]) ww0 (by decide) (by decide) hnw'
    have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [] q ∨
        InRange (st.data.regs.get64 .rbx) (16 * nR m i f) q :=
      hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hFg.nw ha' (by omega) h)
    have hk1 := hm1.kept hwf
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have c1 := chg_blk hpre hB hFg hf1' hk1 (by decide)
    have hfo : ∀ q, InRange (st.data.regs.get64 .rbx) (16 * nR m i f) q →
        q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
      have := fresh_out hpre hB hFg.fresh hq; omega
    have hyk := yk_or (yk_walk (m := m) (lim := []) (by decide)) (yk_out hfo)
    obtain ⟨hH1, hb1⟩ := hat_chg hpre hY.yr.yb c1 hyk (hb_apart fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.gblk)
    obtain ⟨hB1, hlv1⟩ := xb_blk hpre hB (by decide) hFg hf1' hk1 hm1.df hsp
    have hkf : ∀ {o n : Nat}, keepB [] o n = true → KF m _ o n := fun h =>
      kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)
    have h32 := kf_word hpre hf1' (hkf (o := 32) (by decide))
    have h40 := kf_word hpre hf1' (hkf (o := 40) (by decide))
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    obtain ⟨hOh, hkh⟩ := c1.ob hY.blk hb1 fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.sepH.symm
    have hFg1 : FB d0 st1.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f) := fbKeep hFg hk1 (by rw [hlv1])
    refine .done _ (.inl ⟨hpc1, ⟨⟨yb_chg hpre hY.yr.yb hB1 hH1 hf1' hyk hY.yr.yb.lt,
      (kf_word hpre hf1' (hkf (by decide))).trans hY.yr.f48,
      by rw [hr .r13 (by simp), hY.yr.r13]; unfold pR; rw [h32], hY.yr.ne,
      rb_chg c1 hrb h32 h40 hb1 fun x hx => by
        simp only [List.mem_singleton] at hx
        subst hx
        exact hX.sepG.symm⟩, by rw [hr .r14 (by simp)]; exact hY.r14,
      kf_ds hpre hf1' (hkf (o := 1216) (n := 16 * 58) (by decide)) hY.ends,
      (hr .r12 (by simp)).trans hY.r12, by rw [hr .r15 (by simp)]; exact hOh,
      by unfold pR cR; rw [hr .r15 (by simp), h32, h40]; exact hY.sepR,
      by rw [hr .r15 (by simp)]; exact dg_kb hkh (by decide) hY.dg⟩, by omega, ?_, ?_,
      by rw [hr .rbx (by simp)]; exact ⟨hFg1, by rw [hb1]; exact hX.gblk.2⟩,
      by rw [hr .rbx (by simp), hr .r15 (by simp)]; exact hX.sepH,
      by unfold pR cR; rw [hr .rbx (by simp), h32, h40]; exact hX.sepG,
      by rw [hr .rbx (by simp)]; exact hcp hm1 w334_rg0 (by decide) hf1 m20 m28 hFg1.map⟩)
    · rw [reg_of hm1 ax0]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      rw [hX.rax]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 16 + 16 * k' = 16 * (k' + 1) by omega]
    · rw [reg_of hm1 cx0]
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show (st.data.regs.get64 .rcx - BitVec.ofNat 64 1).toNat = (E.regs .rcx - 1#64).toNat from rfl, hsub,
        BitVec.toNat_ofNat]
      omega
  · -- no digest left with a nonzero count: refuted
    have hne : st.data.regs.get64 .r12 ≠ 0 := by
      rw [hY.r12]
      exact ofNat_ne (fun h => hY.yr.ne (List.eq_nil_of_length_eq_zero h)) (by omega)
    exact absurd hc1.1 (NewCall0XChKit2.and_self_ne hne)
  · -- the last digest, then `free` of the hashes
    have hn1 : k' + 1 = nR m i f := by
      have := congrArg BitVec.toNat hc1.2
      rw [hsub] at this
      simp only [BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl] at this
      omega
    have hf1 := fr02 hm1 hwf (lim0 := [(0, 8, 16)]) (lim2 := [(2, 0, 16)]) ww2 (by decide) (by decide) hnw'
    have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [(0, 8, 16)] q ∨
        InRange (st.data.regs.get64 .rbx) (16 * nR m i f) q :=
      hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hFg.nw ha' (by omega) h)
    have hk1 := hm1.kept hwf
    have c1 := chg_blk hpre hB hFg hf1' hk1 (by decide)
    have hfo : ∀ q, InRange (st.data.regs.get64 .rbx) (16 * nR m i f) q →
        q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
      have := fresh_out hpre hB hFg.fresh hq; omega
    have hyk1 := yk_or (yk_walk (m := m) (lim := [(0, 8, 16)]) (by decide)) (yk_out hfo)
    obtain ⟨hH1, hb1⟩ := hat_chg hpre hY.yr.yb c1 hyk1 (hb_apart fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.gblk)
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1' _ fun hy => by
      rcases hy with ⟨x, hx, h1, h2⟩ | hy
      · simp only [List.mem_singleton] at hx
        subst hx
        dsimp only at h1 h2
        exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
      · exact nin_ap hFg.rg hFg.nw base_nw hy (inRange_add base_nw hj)
    have hFg1 : FB d0 st1.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f) := fbKeep hFg hk1 (by rw [hlv1])
    have hOg1 : OB m i d0 st1.data.dmem (st.data.regs.get64 .rbx) (16 * nR m i f) :=
      ⟨hFg1, by rw [hb1]; exact hX.gblk.2⟩
    have hcp1 := hcp hm1 rg2 (by decide) hf1 m22 m282 hFg1.map
    rw [hn1] at hcp1
    obtain ⟨hFh1, hkh1⟩ := c1.fb hFh fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.sepH.symm
    have hsv : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp2 hq
    refine fc_call2 hfree hpre hB (lim := [(0, 8, 16)]) (by decide) hFh hFg
      (hf1'.mono fun q hq => hq.elim .inl fun h => .inr (.inr h)) hk1 hm1.df
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) (reg_of hm1 di2) hpc1 fun st2 hpc2 hB2 hcs hf2 hk2 hlv2 => ?_
    have c2 := chg_free hpre hB hFh1 hlv2 hk2 hf2
    have hfo2 := fo_free hpre hB hFh1 (s := stack)
    have hyk2 := yk_out (m := m) hfo2
    obtain ⟨hH2, hb2⟩ := c2.hat hH1 (fun k hk => kf_miss hpre hyk2.hd k hk) fun x hx y hy hne => by
      simp only [List.mem_singleton] at hx
      subst hx
      unfold HB at hb1
      rw [hb1] at hy
      exact (hY.blk.2 y hy hne).symm
    have c := chg_trans c1 c2
    have hyk := yk_or hyk1 hyk2
    have hkf : ∀ {o n : Nat}, keepB [(0, 8, 16)] o n = true → KF m _ o n := fun h =>
      kf_or (kf_or (kf_walk h) (kf_out hfo (keepB_of h).1)) (kf_out hfo2 (keepB_of h).1)
    have h32 := kf_word hpre c.sf (hkf (o := 32) (by decide))
    have h40 := kf_word hpre c.sf (hkf (o := 40) (by decide))
    obtain ⟨hOg2, hkg2⟩ := c2.ob hOg1 hb2 fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact hX.sepH
    have hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h <;> subst h <;> rfl)).trans (hsv q hq)
    refine .done _ (.inr ⟨hpc2, ⟨⟨yb_chg hpre hY.yr.yb hB2 hH2 c.sf hyk hY.yr.yb.lt,
      (kf_word hpre c.sf (hkf (by decide))).trans hY.yr.f48,
      by rw [hr .r13 (by simp), hY.yr.r13]; unfold pR; rw [h32], hY.yr.ne,
      rb_chg c hrb h32 h40 (hb2.trans hb1) fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hX.sepG.symm
        · exact hY.sepR.symm⟩,
      (hcs .rbp rfl).trans ((reg_of hm1 bp2).trans hY.r12),
      by rw [hr .rbx (by simp)]; exact hOg2,
      by unfold pR cR; rw [hr .rbx (by simp), h32, h40]; exact hX.sepG,
      by rw [hr .rbx (by simp)]; exact dg_kb hkg2 (by decide) hcp1⟩, by rw [hr .r14 (by simp)]; exact hY.r14,
      kf_ds hpre c.sf (hkf (o := 1216) (n := 16 * 58) (by decide)) hY.ends,
      (hr .r12 (by simp)).trans hY.r12⟩)

end

end X86.Pilot.NewCall0XChSteps12
