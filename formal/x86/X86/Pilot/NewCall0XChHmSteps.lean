module

public import X86.Pilot.NewCall0XChHm
public import X86.Pilot.SdTail
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the hashes

`t478`: the zero fill's next 32 bytes, or past it `hash_many` of the batch into the hashes' block.
-/

namespace X86.Pilot.NewCall0XChHmSteps

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChHm X86.Pilot.NewCall0XChHmLab
  X86.Pilot.NewCall0XChLen X86.Pilot.NewCall0XChHmDg
open X86.Pilot.KeccakF (tbl)

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- **The zero fill and `hash_many`** (478 to 478 or 317). -/
theorem t478 {k : Nat} (hp : Placed code k)
    (hhm : Spec (Labels.label X86.Code.F.Lanes_hash_many_from_state_uninit.sym) HashMany.Pre HashMany.Post)
    (hL : Lab) (htop : Sd.TopOk) : T478 k := by
  intro m hpre hx i d0 ⟨f, o⟩ st h0 hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.yd.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hF := hX.blk.1
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hlt := hX.lt
  have hn58 := nR_le m i f
  have ha : (st.data.regs.get64 .r15 + st.data.regs.get64 .rax).toNat =
      (st.data.regs.get64 .r15).toNat + 32 * o := by
    rw [hX.rax]; exact toNat_add_ofNat _ _ (by omega)
  have hnw1 : NoWrap (st.data.regs.get64 .r15 + st.data.regs.get64 .rax) 32 := by unfold NoWrap; rw [ha]; omega
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .r15 + st.data.regs.get64 .rax, 32)]
    (fun _ => 0) (Host.addrOf (k + 317)).toBitVec
  have hwf : E.WF := env1 hpre hB hF ha (by omega) (by decide) _ _
  have hm : Match E I478 st.data := by
    have h0' : Match E (init [3392, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .rax) = _
    rw [Env.base_eq (b := st.data.regs.get64 .r15 + st.data.regs.get64 .rax) (n := 32) rfl,
      show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hfo : ∀ q, InRange (st.data.regs.get64 .r15) (32 * nR m i f) q →
      q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
    have := fresh_out hpre hB hF.fresh hq; omega
  have hLap : ∀ x ∈ [(st.data.regs.get64 .r15, 32 * nR m i f)],
      Apart (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96)) (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
        x.1 x.2 ∧ Apart (pR m st.data.dmem) (cR m st.data.dmem * 8) x.1 x.2 ∧
      ∀ y ∈ HB m i st.data.dmem, y.2 ≠ 0 → Apart y.1 y.2 x.1 x.2 := fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact ⟨hX.sepD.symm, hX.sepR.symm, fun y hy hne => (hX.blk.2 y hy hne).symm⟩
  ok_split w478_ok with kp0 ax0 sp0 m10 m18 m116 m124 ww0 kp1 di1 si1 dx1 cx1 r81 r91 bp1 sp1 ra1 n10 n18 n116 n124
    ww1 rg1
  walk_open0 hp w478 hwf hX.pc hm as st1 hm1 hc1 hpc1
  all_goals walk_conds at hc1
  · -- the next 32 bytes
    have hne : o + 1 ≠ nR m i f := fun he => hc1 (by
      show st.data.regs.get64 .rbp = 32#64 + st.data.regs.get64 .rax
      rw [hX.rbp, hX.rax, ← he, ← BitVec.ofNat_add, show 32 + 32 * o = 32 * (o + 1) by omega])
    have hf1 := fr1 hm1 hwf (lim0 := []) (lim1 := [(1, 0, 32)]) ww0 (by decide) (by decide) hnw1
    have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [] q ∨
        InRange (st.data.regs.get64 .r15) (32 * nR m i f) q :=
      hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hF.nw ha (by omega) h)
    have hk1 := hm1.kept hwf
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have c1 := chg_blk hpre hB hF hf1' hk1 (by decide)
    obtain ⟨hB1, hlv1⟩ := xb_blk hpre hB (by decide) hF hf1' hk1 hm1.df hsp
    have hr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 kp0 hq
    obtain ⟨hyd, hb, hw⟩ := yd_out hpre hX.yd hB1 c1 (fun q hq => hq.elim (fun ⟨_, h, _⟩ => absurd h (by simp))
      (hfo q)) hLap fun q hq => hr q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h <;> simp [h])
    have hr15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hr .r15 (by simp)
    have hp96 : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
      unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw 104 (by decide)
    have hc96 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = capAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
      unfold capAt; rw [hw 96 (by decide)]
    have hpR : pR m st1.data.dmem = pR m st.data.dmem := hw 32 (by decide)
    have hcR : cR m st1.data.dmem = cR m st.data.dmem := by unfold cR; rw [hw 40 (by decide)]
    refine .done _ (.inl ⟨hpc1, hyd, by omega, (hr .rbp (by simp)).trans hX.rbp, ?_,
      by rw [hr15]; exact ob_keep hX.blk hk1 (by rw [hlv1]) hb, by rw [hr15, hp96, hc96]; exact hX.sepD,
      by rw [hr15, hpR, hcR]; exact hX.sepR⟩)
    rw [reg_of hm1 ax0]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st.data.regs.get64 .rax) = _
    rw [hX.rax]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, show 32 + 32 * o = 32 * (o + 1) by omega]
  · -- `hash_many`
    have hn1 : o + 1 = nR m i f := by
      have h := hc1
      change st.data.regs.get64 .rbp = 32#64 + st.data.regs.get64 .rax at h
      rw [hX.rbp, hX.rax, ← BitVec.ofNat_add] at h
      have := ofNat_inj (by omega) (by omega) h
      omega
    have hf1 := fr1 hm1 hwf (lim0 := [(0, 8, 16)]) (lim1 := [(1, 0, 32)]) ww1 (by decide) (by decide) hnw1
    have hf1' : SameOutside st.data.dmem st1.data.dmem fun q => WW m [(0, 8, 16)] q ∨
        InRange (st.data.regs.get64 .r15) (32 * nR m i f) q :=
      hf1.mono fun q hq => hq.elim .inl fun h => .inr (sub_in hF.nw ha (by omega) h)
    have hk1 := hm1.kept hwf
    have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp1).trans (eval_ptr rfl 8)
    have c1 := chg_blk hpre hB hF hf1' hk1 (by decide)
    have hbn := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hbn
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1' _ fun hy => by
      rcases hy with ⟨x, hx, h1, h2⟩ | hy
      · simp only [List.mem_singleton] at hx
        subst hx
        exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by dsimp only at h2; omega) j hj rfl
      · exact nin_ap hF.rg hF.nw base_nw hy (inRange_add base_nw hj)
    have hD := hX.yd.dv
    have hFD := hD.blk.1
    have hle : 64 * nR m i f ≤ capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1 := by
      have := hD.va.le
      rw [hD.len, datB_length m i f _ (Nat.le_refl _)] at this
      omega
    have hdnw := hFD.nw
    unfold NoWrap at hdnw
    have hdtop := htop _ _ _ hFD.lv
    have hkd := (kw_map hpre hB (Kept.refl d0)).1
    have hdK := apart_fresh hFD.pos (by decide) hFD.nw hFD.fresh hkd
    have hoK := apart_fresh hF.pos (by decide) hF.nw hF.fresh hkd
    have hsD := hX.sepD
    unfold Apart at hdK hoK hsD
    have hY1 : ∀ q, (WW m [(0, 8, 16)] q ∨ InRange (st.data.regs.get64 .r15) (32 * nR m i f) q) →
        InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none := fun q hq => by
      rcases hq with ⟨x, hx, h1, h2⟩ | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        exact .inl (r_in_Z hpre (by dsimp only at h1; omega) (by dsimp only at h2; omega))
      · exact .inr (.inr (fresh_at hF.fresh hq))
    have hP1 : ∀ q, (WW m [(0, 8, 16)] q ∨ InRange (st.data.regs.get64 .r15) (32 * nR m i f) q) →
        ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat := fun q hq o ho => by
      rcases hq with ⟨x, hx, h1, h2⟩ | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        dsimp only at h2
        omega
      · exact fresh_xbO hpre hB hF.pos hF.nw hF.fresh hq o ho
    have hsi : (st1.data.regs.get64 .rsi).toNat = 64 * nR m i f := by
      rw [reg_of hm1 si1]
      show (E.load 0 144 8).toNat = _
      rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 128, hX.yd.w128, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hr9 : (st1.data.regs.get64 .r9).toNat = 32 * nR m i f := by
      rw [reg_of hm1 r91]
      show (BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 5)).toNat = _
      rw [hX.yd.r12, shlN _ (by decide), show (2 : Nat) ^ 5 = 32 from rfl, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hcx : st1.data.regs.get64 .rcx = tbl zL := by
      rw [reg_of hm1 cx1]
      exact ext_low_W32 (x := tbl zL) (by have := hL.z.2; omega)
    refine hm_call hhm hL hpre hx h0 hB hf1' hY1 hk1 hm1.df hsp1 (dat := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
      (out := st.data.regs.get64 .r15) (dl := 64 * nR m i f) (ol := 32 * nR m i f) ((reg_of hm1 di1).trans hX.yd.rbx)
      hsi (reg_of hm1 dx1) hcx (reg_of hm1 r81) hr9 (by omega) (by omega) (by omega)
      (fun t ht => hk1 _ (hFD.map t (by omega))) (by unfold NoWrap; omega) (by omega) (hF.map.of_kept hk1) hF.nw
      (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) (z_fresh hx hB hF.pos hF.nw hF.fresh)
      (tabs_fresh hx hB hF.pos hF.nw hF.fresh) hpc1 fun st2 hpc2 hsp2 hz hdone hf2 hk2 hdf2 hcs => ?_
    rw [Nat.mul_div_cancel_left _ (by decide)] at hdone
    have c2 := chg_hm (L := [(st.data.regs.get64 .r15, 32 * nR m i f)]) hpre hB
      (fun q hq => ⟨_, List.mem_singleton_self _, hq⟩) (fun x hx => by rw [List.mem_singleton.mp hx]; exact hF.nw)
      hF.nw (.inr hF.rg) hf2 hk2
    have c := chg_trans c1 c2
    obtain ⟨hB2, hlv2⟩ := xb_hm hpre hB hf1' hY1 hP1 hk1 hlv1 hF.fresh (.inr hF.rg) hF.nw hf2 hk2
      (hdf2.trans hm1.df) hsp2
    have hkw := kw_nat hpre
    have hYo : ∀ q, ((WW m [(0, 8, 16)] q ∨ InRange (st.data.regs.get64 .r15) (32 * nR m i f) q) ∨
        (InRange (st.data.regs.get64 .r15) (32 * nR m i f) q ∨ InRange (KW m) 3024 q)) →
        q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat := fun q hq => by
      rcases hq with (⟨x, hx, h1, h2⟩ | hq) | hq | hq
      · simp only [List.mem_singleton] at hx
        subst hx
        dsimp only at h2
        omega
      · exact hfo q hq
      · exact hfo q hq
      · rw [inRange_iff (by omega_only [hkw.1, g0, g3, hK]), hkw.1] at hq
        omega
    have hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with h | h | h | h | h <;> subst h <;> rfl)).trans (reg_all hm1 kp1 hq)
    obtain ⟨hyd, hb, hw⟩ := yd_out hpre hX.yd hB2 c hYo
      (fun x hx => hLap x (by rcases List.mem_append.mp hx with h | h <;> exact h)) fun q hq => hr q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with h | h | h | h <;> simp [h])
    have hr15 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hr .r15 (by simp)
    have hp96 : ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 96) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
      unfold ptrAt; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hw 104 (by decide)
    have hc96 : capAt st2.data.dmem (SP m + BitVec.ofNat 64 96) = capAt st.data.dmem (SP m + BitVec.ofNat 64 96) := by
      unfold capAt; rw [hw 96 (by decide)]
    have hpR : pR m st2.data.dmem = pR m st.data.dmem := hw 32 (by decide)
    have hcR : cR m st2.data.dmem = cR m st.data.dmem := by unfold cR; rw [hw 40 (by decide)]
    have hO2 : OB m i d0 st2.data.dmem (st.data.regs.get64 .r15) (32 * nR m i f) :=
      ob_keep hX.blk (hk1.trans hk2) (by rw [hlv2]) hb
    have hb1 : bytesOf st1.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96)) (64 * nR m i f) =
        datB m i f (nR m i f) := by
      have e := hD.bytes
      rw [datB_length m i f _ (Nat.le_refl _)] at e
      rw [← e]
      unfold bytesOf
      refine List.map_congr_left fun t ht => congrArg (fun o => Option.getD o 0) (hf1' _ fun hy => ?_)
      have ht' := List.mem_range.mp ht
      have hin : InRange (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
          (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1)
          (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) + BitVec.ofNat 64 t) := inRange_add hFD.nw (by omega)
      rcases hy with ⟨x, hx, h1, h2⟩ | hy
      · simp only [List.mem_singleton] at hx
        subst hx
        have := fresh_out hpre hB hFD.fresh hin
        dsimp only at h1 h2
        omega
      · exact nin_ap hX.sepD hF.nw hFD.nw hy hin
    have hdg := dg_of_done (m := m) (i := i) (f := f) (m1 := st1.data)
      (dat := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96)) (out := st.data.regs.get64 .r15) (zA := tbl zL)
      ((reg_of hm1 di1).trans hX.yd.rbx) (by unfold HashMany.lenOf; rw [reg_of hm1 dx1]; rfl) hcx (reg_of hm1 r81)
      (fun t ht => hk1 _ (hFD.map t (by omega))) hb1 hz hdone hO2.1.map
    refine .done _ (.inr ⟨hpc2, hyd, ?_, by rw [hr15]; exact hO2, by rw [hr15, hp96, hc96]; exact hX.sepD,
      by rw [hr15, hpR, hcR]; exact hX.sepR, by rw [hr15]; exact hdg⟩)
    refine (hcs .rbp rfl).trans ((reg_of hm1 bp1).trans ?_)
    rw [hw 40 (by decide)]
    show E.load 0 56 8 = _
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 40]

end

end X86.Pilot.NewCall0XChHmSteps
