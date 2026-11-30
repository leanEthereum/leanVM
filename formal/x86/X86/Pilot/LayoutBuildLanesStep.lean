module

public import X86.Pilot.LayoutBuildLanesTurn

/-!
# `cpu::layout::build`: `laneTurn`

`wL1` from `At173 i` to `At173 (i + 1)`, `At200 0` or `AtV` (see `LayoutBuildLanesTurn`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildLWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **One output lane's window.** -/
theorem laneTurn {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) {m : MachineData} (h : Pre D TP m)
    {G Q Wp P : BitVec 64} {cap i : Nat} {st : MachineState} (hL : At173 D k m G Q Wp P cap i st) :
    Eventually stepX (fun st' => (i + 1 < lanes ∧ At173 D k m G Q Wp P cap (i + 1) st') ∨
      AtV D k m G Q Wp P cap st' ∨ At200 D k m G Q Wp P cap 0 st') st := by
  have hN := nums h
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk := hL.kk.cf.kept
  have hv := h.ck.virt
  have k4 := h.ck.k4
  have hsp := h.ck.spare
  have hil := hL.i_lt
  have hl : lanes = 25 := rfl
  have hst1 : 1 ≤ steps m := Nat.two_pow_pos _
  have h64 : tau m 5 % 64 < 64 := Nat.mod_lt _ (by decide)
  have wO : Own m st.data.dmem Wp (16 * ncol m) := hL.kk.own (Wp, 16 * ncol m) (by simp [bs3])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by omega)
  have wA := fApart wnone wnw b0m (by omega) (by decide)
  have wnw' := wnw
  unfold NoWrap at wnw'
  have ee : (Wp + BitVec.ofNat 64 (16 * (outCol + i))).toNat = Wp.toNat + 16 * (outCol + i) :=
    toNat_add_ofNat _ _ (by unfold outCol; omega)
  obtain ⟨em, en⟩ := part_ok wm wnw (fun _ h => h) (b := Wp + BitVec.ofNat 64 (16 * (outCol + i))) (n := 16)
    (by omega) (by rw [ee]; unfold outCol; omega)
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
      (fun _ => 0) 0).WF := by
    refine Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨em, en⟩, ⟨wm.mono (by omega), wnw.mono (by omega)⟩, trivial⟩ ?_
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    unfold Apart at wA ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ee]; unfold outCol; omega
    · omega
    · rw [ee]; unfold outCol; omega
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hL.rsp.trans (fB hN).symm
  have hrdi : st.data.regs.get64 .rdi = Wp + BitVec.ofNat 64 (16 * (outCol + i)) + BitVec.ofInt 64 8 := by
    rw [show st.data.regs.get64 .rdi = _ from hL.rdi, BitVec.add_assoc,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hr9 : st.data.regs.get64 .r9 = Wp := hL.r9
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
      (fun _ => 0) 0) SL1 st.data := by
    match_with using [SL1] [hrsp, hrdi, hr9] []
  have ll := l32 h hk (fun p hp => hL.fw p (by simp only [List.mem_append]; exact .inl (.inl (.inr hp))))
    (R := [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]) (ret := 0) rfl
  have w4 : winV m Q P i false 0 4 = winS m Q 0 (ncol m) 4 := by
    unfold winV
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by unfold outCol; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by unfold isSpare; omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
  have ws4 := winS4 (m := m) (Q := Q) (by omega) k4.1
  have l272 : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
      (fun _ => 0) 0).load 2 72 8 = BitVec.ofNat 64 (wlen0 (nv m) 4) := by
    rw [load_eq (r := 2) rfl (wm.mono (by omega)) (by decide)]
    have := (hL.win 4 (by omega)).2
    rw [w4, ws4] at this
    exact this
  have l264 : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
      (fun _ => 0) 0).load 2 64 8 = Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4) := by
    rw [load_eq (r := 2) rfl (wm.mono (by omega)) (by decide)]
    have := (hL.win 4 (by omega)).1
    rw [w4, ws4] at this
    exact this
  have l072 : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
      (fun _ => 0) 0).load 0 72 8 = execP m := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk) (by decide), ← f_b0]
    exact hL.fw (64, execP m) (by simp [L14w])
  have hw4 : wlen0 (nv m) 4 ≤ 2 ^ 30 := by
    unfold wlen0; rw [ite_eq_left_of_eq_true _ _ (eq_true k4.1)]; exact Nat.pow_le_pow_right (by decide) k4.1
  have hk50 : BinOp.apply .shl .W64 (BitVec.ofNat 64 50) (BitVec.ofNat 64 (tau m 5 % 64)) =
      BitVec.ofNat 64 (slots * steps m) := shlN h64 (by
        have := k4.2; rw [show steps m = 2 ^ (tau m 5 % 64) from rfl] at this; unfold slots at this; omega)
  have hand : BinOp.apply .and .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (wlen0 (nv m) 4))
      (BitVec.ofNat 64 (slots * steps m))) (-BitVec.ofNat 64 (steps m)) =
      BitVec.ofNat 64 (nSpare (nv m) (steps m) * steps m) := by
    rw [subN k4.2]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show steps m = 2 ^ (tau m 5 % 64) from rfl, andNeg h64 (by omega)]
    rfl
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 ((lanes - i) * steps m) := hL.rcx
  have hrsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (53 - i) := hL.rsi
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (steps m) := hL.rbp
  have hrax : st.data.regs.get64 .rax = -BitVec.ofNat 64 (steps m) := hL.rax
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tau m 5 % 64) := hL.r12
  have hli : (lanes - i) * steps m = (lanes - i - 1) * steps m + steps m := by
    rw [show lanes - i = lanes - i - 1 + 1 by omega, Nat.succ_mul, Nat.add_sub_cancel]
  have hp1 : 1 ≤ lanes - i - 1 → steps m ≤ (lanes - i - 1) * steps m := fun h1 => Nat.le_mul_of_pos_left _ h1
  have hp0 : lanes - i - 1 = 0 → (lanes - i - 1) * steps m = 0 := fun h0 => by rw [h0, Nat.zero_mul]
  have hs1 : 1 ≤ nSpare (nv m) (steps m) → steps m ≤ nSpare (nv m) (steps m) * steps m :=
    fun h1 => Nat.le_mul_of_pos_left _ h1
  have hs0 : nSpare (nv m) (steps m) = 0 → nSpare (nv m) (steps m) * steps m = 0 := fun h0 => by
    rw [h0, Nat.zero_mul]
  have hnsS : nSpare (nv m) (steps m) * steps m ≤ wlen0 (nv m) 4 - slots * steps m := Nat.div_mul_le_self _ _
  have hvl : lanes * steps m < 2 ^ 63 := by omega
  have hlm : (lanes - i) * steps m ≤ lanes * steps m := Nat.mul_le_mul_right _ (by omega)
  have k42 := k4.2
  have hstl : steps m < 2 ^ 63 := by omega
  have hnsl : nSpare (nv m) (steps m) * steps m < 2 ^ 63 := by omega
  have hrg1 : ∀ S : SState, S.regions = [760, 16, 80] → S.regions[1]? = some 16 := fun S hS => by rw [hS]; rfl
  have hrg2 : ∀ S : SState, S.regions = [760, 16, 80] → S.regions[2]? = some 80 := fun S hS => by rw [hS]; rfl
  have h4w : word st.data.dmem (Wp + BitVec.ofNat 64 64) = Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 4) := by
    have := (hL.win 4 (by omega)).1
    rw [w4, ws4] at this
    exact this
  have hXc : ∀ (st1 : MachineState) (S : SState), writesWithin S [(1, 0, 16), (2, 72, 80)] = true →
      Match (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)]
        (fun _ => 0) 0) S st1.data →
      SameOutside st.data.dmem st1.data.dmem (fun a => InRange (Wp + BitVec.ofNat 64 (16 * (outCol + i))) 16 a ∨
        InRange (Wp + BitVec.ofNat 64 72) 8 a) := fun st1 S hww hmS => by
    refine (hmS.sameOutside_within hwf hww).mono fun a hx => ?_
    obtain ⟨q, hq, b, sz, hb, h1', h2'⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      have en' := en
      unfold NoWrap at en'
      exact .inl ((inRange_iff (by omega)).mpr (by dsimp only at h1' h2'; omega))
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr (by
        dsimp only at h1' h2'; rw [toNat_add_ofNat _ _ (by omega)]; omega))
  have hsz : ∀ q ∈ [(1, 0, 16), (2, 72, 80)], q.1 ≠ 0 → ∀ b sz',
      [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (outCol + i)), 16), (Wp, 80)][q.1]? = some (b, sz') →
      q.2.2 ≤ sz' := by
    intro q hq hne b sz' hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp at hb; show (16 : Nat) ≤ sz'; omega
    · simp at hb; show (80 : Nat) ≤ sz'; omega
  ok_split wL1_ok with a_k a_cx a_dx a_si a_di a_sp a_w8 a_w0 a_ww a_rg b_k b_cx b_8 b_sp b_w8 b_w0 b_w72 b_ww b_rg
    c_k c_ax c_cx c_dx c_si c_8 c_sp c_w8 c_w0 c_w72 c_ww c_rg
  walk_open hp wL1 hwf hL.pc hm [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc] as st1 hm1 hc1 hpc1
  all_goals have hcfx : CallFrame m (F m) (ws m ++ (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hL.kk.cf.words p) (hL.fw p), hL.kk.cf.df, hk⟩
  all_goals obtain ⟨hpG, hpQ, hpP⟩ := wpGQP hL.kk
  all_goals have pO : Own m st.data.dmem P (8 * cap) := hL.kk.own (P, 8 * cap) (by simp [bs3])
  all_goals have hX1 : ∀ a, InRange (Wp + BitVec.ofNat 64 (16 * (outCol + i))) 16 a → InRange Wp (16 * ncol m) a :=
    fun a ha => inSub wnw (o := 16 * (outCol + i)) (n := 16) (by unfold outCol; omega) ha
  all_goals have hX2 : ∀ a, InRange (Wp + BitVec.ofNat 64 72) 8 a → InRange Wp (16 * ncol m) a :=
    fun a ha => inSub wnw (o := 72) (n := 8) (by omega) ha
  -- Another lane.
  · have h1 : i + 1 < lanes := by
      leaf_only hc1 [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
        [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc, hstl, hnsl]
    have hww : writesWithin wL1.S1 [(1, 0, 16)] = true := a_ww
    have hf := hm1.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl en (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hrg1 : wL1.S1.regions[1]? = some 16 := by rw [a_rg]; rfl
    have w0 := hm1.word hwf (r := 1) (o := 0) hrg1 rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) hrg1 rfl (by decide)
    rw [a_w0, BitVec.add_zero] at w0
    rw [a_w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw, LSw, LPw]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    refine .done _ (.inl ⟨h1, hpc1, h1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (reg_all hm1 a_k (by simp)).trans hrax, ?_, ?_, ?_, ?_, (reg_all hm1 a_k (by simp)).trans hrbp,
      (reg_all hm1 a_k (by simp)).trans hL.r8, (reg_all hm1 a_k (by simp)).trans hr9,
      (reg_all hm1 a_k (by simp)).trans hr12, (reg_all hm1 a_k (by simp)).trans hL.r13,
      fun p hp => cf1.words p (List.mem_append_right _ hp), fun c hc => ?_, hL.capB,
      fun t ht => (pKeep pO hpP wnw (by omega) hf hX1 t (by have := hL.capB.1; omega)).trans (hL.pZ t ht),
      MK.step h hL.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf fun a ha => .inr (hX1 a ha)⟩)
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ a_cx]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [hrcx, hrbp, subN (by omega), show (lanes - i) * steps m - steps m = (lanes - (i + 1)) * steps m by
        rw [hli, Nat.add_sub_cancel, show lanes - i - 1 = lanes - (i + 1) by omega]]
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ a_dx]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .r8 = _ from hL.r8, show st.data.regs.get64 .rdx = _ from hL.rdx, addL,
        show 8 * (i * steps m) + 8 * steps m = 8 * ((i + 1) * steps m) by rw [Nat.add_mul, Nat.one_mul]; omega]
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [hrsi]
      show BinOp.apply .sub .W64 (BitVec.ofNat 64 (53 - i)) (BitVec.ofNat 64 1) = _
      rw [subN (by omega), show 53 - i - 1 = 53 - (i + 1) by omega]
    · rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rdi = _ from hL.rdi, addL,
        show 16 * (outCol + i) + 8 + 16 = 16 * (outCol + (i + 1)) + 8 by omega]
    · by_cases hci : c = outCol + i
      · subst hci
        rw [winV_lane_at]
        exact ⟨w0.trans hL.rdx, w8.trans hrbp⟩
      · rw [winV_lane hci]
        exact winsW_keep hL.win hf (fun a ha _ => ha) wnw (Nat.le_refl _) (by unfold outCol; omega) c hc hci
  -- No spare runs: the windows final.
  · have hi24 : i = 24 := by
      leaf_only hc1 [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
        [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc, hstl, hnsl]
    subst hi24
    have hns : nSpare (nv m) (steps m) = 0 := by
      leaf_only hc1 [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
        [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc, hstl, hnsl]
    have hf := hXc _ _ b_ww hm1
    have w0 := hm1.word hwf (r := 1) (o := 0) (hrg1 _ b_rg) rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) (hrg1 _ b_rg) rfl (by decide)
    have w72 := hm1.word hwf (r := 2) (o := 72) (hrg2 _ b_rg) rfl (by decide)
    rw [b_w0, BitVec.add_zero] at w0
    rw [b_w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    rw [b_w72] at w72
    have w72' : word st1.data.dmem (Wp + BitVec.ofNat 64 72) = BitVec.ofNat 64 (slots * steps m) := by
      rw [w72]; simp only [k50, Sym.eval, Env.ofMachine_regs, hr12, hk50]
    have cf1 := cfW2 hcfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw, LSw, LPw]) hsz
    have hXW : ∀ a, (InRange (Wp + BitVec.ofNat 64 (16 * (outCol + 24))) 16 a ∨ InRange (Wp + BitVec.ofNat 64 72) 8 a)
        → InRange Wp (16 * ncol m) a := fun a ha => ha.elim (hX1 a) (hX2 a)
    refine .done _ (.inr (.inl ⟨hpc1, (hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hm1.regs .r8 _ b_8).trans l072, (reg_all hm1 b_k (by simp)).trans hL.r13,
      fun p hp => cf1.words p (List.mem_append_right _ hp), ?_, hL.capB,
      fun t ht => (pKeep pO hpP wnw (by omega) hf hXW t (by have := hL.capB.1; omega)).trans (hL.pZ t ht),
      MK.step h hL.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf fun a ha => .inr (hXW a ha)⟩))
    rw [hns]
    exact exitWin hL.win nc wnw hf (fun a ha => ha) (w0.trans hL.rdx) (w8.trans hrbp) w72' h4w
  -- Spare runs: their loop.
  · have hi24 : i = 24 := by
      leaf_only hc1 [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
        [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc, hstl, hnsl]
    subst hi24
    have hns : 1 ≤ nSpare (nv m) (steps m) := by
      leaf_only hc1 [hrsi, hrcx, hrbp, hrax, hr12, ll, l272, hk50, hand, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_iff]
        [hil, hl, hst1, hli, hp1, hp0, hs1, hs0, hnsS, hvl, hlm, hw4, k42, nc, hstl, hnsl]
    have hf := hXc _ _ c_ww hm1
    have w0 := hm1.word hwf (r := 1) (o := 0) (hrg1 _ c_rg) rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) (hrg1 _ c_rg) rfl (by decide)
    have w72 := hm1.word hwf (r := 2) (o := 72) (hrg2 _ c_rg) rfl (by decide)
    rw [c_w0, BitVec.add_zero] at w0
    rw [c_w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    rw [c_w72] at w72
    have w72' : word st1.data.dmem (Wp + BitVec.ofNat 64 72) = BitVec.ofNat 64 (slots * steps m) := by
      rw [w72]; simp only [k50, Sym.eval, Env.ofMachine_regs, hr12, hk50]
    have cf1 := cfW2 hcfx hm1 hwf c_ww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw, LSw, LPw]) hsz
    have hXW : ∀ a, (InRange (Wp + BitVec.ofNat 64 (16 * (outCol + 24))) 16 a ∨ InRange (Wp + BitVec.ofNat 64 72) 8 a)
        → InRange Wp (16 * ncol m) a := fun a ha => ha.elim (hX1 a) (hX2 a)
    refine .done _ (.inr (.inr ⟨hpc1, by omega, (hm1.regs .rsp _ c_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_,
      ?_, (reg_all hm1 c_k (by simp)).trans hrbp, ?_, hm1.regs .rsi _ c_si, (hm1.regs .r8 _ c_8).trans l072,
      (reg_all hm1 c_k (by simp)).trans hr9, (reg_all hm1 c_k (by simp)).trans hL.r13,
      fun p hp => cf1.words p (List.mem_append_right _ hp),
      exitWin hL.win nc wnw hf (fun a ha => ha) (w0.trans hL.rdx) (w8.trans hrbp) w72' h4w, hL.capB,
      fun t ht => (pKeep pO hpP wnw (by omega) hf hXW t (by have := hL.capB.1; omega)).trans (hL.pZ t ht),
      MK.step h hL.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ (hm1.kept hwf)
        (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf fun a ha => .inr (hXW a ha)⟩))
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ c_ax]
      simp only [k50, Sym.eval, Env.ofMachine_regs, hr12, hk50, l264, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (fun x => Q + BitVec.ofNat 64 x) (by omega_only [])
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ c_cx]
      simp only [remS, k50, Sym.eval, Env.ofMachine_regs, hr12, hk50, l272, hrax]
      rw [hand, Nat.sub_zero]
    · rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ c_dx]
      simp only [Sym.eval, Env.ofMachine_regs, hrbp, mulN]
      rw [Nat.mul_comm]

end

end

end X86.Pilot.LayoutBuild
