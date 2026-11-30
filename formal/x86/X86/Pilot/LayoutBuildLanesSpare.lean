module

public import X86.Pilot.LayoutBuildLanesStep

/-!
# `cpu::layout::build`: one spare run's window, and `LanesOk`

`wL2` from `At200 j`: the entry of KECCAK column `spare_local(j)` (below the column count by `Checks.spare`) set to
run `j` of `q_keccak`'s window; the next run or the windows final. `lanesOk`: `laneEntry`, the two loops.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildLWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The spare run's column as the binary computes it. -/
theorem colE [Labels] {E : Env} {j : Nat} (hj : j < 42) (hr : E.regs .rsi = BitVec.ofNat 64 j) :
    colS.eval E = BitVec.ofNat 64 (kBase + spareLocal j) := by
  simp only [colS, Sym.eval, SBool.eval, hr]
  unfold spareLocal kBase
  by_cases h : j < 15
  · have : CmpOp.apply .ult .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 15) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
      simp only [show j % 2 ^ 64 = j by omega, show 15 % 2 ^ 64 = 15 by decide, decide_eq_true_eq]
      exact h
    simp only [this, Bool.not_true, Bool.false_eq_true, ite_false, h, ite_true, addN]
  · have : CmpOp.apply .ult .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 15) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
      simp only [show j % 2 ^ 64 = j by omega, show 15 % 2 ^ 64 = 15 by decide, decide_eq_false_iff_not]
      exact h
    simp only [this, Bool.not_false, ite_true, h, ite_false, addN]

section
variable [AllocModel] [XHost]

/-- **One spare run's window.** -/
theorem spareTurn {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) {m : MachineData} (h : Pre D TP m)
    {G Q Wp P : BitVec 64} {cap j : Nat} {st : MachineState} (hS : At200 D k m G Q Wp P cap j st) :
    Eventually stepX (fun st' => (j + 1 < nSpare (nv m) (steps m) ∧ At200 D k m G Q Wp P cap (j + 1) st') ∨
      AtV D k m G Q Wp P cap st') st := by
  have hN := nums h
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk := hS.kk.cf.kept
  have hv := h.ck.virt
  have hsp := h.ck.spare
  have hj := hS.j_lt
  have hj42 : j < 42 := by omega
  have hst1 : 1 ≤ steps m := Nat.two_pow_pos _
  have hcol : kBase + spareLocal j < 158 := by unfold kBase spareLocal; split <;> omega
  have wO : Own m st.data.dmem Wp (16 * ncol m) := hS.kk.own (Wp, 16 * ncol m) (by simp [bs3])
  obtain ⟨-, -, wm, wnw, -, wnone⟩ := wO.2 (by omega)
  have wA := fApart wnone wnw b0m (by omega) (by decide)
  have wnw' := wnw
  unfold NoWrap at wnw'
  have ee : (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j))).toNat = Wp.toNat + 16 * (kBase + spareLocal j) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨em, en⟩ := part_ok wm wnw (fun _ h => h) (b := Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)))
    (n := 16) (by omega) (by rw [ee]; omega)
  have hwf : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]
      (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk, b0n⟩, ⟨em, en⟩, trivial⟩ (List.pairwise_pair.mpr (by
      show Apart (B0 m) 760 (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j))) 16
      unfold Apart at wA ⊢; rw [ee]; omega))
  have hrsiE : (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]
      (fun _ => 0) 0).regs .rsi = BitVec.ofNat 64 j := hS.rsi
  have hm : Match (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]
      (fun _ => 0) 0) SL2 st.data := by
    have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hS.rsp.trans (fB hN).symm
    match_with using [SL2] [hrsp] []
    rw [Env.base_eq rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [aS, Sym.eval, colE hj42 hrsiE, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r9 = Wp from hS.r9, shlN (by decide) (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [Nat.mul_comm]
  have ll := l32 h hk (fun p hp => hS.fw p (by simp only [List.mem_append]; exact .inl (.inl (.inr hp))))
    (R := [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]) (ret := 0) rfl
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 ((nSpare (nv m) (steps m) - j) * steps m) := hS.rcx
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (steps m) := hS.rbp
  have hq : (nSpare (nv m) (steps m) - j) * steps m = (nSpare (nv m) (steps m) - j - 1) * steps m + steps m := by
    rw [show nSpare (nv m) (steps m) - j = nSpare (nv m) (steps m) - j - 1 + 1 by omega, Nat.add_mul, Nat.one_mul,
      Nat.add_sub_cancel]
  have hp1 : 1 ≤ nSpare (nv m) (steps m) - j - 1 → steps m ≤ (nSpare (nv m) (steps m) - j - 1) * steps m :=
    fun h1 => Nat.le_mul_of_pos_left _ h1
  have hp0 : nSpare (nv m) (steps m) - j - 1 = 0 → (nSpare (nv m) (steps m) - j - 1) * steps m = 0 := fun h0 => by
    rw [h0, Nat.zero_mul]
  have hw4 : wlen0 (nv m) 4 ≤ 2 ^ 30 := by
    unfold wlen0; rw [ite_eq_left_of_eq_true _ _ (eq_true h.ck.k4.1)]
    exact Nat.pow_le_pow_right (by decide) h.ck.k4.1
  have hnl : (nSpare (nv m) (steps m) - j) * steps m ≤ 2 ^ 30 := by
    have h1 : (nSpare (nv m) (steps m) - j) * steps m ≤ nSpare (nv m) (steps m) * steps m :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : nSpare (nv m) (steps m) * steps m ≤ wlen0 (nv m) 4 - slots * steps m := Nat.div_mul_le_self _ _
    omega
  have hcfx : CallFrame m (F m) (ws m ++ (L14w m G ++ LOw m ++ LSw m Q Wp ++ LPw m P cap)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hS.kk.cf.words p) (hS.fw p), hS.kk.cf.df, hk⟩
  obtain ⟨hpG, hpQ, hpP⟩ := wpGQP hS.kk
  have pO : Own m st.data.dmem P (8 * cap) := hS.kk.own (P, 8 * cap) (by simp [bs3])
  have contE : ∀ b, (SBool.or (.cmp .ult .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rcx) (.reg .rbp)))
      (.cmp .eq .W64 (.reg .rbp) (.bin .sub .W64 (.reg .rcx) (.reg .rbp)))).eval
      (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]
        (fun _ => 0) 0) = b → (b = true ↔ j + 1 < nSpare (nv m) (steps m)) := by
    intro b hb
    rw [← hb]
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, hrcx, hrbp]
    rw [subN (by omega), hq, Nat.add_sub_cancel]
    simp only [ultN, eqN, BitVec.toNat_ofNat, Bool.or_eq_true, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (show steps m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show
      (nSpare (nv m) (steps m) - j - 1) * steps m < 2 ^ 64 by omega)]
    omega
  ok_split wL2_ok with s_k s_ax s_cx s_si s_sp s_w8 s_w0 s_ww s_rg
  walk_open hp wL2 hwf hS.pc hm [hrcx, hrbp, ll, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_false_iff] [hst1, hq, hp1, hp0, hnl, hj] as st1 hm1 hc1 hpc1
  · exfalso
    have c : (SBool.not (SBool.cmp .ult .W64 colS (.load 0 32 8))).eval
      (Env.ofMachine st.data [(B0 m, 760), (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j)), 16)]
        (fun _ => 0) 0) = true := hc1.1
    simp only [SBool.eval, colE hj42 hrsiE, Sym.eval, ll, ultN, BitVec.toNat_ofNat, Bool.not_eq_true',
      decide_eq_false_iff_not] at c
    have e1 : (kBase + spareLocal j) % 2 ^ 64 = kBase + spareLocal j := Nat.mod_eq_of_lt (by omega)
    simp only [e1] at c
    omega
  · have h1 : j + 1 < nSpare (nv m) (steps m) := (contE _ hc1.1).mp rfl
    have hww : writesWithin wL2.S1 [(1, 0, 16)] = true := s_ww
    have hf := hm1.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl en (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hrg1 : wL2.S1.regions[1]? = some 16 := by rw [s_rg]; rfl
    have w0 := hm1.word hwf (r := 1) (o := 0) hrg1 rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) hrg1 rfl (by decide)
    rw [s_w0, BitVec.add_zero] at w0
    rw [s_w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw, LSw, LPw]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    have hX1 : ∀ a, InRange (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j))) 16 a →
        InRange Wp (16 * ncol m) a := fun a ha => inSub wnw (o := 16 * (kBase + spareLocal j)) (n := 16)
      (by omega) ha
    have wn : WinsW st1.data.dmem Wp (winV m Q P lanes true (j + 1)) (ncol m) := fun c hc => by
      by_cases hc' : c = kBase + spareLocal j
      · subst hc'
        rw [winV_spare_at hj42]
        exact ⟨w0.trans hS.rax, w8.trans hrbp⟩
      · rw [winV_spare hc' hj42]
        exact winsW_keep hS.win hf (fun a ha _ => ha) wnw (Nat.le_refl _) (by omega) c hc hc'
    have kk1 := MK.step h hS.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
      (hm1.kept hwf) (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf fun a ha => .inr (hX1 a ha)
    have pz : ∀ t < lanes * steps m, word st1.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0 := fun t ht =>
      (pKeep pO hpP wnw (by omega) hf hX1 t (by have := hS.capB.1; omega)).trans (hS.pZ t ht)
    refine .done _ (.inl ⟨h1, hpc1, h1, (hm1.regs .rsp _ s_sp).trans ((eval_ptr rfl 8).trans (fB hN)), ?_, ?_,
      (reg_all hm1 s_k (by simp)).trans hrbp, (reg_all hm1 s_k (by simp)).trans hS.rdx, ?_,
      (reg_all hm1 s_k (by simp)).trans hS.r8, (reg_all hm1 s_k (by simp)).trans hS.r9,
      (reg_all hm1 s_k (by simp)).trans hS.r13, fun p hp => cf1.words p (List.mem_append_right _ hp), wn, hS.capB,
      pz, kk1⟩)
    · rw [show reg st1.data .rax = _ from hm1.regs .rax _ s_ax]
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st.data.regs.get64 .rdx = _ from hS.rdx, show st.data.regs.get64 .rax = _ from hS.rax, addL]
      exact congrArg (fun x => Q + BitVec.ofNat 64 x) (by rw [Nat.add_mul, Nat.one_mul]; omega_only [])
    · rw [show reg st1.data .rcx = _ from hm1.regs .rcx _ s_cx]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [hrcx, hrbp, subN (by omega), hq, Nat.add_sub_cancel, show nSpare (nv m) (steps m) - j - 1 =
        nSpare (nv m) (steps m) - (j + 1) by omega]
    · rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ s_si]
      simp only [Sym.eval, Env.ofMachine_regs]
      rw [show st.data.regs.get64 .rsi = _ from hS.rsi, addN]
  · have h1 : j + 1 = nSpare (nv m) (steps m) := by
      have := (contE _ hc1.1)
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hww : writesWithin wL2.S1 [(1, 0, 16)] = true := s_ww
    have hf := hm1.sameOutside_range hwf hww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl en (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hrg1 : wL2.S1.regions[1]? = some 16 := by rw [s_rg]; rfl
    have w0 := hm1.word hwf (r := 1) (o := 0) hrg1 rfl (by decide)
    have w8 := hm1.word hwf (r := 1) (o := 8) hrg1 rfl (by decide)
    rw [s_w0, BitVec.add_zero] at w0
    rw [s_w8, BitVec.add_assoc, ← BitVec.ofNat_add] at w8
    have cf1 := cfW2 hcfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, L14w, LOw, LSw, LPw]) (by
      intro q hq hne b sz' hb
      simp only [List.mem_singleton] at hq
      subst hq
      simp at hb
      show (16 : Nat) ≤ sz'
      omega)
    have hX1 : ∀ a, InRange (Wp + BitVec.ofNat 64 (16 * (kBase + spareLocal j))) 16 a →
        InRange Wp (16 * ncol m) a := fun a ha => inSub wnw (o := 16 * (kBase + spareLocal j)) (n := 16)
      (by omega) ha
    have wn : WinsW st1.data.dmem Wp (winV m Q P lanes true (j + 1)) (ncol m) := fun c hc => by
      by_cases hc' : c = kBase + spareLocal j
      · subst hc'
        rw [winV_spare_at hj42]
        exact ⟨w0.trans hS.rax, w8.trans hrbp⟩
      · rw [winV_spare hc' hj42]
        exact winsW_keep hS.win hf (fun a ha _ => ha) wnw (Nat.le_refl _) (by omega) c hc hc'
    have kk1 := MK.step h hS.kk ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩
      (hm1.kept hwf) (by simp [bs3]) (by simp [bs3]) wO hpG hpQ hf fun a ha => .inr (hX1 a ha)
    have pz : ∀ t < lanes * steps m, word st1.data.dmem (P + BitVec.ofNat 64 (8 * t)) = 0 := fun t ht =>
      (pKeep pO hpP wnw (by omega) hf hX1 t (by have := hS.capB.1; omega)).trans (hS.pZ t ht)
    refine .done _ (.inr ⟨hpc1, (hm1.regs .rsp _ s_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (reg_all hm1 s_k (by simp)).trans hS.r8, (reg_all hm1 s_k (by simp)).trans hS.r13,
      fun p hp => cf1.words p (List.mem_append_right _ hp), h1 ▸ wn, hS.capB, pz, kk1⟩)

/-- **`LanesOk`**: `virt` allocated to the windows final. -/
theorem lanesOk {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k) : LanesOk D TP k :=
  fun m G Q Wp P cap st h h159 =>
  (laneEntry hp h h159).bind fun _ h1 =>
    (Sym.loop (Q := fun st' => AtV D k m G Q Wp P cap st' ∨ At200 D k m G Q Wp P cap 0 st')
      (fun r st => ∃ i, r = lanes - i ∧ At173 D k m G Q Wp P cap i st)
      (fun _ st ⟨i, hr, hi⟩ => (laneTurn hp h hi).mono fun st' h' => by
        rcases h' with ⟨_, h2⟩ | h2 | h2
        · exact .inr ⟨_, by have := hi.i_lt; omega, i + 1, rfl, h2⟩
        · exact .inl (.inl h2)
        · exact .inl (.inr h2))
      ⟨0, rfl, h1⟩).bind fun _ h2 => h2.elim (fun h' => .done _ h') fun h' =>
        Sym.loop (Q := AtV D k m G Q Wp P cap) (fun r st => ∃ j, r = nSpare (nv m) (steps m) - j ∧
          At200 D k m G Q Wp P cap j st)
          (fun _ st ⟨j, hr, hj⟩ => (spareTurn hp h hj).mono fun st' h' => by
            rcases h' with ⟨_, h2⟩ | h2
            · exact .inr ⟨_, by have := hj.j_lt; omega, j + 1, rfl, h2⟩
            · exact .inl h2)
          ⟨0, rfl, h'⟩

end

end

end X86.Pilot.LayoutBuild
