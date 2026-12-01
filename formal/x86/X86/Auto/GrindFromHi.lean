module

public import X86.Auto.GrindFromLo

/-!
# `grind_from`: the windows from ten bits on

`step6`: back from `find_first` on window 0, its hit batch searched by `first_nonce` or the window loop. `step7`: the
hit's nonce to the join. `step8`: `find_first` on window `w`. `step9`: the next window or the hit batch searched.
`step10`: the hit's nonce to the join. `ffPreV`: `find_first`'s precondition at a call from the frame.
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Grind_from_9406dc17
  X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.AddScalar (selfOf)
open X86.Pilot.FoldReduce (Enc)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

/-- **`find_first` on window `w`.** -/
theorem step8 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hff : Spec (Labels.label X86.Code.F.Find_first_c2cd4347.sym) FindFirst.PreV FindFirst.PostV)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c8 (I8 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c9 (fun g' d => I9 m n0 g' d ∧ wN g' = wN g) g' st') st := by
  obtain ⟨⟨⟨hW, hSK, hT, hTp, h21⟩, h20, h10⟩, hw⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have hwb : Wb m ≤ 2 ^ 18 := (win_tab ⟨_, hpre.bits⟩ h10).2.2.2.2
  refine hA.walk hp w8 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hff ok89 (fun g' d => I9 m n0 g' d ∧ wN g' = wN g)
    all_goals
      auto_args hA hm [.rsi, .rsp] with (S m)
      fr_word hA hm 2968 as w0 with (S m)
      fr_word hA hm 2976 as w1 with (S m)
      fr_word hA hm 2984 as w2 with (S m)
      fr_word hA hm 2992 as w3 with (S m)
      fr_word hA hm 3000 as wl with (S m)
      obtain ⟨htp, hlp, hfp, hbp⟩ := ffCaps hsi w0 w1 w2 w3
      have hl25 : FindFirst.lane st1.data = laneN (tIn m) := by
        rw [FindFirst.lane, hlp, wl, h21, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show laneN (tIn m) < 2 ^ 64 by have := laneN_lt hpre.n4; omega)]
      have hbits : FindFirst.bits st1.data = bitsOf m := by
        rw [FindFirst.bits, hbp]
        exact knownBits hpre hA rfl hm (by decide +kernel) (by decide +kernel)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hT1 := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
    case pre => exact ffPreV hpre hk hfr.1 hsp hsi hfp hlp hbp htp hl25 hbits (hdf.trans hpre.df)
    case foot =>
      exact ⟨hq.1.same.mono fun a ⟨c, hc, h⟩ => .inl (by rw [List.mem_singleton.mp hc] at h; exact h), hq.1.saved⟩
    case post =>
      have hW0 : FindFirst.W st1.data = S m + BitVec.ofNat 64 0 := by
        unfold FindFirst.W; rw [show rspOf st1.data = _ from hsp, sub_off _ (by decide)]
      have hF : SameOutside st1.data.dmem st2.data.dmem fun a =>
          ∃ p ∈ [(0, 2928)], In (S m + BitVec.ofNat 64 p.1, p.2) a := hq.1.same.mono fun a ⟨c, hc, h⟩ =>
        ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hc, hW0] at h; exact h⟩
      have hW2 := frStepO hpre (by decide) hfr.1 hfr.2 hF
      have hct := keepCT hpre hT1.1 hT1.2 (keepFr hpre hF (o := 3008) (l := 432) (by decide) (by decide))
      auto_args hA hm [.rdi, .rdx] with (S m)
      fr_word hA hm 2960 as wf with (S m)
      have hres := ffRes hN.is hN.lt hpre.n4 hpre.bits (w := wN g) (W := Wb m) hw (d := st1.data)
        (by rw [htp]; exact hT1.2) hl25 (by simp only [FindFirst.wOf, reg, hdx, wN, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]) (by rw [FindFirst.frm, hfp, wf]; rfl) hbits
        (by rw [FindFirst.nOf, reg, hdi, h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      have hE := hq.2
      rw [hres] at hE
      auto_vcl [I9, I8, Hi, Srch, wN])


omit [XHost] [AllocModel] in
/-- A batch index times 64, as the binary shifts it. -/
theorem shl6 (x : Nat) : BitVec.ofNat 64 x <<< 6 = BitVec.ofNat 64 (64 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [XHost] [AllocModel] in
/-- The tag of an `Option` encoding. -/
theorem enc_tag {o : Option Nat} {t i : BitVec 64} (h : Enc o t i) : (o.isSome → t = 1) ∧ (o = none → t = 0) := by
  obtain ⟨h1, -⟩ := h
  refine ⟨fun hs => by rw [h1, hs]; rfl, fun hn => by rw [h1, hn]; rfl⟩

/-- **Back from `find_first` on window 0**: the hit batch searched, or the window loop from window one. -/
theorem step6 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c6 (I6 m n0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c8 (I8 m n0) g' st' ∧ wN g' = Wb m) ∨
      ∃ g', At2H k m 3488 [] c7 (I7 m n0) g' st') st := by
  obtain ⟨⟨⟨hW, hSK, hT, hTp, h21⟩, h20, h10⟩, henc⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have hwb : Wb m ≤ 2 ^ 18 := (win_tab ⟨_, hpre.bits⟩ h10).2.2.2.2
  have hv4 : ((c6.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  have hl16 := laneN_lt hpre.n4
  have hn0 := hN.lt
  refine hA.walk hp w6 (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hA c8 (I8 m n0) [I8, Hi, Srch, wN] with ((29, .var 20) :: Skel.idσ [20, 21]) pre (
      have hmiss : Wb m ≤ n0 / 64 := by
        refine Nat.le_of_not_lt fun hc' => ?_
        have := (enc_tag henc).1 (by simp only [show n0 / 64 < 0 + Wb m by omega, ite_true]; rfl)
        exact absurd (hc.1.symm.trans (tag1 (env := c6.envAt k g st.data) this)) (by decide)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hct := leafCT hpre hA rfl hm (by decide +kernel) hT hTp))
    call (
    auto_callW hA hfn ok67 (I7 m n0) pre (
      have hhit : n0 / 64 < Wb m ∧ g 26 = BitVec.ofNat 64 (n0 / 64) := by
        by_cases hc' : n0 / 64 < 0 + Wb m
        · refine ⟨by omega, ?_⟩
          have := henc.2 (n0 / 64 - 0) (by simp only [hc', ite_true])
          rwa [Nat.sub_zero] at this
        · have := (enc_tag henc).2 (by simp only [hc', ite_false])
          exact absurd (hl.2.1.1.symm.trans (tag0 (env := c6.envAt k g st.data) this)) (by decide))
    all_goals
      auto_args hA hm [.rdi, .rsi, .rsp] with (S m)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have ha : FirstNonce.atOf st1.data = laneN (tIn m) := by
        rw [FirstNonce.atOf, hsi, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show laneN (tIn m) < 2 ^ 64 by omega)]
    case pre => exact fnPre hpre hk hfr.1 hdi hsp (by omega) (hdf.trans hpre.df)
    case foot => exact ⟨hq.2.1.mono fun _ h => .inl h, hq.2.2⟩
    case post =>
      have hT1 := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
      obtain ⟨hW2, hS2, hct⟩ := fnAfter hpre hfr.1 hfr.2 hT1.1 hT1.2 hsp hq
      reg_is hm .r8 maskT as h8
      auto_args hA hm [.rdx, .rcx] with (S m)
      rw [hhit.2, shl6] at hdx hcx
      have hres := fnRes hN.is hN.lt hpre.n4 hpre.bits (b := n0 / 64) (Nat.le_refl _) (d := st1.data)
        (d' := st2.data) (by unfold FirstNonce.tplState; rw [FirstNonce.tplOf, hdi, show (3032 : Nat) = 3008 + 24
          from rfl, add_ofNat_add]; exact tAt_lanes hT1.1) ha
        (by rw [FirstNonce.maskOf, h8, maskT_eval _ hv4 hpre.bits])
        (by rw [FirstNonce.sOf, hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)])
        (by rw [FirstNonce.eOf, hcx, enB_eq]) hq
      rcases hres with ⟨h1, h2, -⟩ | ⟨-, h⟩
      · auto_vcl [I7, Hi, Srch]
      · omega)

/-- **Back from the hit's `first_nonce`**: its nonce to the join. -/
theorem step7 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 3488 [] c7 (I7 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c11 (I11 m n0) g' st') st := by
  obtain ⟨⟨⟨hW, hSK, -, -, -⟩, -, -⟩, h27, h28⟩ := hA.p
  refine hA.walk hp w7 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c8 => (
      refine leafNo fun hc => ?_
      have := hc.1
      simp only [sev_not, sev_cmp, ev_var, ev_lit, vars_envAt, h27, cmp_eq] at this
      exact absurd this (by decide)),
    c11 => (auto_toL hA c11 (I11 m n0) [I11] with [(34, .var 28)] pre (
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))))])


/-- **Back from `find_first` on window `w`**: the next window, or the hit batch searched. -/
theorem step9 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} (hN : N0 m n0)
    (hfn : Spec (Labels.label X86.Code.F.Lanes_first_nonce_b25aaf49.sym) FirstNonce.Pre FirstNonce.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 3488 [] c9 (I9 m n0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m 3488 [] c8 (I8 m n0) g' st' ∧ wN g' = wN g + Wb m) ∨
      ∃ g', At2H k m 3488 [] c10 (fun g' d => I10 m n0 g' d ∧ wN g' = wN g) g' st') st := by
  obtain ⟨⟨⟨⟨hW, hSK, hT, hTp, h21⟩, h20, h10⟩, hw⟩, henc⟩ := hA.p
  have hn := nwS hpre
  unfold NoWrap at hn
  have hwb : Wb m ≤ 2 ^ 18 := (win_tab ⟨_, hpre.bits⟩ h10).2.2.2.2
  have hv4 : ((c9.envAt k g st.data).vars 4).toNat % 2 ^ 32 = bitsOf m := by
    rw [vars_envAt, Fixed.rsi hA.fixed]; rfl
  have hl16 := laneN_lt hpre.n4
  have hn0 := hN.lt
  have hg29 : g 29 = BitVec.ofNat 64 (wN g) := by rw [wN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine hA.walk hp w9 (by walk_ret) ?_
  auto_leaves cut (
    auto_toL hA c8 (I8 m n0) [I8, Hi, Srch, wN] with (Skel.idσ [20, 21]) pre (
      have hmiss : wN g + Wb m ≤ n0 / 64 := by
        refine Nat.le_of_not_lt fun hc' => ?_
        have := (enc_tag henc).1 (by simp only [hc', ite_true]; rfl)
        exact absurd (hc.1.symm.trans (tag1 (env := c9.envAt k g st.data) this)) (by decide)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have hct := leafCT hpre hA rfl hm (by decide +kernel) hT hTp))
    call (
    auto_callW hA hfn ok910 (fun g' d => I10 m n0 g' d ∧ wN g' = wN g) pre (
      have hhit : n0 / 64 < wN g + Wb m ∧ g 31 = BitVec.ofNat 64 (n0 / 64 - wN g) := by
        by_cases hc' : n0 / 64 < wN g + Wb m
        · exact ⟨hc', henc.2 _ (by simp only [hc', ite_true])⟩
        · have := (enc_tag henc).2 (by simp only [hc', ite_false])
          exact absurd (hl.2.1.1.symm.trans (tag0 (env := c9.envAt k g st.data) this)) (by decide)
      have hsum : g 29 + g 31 = BitVec.ofNat 64 (n0 / 64) := by
        rw [hg29, hhit.2, ← BitVec.ofNat_add, show wN g + (n0 / 64 - wN g) = n0 / 64 by omega])
    all_goals
      auto_args hA hm [.rdi, .rsi, .rsp] with (S m)
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))
      have ha : FirstNonce.atOf st1.data = laneN (tIn m) := by
        rw [FirstNonce.atOf, hsi, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show laneN (tIn m) < 2 ^ 64 by omega)]
    case pre => exact fnPre hpre hk hfr.1 hdi hsp (by omega) (hdf.trans hpre.df)
    case foot => exact ⟨hq.2.1.mono fun _ h => .inl h, hq.2.2⟩
    case post =>
      have hT1 := leafCT hpre hA rfl hm (by decide +kernel) hT hTp
      obtain ⟨hW2, hS2, hct⟩ := fnAfter hpre hfr.1 hfr.2 hT1.1 hT1.2 hsp hq
      reg_is hm .r8 maskT as h8
      auto_args hA hm [.rdx, .rcx] with (S m)
      rw [hsum, shl6] at hdx hcx
      have hres := fnRes hN.is hN.lt hpre.n4 hpre.bits (b := n0 / 64) (Nat.le_refl _) (d := st1.data)
        (d' := st2.data) (by unfold FirstNonce.tplState; rw [FirstNonce.tplOf, hdi, show (3032 : Nat) = 3008 + 24
          from rfl, add_ofNat_add]; exact tAt_lanes hT1.1) ha
        (by rw [FirstNonce.maskOf, h8, maskT_eval _ hv4 hpre.bits])
        (by rw [FirstNonce.sOf, hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)])
        (by rw [FirstNonce.eOf, hcx, enB_eq]) hq
      rcases hres with ⟨h1, h2, -⟩ | ⟨-, h⟩
      · auto_vcl [I10, I8, Hi, Srch, wN]
      · omega)

/-- **Back from the hit batch's `first_nonce`**: its nonce to the join. -/
theorem step10 (hp : Placed code k) (hpre : PreV m) {n0 : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 3488 [] c10 (I10 m n0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 3488 [] c11 (I11 m n0) g' st') st := by
  obtain ⟨⟨⟨⟨hW, hSK, -, -, -⟩, -, -⟩, -⟩, h32, h33⟩ := hA.p
  refine hA.walk hp w10 (by walk_ret) ?_
  auto_leaves cut (
    cut_to [c8 => (
      refine leafNo fun hc => ?_
      have : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.var 32) (.lit 1)) (.lit 0))).eval
          (c10.envAt k g st.data) = false := hc.1
      rw [sev_not, tag1 (env := c10.envAt k g st.data) h32] at this
      exact absurd this (by decide)),
    c11 => (auto_toL hA c11 (I11 m n0) [I11] with [(34, .var 33)] pre (
      have hfr := frLeaf hpre hW hSK (At2H.leafFr hA rfl hm (by decide +kernel))))])

end

end

end X86.Auto.GrindFrom
