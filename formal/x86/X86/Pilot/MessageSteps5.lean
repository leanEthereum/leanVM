module

public import X86.Pilot.MessageSteps4

/-!
# The pool task of `constraints::message_joined`: a vector's head

The values of the walks' tests as numbers (`gt_lt`, `ult_lt`), what a vector keeps (`vb_keep`); from a vector's head
through its checks to `partial` when `per < 8` (`eq`'s values at 1216) or to the eight values' load (`nstep`).
-/

namespace X86.Pilot.MessageSteps5

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3

@[expose] public section

/-! ## Values -/

theorem ev_lit [Labels] (E : Env) (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

theorem ev_mul [Labels] (E : Env) (a b : Sym) : (Sym.bin .mul .W64 a b).eval E = a.eval E * b.eval E := by
  show BinOp.apply .mul .W64 _ _ = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_add [Labels] (E : Env) (a b : Sym) : (Sym.bin .add .W64 a b).eval E = a.eval E + b.eval E := by
  show BinOp.apply .add .W64 _ _ = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem ev_xor [Labels] (E : Env) (a b : Sym) : (Sym.bin .xor .W64 a b).eval E = a.eval E ^^^ b.eval E := by
  show BinOp.apply .xor .W64 _ _ = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem mulN (a c : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 c = BitVec.ofNat 64 (a * c) :=
  (BitVec.ofNat_mul a c).symm

theorem addN (a c : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 c = BitVec.ofNat 64 (a + c) :=
  (BitVec.ofNat_add a c).symm

theorem ofN_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `x > y`, as numbers. -/
theorem gt_lt [Labels] {E : Env} {x y : Sym} {a c : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) (h : (gtS x y).eval E = true) : c < a := by
  simp only [gtS, SBool.eval, CmpOp.apply, low_W64, hx, hy, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult,
    ofN_lt ha, ofN_lt hc, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨h1, h2⟩ := h
  rcases Nat.lt_or_ge c a with h3 | h3
  · exact h3
  · exact absurd (by rw [show a = c by omega]) h2

theorem gt_ge [Labels] {E : Env} {x y : Sym} {a c : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64) (h : (gtS x y).eval E = false) :
    a ≤ c := by
  simp only [gtS, SBool.eval, CmpOp.apply, low_W64, hx, hy, Bool.and_eq_false_iff, Bool.not_eq_false', BitVec.ult,
    ofN_lt ha, ofN_lt hc, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · omega
  · have := congrArg BitVec.toNat h
    rw [ofN_lt ha, ofN_lt hc] at this
    omega

theorem ult_lt [Labels] {E : Env} {x y : Sym} {a c : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : (SBool.cmp .ult .W64 x y).eval E = true) : a < c := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, BitVec.ult, ofN_lt ha, ofN_lt hc, decide_eq_true_eq] at h
  exact h

theorem p7_le [Labels] {E : Env} {p : Nat} (hp : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 p) (hl : p < 2 ^ 64)
    (h : p7.eval E = true) : p ≤ 7 := by
  simp only [p7, SBool.eval, CmpOp.apply, low_W64, hp, ev_lit, Bool.or_eq_true, BitVec.ult, ofN_lt hl,
    decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | h
  · rw [ofN_lt (by decide)] at h
    omega
  · have := congrArg BitVec.toNat h
    rw [ofN_lt hl, ofN_lt (by decide)] at this
    omega

theorem p7_ge [Labels] {E : Env} {p : Nat} (hp : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 p) (hl : p < 2 ^ 64)
    (h : p7.eval E = false) : 8 ≤ p := by
  simp only [p7, SBool.eval, CmpOp.apply, low_W64, hp, ev_lit, Bool.or_eq_false_iff, BitVec.ult, ofN_lt hl,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨h1, h2⟩ := h
  rw [ofN_lt (by decide)] at h1
  rcases Nat.lt_or_ge p 8 with h3 | h3
  · exact absurd (by rw [show p = 7 by omega]) h2
  · exact h3

/-! ## What a vector keeps -/

/-- The words a vector keeps: the task's, its own head's. -/
def vbO : List Nat := tkO ++ [336, 360, 192, 344, 248, 352, 216, 240]

section
variable [Host]

theorem vb_keep {m : MachineData} (hpre : Pre m) {i t b : Nat} {d d' : MachineData} (h : VB m i t b d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL vbO lim = true) (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : VB m i t b d' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  refine ⟨tkb_keep hpre h.tk hf hin (avoidL_mono hav (by decide)) hb hdf hk, h.b1, h.b2,
    words_keepL (by omega) h.tw hf
      (by rw [show (tkW m t).map Prod.fst = [208, 336, 360] from rfl]; exact avoidL_mono hav (by decide))
      (by simp [tkW]),
    words_keepL (by omega) h.wk hf
      (by rw [show (wkW m).map Prod.fst = [192, 344, 248, 352, 216] from rfl]; exact avoidL_mono hav (by decide))
      (by simp [wkW]),
    words_keepL (by omega) h.r240 hf
      (by rw [show (w240 m b).map Prod.fst = [240] from rfl]; exact avoidL_mono hav (by decide)) (by simp [w240])⟩

/-- The numbers a vector's checks compare. -/
theorem vb_nat {m : MachineData} (hpre : Pre m) {i t b : Nat} {d : MachineData} (h : VB m i t b d) :
    wd m * (b + 1) ≤ lowsN m ∧ wd m * (b + 1) ≤ highsN m ∧ per m * b + per m ≤ eqN m ∧
      16 * eqN m ≤ 2 ^ 64 ∧ 128 * lowsN m ≤ 2 ^ 64 ∧ 128 * highsN m ≤ 2 ^ 64 ∧ b < 2 ^ 64 := by
  have hb : b + 1 ≤ vecs m := Nat.lt_of_lt_of_le h.b2 (Nat.min_le_left _ _)
  have h1 := Nat.mul_le_mul_left (wd m) hb
  have h2 := Nat.mul_le_mul_left (per m) hb
  have q := hpre.eq.nw
  have l := hpre.lo.nw
  have hh := hpre.hi.nw
  have hv := (vecW m).isLt
  unfold NoWrap at q l hh
  unfold vecs at hb
  rw [Nat.mul_add_one] at h2
  refine ⟨Nat.le_trans h1 hpre.wl, Nat.le_trans h1 hpre.wh, Nat.le_trans h2 hpre.pe, by omega, by omega, by omega,
    by omega⟩

/-- **A vector's head**: its checks, then `partial` (`per < 8`, `eq`'s values at 1216) or the eight values' load. -/
theorem nstep {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partialL) Partial16.Pre Partial16.Post)
    {m : MachineData} (hpre : Pre m) {i t b : Nat} (st : MachineState) (hN : B90 k m i t b st) :
    Eventually (step1 Host.exe) (fun st' => P134 k m i t b st' ∨ Q120 k m i t b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hN.vb
  have hK := hV.tk
  have hi : i ≤ eOf m := Nat.le_of_lt hK.lt
  have hB := hK.bs
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := vb_nat hpre hV
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := ro_map hB hpre.fC
  have hmP := ro_map hB hpre.pC
  have a1 := ro_apart hpre hpre.fC
  have a2 := ro_apart hpre hpre.pC
  have a3 := hpre.fpe
  let E := Env.ofMachine st.data [(G m, 2144), (fP m, 72), (fw m 56, 8)] (fun _ => 0) (Host.addrOf (k + 134)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hpre.fC.nw⟩, ⟨hmP, hpre.pC.nw⟩, trivial⟩
    (by simp [E, a1, a2, a3])
  have hm : Match E SN st.data := by
    have h0 : Match E (init [2144, 72, 8] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hN.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial
        trivial
    refine ((h0.withAlias ?_).withAlias ?_).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
    · exact alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl (hV.wk (216, fP m) (by simp [wkW]))
    · exact alias_ld (r0 := 1) (r := 2) rfl hmF (by decide) rfl (ro_word hpre hi hB hpre.fC (o := 56) (by decide))
  have hl1 : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = fw m o :=
    fun o ho => (load_eq (r := 1) rfl hmF ho).trans (ro_word hpre hi hB hpre.fC (o := o) ho)
  have hl2 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (per m) := by
    have h0 := ro_word hpre hi hB hpre.pC (o := 0) (by decide)
    simp only [BitVec.add_zero] at h0
    rw [show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmP (by decide), BitVec.add_zero, h0]
    exact toN _
  have hl352 : (Sym.load 0 352 8).eval E = BitVec.ofNat 64 (lowsN m) :=
    ((load_eq (r := 0) (off := 352) rfl hmG (by decide)).trans (hV.wk (352, fw m 16) (by simp [wkW]))).trans (toN _)
  have hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 (wd m) := hN.rdi.trans (toN _)
  have hcx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 b := hN.rcx
  have hr0 : rS0.eval E = BitVec.ofNat 64 (wd m * b) := by
    rw [rS0, ev_mul, hdi, hcx, mulN]
  have hr1 : rS1.eval E = BitVec.ofNat 64 (wd m * (b + 1)) := by
    rw [rS1, ev_mul, ev_add, hdi, hcx, ev_lit, addN, mulN]
  have hpb : pbS.eval E = BitVec.ofNat 64 (per m * b) := by
    rw [pbS, ev_mul, hcx, hl2, mulN, Nat.mul_comm]
  have hpb8 : (Sym.bin .add .W64 pbS (.lit 8)).eval E = BitVec.ofNat 64 (per m * b + 8) := by
    rw [ev_add, hpb, ev_lit, addN]
  have hw1 : wd m * b ≤ wd m * (b + 1) := Nat.mul_le_mul_left _ (Nat.le_succ b)
  have hpl : per m < 2 ^ 64 := (perW m).isLt
  have hhs : highsN m < 2 ^ 64 := (fw m 32).isLt
  have heq : eqN m < 2 ^ 64 := (fw m 48).isLt
  have hacc : ∀ (d : MachineData) (lim : List (Nat × Nat)), SameOutside st.data.dmem d.dmem (FrL m lim) →
      avoidL accO lim = true → AccAt m t (fun _ => b - bS m t) d.dmem :=
    fun d lim hf hav => acc_keep (by omega) hN.acc hf hav
  refine walk_then hp wN hwf (by walk_ret) hN.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_, fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have := ult_lt hr1 hr0 (by omega) (by omega) hc.1
    omega
  · have := gt_lt hr1 hl352 (by omega) (by omega) hc.1
    omega
  · have := gt_lt (c := highsN m) hr1 ((hl1 32 (by decide)).trans (toN _)) (by omega) hhs hc.1
    omega
  · -- `partial`
    have hp7 := p7_le hl2 hpl hc.1
    have w3 := wN_3
    unfold nOk at w3
    ok_split w3 with hcx1 hsi1 hdx1 hr81 hbx1 hr151 hr131 hbp1 h3681 hrg1 hdi1 hsp1 hww1
    have hf1 := frL_walk hm1 hwf hww1 (m := m) rfl rfl
    have hV1 := vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp1)) hm1.df (hm1.kept hwf)
    have hB1 := hV1.tk.bs
    have hk1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
    obtain ⟨hmG1, -⟩ := mapG hpre hk1
    have hsp : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 152)
    have e_out : Partial16.outOf st1.data = G m + BitVec.ofNat 64 1216 :=
      (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 1216)
    have e_n : Partial16.nOf st1.data = per m := by
      unfold Partial16.nOf; rw [hm1.regs .r8 _ hr81, hl2, ofN_lt hpl]
    have e_rcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (per m * b) := (hm1.regs .rcx _ hcx1).trans hpb
    have e_i : Partial16.iOf st1.data = per m * b := by
      unfold Partial16.iOf; rw [e_rcx, ofN_lt (by omega)]
    have e_len : Partial16.lenOf st1.data = eqN m := by
      unfold Partial16.lenOf; rw [hm1.regs .rdx _ hdx1, hl1 48 (by decide)]; rfl
    have e_val : Partial16.valOf st1.data = eqP m + BitVec.ofNat 64 (16 * (per m * b)) := by
      unfold Partial16.valOf; rw [hm1.regs .rsi _ hsi1, e_rcx, hl1 40 (by decide), shl4]; rfl
    have e_zone : Partial16.zoneOf st1.data = G m := by
      unfold Partial16.zoneOf; rw [hsp, BitVec.add_sub_cancel]
    have eqn := hpre.eq.nw
    have eqa := ro_apart hpre hpre.eq
    have eqp := (eqP m).isLt
    have hpbz : per m * b = 0 ∨ 0 < per m := by
      rcases Nat.eq_zero_or_pos (per m) with h | h
      · left; rw [h, Nat.zero_mul]
      · right; exact h
    unfold NoWrap at eqn
    unfold Apart at eqa
    have hvn : (eqP m + BitVec.ofNat 64 (16 * (per m * b))).toNat = (eqP m).toNat + 16 * (per m * b) :=
      toNat_add_ofNat _ _ (by omega)
    have e1216 := g_add hpre (o := 1216) (by decide)
    have e152 := g_add hpre (o := 152) (by decide)
    have hP : Partial16.Pre st1.data := by
      refine ⟨by rw [e_n]; omega, by rw [e_i, e_n, e_len]; omega, by rw [hsp, e152]; omega,
        by rw [hsp, e152]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e_out]; exact (frame_part hmG1 hnG (Kept.refl _) (o := 1216) (n := 128) (by decide) (by decide)).1
      · rw [e_out]; exact (frame_part hmG1 hnG (Kept.refl _) (o := 1216) (n := 128) (by decide) (by decide)).2
      · rw [e_zone]; exact mapped_sub hmG1 hnG (Nat.le_refl _) (by omega)
      · rw [e_zone]; unfold NoWrap at hnG ⊢; omega
      · rw [e_val, e_n]
        exact (part_ok hpre.eq.map hpre.eq.nw hk1 (by rw [hvn]; omega) (by rw [hvn]; omega)).1
      · rw [e_val, e_n]; unfold NoWrap; rw [hvn]; omega
      · rw [e_out, e_zone]; unfold Apart; rw [e1216]; omega
      · rw [e_out, e_val, e_n]; unfold Apart; rw [e1216, hvn]; omega
      · rw [e_zone, e_val, e_n]; unfold Apart; rw [hvn]; omega
    have hX : ∀ p, (InRange (Partial16.outOf st1.data) 128 p ∨ InRange (Partial16.zoneOf st1.data) 152 p) →
        FrL m [(1216, 1344), (0, 152)] p := by
      rintro p (h | h)
      · rw [e_out] at h
        exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
      · rw [e_zone, show G m = G m + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm] at h
        exact frL_mono (by simp) (frL_of_inRange (by omega) (by decide) h)
    refine CallFrame.step hB1.cf hpc1 hpart hP (X := FrL m [(1216, 1344), (0, 152)])
      (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩) (ws_notFr hpre (by decide))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inl ?_)
    obtain ⟨hwords, hf2', hsv2⟩ := hq
    have hf2 := hf2'.mono hX
    have hw368 : word st1.data.dmem (G m + BitVec.ofNat 64 368) = BitVec.ofNat 64 (b + 1) := by
      rw [hm1.word hwf (r := 0) (o := 368) (sz := 2144) (by rw [hrg1]; rfl) rfl (by decide), h3681, ev_add, hcx,
        ev_lit, addN]
    refine ⟨hpc2, vb_keep hpre hV1 hf2 (by decide) (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1,
      by rw [rsp_back hsp hsp2], ?_, ?_, ?_, ?_, ?_,
      acc_keep (by omega) (hacc st1.data _ hf1 (by decide)) hf2 (by decide)⟩
    · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx1, hr0]
    · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ hr151).trans (hl1 8 (by decide)))
    · exact (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ hr131).trans (hl1 24 (by decide)))
    · rw [word_keepL (by omega) hf2 (by decide) (by decide), hw368]
    · intro l hl h hh
      have hw := hwords (2 * l + h) (by omega)
      rw [e_out, e_n, e_val] at hw
      have ea : G m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (8 * (2 * l + h)) =
          G m + BitVec.ofNat 64 (1216 + 16 * l + 8 * h) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1216 + 8 * (2 * l + h) = 1216 + 16 * l + 8 * h by omega]
      rw [ea] at hw
      rw [hw]
      unfold eqW
      by_cases hlp : l < per m
      · simp only [show 2 * l + h < 2 * per m by omega, show (8 ≤ per m ∨ l < per m) from Or.inr hlp,
          ↓reduceIte]
        have ev : eqP m + BitVec.ofNat 64 (16 * (per m * b)) + BitVec.ofNat 64 (8 * (2 * l + h)) =
            eqP m + BitVec.ofNat 64 (16 * (per m * b + l) + 8 * h) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show 16 * (per m * b) + 8 * (2 * l + h) = 16 * (per m * b + l) + 8 * h by omega]
        rw [ev]
        exact ro_word hpre hi hB1 hpre.eq (o := 16 * (per m * b + l) + 8 * h) (by omega)
      · simp only [show ¬(2 * l + h < 2 * per m) by omega, show ¬(8 ≤ per m ∨ l < per m) by omega, ↓reduceIte]
  · have := gt_lt hpb (ev_lit E _) (by omega) (by decide) hc.1
    omega
  · have hp8 := p7_ge hl2 hpl hc.2.2.1
    have := gt_lt (c := eqN m) hpb8 ((hl1 48 (by decide)).trans (toN _)) (by omega) heq hc.1
    omega
  · -- the eight values' load
    have hp8 := p7_ge hl2 hpl hc.2.2.1
    have w5 := wN_5
    unfold nOk at w5
    ok_split w5 with hcx1 hsi1 hdx1 hr81 hbx1 hr151 hr131 hbp1 h3681 hrg1 hdi1 hsp1 hww1
    have hf1 := frL_walk hm1 hwf hww1 (m := m) rfl rfl
    refine ⟨hpc1, vb_keep hpre hV hf1 (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp1)) hm1.df
      (hm1.kept hwf), (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 160), hp8, (hm1.regs .rcx _ hcx1).trans hpb,
      (hm1.regs .rsi _ hsi1).trans (hl1 40 (by decide)), (hm1.regs .rbx _ hbx1).trans hr0,
      (hm1.regs .rdi _ hdi1).trans hN.rdi, (hm1.regs .r15 _ hr151).trans (hl1 8 (by decide)),
      (hm1.regs .r13 _ hr131).trans (hl1 24 (by decide)), ?_, hacc st1.data _ hf1 (by decide)⟩
    rw [hm1.word hwf (r := 0) (o := 368) (sz := 2144) (by rw [hrg1]; rfl) rfl (by decide), h3681, ev_add, hcx,
        ev_lit, addN]

end

end

end X86.Pilot.MessageSteps5
