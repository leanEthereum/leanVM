module

public import X86.Pilot.PairValuesKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the tail (261 to the return)

Each value times `eq` by `F128::mul_unreduced`, inlined: words 0 and 1 `a0 e0 + a1 e1`, words 2 and 3
`a1 e0 + a0 e1 + x (a1 e1)`, `x (a1 e1)` by an `ADD` and a `SHLD` (`outT`, `out_eval`). The loop's flag is a byte
register the walk keeps symbolic: the one-turn exit is refuted from its bit (`flag_set`).
-/

namespace X86.Pilot.PairValuesTail

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesExit X86.Pilot.PairValuesKit X86.Pilot.PairValuesCongr
open X86.Pilot.MulUnreduced (lo_shl1 hi_shl1)

@[expose] public section

/-- The flag test of the first turn's exit. -/
def flagC : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rsi) (.lit 1))) (.lit 1)) (.lit 0))

theorem shld1 (x y : BitVec 64) : TernOp.apply .shld .W64 x y (BitVec.ofNat 64 1) = x <<< 1 ||| y >>> 63 := by
  simp only [TernOp.apply, low_W64, ext_W64]
  rw [show shiftCount Width.W64 (BitVec.ofNat 64 1) = 1 from rfl]
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, BitVec.drop]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Width.bits] at hi ⊢
  by_cases h : i < 1
  · obtain rfl : i = 0 := by omega
    simp
    rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append]
    rfl
  · simp [hi, h]
    simp only [show 64 + i < 128 by omega, decide_true, Bool.true_and, BitVec.getLsbD_of_ge y (63 + i) (by omega),
      Bool.or_false]
    rw [BitVec.getLsbD_append, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 63 + i - 64 = i - 1 by omega]
    exact BitVec.getLsbD_eq_getElem (by omega)

section
variable [Labels]

theorem flag_set (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .rsi)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

/-- **The product's words.** -/
theorem out_eval (E : Env) (j : Nat) {e : Nat} (he : e < 4) :
    (outT j e).eval E =
      mulW (E.load 0 (128 + 16 * j) 8) (E.load 0 (136 + 16 * j) 8) (E.load 1 16 8) (E.load 1 24 8) e := by
  obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals simp only [outT, mulW, lT, pT, mT, cl, ld, show (0 : Nat) < 2 from by decide,
    show (1 : Nat) < 2 from by decide, show ¬(2 : Nat) < 2 from by decide, show ¬(3 : Nat) < 2 from by decide,
    ↓reduceIte, Sym.eval, VSym.eval, VBin.apply, VUn.apply, BinOp.apply, low_W64, ext_W64]
  all_goals lane_simp
  all_goals try simp only [shld1, lo_shl1, hi_shl1]
  all_goals ac_rfl

end

/-! ## The step -/

section
variable [XHost]

theorem s261 {k : Nat} (hp : Placed code k) : S261 k := by
  intro m hpre st hC
  have hb := hC.base
  have hk := hb.fix.kept
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1⟩ := eq_map hpre hk
  have m2 : Mapped st.data.dmem (outP m) 64 := hpre.oMap.of_kept hk
  let E := Env.ofMachine st.data [(F0 m, 5664), (SA m + BitVec.ofNat 64 40, 32), (outP m, 64)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, hpre.oNw⟩, trivial⟩
    (List.Pairwise.cons (by simp [f0_eq hpre, f0_out hpre]) (List.pairwise_pair.mpr (eq_out hpre)))
  have hm0 : Match E (init [5664, 32, 64] [(.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hb.rsp.trans ((f0_add m).symm.trans (eval_ptr rfl 32).symm), trivial⟩ trivial trivial trivial
  have hm : Match E S261 st.data := by
    refine ((hm0.withAlign ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := F0 m) (n := 5664) rfl]
      exact f0_al hpre
    · show st.data.regs.get64 .rbp = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := SA m + BitVec.ofNat 64 40) (n := 32) rfl, hb.fix.rbp]
      exact (BitVec.add_zero _).symm
    · show st.data.regs.get64 .r14 = E.base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := outP m) (n := 64) rfl, hC.r14]
      exact (BitVec.add_zero _).symm
  ok_split w261_ok with hsp hbp hww hrg hout
  refine walk_then hp w261 hwf (by walk_ret) hC.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    trivial⟩
  · have hw : SameOutside st.data.dmem st'.data.dmem fun q => Wl m q ∨ InRange (outP m) 64 q :=
      (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact .inl (wl_f0 hpre (lo := 256) (hi := 320) (by decide) h1 h2)
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact .inr (out_in hpre (lo := 0) (hi := 64) (by decide) h1 h2)
    have hfr : SameOutside st.data.dmem st'.data.dmem (Wf m) := hw.mono fun _ h => h.elim .inl (.inr ∘ .inl)
    have hxo : SameOutside st.data.dmem st'.data.dmem (Xo m) :=
      hw.mono fun _ h => h.elim (fun h => .inr (wl_wb hpre h)) .inl
    refine exitStep hp hpre st' ⟨hpc', Fix.step hpre hb.fix hfr (X86.Cfg.reg_of hm' hbp) (hm'.kept hwf) hm'.df,
      (hb.frame.trans hfr).mono fun _ hp => hp.elim id (wf_wr hpre), fun j hj e he => ?_,
      RowsOk_congr hpre hxo hC.rows⟩
    rw [V_congr hpre hb.frame hxo j 0, V_congr hpre hb.frame hxo j 1]
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hout (4 * j + e) (List.mem_range.mpr (by omega)))
    rw [show 8 * (4 * j + e) = 32 * j + 8 * e by omega, show (4 * j + e) / 4 = j by omega,
      show (4 * j + e) % 4 = e by omega] at hx
    have e0 : word st.data.dmem (SA m + BitVec.ofNat 64 40 + BitVec.ofNat 64 16) = eqW m 0 :=
      eq_word hpre hb.frame (h := 0) (by decide)
    have e1 : word st.data.dmem (SA m + BitVec.ofNat 64 40 + BitVec.ofNat 64 24) = eqW m 1 :=
      eq_word hpre hb.frame (h := 1) (by decide)
    rw [hm'.word hwf (r := 2) (sz := 64) (o := 32 * j + 8 * e) (by rw [hrg]; rfl) rfl (by omega), hx,
      out_eval E j he, load_eq (r := 0) rfl m0 (by omega), load_eq (r := 0) rfl m0 (by omega),
      load_eq (r := 1) rfl m1 (by decide), load_eq (r := 1) rfl m1 (by decide), e0, e1,
      show 128 + 16 * j = 32 + (96 + 16 * j + 8 * 0) by omega,
      show 136 + 16 * j = 32 + (96 + 16 * j + 8 * 1) by omega,
      f0_fwd, f0_fwd, hC.vals j hj 0 (by decide), hC.vals j hj 1 (by decide)]
  · have h : flagC.eval E = false := hc.1
    rw [flag_set] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.PairValuesTail
