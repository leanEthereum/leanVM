module

public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovDefs
public import X86.Cfg.Sim2HeapVec

/-!
# `coverage::sorted_firsts`: the fill loop with the registry, and `vec![0; n]`

`fillTurn`: `CovFill.turn` over `FillP` (the order block's registry entry carried): back to the head with `i + 1`, or,
at the last turn, through `vec::from_elem_global(out, 0, n)` (`At2H.fromElemUsize`) to `c40` with the order filled
(`P40`).
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [AllocModel]

/-- Back from `from_elem`: the order filled (ghost 18), the new block (ghost 22) with its capacity and length `n`. -/
def P40 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m0 d ∧ HeapBlk m0 (g 18) ((g Reg64.rdx.idx).toNat * 8) d ∧
    HeapBlk m0 (g 22) ((g Reg64.rdx.idx).toNat * 8) d ∧
    g 23 = g Reg64.rdx.idx ∧ g 24 = g Reg64.rdx.idx ∧
    (∀ t < (g Reg64.rdx.idx).toNat, word d.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t) ∧
    0 < (g Reg64.rdx.idx).toNat ∧ (g Reg64.rdx.idx).toNat * 64 < 2 ^ 63

variable [XHost] {k : Nat} {m0 : MachineData}

/-- The `from_elem` label. -/
abbrev feL : Label := "_RINvNtCsaWpKMZoDXGk_5alloc3vec16from_elem_globaljECskJOmfFTGJj7_8verifier"

/-- **A turn of the fill loop**, the registry carried; the last one through `vec![0; n]` to `c40`. -/
theorem fillTurn (hp : Placed code k) (hpre : Pre m0)
    (hfe : Spec (Labels.label feL) FromElemUsize.Pre FromElemUsize.Post) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c21 (FillP m0) g st) :
    Eventually stepX (fun st' => (∃ g', At2H k m0 176 (allocO m0 176 120) c21 (FillP m0) g' st' ∧
      (g' 19).toNat = (g 19).toNat + 1) ∨ ∃ g', At2H k m0 176 (allocO m0 176 120) c40 (P40 m0) g' st') st := by
  obtain ⟨⟨hi, h8, hmem⟩, hkp, hblk, hlt⟩ := hA.p
  have hb0 : (c21.regions g)[0]? = some (g 17, 184) := rfl
  have hb1 : (c21.regions g)[1]? = some (g 20, 8) := rfl
  have hH : c21.H k g st.data = [(g 18, (g Reg64.rdx.idx).toNat * 8)] := by
    show [((Sym.var 18).eval (c21.envAt k g st.data),
      ((Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval (c21.envAt k g st.data)).toNat)] = _
    rw [show (Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval (c21.envAt k g st.data) =
      BinOp.apply .mul .W64 (g Reg64.rdx.idx) (BitVec.ofNat 64 8) from rfl, mul8_toNat h8]
    rfl
  have hx : ((g 18, (g Reg64.rdx.idx).toNat * 8) : BitVec 64 × Nat) ∈ c21.H k g st.data := by
    rw [hH]
    exact List.mem_singleton_self _
  have hnw : (g 18).toNat + (g Reg64.rdx.idx).toNat * 8 ≤ 2 ^ 64 := hA.hnw _ hx
  have hal : g 20 = BinOp.apply .add .W64 (g 18) (BinOp.apply .mul .W64 (g 19) (BitVec.ofNat 64 8)) := by
    have := hA.m.aliases (eltS (.var 19)) 1 0 rfl
    rw [Env.base_eq (env := c21.envAt k g st.data) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero] at this
    exact this.symm
  have h20 : (g 20).toNat = (g 18).toNat + (g 19).toNat * 8 := by
    rw [hal]
    exact elt_toNat (by omega)
  have hap0 : Apart (g 17) 184 (g 18) ((g Reg64.rdx.idx).toNat * 8) := by
    have h := hA.hout 0 _ _ hb0 rfl _ hx
    unfold SepH at h
    rcases h with h | h | h
    · omega
    · omega
    · exact h
  have keep : ∀ {S : SState} {st' : MachineState} {lim : List (Nat × Nat × Nat)},
      Match (c21.envAt k g st.data) S st'.data → writesWithin S lim = true →
      (∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 184) ∨ q = (1, 0, 8)) → ∀ t < (g 19).toNat,
      word st'.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := by
    intro S st' lim hm hlim hq t ht
    have hy : (g 18 + BitVec.ofNat 64 (8 * t)).toNat = (g 18).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
    rw [hA.keep_word hm hlim (by unfold NoWrap; omega) fun q hq' b nr hb => ?_]
    · exact hmem t ht
    · rw [hy]
      rcases hq q hq' with ⟨h0, hhi⟩ | rfl
      · rw [h0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold Apart at hap0
        omega
      · simp only at hb
        rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        omega
  have hat : g 18 + BitVec.ofNat 64 (8 * (g 19).toNat) = g 20 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), h20]
    omega
  have hv19 : (Sym.var 19).eval (c21.envAt k g st.data) = BitVec.ofNat 64 (g 19).toNat := by
    show g 19 = _
    simp
  refine hA.walk hp w21x (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 := hc.1
    change (!(CmpOp.apply .eq .W64 (g Reg64.rdx.idx) (BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 1)))) = true
      at hc1
    have hg19 : (g 19).toNat + 1 < 2 ^ 64 := by omega
    have hne : (g Reg64.rdx.idx).toNat ≠ (g 19).toNat + 1 := by
      intro h
      rw [← add1_toNat hg19] at h
      rw [BitVec.eq_of_toNat_eq h] at hc1
      simp [CmpOp.apply] at hc1
    have e19 := At2H.g'_eq (env := c21.envAt k g st.data) infB19
    have e20 := At2H.g'_eq (env := c21.envAt k g st.data) infB20
    have e18 := At2H.g'_eq (env := c21.envAt k g st.data) infB18
    have eN := At2H.g'_keep (env := c21.envAt k g st.data) infBN
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm limBa fitBa
    have t19 : (At2H.g' σ21 c21 c21 w21x.S0 (c21.envAt k g st.data) 19).toNat = (g 19).toNat + 1 := by
      rw [e19, ev_bin, ev_var, ev_lit, vars_env]
      exact add1_toNat hg19
    have t18 : At2H.g' σ21 c21 c21 w21x.S0 (c21.envAt k g st.data) 18 = g 18 := by rw [e18, ev_var, vars_env]
    refine .done _ (.inl ⟨_, hA.next (B := c21) (P' := FillP m0) (σ0 := σ21) (p := 1) hm hpc okB
      (fun q hq b n hb => ?_) (pw_one (by decide)) (At2H.aliases_of alB)
      ⟨⟨?_, ?_, ?_⟩, fun q hq => (hlv q).trans (hkp q hq), ⟨?_, ?_, ?_⟩, ?_⟩, t19⟩)
    · simp only [c21, List.mem_singleton] at hq
      subst hq
      simp only at hb
      rw [show (c21.regions (At2H.g' σ21 c21 c21 w21x.S0 (c21.envAt k g st.data)))[1]? =
        some (At2H.g' σ21 c21 c21 w21x.S0 (c21.envAt k g st.data) 20, 8) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hH]
      refine ⟨_, rfl, ?_⟩
      have h1 := add1_toNat hg19
      have h2 : (At2H.g' σ21 c21 c21 w21x.S0 (c21.envAt k g st.data) 20).toNat =
          (g 18).toNat + ((g 19).toNat + 1) * 8 := by
        rw [e20, eltS, ev_bin, ev_bin, ev_bin, ev_var, ev_var, ev_lit, ev_lit, vars_env,
          elt_toNat (by rw [h1]; omega), h1]
      unfold Within
      simp only
      omega
    · rw [t19, eN]
      show (g 19).toNat + 1 < (g Reg64.rdx.idx).toNat
      omega
    · rw [eN]
      exact h8
    · intro t ht
      rw [t19] at ht
      rw [t18]
      rcases Nat.lt_or_ge t (g 19).toNat with h | h
      · exact keep hm limBa (fun q hq => .inr (List.mem_singleton.mp hq)) t h
      · obtain rfl : t = (g 19).toNat := by omega
        rw [hat, leaf_word hm hA.wf hb1 (Nat.le_refl 8), ldBa, hv19]
    · rw [t18, eN, hlv]
      exact hblk.lv
    · rw [t18]
      exact hblk.nz
    · rw [t18, eN]
      exact hblk.born
    · rw [eN]
      exact hlt
  · have hc1 := hc.1
    change (!(CmpOp.apply .eq .W64 (g Reg64.rdx.idx) (BinOp.apply .add .W64 (g 19) (BitVec.ofNat 64 1)))) = false
      at hc1
    have hg19 : (g 19).toNat + 1 < 2 ^ 64 := by omega
    have heq : (g Reg64.rdx.idx).toNat = (g 19).toNat + 1 := by
      simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc1
      rw [hc1, add1_toNat hg19]
    -- the order filled at the call
    have hfill : ∀ t < (g Reg64.rdx.idx).toNat,
        word st1.data.dmem (g 18 + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t := by
      intro t ht
      rcases Nat.lt_or_ge t (g 19).toNat with h | h
      · refine keep hm limBb (fun q hq => ?_) t h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inl ⟨rfl, by decide⟩
        · exact .inl ⟨rfl, by decide⟩
        · exact .inr rfl
      · obtain rfl : t = (g 19).toNat := by omega
        rw [hat, leaf_word hm hA.wf hb1 (Nat.le_refl 8), ldBb, hv19]
    let E := c21.envAt k g st.data
    have hw := hpre.win
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm limBb fitBb
    have hk1 := hm.kept hA.wf
    have hdx : reg st1.data .rdx = g Reg64.rdx.idx := hm.regs .rdx _ dx40
    have hdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 56 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ di40]
      show E.base 0 + BitVec.ofInt 64 56 = _
      rw [Env.base_eq (env := E) hb0]
      rfl
    have hsi : reg st1.data .rsi = 0 := hm.regs .rsi _ si40
    have w1 := hA.win hw hm fc40 (K := stack + 80) (by omega)
    have w2 := hA.win hw hm fc40 (K := 120) (by omega)
    -- a byte of the order is in no outer range
    have noO : ∀ a, InRange (g 18) ((g Reg64.rdx.idx).toNat * 8) a → InOuter (allocO m0 176 120) a → False := by
      intro a ha ⟨o, ho, hin⟩
      have hap : Apart (g 18) ((g Reg64.rdx.idx).toNat * 8) o.1 o.2 := hA.hO _ hx (by simp only; omega) o ho
      have honw := hw.onw o ho
      unfold NoWrap at honw
      rw [inRange_iff honw] at hin
      rw [inRange_iff hnw] at ha
      unfold Apart at hap
      omega
    refine X86.Eventually.mono (At2H.fromElemUsize hA hw (by decide) hpre.al (by decide) hm hpc hfe rfl ok40 fc40
      (o := 56) (by decide) (by decide) hdi hsi (by rw [hdx]; omega) fun st2 hq => ?_) fun _ h => .inr ⟨_, h⟩
    have e18 : gCH [] [] resM40 c21 c40 w21x.S1 E st2.data 18 = g 18 :=
      gC_var (by decide) (by decide) gs40 (by decide)
    have eN : gCH [] [] resM40 c21 c40 w21x.S1 E st2.data Reg64.rdx.idx = g Reg64.rdx.idx :=
      gC_var (by decide) (by decide) gs40 (by decide)
    have eb : ∀ o, E.base 0 + BitVec.ofNat 64 o = g 17 + BitVec.ofNat 64 o := fun o => by
      rw [Env.base_eq (env := E) hb0]
    have e22 : gCH [] [] resM40 c21 c40 w21x.S1 E st2.data 22 = FromElemUsize.blk st1.data st2.data := by
      show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 64) = word st2.data.dmem (reg st1.data .rdi + _)
      rw [eb, hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e23 : gCH [] [] resM40 c21 c40 w21x.S1 E st2.data 23 = word st2.data.dmem (reg st1.data .rdi) := by
      show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 56) = _
      rw [eb, hdi]
    have e24 : gCH [] [] resM40 c21 c40 w21x.S1 E st2.data 24 =
        word st2.data.dmem (reg st1.data .rdi + BitVec.ofNat 64 16) := by
      show word st2.data.dmem (E.base 0 + BitVec.ofNat 64 72) = _
      rw [eb, hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨hcap, hlen, -, hpos, hso, -⟩ := hq
    have hn0 : FromElemUsize.nOf st1.data ≠ 0 := by
      show (reg st1.data .rdx).toNat ≠ 0
      rw [hdx]
      omega
    obtain ⟨hb0', -, hF, -, hadd⟩ := hpos hn0
    obtain ⟨-, hnone, -, -⟩ := hF
    have hn' : FromElemUsize.nOf st1.data = (g Reg64.rdx.idx).toNat := by
      show (reg st1.data .rdx).toNat = _
      rw [hdx]
    rw [hn'] at hnone hadd
    -- a byte of data memory at the call is not the new block
    have notB : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ FromElemUsize.blk st1.data st2.data := by
      rintro q hq rfl
      have := hnone 0 (by omega)
      rw [BitVec.add_zero] at this
      rw [this] at hq
      cases hq
    have h18m : (st1.data.dmem.get? (g 18)).isSome := by
      have := ((hA.hmap _ hx).of_kept hk1) 0 (by omega)
      rwa [BitVec.add_zero] at this
    refine ⟨?_, fun q hq => (by cases hq), ?_⟩
    · show [((Sym.var 22).eval _, (n8S.eval _).toNat)] = _
      rw [n8S, ev_var, ev_bin, ev_var, ev_lit, vars_env, e22, eN, mul8_toNat h8, hdx, Nat.mul_comm]
    · refine ⟨fun q hq => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, fun t ht => ?_, ?_, ?_⟩
      · rw [hadd.2 q (notB q (hk1 _ (hA.kept _ hq))), hlv q]
        exact hkp q hq
      · rw [e18, eN, hadd.2 _ (notB _ h18m), hlv]
        exact hblk.lv
      · rw [e18]
        exact hblk.nz
      · rw [e18, eN]
        exact hblk.born
      · rw [e22, eN, Nat.mul_comm]
        exact hadd.1
      · rw [e22]
        exact hb0'
      · rw [e22, eN]
        intro i hi
        cases h : m0.dmem.get? (FromElemUsize.blk st1.data st2.data + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have h1 := hk1 _ (hA.kept _ (by rw [h]; rfl))
          rw [hnone i (by omega)] at h1
          cases h1
      · unfold FromElemUsize.outOf at hcap
        rw [e23, eN, hcap, hdx]
      · rw [e24, eN]
        unfold FromElemUsize.outOf at hlen
        rw [hlen, hdx]
      · rw [e18]
        rw [eN] at ht
        have hy : (g 18 + BitVec.ofNat 64 (8 * t)).toNat = (g 18).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
        rw [hso.word fun i hi hR => ?_]
        · exact hfill t ht
        · have hyi : (g 18 + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 i).toNat = (g 18).toNat + 8 * t + i := by
            rw [toNat_add_ofNat _ _ (by omega), hy]
          have hin : InRange (g 18) ((g Reg64.rdx.idx).toNat * 8) (g 18 + BitVec.ofNat 64 (8 * t) +
              BitVec.ofNat 64 i) := by
            rw [inRange_iff hnw, hyi]
            omega
          rcases hR with hR | hR | hR | hR | hR
          · unfold FromElemUsize.outOf at hR
            rw [hdi] at hR
            have hnw0 := hA.wf.noWrap 0 _ _ hb0
            unfold NoWrap at hnw0
            have h56 : (g 17 + BitVec.ofNat 64 56).toNat = (g 17).toNat + 56 := toNat_add_ofNat _ _ (by omega)
            rw [inRange_iff (by rw [h56]; omega), h56, hyi] at hR
            unfold Apart at hap0
            omega
          · have hbm : (st1.data.dmem.get? (g 18 + BitVec.ofNat 64 (8 * t + i))).isSome :=
              ((hA.hmap _ hx).of_kept hk1) _ (by omega)
            rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hbm
            have hbnw : NoWrap (FromElemUsize.blk st1.data st2.data) (8 * (g Reg64.rdx.idx).toNat) := by
              have := hpos hn0
              rw [hn'] at this
              exact this.2.2.1.1
            unfold NoWrap at hbnw
            rw [hn', inRange_iff (by omega)] at hR
            obtain ⟨j, hj, hje⟩ := addr_of_range hR.1 hR.2
            rw [hje, hnone j (by omega)] at hbm
            cases hbm
          · exact noO _ hin ⟨_, reg_memO m0 176 120, hR⟩
          · have eWZ : ZeroedKit.WZ 48 st1.data = rspOf st1.data - BitVec.ofNat 64 (stack + 80) := by
              unfold ZeroedKit.WZ
              rw [show stack + 32 + 48 = stack + 80 by omega]
            rw [eWZ] at hR
            exact noO _ hin (w1.2.2.2.2 _ hR)
          · exact noO _ hin (w2.2.2.2.2 _ (by
              have : ZeroedKit.ZZ 48 st1.data = rspOf st1.data - BitVec.ofNat 64 120 := rfl
              rw [this] at hR
              unfold InRange at hR ⊢
              omega))
      · rw [eN]
        omega
      · rw [eN]
        exact hlt

end

end

end X86.Pilot.CovFill
