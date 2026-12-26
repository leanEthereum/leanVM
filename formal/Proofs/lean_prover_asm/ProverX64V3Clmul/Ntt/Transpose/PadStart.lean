module

public import ProverX64V3Clmul.Ntt.Transpose.LaneStep
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: a padding lane's first row

`pad_start`: a padding lane of more rows than one, its first row zeroed, to `c210`.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

variable [Host] {k : Nat} {x : Ctx}

/-- **A padding lane of more rows**: its first row zeroed, to `c210` at its second. -/
theorem pad_start (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g st (rtRel x.Rel)) (hPL : PL x g st.data)
    (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {st' : MachineState}
    (hm : Match (c192.envAt k g st.data) w192.S7 st'.data) (hpc : st'.pc = Host.addrOf (k + 210))
    (hpd : (g 47).toNat < x.c.pad) (hrc : x.c.rowWords - 1 < x.c.chunk - 1 - (g 47).toNat)
    (hrow : (∀ a, InLim (c192.envAt k g st.data) [(14, 0, 8)] a → InRange (g 54) (8 * x.c.chunk) a) ∧
      Filled x (g 54) (g 30).toNat (g 47).toNat st'.data.dmem ∧
      Rows x (g 54) (g 30).toNat (g 47).toNat 1 st'.data.dmem) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c210 (P210 x) g' st' (rtRel x.Rel) ∧ g' 47 = g 47 := by
  obtain ⟨hTS, h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn, hle, e54, -⟩ := hPL
  obtain ⟨hW, hF', hR'⟩ := hrow
  have hTS0 := hTS
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS0
  let env := c192.envAt k g st.data
  let g' := gOf σ210 env
  have hok := w192_10
  have hwi : writesWithin w192.S7 [(14, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf hwi
  obtain ⟨_, _, hF, _, hR⟩ := id hIn
  have hlenl : len ≤ l.2 := hF.2.2.2.1.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hcw : ∀ a, InRange (g 54) (8 * x.c.chunk) a → InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by rw [e54] at h; exact InRange.mono h (by unfold lineBlock lineBytes; dsimp only; omega)
  obtain ⟨hTS', hIn'⟩ := lane_mem hx hTS hIn hk hs (fun a h ↦ hcw a (hW a h)) hm.df
  obtain ⟨hrwc, h8c, -⟩ := lane_bounds hx hTS
  have hg := hx.geom
  set lane := (g 47).toNat with hl
  have hchunk : x.c.chunk = x.c.tileRows * x.c.rowWords := hg.2.2.2.1
  have htr2 : 1 < x.c.tileRows := by
    rcases Nat.lt_or_ge x.c.tileRows 2 with h | h
    · have : x.c.tileRows = 1 := by have := hg.2.1; omega
      rw [this, Nat.one_mul] at hchunk
      omega
    · omega
  have hk' : KeptRel (rtRel x.Rel) x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hr1 : 1 * x.c.rowWords + lane < x.c.chunk := by omega
  have hcL : x.c.chunk ≤ 8 * l.2 := by omega
  have e56 : g' 56 = g 54 + BitVec.ofNat 64 (8 * (1 * x.c.rowWords + lane)) := by
    show g 52 = _
    rw [e52, e55, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hb14 : (c210.regions g')[14]? = some (g' 55, 8) := rfl
  have hb15 : (c210.regions g')[15]? = some (g' 56, 8) := rfl
  have hnwT : (g 54).toNat + 8 * x.c.chunk ≤ 2 ^ 64 := by rw [e54]; omega
  refine ⟨g', lane_edge hA hm hpc hok (by
      have cov := lane_cov
      simp only [Bool.and_eq_true] at cov
      exact cov.1.1.1.1.1.1.1.2) rfl
    (fun a h ↦ (hR.linesOut hx.tlsT (hcw a (hW a h))).elim .inl .inr) ?_ ?_
    (fun q hq ↦ by simp [c210, base] at hq) ⟨⟨hTS', h36, h37, hlane, e55, e48, e52, e49, e53, l, len, hIn',
      hle, e54, hF'⟩, hpd, 1, le_refl _, htr2, e56, ?_, hR'⟩, rfl⟩
  · refine fresh_lane hx (B := c210) (g := g') rfl hHG hVG (g17_eq hA : g 17 = x.fb)
      (hA.fixed.regs .rdi : g 5 = _) e18 e19 hk' hIn' (p := 15) (by decide) (fun r h ↦ h)
      (fun r hr b n hb ↦ ?_) (fun r r2 b b2 hne' hr hr2 hb hb2 _ _ ↦ ?_)
    · have h16 := regions_lt hb
      have : c210.rs.length = 16 := rfl
      rcases (show r = 14 ∨ r = 15 by omega) with rfl | rfl
      · rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, lane, by omega, by
          show g 55 = _; rw [e55, e54]⟩
      · rw [hb15, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact Or.inl ⟨by decide, rfl, 1 * x.c.rowWords + lane, by omega, by rw [e56, e54]⟩
    · have h1 := regions_lt hb
      have h2 := regions_lt hb2
      have : c210.rs.length = 16 := rfl
      have w14 : g' 55 = g 54 + BitVec.ofNat 64 (8 * lane) := e55
      rcases (show (r = 14 ∧ r2 = 15) ∨ (r = 15 ∧ r2 = 14) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb14, Option.some.injEq] at hb
        rw [hb15, Option.some.injEq] at hb2
        cases hb; cases hb2
        rw [w14, e56]
        exact words_ne hnwT (by omega) (by omega) (by omega)
      · rw [hb15, Option.some.injEq] at hb
        rw [hb14, Option.some.injEq] at hb2
        cases hb; cases hb2
        rw [w14, e56]
        exact words_ne hnwT (by omega) (by omega) (by omega)
  · intro q hq
    rw [show c210.aliases = aliasesV ++ [lwAlias] from rfl, List.mem_append] at hq
    rcases hq with hq | hq
    · exact aliasesV_eval (k := k) (c := c210) (g' := g') hx rfl hHG hVG hTS'.2.2.2.2.2.1 q hq
    · rw [List.mem_singleton] at hq
      subst hq
      show g 54 + g 47 * BitVec.ofNat 64 8 = (c210.envAt k g' st'.data).base 14 + BitVec.ofInt 64 0
      rw [Env.base_eq (env := c210.envAt k g' st'.data) hb14, show g' 55 = g 55 from rfl, e55,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hg47 : g 47 = BitVec.ofNat 64 lane := by rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      rw [hg47, ofNat_mul_ofNat, Nat.mul_comm]
  · show g 53 = BitVec.ofNat 64 (8 * (x.c.chunk - 1 - (1 * x.c.rowWords + lane)))
    rw [e53, e49, ofNat_sub_ofNat (by omega) (by omega)]
    congr 1
    omega

end

end ProverX64V3Clmul.Ntt.Transpose
