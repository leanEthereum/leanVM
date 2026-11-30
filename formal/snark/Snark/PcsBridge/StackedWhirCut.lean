/-
  Snark.PcsBridge.StackedWhirCut

  The stacked WHIR opening cut before its final query (`Compiler.OpeningCut`): the cut returns the
  opening's trace and the final level's rest, a final query of error `2^-127`, and the descent
  extractor reads only the trace and the words committed up to the cut.
-/

module

public import Snark.PcsBridge.StackedWhir
public import Snark.Statement.Compiler.Snark
public import Snark.EndToEnd.Sound.CutXrun
public import Pcs.Whir.Sound.CutK
public import Pcs.Whir.Params.Opening
import Common.Field
import Common.RoundByRound.SpecRules.Basic

/-!
# Stacked WHIR, cut before its final query

`Pcs.stackedWhirCut thr listMax D` cuts the stacked opening at its final polynomial
(`Whir.Sound.verifyStackedOpeningK`): the data is the opening's trace (`WhirTrace`), the program
left the final level's rest (`finalTailRest`), and the extractor descends the trace through the
words committed up to the cut (`descendTrace`) to level 0's stack (`tupleStack`).

`Pcs.stackedWhirCut_sound`: it is sound with a final query of error `2^-127`.

* The opening is the cut, then the program left (`verifyStackedOpening_eq_K`).
* The program left is a proof of work of `queryGrindingBits = 17` bits, then a challenge `c`, whose
  first `n = min(128 / depth, count)` positions of `depth` bits (`firstPositions`) begin the final
  level's opening (`finalTailRest_shape`), at the ladder's final depth and count
  (`returns_verifyStackedOpeningK`). At every admissible shape those are `110` to `128` bits
  (`finalBits_all`), and a challenge names given first positions with probability at most
  `2^-(n·depth)` (`card_firstPositions_div_le`): `2^-17 · 2^-110 = 2^-127` (`finalQuery_bound`).
* The ghost opening is the cut then the program left, returning the trace
  (`verifyStackedOpeningG_eq_K`), and the program left commits nothing (`noCommitQ_finRest`), so
  the descent extractor (`Whir.Params.descentExt`) on the whole opening is the cut's extractor on
  the words committed up to the cut; at admissible sizes the extractor's guards hold
  (`level0Facts`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open scoped ENNReal

@[expose] public section

/-! ## The positions' bits -/

theorem length_firstPositions (d n : ℕ) (c : E) : (firstPositions d n c).length = n := by
  simp [firstPositions]

theorem firstPositions_succ (d n : ℕ) (c : E) :
    firstPositions d (n + 1) c = firstPositions d n c ++ [(eToNat c >>> (n * d)) % 2 ^ d] := by
  simp [firstPositions, List.range_succ]

/-- The first `n` positions at `depth` bits fix the challenge's low `n · depth` bits. -/
theorem mod_of_firstPositions {d : ℕ} : ∀ {n : ℕ} {c c' : E},
    firstPositions d n c = firstPositions d n c' → eToNat c % 2 ^ (n * d) = eToNat c' % 2 ^ (n * d)
  | 0, _, _, _ => by simp [Nat.mod_one]
  | n + 1, c, c', h => by
    rw [firstPositions_succ, firstPositions_succ] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have ih := mod_of_firstPositions h1
    simp only [List.cons.injEq, and_true, Nat.shiftRight_eq_div_pow] at h2
    rw [Nat.succ_mul, pow_add, Nat.mod_mul, Nat.mod_mul, ih, h2]

theorem eToNat_lt (c : E) : eToNat c < 2 ^ 128 := by
  have h0 : kToNat (c.limb 0) < 2 ^ 64 := UInt64.toNat_lt (K.lane (c.limb 0))
  have h1 : kToNat (c.limb 1) < 2 ^ 64 := UInt64.toNat_lt (K.lane (c.limb 1))
  unfold eToNat
  generalize kToNat (c.limb 0) = a at h0
  generalize kToNat (c.limb 1) = b at h1
  have : (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [this]
  nlinarith

theorem eToNat_injective : Function.Injective eToNat := by
  intro c c' h
  have hl : ∀ x : E, ∀ i : Fin 2, kToNat (x.limb i) < 2 ^ 64 := fun x i ↦
    UInt64.toNat_lt (K.lane (x.limb i))
  unfold eToNat at h
  have h0 : kToNat (c.limb 0) = kToNat (c'.limb 0) := by
    have := congrArg (· % 2 ^ 64) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hl _ _)] at this
    exact this
  have h1 : kToNat (c.limb 1) = kToNat (c'.limb 1) := by
    have := congrArg (· / 2 ^ 64) h
    simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt (hl _ _),
      zero_add] at this
    exact this
  have hk : ∀ a b : K, kToNat a = kToNat b → a = b := fun a b hab ↦ by
    have hlane : K.lane a = K.lane b := UInt64.toNat_inj.mp hab
    have ha : a = K.ofLane (K.lane a) := rfl
    have hb : b = K.ofLane (K.lane b) := rfl
    rw [ha, hb, hlane]
  rw [← ofLimbs_limb c, ← ofLimbs_limb c', hk _ _ h0, hk _ _ h1]

/-- **At most `2^(128 − n·d)` challenges name given first positions.** -/
theorem card_firstPositions_le (d n : ℕ) (hnd : n * d ≤ 128) (T : List ℕ) :
    (Finset.univ.filter fun c : E ↦ firstPositions d n c = T).card ≤ 2 ^ (128 - n * d) := by
  classical
  have hmap : ∀ c ∈ Finset.univ.filter (fun c : E ↦ firstPositions d n c = T),
      eToNat c / 2 ^ (n * d) ∈ Finset.range (2 ^ (128 - n * d)) := by
    intro c _
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      Nat.sub_add_cancel hnd]
    exact eToNat_lt c
  have hinj : Set.InjOn (fun c ↦ eToNat c / 2 ^ (n * d))
      (Finset.univ.filter (fun c : E ↦ firstPositions d n c = T) : Set E) := by
    intro c hc c' hc' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
    have hm := mod_of_firstPositions (hc.trans hc'.symm)
    apply eToNat_injective
    rw [← Nat.div_add_mod (eToNat c) (2 ^ (n * d)), ← Nat.div_add_mod (eToNat c') (2 ^ (n * d))]
    simp only at h
    rw [h, hm]
  exact (Finset.card_le_card_of_injOn _ hmap hinj).trans (Finset.card_range _).le

/-- **A uniform challenge names given first positions with probability at most `2^-(n·d)`.** -/
theorem card_firstPositions_div_le (d n : ℕ) (hnd : n * d ≤ 128) (T : List ℕ) :
    ((Finset.univ.filter fun c : E ↦ firstPositions d n c = T).card : ℝ≥0∞) / Fintype.card E ≤
      2⁻¹ ^ (n * d) := by
  rw [LeanVM.Protocol.card_E]
  have hc := card_firstPositions_le d n hnd T
  calc ((Finset.univ.filter fun c : E ↦ firstPositions d n c = T).card : ℝ≥0∞) /
        ((2 ^ 128 : ℕ) : ℝ≥0∞)
      ≤ ((2 ^ (128 - n * d) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = 2⁻¹ ^ (n * d) := by
        have h128 : (2 : ℝ≥0∞) ^ 128 = 2 ^ (128 - n * d) * 2 ^ (n * d) := by
          rw [← pow_add, Nat.sub_add_cancel hnd]
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, h128, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (by simp) (by simp), mul_comm (2 ^ (128 - n * d))⁻¹, mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ENNReal.inv_pow]

/-- **The final query's error**: `2^-min(17, 64)` times the probability that a uniform challenge's
first `n` positions at `d` bits are a prefix of `L` is at most `2^-127`, for `110 ≤ n·d ≤ 128`. -/
theorem finalQuery_bound (d n : ℕ) (h110 : 110 ≤ n * d) (h128 : n * d ≤ 128) (L : List ℕ)
    {_ : DecidablePred fun c : E ↦ firstPositions d n c <+: L} :
    (2 : ℝ≥0∞)⁻¹ ^ min Whir.queryGrindingBits 64 *
        (((Finset.univ.filter fun c : E ↦ firstPositions d n c <+: L).card : ℝ≥0∞) /
          Fintype.card E) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 127 := by
  have hsub : (Finset.univ.filter fun c : E ↦ firstPositions d n c <+: L).card ≤
      (Finset.univ.filter fun c : E ↦ firstPositions d n c = L.take n).card := by
    refine Finset.card_le_card fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have := List.prefix_iff_eq_take.mp hc
    rwa [length_firstPositions] at this
  calc (2 : ℝ≥0∞)⁻¹ ^ min Whir.queryGrindingBits 64 *
        (((Finset.univ.filter fun c : E ↦ firstPositions d n c <+: L).card : ℝ≥0∞) /
          Fintype.card E)
      ≤ 2⁻¹ ^ 17 * 2⁻¹ ^ (n * d) := by
        rw [show min Whir.queryGrindingBits 64 = 17 by decide]
        gcongr
        calc ((Finset.univ.filter fun c : E ↦ firstPositions d n c <+: L).card : ℝ≥0∞) /
              Fintype.card E
            ≤ ((Finset.univ.filter fun c : E ↦ firstPositions d n c = L.take n).card : ℝ≥0∞) /
              Fintype.card E := by
              gcongr
          _ ≤ 2⁻¹ ^ (n * d) := card_firstPositions_div_le d n h128 _
    _ = 2⁻¹ ^ (17 + n * d) := by rw [pow_add]
    _ ≤ 2⁻¹ ^ 127 := pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) (by omega)

/-! ## The deployed shapes -/

/-- The final level's position bits of a shape's ladder are at least `110`. -/
def finalBitsOK (μ R : ℕ) : Bool :=
  match Whir.ladder μ R with
  | some config =>
    decide (110 ≤ min (128 / finalDepth μ 0 config) (finalCount config) * finalDepth μ 0 config)
  | none => true

/-- **Every shape passes.** -/
theorem finalBits_all : ∀ μ < 31, ∀ R < 5, finalBitsOK μ R = true := by
  decide +kernel

theorem admissible_of_ladder {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : Whir.Admissible μ R := by
  by_contra hn
  simp [Whir.ladder, hn] at h

/-- **An admissible shape's ladder has `110` to `128` final position bits.** -/
theorem finalBits_of_admissible {μ R : ℕ} (hadm : Whir.Admissible μ R) {config : List Whir.Level}
    (hc : Whir.ladder μ R = some config) :
    110 ≤ min (128 / finalDepth μ 0 config) (finalCount config) * finalDepth μ 0 config ∧
      min (128 / finalDepth μ 0 config) (finalCount config) * finalDepth μ 0 config ≤ 128 := by
  have hok := finalBits_all μ (by have := hadm.2.1; unfold Whir.maxLogStack at this; omega) R
    (by have := hadm.2.2.2; omega)
  simp only [finalBitsOK, hc, decide_eq_true_eq] at hok
  exact ⟨hok, (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)⟩

/-! ## The program the cut leaves -/

/-- The loop of `sample_queries` with positions left: a challenge, whose first positions it
yields first. -/
theorem sampleQueriesAux_succ (depth fuel rem : ℕ) (hr : rem ≠ 0) :
    sampleQueriesAux depth (fuel + 1) rem = .sample fun c ↦
      (sampleQueriesAux depth fuel (rem - min (128 / depth) rem)).bind fun rest ↦
        .ret (firstPositions depth (min (128 / depth) rem) c ++ rest) := by
  rw [sampleQueriesAux, ite_eq_right hr]
  rfl

/-- The query positions, then a program opening first at positions beginning with `T` whatever
they are, open first at positions beginning with `T`. -/
theorem opensFirstAt_sampleQueriesAux_bind {α : Type} {T : List ℕ} (depth : ℕ)
    {f : List ℕ → VerifierProgram α} (hf : ∀ qs, Compiler.OpensFirstAt T (f qs)) :
    ∀ fuel rem, Compiler.OpensFirstAt T ((sampleQueriesAux depth fuel rem).bind f)
  | 0, _ => hf []
  | fuel + 1, rem => by
    by_cases hr : rem = 0
    · rw [sampleQueriesAux, ite_eq_left hr]
      exact hf []
    · rw [sampleQueriesAux_succ depth fuel rem hr]
      refine .sample fun c ↦ ?_
      simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
      exact opensFirstAt_sampleQueriesAux_bind depth (fun _ ↦ hf _) fuel _

/-- **The final level's rest is a final query**: a proof of work of `queryGrindingBits` bits, then
a challenge `c`, after which the first opening is at positions beginning with the first positions
`c` names at the level's depth. -/
theorem finalTailRest_shape (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (level : Whir.Level) (s : WhirState) (rounds : List FoldRound) (folded : List E)
    (hq : level.queries ≠ 0) :
    ∃ k : E → VerifierProgram Unit,
      finalTailRest logN laneFolds eb index level s rounds folded =
        .grind Whir.queryGrindingBits (.sample k) ∧
      ∀ c, Compiler.OpensFirstAt (firstPositions (logN - s.alphas.length + level.logInvRate)
        (min (128 / (logN - s.alphas.length + level.logInvRate)) level.queries) c) (k c) := by
  have hg : VerifierProgram.grindProofOfWork Whir.queryGrindingBits =
      .grind Whir.queryGrindingBits (.ret ()) := by
    unfold VerifierProgram.grindProofOfWork
    exact ite_eq_right (by decide)
  obtain ⟨q, hq'⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  unfold finalTailRest
  rw [hg, sampleQueries, hq', sampleQueriesAux_succ _ _ _ (Nat.add_one_ne_zero q)]
  refine ⟨_, rfl, fun c ↦ ?_⟩
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  exact opensFirstAt_sampleQueriesAux_bind _ (fun _ ↦ .query (List.prefix_append _ _)) _ _

/-- **What the cut levels return**: the final level's rest, at the final depth and count of the
levels from the state `s`. -/
theorem returns_whirLevelsK {logN laneFolds : ℕ} {eb : List E → E} :
    ∀ {index : ℕ} {levels : List Whir.Level} {s : WhirState}
      {d : WhirTrace × VerifierProgram Unit},
      VerifierProgram.Returns (whirLevelsK logN laneFolds eb index levels s) d →
      ∃ index' level s' rounds folded,
        d.2 = finalTailRest logN laneFolds eb index' level s' rounds folded ∧
        logN - s'.alphas.length + level.logInvRate = finalDepth logN s.alphas.length levels ∧
        level.queries = finalCount levels
  | _, [], _, _, h => by
    rw [whirLevelsK] at h
    cases h
  | index, [level], s, d, h => by
    rw [whirLevelsK] at h
    obtain ⟨r, hr, h⟩ := VerifierProgram.returns_bind h
    unfold finK at h
    obtain ⟨folded, -, h⟩ := VerifierProgram.returns_bind h
    rw [VerifierProgram.returns_ret h]
    refine ⟨index, level, r.1, r.2, folded, rfl, ?_, rfl⟩
    rw [finalDepth_single, returns_foldRounds hr]
  | index, level :: next :: rest, s, d, h => by
    rw [whirLevelsK] at h
    obtain ⟨r, hr, h⟩ := VerifierProgram.returns_bind h
    rw [midTailC_eq_pre] at h
    obtain ⟨p, hp, h⟩ := VerifierProgram.returns_bind h
    obtain ⟨d', hd', h⟩ := VerifierProgram.returns_bind h
    rw [VerifierProgram.returns_ret h]
    obtain ⟨index', level', s', rounds, folded, h2, hdepth, hcount⟩ := returns_whirLevelsK hd'
    refine ⟨index', level', s', rounds, folded, h2, ?_, ?_⟩
    · rw [hdepth, returns_midTailPre hp, returns_foldRounds hr, finalDepth_cons]
    · rw [hcount, finalCount_cons]

/-- **What the cut opening returns**: the final level's rest, at the final depth and count of the
shape's ladder. -/
theorem returns_verifyStackedOpeningK {μ R : ℕ} {claims : List StackClaim}
    {d : WhirTrace × VerifierProgram Unit}
    (h : VerifierProgram.Returns (verifyStackedOpeningK μ R claims) d) :
    ∃ config, Whir.ladder μ R = some config ∧ ∃ laneFolds eb index level s rounds folded,
      d.2 = finalTailRest μ laneFolds eb index level s rounds folded ∧
      μ - s.alphas.length + level.logInvRate = finalDepth μ 0 config ∧
      level.queries = finalCount config := by
  unfold verifyStackedOpeningK verifyWhirK at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨config, hc, h⟩ := VerifierProgram.returns_bind h
  exact ⟨config, returns_liftOption hc, _, _, returns_whirLevelsK h⟩

/-- **At admissible sizes the cut opening leaves a final query of error `2^-127`.** -/
theorem finalQuery_of_returns {μ R : ℕ} (hadm : Whir.Admissible μ R)
    {claims : List StackClaim} {d : WhirTrace × VerifierProgram Unit}
    (h : VerifierProgram.Returns (verifyStackedOpeningK μ R claims) d) :
    Compiler.FinalQuery ((2 : ℝ≥0∞)⁻¹ ^ 127) d.2 := by
  obtain ⟨config, hc, lf, eb, index, level, s, rounds, folded, hd, hdepth, hcount⟩ :=
    returns_verifyStackedOpeningK h
  obtain ⟨h110, h128⟩ := finalBits_of_admissible hadm hc
  rw [← hdepth, ← hcount] at h110 h128
  have hq : level.queries ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.min_zero, zero_mul] at h110
    omega
  obtain ⟨k, hk, hopen⟩ := finalTailRest_shape μ lf eb index level s rounds folded hq
  exact ⟨_, _, k, hd.trans hk, hopen, fun L ↦ finalQuery_bound _ _ h110 h128 L⟩

end
end LeanVM.Protocol.EndToEnd.Sound

namespace LeanVM.Protocol.Pcs

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd
  LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

/-- **Stacked WHIR cut before its final query**, with the descent extractor over the near-tuple
decoder `D`: the cut opening (`verifyStackedOpeningK`), its trace the data; the extractor descends
the trace through the words committed up to the cut to level 0's stack, where the stack has at
least `laneBits` variables and level 0's code at least as many points as a block. -/
noncomputable def stackedWhirCut (thr listMax : ℕ → ℕ → ℕ) (D : NearDecoder) :
    Compiler.OpeningCut (stackedWhir thr listMax (descentExt D)) where
  Data := WhirTrace
  cut := verifyStackedOpeningK
  extract μ R tr words :=
    if hμ : laneBits ≤ μ then
      if 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n then
        (descendTrace D (codesOf μ R) words tr 0).bind fun T ↦
          if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
      else none
    else none

variable {thr listMax : ℕ → ℕ → ℕ} {D : NearDecoder}

/-- **The descent extractor reads the cut's trace and the words committed up to the cut**: on a
run of the cut returning `d` then of `d`'s program, at admissible sizes. -/
theorem stackedWhirCut_extract_eq {μ R : ℕ} {claims : List StackClaim} {h₀ l₁ l₂ : List Ev}
    {d : WhirTrace × VerifierProgram Unit} (hadm : Whir.Admissible μ R)
    (h1 : (verifyStackedOpeningK μ R claims).after l₁ = some (.ret d))
    (h2 : d.2.after l₂ = some (.ret ())) :
    descentExt D μ R claims h₀ (l₁ ++ l₂) =
      (stackedWhirCut thr listMax D).extract μ R d.1 (commits (h₀ ++ l₁)) := by
  have hG : (verifyStackedOpeningG μ R claims).after (l₁ ++ l₂) = some (.ret d.1) := by
    rw [verifyStackedOpeningG_eq_K, VerifierProgram.after_bind_append _ h1]
    have := VerifierProgram.after_bind_append (fun _ ↦ VerifierProgram.ret d.1) h2 []
    rw [List.append_nil] at this
    rw [this]
    rfl
  obtain ⟨-, -, lf, eb, index, level, s, rounds, folded, hd2, -, -⟩ :=
    returns_verifyStackedOpeningK (returns_of_after h1)
  have hnil : commits l₂ = [] := by
    rw [hd2] at h2
    exact (noCommitQ_finRest μ lf eb index level s rounds (.final rounds folded)).commits_nil
      (VerifierProgram.after_bind_of_after _ _ _ h2)
  obtain ⟨level0, rest0, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  have hn : 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n := by
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  show descentExt D μ R claims h₀ (l₁ ++ l₂) =
    if hμ : laneBits ≤ μ then
      if 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n then
        (descendTrace D (codesOf μ R) (commits (h₀ ++ l₁)) d.1 0).bind fun T ↦
          if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
      else none
    else none
  rw [descentExt_of_after D hG, ← List.append_assoc, commits_append (h₀ ++ l₁), hnil,
    List.append_nil, dite_eq_left F.hμ, ite_eq_left hn]
  refine congrArg (Option.bind _) (funext fun T ↦ ?_)
  by_cases hm : T.1 = laneBits
  · rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left F.hμ]
  · rw [dite_eq_right hm, dite_eq_right hm]

/-- **Stacked WHIR's cut is sound with a final query of error `2^-127`.** -/
theorem stackedWhirCut_sound :
    (stackedWhirCut thr listMax D).Sound ((2 : ℝ≥0∞)⁻¹ ^ 127) where
  opening_eq μ R claims := verifyStackedOpening_eq_K μ R claims
  finalQuery hadm h := finalQuery_of_returns hadm (returns_of_after h)
  extract_eq hadm h1 h2 := stackedWhirCut_extract_eq hadm h1 h2

end
end LeanVM.Protocol.Pcs
