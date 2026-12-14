module

public import LeanSphincs.Proof.SmallBudget.Linear.Step
public import LeanSphincs.Proof.LargeBudget.SurvivalWeight

@[expose] public section

/-! The core multiplicative survival weight for the unified small+large route:
  `coreWeight K s F_arm = jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s`,
where `jointWeight` tracks the joint survival probability against the union of first-order targeting debts
(`debts K.tg K.initial s c`) and armed/unrecorded FORS leaf debts (`fleafDebts K s F_arm c`) on every
unexposed coordinate `c`.
- `coreWeight` starts at `1` (at `F_arm = ∅`),
- `coreWeight` is bounded by `1` and lower-bounds the joint avoidance probability over `completion s.known`
  (with no disjointness restriction on `K.tg`),
- `coreWeight` is an exact martingale under `expose` / `sampleCoordinate`,
- `coreWeight` is unchanged by fresh/cached message-digest reads,
- on `IsA`/`IsB`/`IsFleafIn`/`IsEnc`/other queries, `coreWeight` drops by the exact survival factor. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenReveal PotentialA EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable
attribute [local instance] saturationDecEqCoordinate

abbrev St := DebtState HashInput HashOutput Coordinate

/-! ### Half-unit survival factor for 2-step WOTS inputs (`UAset`) -/

noncomputable def uaFactor : ℝ≥0∞ := 1 - 1 / (2 * space)

theorem uaFactor_le_one : uaFactor ≤ 1 := tsub_le_self

theorem uaFactor_ne_zero : uaFactor ≠ 0 := by
  unfold uaFactor space
  intro h
  have hle : (1 : ℝ≥0∞) ≤ 1 / (2 * 2 ^ digestBits) := tsub_eq_zero_iff_le.1 h
  have hne_top : (2 : ℝ≥0∞) * 2 ^ digestBits ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hlt : (1 : ℝ≥0∞) / (2 * 2 ^ digestBits) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl hne_top), one_mul]
    have h1 : (1 : ℕ) ≤ 2 ^ digestBits := Nat.one_le_two_pow
    have h2 : (1 : ℕ) < 2 * 2 ^ digestBits := by omega
    exact_mod_cast h2
  exact not_lt_of_ge hle hlt

theorem uaFactor_ne_top : uaFactor ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top uaFactor_le_one

noncomputable def uaPow : ℕ∞ → ℝ≥0∞
  | ⊤ => 0
  | (k : ℕ) => uaFactor ^ k

theorem uaPow_zero : uaPow 0 = 1 := by
  change uaPow ((0 : ℕ) : ℕ∞) = 1
  simp [uaPow]

theorem uaPow_coe (n : ℕ) : uaPow (n : ℕ∞) = uaFactor ^ n := rfl

theorem uaPow_top : uaPow ⊤ = 0 := rfl

theorem uaPow_le_one (n : ℕ∞) : uaPow n ≤ 1 := by
  cases n with
  | top => exact zero_le_one
  | coe k => exact pow_le_one' uaFactor_le_one k

theorem uaPow_succ (n : ℕ∞) : uaPow (n + 1) = uaFactor * uaPow n := by
  cases n with
  | top => simp [uaPow_top]
  | coe k =>
      change uaPow ((k + 1 : ℕ) : ℕ∞) = uaFactor * uaFactor ^ k
      rw [uaPow_coe, pow_succ']

theorem uaPow_anti {a b : ℕ∞} (h : a ≤ b) : uaPow b ≤ uaPow a := by
  cases a with
  | top =>
      have : b = ⊤ := top_unique h
      subst this; exact le_rfl
  | coe m =>
      cases b with
      | top => rw [uaPow_top]; exact bot_le
      | coe n =>
          have hmn : m ≤ n := Nat.cast_le.1 h
          exact pow_le_pow_of_le_one bot_le uaFactor_le_one hmn

noncomputable def uaSurvival (K : Ctx) (s : St) : ℝ≥0∞ := uaPow (K.UAset s).encard

theorem uaSurvival_le_one (K : Ctx) (s : St) : uaSurvival K s ≤ 1 := uaPow_le_one _

theorem uaSurvival_anti (K : Ctx) {s s' : St} (h : K.UAset s' ⊆ K.UAset s) :
    uaSurvival K s ≤ uaSurvival K s' :=
  uaPow_anti (Set.encard_le_encard h)

theorem uaSurvival_insert (K : Ctx) {s s' : St} (x : HashInput) (h : K.UAset s' ⊆ insert x (K.UAset s)) :
    uaFactor * uaSurvival K s ≤ uaSurvival K s' := by
  rw [uaSurvival, uaSurvival, ← uaPow_succ]
  exact uaPow_anti ((Set.encard_le_encard h).trans (Set.encard_insert_le _ _))

theorem uaSurvival_strict (K : Ctx) {s s' : St} {y : HashInput} (h : K.UAset s' ⊆ K.UAset s)
    (hy : y ∈ K.UAset s) (hy' : y ∉ K.UAset s') :
    uaSurvival K s ≤ uaFactor * uaSurvival K s' := by
  rw [uaSurvival, uaSurvival, ← uaPow_succ]
  have hsub : K.UAset s' ⊆ K.UAset s \ {y} := fun z hz => ⟨h hz, fun hzy => hy' (hzy ▸ hz)⟩
  have hcard : (K.UAset s').encard + 1 ≤ (K.UAset s).encard := by
    rw [← Set.encard_sdiff_singleton_add_one hy]
    exact add_le_add (Set.encard_le_encard hsub) le_rfl
  exact uaPow_anti hcard

theorem uaSurvival_expose (K : Ctx) (s : St) (c : Coordinate) (v : Digest) :
    uaSurvival K (s.expose c v) = uaSurvival K s := rfl

theorem uaSurvival_record (K : Ctx) (s : St) (g : Coordinate × Digest) :
    uaSurvival K (s.record g) = uaSurvival K s := rfl

/-! ### Joint multiplicative survival for targeting debts + armed/unrecorded FORS leaf debts -/

def fleafDebts (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) : Set Digest :=
  {t | ∃ f : FIn, (f ∈ F_arm ∨ ¬Ctx.Recd s f) ∧ f.outC = c ∧ ∃ u, K.Fr s (f.input K.p) u ∧ truncateHash u = t}

def FleafRealized (K : Ctx) (s : St) (F_arm : Set FIn) : Prop :=
  ∃ f : FIn, (f ∈ F_arm ∨ ¬Ctx.Recd s f) ∧ K.FC s f

def jointDebts (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) : Set Digest :=
  debts K.tg K.initial s c ∪ fleafDebts K s F_arm c

def JointRealized (K : Ctx) (s : St) (F_arm : Set FIn) : Prop :=
  Realized K.tg K.initial s ∨ FleafRealized K s F_arm

noncomputable def jointFactor (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) : ℝ≥0∞ :=
  1 - ((jointDebts K s F_arm c).encard : ℝ≥0∞) / space

noncomputable def jointSurvival (K : Ctx) (s : St) (F_arm : Set FIn) : ℝ≥0∞ :=
  ∏ c : Coordinate, if s.known c = none then jointFactor K s F_arm c else 1

noncomputable def jointWeight (K : Ctx) (s : St) (F_arm : Set FIn) : ℝ≥0∞ :=
  if JointRealized K s F_arm then 0 else jointSurvival K s F_arm

theorem jointDebts_finite (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) :
    (jointDebts K s F_arm c).Finite := Set.toFinite _

theorem fleafDebts_empty_of_ne_forsOut (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate)
    (h : ∀ index κ leaf, c ≠ .fors index κ leaf 1) :
    fleafDebts K s F_arm c = ∅ := by
  ext t
  simp only [fleafDebts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro f _ hc
  exact absurd hc.symm (h f.index f.κ f.leaf)

theorem jointWeight_le_one (K : Ctx) (s : St) (F_arm : Set FIn) : jointWeight K s F_arm ≤ 1 := by
  unfold jointWeight jointSurvival jointFactor
  split_ifs
  · exact zero_le_one
  · refine Finset.prod_le_one fun c _ => ?_
    split_ifs
    · exact tsub_le_self
    · exact le_rfl

/-! ### The core multiplicative survival weight -/

noncomputable def coreWeight (K : Ctx) (s : St) (F_arm : Set FIn) : ℝ≥0∞ :=
  jointWeight K s F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s

theorem coreWeight_le_one (K : Ctx) (s : St) (F_arm : Set FIn) : coreWeight K s F_arm ≤ 1 := by
  unfold coreWeight
  have h1 : jointWeight K s F_arm ≤ 1 := jointWeight_le_one K s F_arm
  have h2 : (if K.WotsBad s then (0 : ℝ≥0∞) else 1) ≤ 1 := by split_ifs <;> simp
  have h3 : uaSurvival K s ≤ 1 := uaSurvival_le_one K s
  exact mul_le_one' (mul_le_one' h1 h2) h3

theorem coreWeight_start (K : Ctx) (known : Knowledge Coordinate) :
    coreWeight K (DebtState.start K.initial known) ∅ = 1 := by
  set s := DebtState.start K.initial known
  have hfr : ∀ x u, ¬K.Fr s x u := by
    rintro x u ⟨hc, hi⟩
    change K.initial x = some u at hc
    rw [hi] at hc; cases hc
  have hwots : ¬K.WotsBad s := by
    rintro ⟨l, -, ⟨i, ⟨v, ⟨⟨x, u, -, hf, -⟩, -⟩⟩⟩ | ⟨i, ⟨v, ⟨x, u, -, hf, -⟩⟩, -⟩ |
      ⟨i, i', -, ⟨v, ⟨x, u, -, hf, -⟩⟩, -⟩⟩ <;> exact hfr x u hf
  have hreal : ¬Realized K.tg K.initial s := by
    rintro (⟨y, a, t, hc, hi, -, -⟩ | ⟨c, w, -, hm⟩)
    · change K.initial y = some a at hc; rw [hi] at hc; cases hc
    · rw [debts_start K.tg K.initial known c] at hm; exact hm
  have hfreal : ¬FleafRealized K s ∅ := by
    rintro ⟨f, -, u, w, hf, -⟩; exact hfr _ u hf
  have hjreal : ¬JointRealized K s ∅ := fun h => h.elim hreal hfreal
  have hjdebts : ∀ c, jointDebts K s ∅ c = ∅ := fun c => by
    unfold jointDebts
    rw [debts_start K.tg K.initial known c, Set.empty_union]
    ext t; simp only [fleafDebts, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨f, -, -, u, hf, -⟩; exact hfr _ u hf
  have hua : K.UAset s = ∅ := by
    ext x; simp only [Ctx.UAset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨l, i, u, -, -, hf, -⟩; exact hfr _ u hf
  have hprod : jointSurvival K s ∅ = 1 := by
    unfold jointSurvival jointFactor
    refine Finset.prod_eq_one fun c _ => ?_
    split_ifs
    · simp [hjdebts]
    · rfl
  unfold coreWeight jointWeight uaSurvival
  rw [ite_eq_right hjreal, hprod, ite_eq_right hwots, hua, Set.encard_empty, uaPow_zero]
  simp

/-! ### Completion bound -/

theorem coreWeight_le_noBad (K : Ctx) (s : St) (F_arm : Set FIn) :
    coreWeight K s F_arm ≤
      Pr{let T ← completion s.known}[¬Hit K.tg K.initial T s ∧ ¬K.WotsBad s ∧
        ∀ f : FIn, (f ∈ F_arm ∨ ¬Ctx.Recd s f) → ¬K.FCT T s f] := by
  refine le_trans (mul_le_of_le_one_right' (uaSurvival_le_one K s)) ?_
  by_cases hj : JointRealized K s F_arm
  · rw [jointWeight, ite_eq_left hj, zero_mul]; exact bot_le
  by_cases hw : K.WotsBad s
  · rw [ite_eq_left hw, mul_zero]; exact bot_le
  have hr : ¬Realized K.tg K.initial s := fun h => hj (Or.inl h)
  have hf : ¬FleafRealized K s F_arm := fun h => hj (Or.inr h)
  rw [jointWeight, ite_eq_right hj, ite_eq_right hw, mul_one]
  let avoid : Coordinate → Finset Digest := fun c =>
    if s.known c = none then (jointDebts_finite K s F_arm c).toFinset else ∅
  have hsub : Pr{let T ← completion s.known}[∀ c, s.known c = none → T c ∉ avoid c] ≤
      Pr{let T ← completion s.known}[¬Hit K.tg K.initial T s ∧ ¬K.WotsBad s ∧
        ∀ f : FIn, (f ∈ F_arm ∨ ¬Ctx.Recd s f) → ¬K.FCT T s f] := by
    refine prEvent_mono_of_support _ _ _ fun T hT h => ?_
    have hag : Agrees s.known T := by
      unfold completion at hT; rw [support_map] at hT
      obtain ⟨t, _, rfl⟩ := hT
      exact fun c v hc => completion_known _ c v hc t
    refine ⟨?_, hw, ?_⟩
    · rintro (hreal | ⟨c, hc, hmem⟩)
      · exact hr hreal
      · have := h c hc
        simp only [avoid, ite_eq_left hc, Set.Finite.mem_toFinset] at this
        exact this (Or.inl hmem)
    · rintro f hfa ⟨u, hfr, htu⟩
      cases hk : s.known f.outC with
      | none =>
          have := h f.outC hk
          simp only [avoid, ite_eq_left hk, Set.Finite.mem_toFinset] at this
          exact this (Or.inr ⟨f, hfa, rfl, u, hfr, htu⟩)
      | some w =>
          have htw : T f.outC = w := hag f.outC w hk
          exact hf ⟨f, hfa, u, w, hfr, hk, htu.trans htw⟩
  refine le_trans ?_ hsub
  rw [completion_avoid, jointSurvival]
  refine le_of_eq (Finset.prod_congr rfl fun c _ => ?_)
  by_cases hc : s.known c = none
  · simp only [ite_eq_left hc, avoid, jointFactor]
    have hfin := jointDebts_finite K s F_arm c
    rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe, space_eq, ENNReal.natCast_sub,
      ENNReal.sub_div (fun _ _ => by simp), ENNReal.div_self (by simp) (by simp)]
  · simp only [ite_eq_right hc]

/-! ### Martingale property under `expose` and `sampleCoordinate` -/

theorem fleafDebts_expose (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) (v : Digest) (c' : Coordinate) :
    fleafDebts K (s.expose c v) F_arm c' = fleafDebts K s F_arm c' := rfl

theorem jointDebts_expose (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) (v : Digest) (c' : Coordinate) :
    jointDebts K (s.expose c v) F_arm c' = jointDebts K s F_arm c' := by
  unfold jointDebts
  rw [debts_expose, fleafDebts_expose]

theorem expose_known_self (s : St) (c : Coordinate) (v : Digest) :
    (s.expose c v).known c = some v := by
  unfold DebtState.expose
  simp [QueryCache.cacheQuery]

theorem expose_known_ne (s : St) (c : Coordinate) (v : Digest) (other : Coordinate) (hne : other ≠ c) :
    (s.expose c v).known other = s.known other := by
  unfold DebtState.expose
  simp [QueryCache.cacheQuery, hne]

theorem fleafRealized_expose (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) (v : Digest)
    (hc : s.known c = none) :
    FleafRealized K (s.expose c v) F_arm ↔
      FleafRealized K s F_arm ∨ v ∈ fleafDebts K s F_arm c := by
  constructor
  · rintro ⟨f, hfa, u, w, hfr, hkn, ht⟩
    by_cases hfc : f.outC = c
    · subst hfc
      rw [expose_known_self] at hkn
      cases hkn
      exact Or.inr ⟨f, hfa, rfl, u, hfr, ht⟩
    · rw [expose_known_ne _ _ _ _ hfc] at hkn
      exact Or.inl ⟨f, hfa, u, w, hfr, hkn, ht⟩
  · rintro (⟨f, hfa, u, w, hfr, hkn, ht⟩ | ⟨f, hfa, hfc, u, hfr, ht⟩)
    · have hne : f.outC ≠ c := fun h => by subst h; simp [hc] at hkn
      exact ⟨f, hfa, u, w, hfr, by rw [expose_known_ne _ _ _ _ hne]; exact hkn, ht⟩
    · subst hfc
      exact ⟨f, hfa, u, v, hfr, expose_known_self s f.outC v, ht⟩

theorem jointRealized_expose (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) (v : Digest)
    (hc : s.known c = none) :
    JointRealized K (s.expose c v) F_arm ↔
      JointRealized K s F_arm ∨ v ∈ jointDebts K s F_arm c := by
  unfold JointRealized jointDebts
  rw [realized_expose K.tg K.initial s c v hc, fleafRealized_expose K s F_arm c v hc]
  simp only [Set.mem_union]
  tauto

theorem jointSurvival_expose (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate) (v : Digest)
    (hc : s.known c = none) :
    jointSurvival K s F_arm = jointFactor K s F_arm c * jointSurvival K (s.expose c v) F_arm := by
  unfold jointSurvival
  rw [Fintype.prod_eq_mul_prod_compl c, Fintype.prod_eq_mul_prod_compl c (f := fun other =>
    if (s.expose c v).known other = none then jointFactor K (s.expose c v) F_arm other else 1)]
  simp only [hc, ite_true, expose_known_self, reduceCtorEq, ite_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun other hother => ?_
  have hne : other ≠ c := by simpa using hother
  rw [expose_known_ne _ _ _ _ hne]
  simp only [jointFactor, jointDebts_expose]

theorem jointWeight_expose_mean (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate)
    (hc : s.known c = none) :
    (∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * jointWeight K (s.expose c v) F_arm) =
      jointWeight K s F_arm := by
  by_cases hjr : JointRealized K s F_arm
  · have hzero : ∀ v, jointWeight K (s.expose c v) F_arm = 0 := fun v => by
      rw [jointWeight, ite_eq_left ((jointRealized_expose K s F_arm c v hc).2 (Or.inl hjr))]
    rw [jointWeight, ite_eq_left hjr]
    exact (tsum_congr fun v => by rw [hzero v, mul_zero]).trans tsum_zero
  · have hrest : ∀ v, jointSurvival K (s.expose c v) F_arm = jointSurvival K (s.expose c 0) F_arm := by
      intro v; unfold jointSurvival
      refine Finset.prod_congr rfl fun other _ => ?_
      by_cases heq : other = c
      · subst heq; simp [expose_known_self]
      · rw [expose_known_ne _ _ _ _ heq, expose_known_ne _ _ _ _ heq]
        simp only [jointFactor, jointDebts_expose]
    have hpt : ∀ v, jointWeight K (s.expose c v) F_arm =
        (if v ∈ jointDebts K s F_arm c then 0 else 1) * jointSurvival K (s.expose c 0) F_arm := by
      intro v; rw [jointWeight, hrest]
      by_cases hv : v ∈ jointDebts K s F_arm c
      · rw [ite_eq_left ((jointRealized_expose K s F_arm c v hc).2 (Or.inr hv)), ite_eq_left hv, zero_mul]
      · have hnot : ¬JointRealized K (s.expose c v) F_arm := fun h =>
          ((jointRealized_expose K s F_arm c v hc).1 h).elim hjr hv
        rw [ite_eq_right hnot, ite_eq_right hv, one_mul]
    simp_rw [hpt, ← mul_assoc]
    rw [ENNReal.tsum_mul_right]
    have hprob : (∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
        (if v ∈ jointDebts K s F_arm c then 0 else 1)) =
        Pr{let v ← ($ᵗ Digest : ProbComp Digest)}[v ∉ jointDebts K s F_arm c] := by
      rw [OracleComp.prEvent_eq_tsum_ite]
      refine tsum_congr fun v => ?_
      split_ifs <;> simp only [mul_zero, mul_one]
    rw [hprob, prob_uniform_not_mem _ (jointDebts_finite K s F_arm c), jointWeight, ite_eq_right hjr,
      jointSurvival_expose K s F_arm c 0 hc]
    rfl

theorem coreWeight_expose_mean (K : Ctx) (s : St) (F_arm : Set FIn) (c : Coordinate)
    (hc : s.known c = none) :
    (∑' v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * coreWeight K (s.expose c v) F_arm) =
      coreWeight K s F_arm := by
  have hwots : ∀ v, K.WotsBad (s.expose c v) ↔ K.WotsBad s := fun _ => Iff.rfl
  unfold coreWeight
  simp only [hwots, uaSurvival_expose]
  set C := (if K.WotsBad s then (0 : ℝ≥0∞) else 1) * uaSurvival K s
  have hpt : ∀ v, Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] *
      (jointWeight K (s.expose c v) F_arm * (if K.WotsBad s then 0 else 1) * uaSurvival K s) =
      (Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = v] * jointWeight K (s.expose c v) F_arm) * C := fun v => by
    dsimp only [C]; ring
  simp_rw [hpt]
  rw [ENNReal.tsum_mul_right, jointWeight_expose_mean K s F_arm c hc]
  dsimp only [C]; ring

/-! ### Effect of `record` on `jointWeight` -/

theorem jointWeight_record_general (K : Ctx) (s : St) (F_arm F_arm' : Set FIn) (g : Coordinate × Digest)
    (hc : s.known g.1 = none) (probes : ℕ)
    (hcnt : (jointDebts K s F_arm g.1).encard ≤ probes) (hp : (probes : ℝ) < spaceReal)
    (hrealF : FleafRealized K (s.record g) F_arm' → FleafRealized K s F_arm)
    (hsubF : ∀ c, fleafDebts K (s.record g) F_arm' c ⊆ fleafDebts K s F_arm c) :
    probeFactor probes * jointWeight K s F_arm ≤ jointWeight K (s.record g) F_arm' := by
  by_cases hj : JointRealized K s F_arm
  · rw [jointWeight, ite_eq_left hj, mul_zero]; exact bot_le
  have hnot : ¬JointRealized K (s.record g) F_arm' := fun h =>
    h.elim (fun hr => hj (Or.inl ((realized_record K.tg K.initial s g hc).1 hr))) (fun hf => hj (Or.inr (hrealF hf)))
  rw [jointWeight, jointWeight, ite_eq_right hj, ite_eq_right hnot]
  unfold jointSurvival
  rw [Fintype.prod_eq_mul_prod_compl g.1, Fintype.prod_eq_mul_prod_compl g.1 (f := fun c =>
    if (s.record g).known c = none then jointFactor K (s.record g) F_arm' c else 1)]
  have hkn : (s.record g).known = s.known := rfl
  rw [hkn, ite_eq_left hc, ite_eq_left hc, ← mul_assoc]
  have hrest : ∏ c ∈ ({g.1}ᶜ : Finset Coordinate), (if s.known c = none then jointFactor K s F_arm c else 1) ≤
      ∏ c ∈ ({g.1}ᶜ : Finset Coordinate), (if s.known c = none then jointFactor K (s.record g) F_arm' c else 1) := by
    refine Finset.prod_le_prod fun c hcm => ?_
    have hne : c ≠ g.1 := by simpa using hcm
    split_ifs
    · unfold jointFactor jointDebts
      rw [debts_record, ite_eq_right hne]
      exact tsub_le_tsub_left (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard
        (Set.union_subset_union_right _ (hsubF c)))) _) 1
    · exact le_rfl
  refine mul_le_mul' ?_ hrest
  have hsub_g : jointDebts K (s.record g) F_arm' g.1 ⊆ insert g.2 (jointDebts K s F_arm g.1) := by
    rintro t (hd | hf)
    · rw [debts_record, ite_eq_left rfl] at hd
      rcases hd with rfl | hd
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (hsubF g.1 hf))
  have hfac_ge : 1 - ((insert g.2 (jointDebts K s F_arm g.1)).encard : ℝ≥0∞) / space ≤
      jointFactor K (s.record g) F_arm' g.1 :=
    tsub_le_tsub_left (ENNReal.div_le_div_right (ENat.toENNReal_le.2 (Set.encard_le_encard hsub_g)) _) 1
  refine le_trans ?_ hfac_ge
  unfold jointFactor
  set hfin := jointDebts_finite K s F_arm g.1
  set count := hfin.toFinset.card with hcountdef
  have hencard : ((jointDebts K s F_arm g.1).encard : ℝ≥0∞) = (count : ℝ≥0∞) := by
    rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe]
  have hcount' : count ≤ probes := by
    have h : ((count : ℕ) : ℕ∞) ≤ probes := by
      rw [hcountdef, ← Set.Finite.encard_eq_coe_toFinset_card hfin]
      exact hcnt
    exact_mod_cast h
  by_cases hv : g.2 ∈ jointDebts K s F_arm g.1
  · rw [Set.insert_eq_of_mem hv]
    exact mul_le_of_le_one_left' (probeFactor_le_one probes hp)
  · rw [Set.encard_insert_of_notMem hv, ENat.toENNReal_add, hencard]
    have h := probeFactor_debt count probes hcount' hp
    push_cast at h ⊢
    exact h

theorem fleafDebts_record_sub (K : Ctx) (s : St) (F_arm : Set FIn) (g : Coordinate × Digest) (c : Coordinate) :
    fleafDebts K (s.record g) F_arm c ⊆ fleafDebts K s F_arm c := by
  rintro t ⟨f, hfa, hfc, u, hfr, ht⟩
  exact ⟨f, hfa.imp_right fun hnr hmem => hnr (List.mem_cons_of_mem g hmem), hfc, u, hfr, ht⟩

theorem fleafRealized_record_imp (K : Ctx) (s : St) (F_arm : Set FIn) (g : Coordinate × Digest) :
    FleafRealized K (s.record g) F_arm → FleafRealized K s F_arm := by
  rintro ⟨f, hfa, hfc⟩
  exact ⟨f, hfa.imp_right fun hnr hmem => hnr (List.mem_cons_of_mem g hmem), hfc⟩

theorem jointWeight_record_fleaf_fresh (K : Ctx) (s : St) (F_arm : Set FIn) (f : FIn)
    (hx : s.cache (f.input K.p) = none) (hc : s.known f.inC = none) (probes : ℕ)
    (hcnt : (debts K.tg K.initial s f.inC).encard ≤ probes) (hp : (probes : ℝ) < spaceReal) :
    probeFactor probes * jointWeight K s F_arm ≤ jointWeight K (s.record (f.inC, f.v)) F_arm ∧
    probeFactor probes * jointWeight K s F_arm ≤ jointWeight K (s.record (f.inC, f.v)) (insert f F_arm) := by
  have hfe : fleafDebts K s F_arm f.inC = ∅ :=
    fleafDebts_empty_of_ne_forsOut K s F_arm f.inC (fun _ _ _ h => by cases h)
  have hcntJ : (jointDebts K s F_arm f.inC).encard ≤ probes := by
    unfold jointDebts; rw [hfe, Set.union_empty]; exact hcnt
  have hnofr : ∀ u, ¬K.Fr s (f.input K.p) u := fun u ⟨hc', _⟩ => by rw [hx] at hc'; cases hc'
  have hnofc : ¬K.FC s f := fun ⟨u, _, hfr, _⟩ => hnofr u hfr
  have hrec_ne : ∀ g : FIn, g ≠ f → (Ctx.Recd (s.record (f.inC, f.v)) g ↔ Ctx.Recd s g) := fun g hne => by
    simp only [Ctx.Recd, DebtState.record, List.mem_cons]
    have hneq : (g.inC, g.v) ≠ (f.inC, f.v) := fun heq => by
      have hc' : Coordinate.fors g.index g.κ g.leaf 0 = Coordinate.fors f.index f.κ f.leaf 0 := congrArg Prod.fst heq
      have hv : g.v = f.v := congrArg Prod.snd heq
      rw [Coordinate.fors.injEq] at hc'
      cases g; cases f; simp_all
    simp [hneq]
  refine ⟨jointWeight_record_general K s F_arm F_arm (f.inC, f.v) hc probes hcntJ hp
      (fleafRealized_record_imp K s F_arm _) (fleafDebts_record_sub K s F_arm _),
    jointWeight_record_general K s F_arm (insert f F_arm) (f.inC, f.v) hc probes hcntJ hp ?_ ?_⟩
  · rintro ⟨g, hga, hfc⟩
    by_cases hg : g = f
    · subst hg; exact absurd hfc hnofc
    · rcases hga with (rfl | hga) | hn
      · exact absurd rfl hg
      · exact ⟨g, Or.inl hga, hfc⟩
      · exact ⟨g, Or.inr ((hrec_ne g hg).2.mt hn), hfc⟩
  · intro c t ⟨g, hga, hgc, u, hfr, ht⟩
    by_cases hg : g = f
    · subst hg; exact absurd hfr (hnofr u)
    · rcases hga with (rfl | hga) | hn
      · exact absurd rfl hg
      · exact ⟨g, Or.inl hga, hgc, u, hfr, ht⟩
      · exact ⟨g, Or.inr ((hrec_ne g hg).2.mt hn), hgc, u, hfr, ht⟩

/-! ### Effect of `store` on `jointWeight` and `coreWeight` -/

theorem fleaf_store_other_eq (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn)
    (hF : ∀ f : FIn, x ≠ f.input K.p) :
    (FleafRealized K (s.store x u) F_arm ↔ FleafRealized K s F_arm) ∧
    (∀ c, fleafDebts K (s.store x u) F_arm c = fleafDebts K s F_arm c) := by
  have hfr : ∀ (f : FIn) v, K.Fr (s.store x u) (f.input K.p) v ↔ K.Fr s (f.input K.p) v := fun f v => by
    unfold Ctx.Fr
    rw [store_cache_ne s x (f.input K.p) (hF f).symm]
  have hfc : ∀ f : FIn, K.FC (s.store x u) f ↔ K.FC s f := fun f => by
    simp only [Ctx.FC, hfr]; rfl
  refine ⟨by simp only [FleafRealized, hfc]; rfl, fun c => ?_⟩
  ext t; simp only [fleafDebts, Set.mem_ofPred_eq, hfr]; rfl

theorem jointWeight_store_other_none (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn)
    (hF : ∀ f : FIn, x ≠ f.input K.p) (hk : K.tg.kind x = .none) :
    jointWeight K (s.store x u) F_arm = jointWeight K s F_arm := by
  obtain ⟨hfreal, hfdebts⟩ := fleaf_store_other_eq K u F_arm hF
  have hreal : Realized K.tg K.initial (s.store x u) ↔ Realized K.tg K.initial s := by
    unfold Realized FixedHit
    have hkn : (s.store x u).known = s.known := rfl
    simp_rw [hkn, debts_store_untargeted K.tg K.initial s x u hk]
    refine or_congr ?_ Iff.rfl
    constructor <;> rintro ⟨y, a, t, hc, hi, hky, ht⟩
    · have hne : y ≠ x := fun e => by rw [e, hk] at hky; cases hky
      rw [store_cache_ne s x y hne] at hc
      exact ⟨y, a, t, hc, hi, hky, ht⟩
    · have hne : y ≠ x := fun e => by rw [e, hk] at hky; cases hky
      exact ⟨y, a, t, by rw [store_cache_ne s x y hne]; exact hc, hi, hky, ht⟩
  have hjreal : JointRealized K (s.store x u) F_arm ↔ JointRealized K s F_arm := by
    unfold JointRealized; rw [hreal, hfreal]
  have hjdebts : ∀ c, jointDebts K (s.store x u) F_arm c = jointDebts K s F_arm c := fun c => by
    unfold jointDebts
    rw [debts_store_untargeted K.tg K.initial s x u hk c, hfdebts c]
  unfold jointWeight jointSurvival jointFactor
  simp only [hjreal, hjdebts]; rfl

theorem jointWeight_store_other_mean (K : Ctx) {s : St} {x : HashInput} (F_arm : Set FIn)
    (hx : s.cache x = none) (hi : K.initial x = none) (hF : ∀ f : FIn, x ≠ f.input K.p) :
    (1 - 1 / space) * jointWeight K s F_arm ≤
      ∑' u, Pr{let y ← ($ᵗ HashOutput : ProbComp HashOutput)}[y = u] *
        jointWeight K (s.store x u) F_arm := by
  by_cases hjr : JointRealized K s F_arm
  · rw [jointWeight, ite_eq_left hjr, mul_zero]; exact bot_le
  have htrunc : UniformTruncation (R := HashOutput) K.tg := by
    unfold UniformTruncation; rw [K.trunc_eq]; exact evalDist_truncateHash_uniform
  cases hk : K.tg.kind x with
  | none =>
      simp_rw [jointWeight_store_other_none K _ F_arm hF hk]
      rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one, one_mul]
      exact mul_le_of_le_one_left' tsub_le_self
  | fixed target =>
      have hreal : ∀ u, JointRealized K (s.store x u) F_arm ↔ truncateHash u = target := fun u => by
        unfold JointRealized
        rw [(fleaf_store_other_eq K u F_arm hF).1, realized_store K.tg K.initial s x u hx hi, hk, K.trunc_eq]
        simp only [Fatal]
        have hr : ¬Realized K.tg K.initial s := fun h => hjr (Or.inl h)
        have hf : ¬FleafRealized K s F_arm := fun h => hjr (Or.inr h)
        simp [hr, hf]
      have hdebts : ∀ u c, jointDebts K (s.store x u) F_arm c = jointDebts K s F_arm c := fun u c => by
        unfold jointDebts
        rw [debts_store K.tg K.initial s x u hx hi, hk, ite_eq_right (by simp), (fleaf_store_other_eq K u F_arm hF).2 c]
      have hsurv : ∀ u, jointSurvival K (s.store x u) F_arm = jointSurvival K s F_arm := fun u => by
        unfold jointSurvival jointFactor; simp only [hdebts u]; rfl
      have hpt : ∀ u, jointWeight K (s.store x u) F_arm =
          if truncateHash u = target then 0 else jointSurvival K s F_arm := fun u => by
        unfold jointWeight; simp only [hreal u, hsurv u]
      simp_rw [hpt]
      rw [jointWeight, ite_eq_right hjr]
      have hmean := truncation_mean K.tg htrunc (fun val => if val = target then 0 else jointSurvival K s F_arm)
      rw [K.trunc_eq] at hmean
      rw [hmean]
      have hsplit := uniform_split ({target} : Set Digest) 0 (jointSurvival K s F_arm)
      simp only [Set.mem_singleton_iff] at hsplit
      have hnot := prob_uniform_not_mem ({target} : Set Digest) (Set.finite_singleton _)
      simp only [Set.mem_singleton_iff, Set.encard_singleton] at hnot
      rw [hsplit, mul_zero, zero_add, hnot]
      simp
  | hidden c0 =>
      have hdebts : ∀ u c, jointDebts K (s.store x u) F_arm c =
          if c = c0 then insert (truncateHash u) (jointDebts K s F_arm c) else jointDebts K s F_arm c := fun u c => by
        unfold jointDebts
        rw [debts_store K.tg K.initial s x u hx hi, hk, (fleaf_store_other_eq K u F_arm hF).2 c, K.trunc_eq]
        by_cases hc : c = c0
        · subst hc; simp [Set.insert_union]
        · rw [ite_eq_right (fun h => hc (HiddenDebt.TargetKind.hidden.inj h).symm), ite_eq_right hc]
      cases hkn : s.known c0 with
      | some w =>
          have hreal : ∀ u, JointRealized K (s.store x u) F_arm ↔ truncateHash u = w := fun u => by
            unfold JointRealized
            rw [(fleaf_store_other_eq K u F_arm hF).1, realized_store K.tg K.initial s x u hx hi, hk, K.trunc_eq]
            simp only [Fatal, hkn, Option.some.injEq]
            have hr : ¬Realized K.tg K.initial s := fun h => hjr (Or.inl h)
            have hf : ¬FleafRealized K s F_arm := fun h => hjr (Or.inr h)
            simp [hr, hf, eq_comm]
          have hsurv : ∀ u, jointSurvival K (s.store x u) F_arm = jointSurvival K s F_arm := fun u => by
            unfold jointSurvival jointFactor
            refine Finset.prod_congr rfl fun c _ => ?_
            change (if s.known c = none then _ else 1) = if s.known c = none then _ else 1
            split_ifs with hc
            · have hne : c ≠ c0 := fun e => by rw [e, hkn] at hc; cases hc
              rw [hdebts u c, ite_eq_right hne]
            · rfl
          have hpt : ∀ u, jointWeight K (s.store x u) F_arm =
              if truncateHash u = w then 0 else jointSurvival K s F_arm := fun u => by
            unfold jointWeight; simp only [hreal u, hsurv u]
          simp_rw [hpt]
          rw [jointWeight, ite_eq_right hjr]
          have hmean := truncation_mean K.tg htrunc (fun val => if val = w then 0 else jointSurvival K s F_arm)
          rw [K.trunc_eq] at hmean
          rw [hmean]
          have hsplit := uniform_split ({w} : Set Digest) 0 (jointSurvival K s F_arm)
          simp only [Set.mem_singleton_iff] at hsplit
          have hnot := prob_uniform_not_mem ({w} : Set Digest) (Set.finite_singleton _)
          simp only [Set.mem_singleton_iff, Set.encard_singleton] at hnot
          rw [hsplit, mul_zero, zero_add, hnot]
          simp
      | none =>
          have hnot : ∀ u, ¬JointRealized K (s.store x u) F_arm := fun u h => by
            rcases h with hr | hf
            · rcases (realized_store K.tg K.initial s x u hx hi).1 hr with hr0 | h0
              · exact hjr (Or.inl hr0)
              · rw [hk] at h0; simp only [Fatal, hkn] at h0; cases h0
            · exact hjr (Or.inr ((fleaf_store_other_eq K u F_arm hF).1.1 hf))
          set rest := ∏ c ∈ ({c0}ᶜ : Finset Coordinate),
              (if s.known c = none then jointFactor K s F_arm c else 1) with hrest
          have hsplit_s : jointSurvival K s F_arm = jointFactor K s F_arm c0 * rest := by
            unfold jointSurvival
            rw [Fintype.prod_eq_mul_prod_compl c0, ite_eq_left hkn]
          have hpt : ∀ u, jointWeight K (s.store x u) F_arm =
              (1 - ((insert (truncateHash u) (jointDebts K s F_arm c0)).encard : ℝ≥0∞) / space) * rest := fun u => by
            rw [jointWeight, ite_eq_right (hnot u)]
            unfold jointSurvival
            rw [Fintype.prod_eq_mul_prod_compl c0]
            have hkn' : (s.store x u).known = s.known := rfl
            rw [hkn', ite_eq_left hkn, jointFactor, hdebts u c0, ite_eq_left rfl]
            congr 1
            refine Finset.prod_congr rfl fun c hc => ?_
            have hne : c ≠ c0 := by simpa using hc
            simp only [jointFactor, hdebts u c, ite_eq_right hne]
          simp_rw [hpt]
          have hmean := truncation_mean K.tg htrunc (fun val =>
            (1 - ((insert val (jointDebts K s F_arm c0)).encard : ℝ≥0∞) / space) * rest)
          rw [K.trunc_eq] at hmean
          rw [hmean, jointWeight, ite_eq_right hjr, hsplit_s, jointFactor]
          set debt := jointDebts K s F_arm c0 with hdebt
          have hfin := jointDebts_finite K s F_arm c0
          set count := hfin.toFinset.card with hcount
          have hencard : (debt.encard : ℝ≥0∞) = (count : ℝ≥0∞) := by
            rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe]
          have hpt2 : ∀ val, (1 - ((insert val debt).encard : ℝ≥0∞) / space) * rest =
              if val ∈ debt then (1 - (count : ℝ≥0∞) / space) * rest
              else (1 - ((count + 1 : ℕ) : ℝ≥0∞) / space) * rest := fun val => by
            split_ifs with hv
            · rw [Set.insert_eq_of_mem hv, hencard]
            · rw [Set.encard_insert_of_notMem hv, ENat.toENNReal_add, hencard]; push_cast; rfl
          simp_rw [hpt2]
          rw [uniform_split, prob_uniform_mem _ hfin, prob_uniform_not_mem _ hfin, hencard]
          have hle : count ≤ 2 ^ digestBits := by rw [hcount, ← card_digest]; exact Finset.card_le_univ _
          have hm := factor_insert_mean count hle
          refine le_of_eq ?_
          calc (1 - 1 / space) * ((1 - (count : ℝ≥0∞) / space) * rest)
              = ((1 - (count : ℝ≥0∞) / space) * (1 - 1 / space)) * rest := by ring
            _ = _ := by rw [← hm]; ring

theorem jointWeight_store_fleaf_untracked (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn) (u : HashOutput)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none)
    (hk : K.tg.kind (f.input K.p) = .none)
    (hnf : f ∉ F_arm) (hrec : Ctx.Recd s f) :
    jointWeight K (s.store (f.input K.p) u) F_arm = jointWeight K s F_arm := by
  have hfr : ∀ (g : FIn) v, g ≠ f → (K.Fr (s.store (f.input K.p) u) (g.input K.p) v ↔ K.Fr s (g.input K.p) v) :=
    fun g v hg => by
      rw [K.fr_store u hx hi]
      exact ⟨fun h => h.resolve_right fun h' => hg (fleaf_inj h'.1), Or.inl⟩
  have hfreal : FleafRealized K (s.store (f.input K.p) u) F_arm ↔ FleafRealized K s F_arm := by
    constructor <;> rintro ⟨g, hga, v, w, hfrg, hkn, ht⟩
    · have hg : g ≠ f := fun e => by subst e; exact hga.elim hnf (fun h => h hrec)
      exact ⟨g, hga, v, w, (hfr g v hg).1 hfrg, hkn, ht⟩
    · have hg : g ≠ f := fun e => by subst e; exact hga.elim hnf (fun h => h hrec)
      exact ⟨g, hga, v, w, (hfr g v hg).2 hfrg, hkn, ht⟩
  have hfdebts : ∀ c, fleafDebts K (s.store (f.input K.p) u) F_arm c = fleafDebts K s F_arm c := fun c => by
    ext t; constructor <;> rintro ⟨g, hga, hgc, v, hfrg, ht⟩
    · have hg : g ≠ f := fun e => by subst e; exact hga.elim hnf (fun h => h hrec)
      exact ⟨g, hga, hgc, v, (hfr g v hg).1 hfrg, ht⟩
    · have hg : g ≠ f := fun e => by subst e; exact hga.elim hnf (fun h => h hrec)
      exact ⟨g, hga, hgc, v, (hfr g v hg).2 hfrg, ht⟩
  have hjreal : JointRealized K (s.store (f.input K.p) u) F_arm ↔ JointRealized K s F_arm := by
    unfold JointRealized
    rw [realized_store_of_none K.tg K.initial s _ u hx hi hk, hfreal]
  have hjdebts : ∀ c, jointDebts K (s.store (f.input K.p) u) F_arm c = jointDebts K s F_arm c := fun c => by
    unfold jointDebts
    rw [debts_store_untargeted K.tg K.initial s _ u hk c, hfdebts c]
  unfold jointWeight jointSurvival jointFactor
  simp only [hjreal, hjdebts]; rfl

theorem jointWeight_store_fleaf_mean (K : Ctx) {s : St} (F_arm : Set FIn) (f : FIn)
    (hx : s.cache (f.input K.p) = none) (hi : K.initial (f.input K.p) = none)
    (hk : K.tg.kind (f.input K.p) = .none)
    (htrack : f ∈ F_arm ∨ ¬Ctx.Recd s f) :
    (1 - 1 / space) * jointWeight K s F_arm ≤
      ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
        jointWeight K (s.store (f.input K.p) u) F_arm := by
  by_cases hjr : JointRealized K s F_arm
  · rw [jointWeight, ite_eq_left hjr, mul_zero]; exact bot_le
  have hr0 : ¬Realized K.tg K.initial s := fun h => hjr (Or.inl h)
  have hf0 : ¬FleafRealized K s F_arm := fun h => hjr (Or.inr h)
  have hfrg : ∀ (u : HashOutput) (g : FIn) v, g ≠ f →
      (K.Fr (s.store (f.input K.p) u) (g.input K.p) v ↔ K.Fr s (g.input K.p) v) := fun u g v hg => by
    rw [K.fr_store u hx hi]
    exact ⟨fun h => h.resolve_right fun h' => hg (fleaf_inj h'.1), Or.inl⟩
  have hreal_store : ∀ u, JointRealized K (s.store (f.input K.p) u) F_arm ↔
      s.known f.outC = some (truncateHash u) := fun u => by
    unfold JointRealized
    rw [realized_store_of_none K.tg K.initial s _ u hx hi hk]
    simp only [hr0, false_or]
    constructor
    · rintro ⟨g, hga, v, w, hfrv, hkn, ht⟩
      by_cases hg : g = f
      · subst hg
        rcases (K.fr_store u hx hi).1 hfrv with h0 | ⟨-, rfl⟩
        · exact absurd ⟨g, hga, v, w, h0, hkn, ht⟩ hf0
        · rw [ht]; exact hkn
      · exact absurd ⟨g, hga, v, w, (hfrg u g v hg).1 hfrv, hkn, ht⟩ hf0
    · intro hkn
      exact ⟨f, htrack, u, truncateHash u, (K.fr_store u hx hi).2 (Or.inr ⟨rfl, rfl⟩), hkn, rfl⟩
  have hdebts_store : ∀ u c, jointDebts K (s.store (f.input K.p) u) F_arm c =
      if c = f.outC then insert (truncateHash u) (jointDebts K s F_arm c) else jointDebts K s F_arm c := by
    intro u c
    have hfdeb : fleafDebts K (s.store (f.input K.p) u) F_arm c =
        if c = f.outC then insert (truncateHash u) (fleafDebts K s F_arm c) else fleafDebts K s F_arm c := by
      ext t; split_ifs with hc
      · subst hc
        simp only [Set.mem_insert_iff, fleafDebts, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨g, hga, hgc, v, hfrv, ht⟩
          by_cases hg : g = f
          · subst hg
            rcases (K.fr_store u hx hi).1 hfrv with h0 | ⟨-, rfl⟩
            · exact Or.inr ⟨g, hga, hgc, v, h0, ht⟩
            · exact Or.inl ht.symm
          · exact Or.inr ⟨g, hga, hgc, v, (hfrg u g v hg).1 hfrv, ht⟩
        · rintro (rfl | ⟨g, hga, hgc, v, hfrv, ht⟩)
          · exact ⟨f, htrack, rfl, u, (K.fr_store u hx hi).2 (Or.inr ⟨rfl, rfl⟩), rfl⟩
          · exact ⟨g, hga, hgc, v, K.fr_store_of u hx hi hfrv, ht⟩
      · simp only [fleafDebts, Set.mem_ofPred_eq]
        constructor <;> rintro ⟨g, hga, hgc, v, hfrv, ht⟩
        · have hg : g ≠ f := fun e => hc (hgc.symm.trans (by rw [e]))
          exact ⟨g, hga, hgc, v, (hfrg u g v hg).1 hfrv, ht⟩
        · exact ⟨g, hga, hgc, v, K.fr_store_of u hx hi hfrv, ht⟩
    unfold jointDebts
    rw [debts_store_untargeted K.tg K.initial s _ u hk c, hfdeb]
    split_ifs
    · simp [Set.union_insert]
    · rfl
  have htrunc : UniformTruncation (R := HashOutput) K.tg := by
    unfold UniformTruncation; rw [K.trunc_eq]; exact evalDist_truncateHash_uniform
  cases hkn : s.known f.outC with
  | some w =>
      have hsame : ∀ u, jointSurvival K (s.store (f.input K.p) u) F_arm = jointSurvival K s F_arm := fun u => by
        unfold jointSurvival jointFactor
        refine Finset.prod_congr rfl fun c _ => ?_
        have hkn' : (s.store (f.input K.p) u).known = s.known := rfl
        rw [hkn']
        split_ifs with hcn
        · have hne : c ≠ f.outC := fun e => by rw [e, hkn] at hcn; cases hcn
          rw [hdebts_store u c, ite_eq_right hne]
        · rfl
      have hpt : ∀ u, jointWeight K (s.store (f.input K.p) u) F_arm =
          if truncateHash u = w then 0 else jointSurvival K s F_arm := fun u => by
        rw [jointWeight, hreal_store u, hsame u]
        simp only [hkn, Option.some.injEq, eq_comm]
      simp_rw [hpt]
      rw [jointWeight, ite_eq_right hjr]
      have hmean := truncation_mean K.tg htrunc (fun val => if val = w then 0 else jointSurvival K s F_arm)
      rw [K.trunc_eq] at hmean
      rw [hmean]
      have hsplit := uniform_split ({w} : Set Digest) 0 (jointSurvival K s F_arm)
      simp only [Set.mem_singleton_iff] at hsplit
      have hnot := prob_uniform_not_mem ({w} : Set Digest) (Set.finite_singleton _)
      simp only [Set.mem_singleton_iff, Set.encard_singleton] at hnot
      rw [hsplit, mul_zero, zero_add, hnot]
      simp
  | none =>
      have hnot : ∀ u, ¬JointRealized K (s.store (f.input K.p) u) F_arm := fun u h => by
        have h0 := (hreal_store u).1 h
        rw [hkn] at h0; cases h0
      set rest := ∏ c ∈ ({f.outC}ᶜ : Finset Coordinate),
          (if s.known c = none then jointFactor K s F_arm c else 1) with hrest
      have hsplit_s : jointSurvival K s F_arm = jointFactor K s F_arm f.outC * rest := by
        unfold jointSurvival
        rw [Fintype.prod_eq_mul_prod_compl f.outC, ite_eq_left hkn]
      have hpt : ∀ u, jointWeight K (s.store (f.input K.p) u) F_arm =
          (1 - ((insert (truncateHash u) (jointDebts K s F_arm f.outC)).encard : ℝ≥0∞) / space) * rest := fun u => by
        rw [jointWeight, ite_eq_right (hnot u)]
        unfold jointSurvival
        rw [Fintype.prod_eq_mul_prod_compl f.outC]
        have hkn' : (s.store (f.input K.p) u).known = s.known := rfl
        rw [hkn', ite_eq_left hkn, jointFactor, hdebts_store u f.outC, ite_eq_left rfl]
        congr 1
        refine Finset.prod_congr rfl fun c hc => ?_
        have hne : c ≠ f.outC := by simpa using hc
        simp only [jointFactor, hdebts_store u c, ite_eq_right hne]
      simp_rw [hpt]
      have hmean := truncation_mean K.tg htrunc (fun val =>
        (1 - ((insert val (jointDebts K s F_arm f.outC)).encard : ℝ≥0∞) / space) * rest)
      rw [K.trunc_eq] at hmean
      rw [hmean, jointWeight, ite_eq_right hjr, hsplit_s, jointFactor]
      set debt := jointDebts K s F_arm f.outC with hdebt
      have hfin := jointDebts_finite K s F_arm f.outC
      set count := hfin.toFinset.card with hcount
      have hencard : (debt.encard : ℝ≥0∞) = (count : ℝ≥0∞) := by
        rw [Set.Finite.encard_eq_coe_toFinset_card hfin, ENat.toENNReal_coe]
      have hpt2 : ∀ val, (1 - ((insert val debt).encard : ℝ≥0∞) / space) * rest =
          if val ∈ debt then (1 - (count : ℝ≥0∞) / space) * rest
          else (1 - ((count + 1 : ℕ) : ℝ≥0∞) / space) * rest := fun val => by
        split_ifs with hv
        · rw [Set.insert_eq_of_mem hv, hencard]
        · rw [Set.encard_insert_of_notMem hv, ENat.toENNReal_add, hencard]; push_cast; rfl
      simp_rw [hpt2]
      rw [uniform_split, prob_uniform_mem _ hfin, prob_uniform_not_mem _ hfin, hencard]
      have hle : count ≤ 2 ^ digestBits := by rw [hcount, ← card_digest]; exact Finset.card_le_univ _
      have hm := factor_insert_mean count hle
      refine le_of_eq ?_
      calc (1 - 1 / space) * ((1 - (count : ℝ≥0∞) / space) * rest)
          = ((1 - (count : ℝ≥0∞) / space) * (1 - 1 / space)) * rest := by ring
        _ = _ := by rw [← hm]; ring

/-! ### Unconditional digest-store invariance (no `s.cache x = none` required) -/

theorem wots_store_digest_any (K : Ctx) {s : St} {x : HashInput} (u : HashOutput)
    (hd : ForsSigner.IsMsgInput x) :
    (K.WotsBad (s.store x u) ↔ K.WotsBad s) ∧
    (K.Armed (s.store x u) ↔ K.Armed s) ∧
    K.contactCount (s.store x u) = K.contactCount s ∧
    K.UAset (s.store x u) = K.UAset s := by
  have hfr_ne : ∀ y w, y ≠ x → (K.Fr (s.store x u) y w ↔ K.Fr s y w) := fun y w hne => by
    unfold Ctx.Fr; rw [store_cache_ne s x y hne]
  have hsame : ∀ l, Retained l → K.SameLeaf s (s.store x u) l := fun l _ => by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · ext v; simp only [Ctx.ContactB, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨y, a, hB, hfr, ht⟩
      · have ⟨st, _, he⟩ := hB
        exact ⟨y, a, hB, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).1 hfr, ht⟩
      · have ⟨st, _, he⟩ := hB
        exact ⟨y, a, hB, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).2 hfr, ht⟩
    · ext t; simp only [Ctx.AAns, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨y, a, hA, hfr, ht⟩
      · have ⟨st, pay, _, he⟩ := hA
        exact ⟨y, a, hA, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).1 hfr, ht⟩
      · have ⟨st, pay, _, he⟩ := hA
        exact ⟨y, a, hA, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).2 hfr, ht⟩
    · simp only [Ctx.Marker]
      constructor <;> rintro ⟨msg, ctr, a, hm, hfr, ht⟩
      · exact ⟨msg, ctr, a, hm, (hfr_ne _ a (fun e => msg_ne_enc hd hm e.symm)).1 hfr, ht⟩
      · exact ⟨msg, ctr, a, hm, (hfr_ne _ a (fun e => msg_ne_enc hd hm e.symm)).2 hfr, ht⟩
  obtain ⟨hW, hA, hC⟩ := K.wots_of_allSame hsame
  have hBPay : ∀ l i, K.BPay (s.store x u) l i = K.BPay s l i := fun l i => by
    ext v; simp only [Ctx.BPay, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨y, a, hB, hfr⟩
    · have ⟨st, _, he⟩ := hB
      exact ⟨y, a, hB, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).1 hfr⟩
    · have ⟨st, _, he⟩ := hB
      exact ⟨y, a, hB, (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).2 hfr⟩
  have hUA : K.UAset (s.store x u) = K.UAset s := by
    ext y; simp only [Ctx.UAset, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨l, i, a, hl, hA', hfr, hnb⟩
    · have ⟨st, pay, _, he⟩ := hA'
      rw [hBPay l i] at hnb
      exact ⟨l, i, a, hl, hA', (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).1 hfr, hnb⟩
    · have ⟨st, pay, _, he⟩ := hA'
      exact ⟨l, i, a, hl, hA', (hfr_ne y a (fun e => msg_ne_chain hd (e ▸ he))).2 hfr, by rwa [hBPay l i]⟩
  exact ⟨hW, hA, hC, hUA⟩

theorem coreWeight_store_digest_any (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn)
    (hd : ForsSigner.IsMsgInput x) (hk : K.tg.kind x = .none) :
    coreWeight K (s.store x u) F_arm = coreWeight K s F_arm := by
  obtain ⟨hW, -, -, hUA⟩ := wots_store_digest_any K u hd
  unfold coreWeight uaSurvival
  rw [jointWeight_store_other_none K u F_arm (fun f => msg_ne_fleaf hd) hk, hUA]
  simp only [hW]

theorem coreWeight_store_digest (K : Ctx) {s : St} {x : HashInput} (u : HashOutput) (F_arm : Set FIn)
    (_hx : s.cache x = none) (_hi : K.initial x = none) (hd : ForsSigner.IsMsgInput x)
    (hk : K.tg.kind x = .none) :
    coreWeight K (s.store x u) F_arm = coreWeight K s F_arm :=
  coreWeight_store_digest_any K u F_arm hd hk

end leanSphincs.Security.Unified
