module

public import Statement.Probability
public import Common.Sponge
public import VCVio.EvalDist.EvalDistEq

/-!
# The statement's probabilities are VCVio's

`Statement/Probability.lean` states the model in Lean alone: computations as trees of queries
(`Rpm.Comp`), the lazily sampled permutation (`Rpm.lazyPermutation`), and the probability of an
event in `Rat` (`Rpm.Pr`). This module carries them to VCVio's, once for every computation:

* `Rpm.Comp` is a lawful monad, and `interp` a monad morphism that commutes with any other
  (`Comp.map_interp`);
* a coin computation read as VCVio's (`Coins.toProbComp`) gives each event the statement's
  probability (`prEvent_toProbComp`);
* a computation of the model read as VCVio's (`toOracleComp`) and run against VCVio's lazily
  sampled permutation is, in distribution, the statement's run (`toProbComp_run`): a fresh state,
  the `i`-th state outside a list at a coin `i`, is VCVio's uniform draw avoiding the list
  (`toProbComp_freshState`);
* a query cost bound is VCVio's (`queryCostAtMost_iff`);
* Keccak-256 over `π` commutes with any monad morphism (`KeccakHash.keccak256With_map`), so Keccak-256
  over the model's `π` read in VCVio is Keccak-256 over VCVio's (`toOracleComp_keccak256With`).
-/

@[expose] public section

open OracleComp OracleSpec Common
open scoped ENNReal

/-! ## Keccak-256 through a monad morphism -/

namespace LeanVM.Protocol.KeccakHash

open LeanVM.Semantics (KeccakState)

section Map

variable {m n : Type → Type} [Monad m] [Monad n] (φ : ∀ {α}, m α → n α)
  (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (P : KeccakState → m KeccakState)

include hbind in
/-- Absorbing through a monad morphism. -/
theorem absorbWith_map : ∀ (blocks : Nat) (s : KeccakState) (d : List UInt8),
    φ (absorbWith P blocks s d) = absorbWith (fun x ↦ φ (P x)) blocks s d
  | 0, _, _ => rfl
  | blocks + 1, s, d => by
    simp only [absorbWith, hbind]
    exact bind_congr fun s' ↦ absorbWith_map blocks s' _

include hpure hbind in
/-- **Keccak-256 over `π` through a monad morphism `φ`** is Keccak-256 over `φ ∘ π`. -/
theorem keccak256With_map (d : List UInt8) :
    φ (LeanVM.Protocol.KeccakHash.keccak256With P d) =
      LeanVM.Protocol.KeccakHash.keccak256With (fun x ↦ φ (P x)) d := by
  simp only [LeanVM.Protocol.KeccakHash.keccak256With, hbind, hpure, absorbWith_map φ hbind]

end Map

end LeanVM.Protocol.KeccakHash

namespace Rpm

open LeanVM.Semantics (KeccakState)

-- `stateCount` is `2^1600` and `allStates` that many states: never evaluated.
attribute [local irreducible] stateCount allStates

/-! ## The free monad -/

namespace Comp

variable {Q : Type} {A : Q → Type} {α β γ : Type}

@[simp] theorem pure_def (a : α) : (Pure.pure a : Comp Q A α) = Comp.pure a := rfl

@[simp] theorem bind_def (c : Comp Q A α) (f : α → Comp Q A β) : c >>= f = Comp.bind c f := rfl

theorem bind_pure_eq : ∀ c : Comp Q A α, Comp.bind c Comp.pure = c
  | .pure _ => rfl
  | .query q k => congrArg (Comp.query q) (funext fun r ↦ bind_pure_eq (k r))

theorem bind_bind_eq : ∀ (c : Comp Q A α) (f : α → Comp Q A β) (g : β → Comp Q A γ),
    Comp.bind (Comp.bind c f) g = Comp.bind c fun a ↦ Comp.bind (f a) g
  | .pure _, _, _ => rfl
  | .query q k, f, g => congrArg (Comp.query q) (funext fun r ↦ bind_bind_eq (k r) f g)

instance : LawfulMonad (Comp Q A) := LawfulMonad.mk'
  (id_map := fun c ↦ bind_pure_eq c)
  (pure_bind := fun _ _ ↦ rfl)
  (bind_assoc := bind_bind_eq)

section Interp

variable {m : Type → Type} [Monad m] (answer : (q : Q) → m (A q))

@[simp] theorem interp_pure (a : α) : (Comp.pure a : Comp Q A α).interp answer = Pure.pure a := rfl

@[simp] theorem interp_query (q : Q) (k : A q → Comp Q A α) :
    (Comp.query q k).interp answer = answer q >>= fun r ↦ (k r).interp answer := rfl

/-- **`interp` commutes with a monad morphism `φ`**: `φ` of the run is the run with `φ` of each
answer. -/
theorem map_interp {n : Type → Type} [Monad n] (φ : ∀ {α}, m α → n α)
    (hpure : ∀ {α} (a : α), φ (Pure.pure a) = Pure.pure a)
    (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a)) :
    ∀ c : Comp Q A α, φ (c.interp answer) = c.interp fun q ↦ φ (answer q)
  | .pure a => hpure a
  | .query q k => by
    simp only [interp_query, hbind]
    exact bind_congr fun r ↦ map_interp φ hpure hbind (k r)

variable [LawfulMonad m]

/-- `interp` maps sequencing to sequencing. -/
@[simp] theorem interp_bind : ∀ (c : Comp Q A α) (f : α → Comp Q A β),
    (Comp.bind c f).interp answer = c.interp answer >>= fun a ↦ (f a).interp answer
  | .pure a, f => by simp only [Comp.bind, interp_pure, pure_bind]
  | .query q k, f => by
    simp only [Comp.bind, interp_query, LawfulMonad.bind_assoc]
    exact bind_congr fun r ↦ interp_bind (k r) f

@[simp] theorem interp_map (f : α → β) (c : Comp Q A α) :
    (f <$> c).interp answer = f <$> c.interp answer := by
  rw [map_eq_bind_pure_comp, bind_def, interp_bind, map_eq_bind_pure_comp]
  rfl

@[simp] theorem interp_ask (q : Q) : (ask q : Comp Q A (A q)).interp answer = answer q := by
  simp [ask]

end Interp

end Comp

/-! ## Coins and their probabilities -/

/-- **A coin computation as VCVio's**: a coin of `n` is VCVio's uniform `Fin (n + 1)`. -/
def Coins.toProbComp {α : Type} (c : Coins α) : ProbComp α := c.interp fun n ↦ $[0..n]

@[simp] theorem Coins.toProbComp_pure {α : Type} (a : α) :
    Coins.toProbComp (Comp.pure a) = pure a := rfl

@[simp] theorem Coins.toProbComp_query {α : Type} (n : Nat) (k : Fin (n + 1) → Coins α) :
    Coins.toProbComp (Comp.query n k) = $[0..n] >>= fun i ↦ (k i).toProbComp := rfl

theorem Pr_pure {α : Type} (a : α) (p : α → Prop) [DecidablePred p] :
    Pr (Comp.pure a) p = if p a then 1 else 0 := rfl

theorem Pr_query {α : Type} (n : Nat) (k : Fin (n + 1) → Coins α) (p : α → Prop)
    [DecidablePred p] : Pr (Comp.query n k) p = (List.ofFn fun i ↦ Pr (k i) p).sum / (n + 1) := rfl

@[simp] theorem Coins.toProbComp_map {α β : Type} (f : α → β) (c : Coins α) :
    (f <$> c).toProbComp = f <$> c.toProbComp :=
  Comp.interp_map _ f c

/-- A probability is nonnegative. -/
theorem Pr_nonneg {α : Type} (c : Coins α) (p : α → Prop) [DecidablePred p] : 0 ≤ Pr c p := by
  induction c with
  | pure a => rw [Pr_pure]; split_ifs <;> decide
  | query n k ih =>
    rw [Pr_query]
    refine div_nonneg (List.sum_nonneg fun x hx ↦ ?_) (by positivity)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ih i

/-- **The statement's probability is VCVio's**: an event of a coin computation has the
probability `Pr` gives it. -/
theorem prEvent_toProbComp {α : Type} (c : Coins α) (p : α → Prop) [DecidablePred p] :
    Pr{let a ← c.toProbComp}[p a] = ENNReal.ofReal (Pr c p) := by
  induction c with
  | pure a =>
    rw [Coins.toProbComp_pure, prEvent_pure, Pr_pure]
    split_ifs <;> simp
  | query n k ih =>
    let : MeasurableSpace (Fin (n + 1)) := ⊤
    rw [Coins.toProbComp_query, prEvent_bind_eq_lintegral_of_discrete,
      ProbComp.lintegral_evalDist_uniformFin]
    simp only [ih]
    rw [Pr_query, List.sum_ofFn, Rat.cast_div, Rat.cast_sum, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Rat.cast_nonneg.mpr (Pr_nonneg _ _)]
    push_cast
    rw [ENNReal.ofReal_add (by positivity) zero_le_one]
    simp

/-- **A probability is monotone in the event**, whatever decides the events. -/
theorem Pr_mono {α : Type} (c : Coins α) {p q : α → Prop} {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ a, p a → q a) : Pr c p ≤ Pr c q := by
  have hle := prEvent_mono c.toProbComp p q h
  rw [prEvent_toProbComp, prEvent_toProbComp,
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr (Pr_nonneg c q))] at hle
  exact_mod_cast hle

/-! ## A fresh state is VCVio's uniform draw avoiding a list -/

section Fresh

/-- Lean core's power on `Nat`, which the statement's numerals use, is Mathlib's. -/
theorem corePow_eq (a b : Nat) :
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a b = a ^ b := rfl

/-- The states' count: `25` lanes of `64` bits. -/
theorem stateCount_eq : stateCount = (2 ^ 64) ^ 25 := by
  unfold stateCount
  exact (corePow_eq 2 1600).trans
    ((congrArg (2 ^ ·) (show 1600 = 64 * 25 from rfl)).trans (pow_mul 2 64 25))

theorem stateCount_pos : 0 < stateCount := by
  rw [stateCount_eq]
  positivity

/-- Lane `j` of state number `n` is the `j`-th base-`2^64` digit of `n`. -/
theorem stateOfNat_lane (n j : Nat) (hj : j < 25) :
    ((stateOfNat n)[j]).toNat = n / (2 ^ 64) ^ j % 2 ^ 64 := by
  rw [← pow_mul]
  simp only [stateOfNat, Vector.getElem_ofFn, UInt64.toNat_ofNat', corePow_eq]

/-- Every state has a number below `stateCount`. -/
theorem exists_stateOfNat (y : KeccakState) : ∃ n < stateCount, stateOfNat n = y := by
  let a := finFunctionFinEquiv fun j : Fin 25 ↦ (y[j]).toFin
  refine ⟨a, lt_of_lt_of_eq a.isLt stateCount_eq.symm, Vector.ext fun j hj ↦ UInt64.toNat_inj.mp ?_⟩
  have h := congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply
    fun j : Fin 25 ↦ (y[j]).toFin) ⟨j, hj⟩)
  rw [finFunctionFinEquiv_symm_apply_val] at h
  rw [stateOfNat_lane _ j hj]
  exact h

/-- States numbered below `stateCount` are different. -/
theorem stateOfNat_injOn {n n' : Nat} (hn : n < stateCount) (hn' : n' < stateCount)
    (h : stateOfNat n = stateOfNat n') : n = n' := by
  rw [stateCount_eq] at hn hn'
  have hs : finFunctionFinEquiv.symm (⟨n, hn⟩ : Fin ((2 ^ 64) ^ 25)) =
      finFunctionFinEquiv.symm ⟨n', hn'⟩ := by
    funext j
    refine Fin.ext ?_
    rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val,
      ← stateOfNat_lane _ _ j.isLt, ← stateOfNat_lane _ _ j.isLt]
    rw [h]
  exact congrArg Fin.val (finFunctionFinEquiv.symm.injective hs)

theorem mem_allStates (y : KeccakState) : y ∈ allStates := by
  obtain ⟨n, hn, rfl⟩ := exists_stateOfNat y
  unfold allStates
  exact List.mem_map_of_mem (List.mem_range.mpr hn)

theorem nodup_allStates : allStates.Nodup := by
  unfold allStates
  exact List.nodup_range.map_on fun _ hn _ hn' h ↦
    stateOfNat_injOn (List.mem_range.mp hn) (List.mem_range.mp hn') h

/-- The coin's numbers are the states: `stateOfNat` is a bijection from `Fin stateCount`. -/
theorem stateOfNat_bijective :
    Function.Bijective fun i : Fin (stateCount - 1 + 1) ↦ stateOfNat i := by
  have h1 : stateCount - 1 + 1 = stateCount := by have := stateCount_pos; omega
  refine ⟨fun i i' h ↦ Fin.ext (stateOfNat_injOn (lt_of_lt_of_eq i.isLt h1)
    (lt_of_lt_of_eq i'.isLt h1) h), fun y ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := exists_stateOfNat y
  exact ⟨⟨n, lt_of_lt_of_eq hn h1.symm⟩, rfl⟩

@[simp] theorem toProbComp_coin (n : Nat) : (coin n).toProbComp = $[0..n] := by
  simp [coin, Coins.toProbComp]

/-- A uniform element of a list without repetition outputs each of its elements with probability
one over its length. -/
theorem prEvent_uniformElement {α : Type} (otherwise : Coins α) {x : α} {xs : List α}
    (hl : (x :: xs).Nodup) (y : α) [Decidable (y ∈ x :: xs)] :
    Pr{let z ← (uniformElementOr otherwise (x :: xs)).toProbComp}[z = y] =
      if y ∈ x :: xs then 1 / (xs.length + 1 : ℝ≥0∞) else 0 := by
  classical
  rw [uniformElementOr, Coins.toProbComp, Comp.interp_map, ← Coins.toProbComp, toProbComp_coin,
    prEvent_map, ProbComp.prEvent_uniformFin]
  have hinj := List.nodup_iff_injective_get.mp hl
  split_ifs with hy
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hy
    rw [Finset.card_eq_one.mpr ⟨i, Finset.ext fun i' ↦ ?_⟩]
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hinj (h.trans hi.symm), fun h ↦ h ▸ hi⟩
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun i _ (hi : (x :: xs).get i = y) ↦ hy (hi ▸ List.get_mem _ _))]
    simp

/-- **A fresh state is VCVio's uniform draw avoiding the list**: the `i`-th state outside `used` at
a coin `i` has the distribution of `uniformAvoiding used`. -/
theorem toProbComp_freshState (used : List KeccakState) :
    (freshState used).toProbComp =ᵈ uniformAvoiding used := by
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun y ↦ ?_
  have hnd := nodup_allStates.filter fun z ↦ decide (z ∉ used)
  have hmem : ∀ z, z ∈ allStates.filter (fun z ↦ decide (z ∉ used)) ↔ z ∉ used := fun z ↦ by
    simp [List.mem_filter, mem_allStates]
  unfold freshState
  revert hnd hmem
  generalize allStates.filter (fun z ↦ decide (z ∉ used)) = l
  intro hnd hmem
  cases l with
  | cons x xs =>
    have hout : ∃ z, z ∉ used := ⟨x, (hmem x).mp List.mem_cons_self⟩
    rw [prEvent_uniformElement _ hnd, prEvent_uniformAvoiding hout]
    -- The events' decidability is left free, to match the one `prEvent_uniformAvoiding` uses.
    have hcard : ∀ {_ : DecidablePred fun z ↦ z ∉ used},
        (Finset.univ.filter fun z ↦ z ∉ used).card = xs.length + 1 := by
      intro _
      rw [← List.length_cons, ← List.toFinset_card_of_nodup hnd]
      refine congrArg Finset.card (Finset.ext fun z ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact (hmem z).symm
    have hy : ∀ {_ : DecidablePred fun z ↦ z ∉ used ∧ z = y},
        (Finset.univ.filter fun z ↦ z ∉ used ∧ z = y).card = if y ∈ x :: xs then 1 else 0 := by
      intro _
      split_ifs with hy
      · refine Finset.card_eq_one.mpr ⟨y, Finset.ext fun z ↦ ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨And.right, fun h ↦ ⟨h ▸ (hmem y).mp hy, h⟩⟩
      · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun z _ hz ↦
          hy ((hmem y).mpr (hz.2 ▸ hz.1)))
    rw [hcard, hy]
    split_ifs <;> simp
  | nil =>
    have hall : ¬ ∃ z, z ∉ used := fun ⟨z, hz⟩ ↦ List.not_mem_nil ((hmem z).mpr hz)
    rw [uniformElementOr, uniformAvoiding, dite_eq_right hall, Coins.toProbComp, Comp.interp_map, ← Coins.toProbComp,
      toProbComp_coin, prEvent_map, ProbComp.prEvent_uniformFin,
      SampleableType.prEvent_uniformSample, ← Fintype.card_of_bijective stateOfNat_bijective]
    obtain ⟨i, hi⟩ := stateOfNat_bijective.2 y
    rw [Finset.card_eq_one.mpr ⟨i, Finset.ext fun i' ↦ ?_⟩,
      Finset.card_eq_one.mpr ⟨y, by ext; simp⟩]
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ stateOfNat_bijective.1 (h.trans hi.symm), fun h ↦ h ▸ hi⟩

end Fresh

/-! ## The model's computations and their run -/

/-- **A query of the model as VCVio's**: a coin `unifSpec`'s, `π` and `π⁻¹`
`permutationOracleSpec`'s. -/
def askOracle : (q : Query) → OracleComp RandomPermutationOracles q.Answer
  | .coin n => liftM (RandomPermutationOracles.query (.inl n))
  | .forward x => liftM (RandomPermutationOracles.query (.inr (.forward x)))
  | .inverse y => liftM (RandomPermutationOracles.query (.inr (.inverse y)))

/-- **A computation of the model as VCVio's**: each query asked of VCVio's oracles. -/
def toOracleComp {α : Type} (c : RpmComp α) : OracleComp RandomPermutationOracles α :=
  c.interp askOracle

@[simp] theorem toOracleComp_pure {α : Type} (a : α) :
    toOracleComp (pure a : RpmComp α) = pure a := rfl

@[simp] theorem toOracleComp_bind {α β : Type} (c : RpmComp α) (f : α → RpmComp β) :
    toOracleComp (c >>= f) = toOracleComp c >>= fun a ↦ toOracleComp (f a) :=
  Comp.interp_bind _ c f

@[simp] theorem toOracleComp_ask (q : Query) : toOracleComp (Comp.ask q) = askOracle q :=
  Comp.interp_ask _ q

@[simp] theorem toOracleComp_map {α β : Type} (f : α → β) (c : RpmComp α) :
    toOracleComp (f <$> c) = f <$> toOracleComp c :=
  Comp.interp_map _ f c

@[simp] theorem toOracleComp_queryPermutation (x : KeccakState) :
    toOracleComp (queryPermutation x) = Common.queryPermutation x := by
  simp [toOracleComp, queryPermutation, askOracle, Common.queryPermutation]

/-- **A computation of VCVio's model as the statement's**: each query asked of the model, the
inverse of `toOracleComp` (`toOracleComp_ofOracleComp`). So every adversary of VCVio's model is one
of the statement's, read in VCVio. -/
def ofOracleComp {α : Type} : OracleComp RandomPermutationOracles α → RpmComp α
  | .pure a => .pure a
  | .liftBind (.inl n) k => .query (.coin n) fun r ↦ ofOracleComp (k r)
  | .liftBind (.inr (.forward x)) k => .query (.forward x) fun r ↦ ofOracleComp (k r)
  | .liftBind (.inr (.inverse y)) k => .query (.inverse y) fun r ↦ ofOracleComp (k r)

@[simp] theorem toOracleComp_ofOracleComp {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    toOracleComp (ofOracleComp oa) = oa := by
  induction oa with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with n | x | y <;>
    · simp only [ofOracleComp, toOracleComp, Comp.interp_query, askOracle] at ih ⊢
      simp only [ih]
      rfl

/-- **Every computation of VCVio's model is one of the statement's, read in VCVio.** -/
theorem exists_toOracleComp {α : Type} (oa : OracleComp RandomPermutationOracles α) :
    ∃ c : RpmComp α, toOracleComp c = oa :=
  ⟨ofOracleComp oa, toOracleComp_ofOracleComp oa⟩

/-- A state transformer over coins as one over VCVio's coins. -/
def liftState {σ α : Type} (x : StateT σ Coins α) : StateT σ ProbComp α :=
  fun s ↦ (x s).toProbComp

@[simp] theorem liftState_run {σ α : Type} (x : StateT σ Coins α) (s : σ) :
    (liftState x).run s = (x s).toProbComp := rfl

theorem liftState_pure {σ α : Type} (a : α) : liftState (pure a : StateT σ Coins α) = pure a := rfl

theorem liftState_bind {σ α β : Type} (x : StateT σ Coins α) (f : α → StateT σ Coins β) :
    liftState (x >>= f) = liftState x >>= fun a ↦ liftState (f a) := by
  funext s
  exact Comp.interp_bind _ (x s) _

theorem lookup_eq_forwardLookup (E : Edges) (x : KeccakState) :
    List.lookup x E = forwardLookup E x := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : a = x
    · simp [List.lookup, forwardLookup, h]
    · have hx : (x == a) = false := beq_false_of_ne (Ne.symm h)
      simp [List.lookup, forwardLookup, h, hx, ih]

theorem lookup_swap_eq_inverseLookup (E : Edges) (y : KeccakState) :
    List.lookup y (E.map Prod.swap) = inverseLookup E y := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨a, b⟩ := e
    by_cases h : b = y
    · simp [inverseLookup, h]
    · have hy : (y == b) = false := beq_false_of_ne (Ne.symm h)
      simp [List.lookup, inverseLookup, h, hy, ih]

/-- **Each answer of the statement's lazy permutation is VCVio's, in distribution.** -/
theorem lazyPermutation_evalDistEq (q : Query) (E : Edges) :
    (liftState (lazyPermutation q)).run E =ᵈ
      (simulateQ lazyRandomPermutationOracles (askOracle q)).run E := by
  cases q with
  | coin n =>
    have h : (liftState (lazyPermutation (.coin n))).run E =
        (simulateQ lazyRandomPermutationOracles (askOracle (.coin n))).run E := by
      simp [liftState, lazyPermutation, askOracle, lazyRandomPermutationOracles, StateT.lift,
        Coins.toProbComp, coin, Comp.ask, StateT.run]
      rfl
    rw [h]
  | forward x =>
    simp only [askOracle, simulateQ_spec_query, lazyRandomPermutationOracles, lazyRandomPermutation,
      StateT.run_mk, liftState_run, lazyPermutation, lookup_eq_forwardLookup]
    cases forwardLookup E x with
    | some y => exact .rfl
    | none => exact (Coins.toProbComp_map _ _).symm ▸ (toProbComp_freshState _).map _
  | inverse y =>
    simp only [askOracle, simulateQ_spec_query, lazyRandomPermutationOracles, lazyRandomPermutation,
      StateT.run_mk, liftState_run, lazyPermutation, lookup_swap_eq_inverseLookup]
    cases inverseLookup E y with
    | some x => exact .rfl
    | none => exact (Coins.toProbComp_map _ _).symm ▸ (toProbComp_freshState _).map _

/-- Runs whose answers agree in distribution agree in distribution. -/
theorem interp_run_evalDistEq {Q : Type} {A : Q → Type} {σ α : Type}
    {f g : (q : Q) → StateT σ ProbComp (A q)} (h : ∀ q s, (f q).run s =ᵈ (g q).run s) :
    ∀ (c : Comp Q A α) (s : σ), (c.interp f).run s =ᵈ (c.interp g).run s
  | .pure _, _ => .rfl
  | .query q k, s => by
    simp only [Comp.interp_query, StateT.run_bind]
    exact (h q s).bind fun p ↦ interp_run_evalDistEq h (k p.1) p.2

/-- **The statement's run is VCVio's, in distribution**: a game of the model run against the
statement's lazy permutation has the distribution of the game read in VCVio and run against
VCVio's. -/
theorem toProbComp_run {α : Type} (game : RpmComp α) :
    (run game).toProbComp =ᵈ runWithRandomPermutation (toOracleComp game) := by
  have h1 : (run game).toProbComp =
      Prod.fst <$> ((game.interp fun q ↦ liftState (lazyPermutation q)).run []) := by
    rw [run, StateT.run'_eq, Coins.toProbComp, Comp.interp_map, ← Coins.toProbComp]
    congr 1
    exact congrArg (fun x ↦ StateT.run x []) (Comp.map_interp _ (fun x ↦ liftState x)
      liftState_pure liftState_bind game)
  have h2 : runWithRandomPermutation (toOracleComp game) =
      Prod.fst <$> ((game.interp fun q ↦
        simulateQ lazyRandomPermutationOracles (askOracle q)).run []) := by
    rw [runWithRandomPermutation, StateT.run'_eq, toOracleComp,
      Comp.map_interp _ (simulateQ lazyRandomPermutationOracles) (fun _ ↦ simulateQ_pure _ _)
        (fun _ _ ↦ simulateQ_bind _ _ _)]
  rw [h1, h2]
  exact (interp_run_evalDistEq lazyPermutation_evalDistEq game []).map _

/-- **The statement's probability of a game's event is VCVio's.** -/
theorem Pr_run {α : Type} (game : RpmComp α) (p : α → Prop) [DecidablePred p] :
    ENNReal.ofReal (Pr (run game) p) =
      Pr{let a ← runWithRandomPermutation (toOracleComp game)}[p a] := by
  rw [← prEvent_toProbComp]
  exact (toProbComp_run game).prEvent_eq p

/-- **A bound in `Rat` on a game's event from VCVio's**, whatever decides the event. -/
theorem Pr_run_le {α : Type} (game : RpmComp α) (p : α → Prop) {_ : DecidablePred p} {b : Rat}
    (hb : 0 ≤ b) (h : Pr{let a ← runWithRandomPermutation (toOracleComp game)}[p a] ≤ ENNReal.ofReal b) :
    Pr (run game) p ≤ b := by
  rw [← Pr_run, ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr hb)] at h
  exact_mod_cast h

/-- **A mapped game's event is the game's event at the map.** -/
theorem Pr_run_map {α β : Type} (f : α → β) (game : RpmComp α) (p : β → Prop)
    [DecidablePred p] : Pr (run (f <$> game)) p = Pr (run game) fun a ↦ p (f a) := by
  have h := Pr_run (f <$> game) p
  rw [toOracleComp_map, runWithRandomPermutation_map, prEvent_map, ← Pr_run] at h
  exact_mod_cast (ENNReal.ofReal_eq_ofReal_iff (Rat.cast_nonneg.mpr (Pr_nonneg _ _))
    (Rat.cast_nonneg.mpr (Pr_nonneg _ _))).mp h

/-! ## Query costs -/

/-- **A query cost bound is VCVio's**, for the cost `cost` of VCVio's queries. -/
theorem queryCostAtMost_iff {α : Type} (cost : RandomPermutationOracles.Domain → Nat)
    (c : RpmComp α) (budget : Nat) :
    c.QueryCostAtMost (fun q ↦ cost (match q with
      | .coin n => .inl n | .forward x => .inr (.forward x) | .inverse y => .inr (.inverse y)))
      budget ↔ QueryCostAtMost (toOracleComp c) cost budget := by
  induction c generalizing budget with
  | pure a => exact iff_of_true trivial (isQueryBound_pure _ _ _ _)
  | query q k ih =>
    cases q <;>
    · simp only [Comp.QueryCostAtMost, toOracleComp, Comp.interp_query, askOracle, QueryCostAtMost,
        isQueryBound_query_bind_iff]
      exact and_congr_right fun _ ↦ forall_congr' fun r ↦ ih r _

/-- The statement's cost of permutation calls is VCVio's. -/
theorem queryCostAtMost_permutationCallCost_iff {α : Type} (c : RpmComp α) (budget : Nat) :
    c.QueryCostAtMost permutationCallCost budget ↔
      QueryCostAtMost (toOracleComp c) Common.permutationCallCost budget := by
  rw [← queryCostAtMost_iff]
  exact Iff.of_eq (congrArg (fun cost ↦ c.QueryCostAtMost cost budget)
    (funext fun q ↦ by cases q <;> rfl))

/-! ## Keccak-256 over the model's `π` -/

/-- **Keccak-256 over the model's `π`, read in VCVio, is Keccak-256 over VCVio's `π`.** -/
@[simp] theorem toOracleComp_keccak256With (d : List UInt8) :
    toOracleComp (LeanVM.Protocol.KeccakHash.keccak256With Rpm.queryPermutation d) =
      LeanVM.Protocol.KeccakHash.keccak256With Common.queryPermutation d := by
  rw [LeanVM.Protocol.KeccakHash.keccak256With_map (fun x ↦ toOracleComp x) toOracleComp_pure
    toOracleComp_bind]
  simp only [toOracleComp_queryPermutation]

end Rpm
