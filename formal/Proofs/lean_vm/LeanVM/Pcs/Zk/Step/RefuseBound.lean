module

public import LeanVM.Pcs.Zk.Step.RefuseAttempt
public import LeanVM.Pcs.Zk.Step.FreshRoot

/-!
# The commitment stage is refused rarely

`attempt_refused_le_exact`: from states of the oracles of size at most `N` (`Sized`), the first
attempt of the commitment is refused with probability at most `attemptBound`: its planted tree's
root is a fresh answer of `H` (`plantRun_root_le`), so the inputs of the out-of-domain point are
new, and a point of new inputs has a coordinate in `K` rarely (`prEvent_ood_twice_le`).
`attempt_refused_le_tight` reads the bound as `(n + 2) / 2^128 + (N + 2^40) / 2^200`, and
`attempt_refused_le` as `attemptError N`, from a state that a computation of cost at most `N`
reaches (`Reachable`).

`headRefused_le`: the commitment stage of the Merkle-lazy world on any table is refused, every
attempt included, with probability at most the product of the two attempts' bounds
(`attempt_refused_le_sharp`, the second from the state the first leaves, of size at most
`Q + 2^32`: `lazyCommit_callCost`), at most `(Q + 2^41) / 2^200` for a distinguisher of at most `Q`
calls. `refuse_close` follows.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Costs -/

/-- Coins cost nothing. -/
theorem lift_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) callCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem lift_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp LSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) callCost (r + E)) :
    Common.QueryCostAtMost (lazyOps.lift c >>= f) callCost (B + E) := by
  induction c generalizing B with
  | pure a => simpa [lazyOps] using hf a B hc
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : lazyOps.lift (Rpm.Free.query q k) >>= f =
        askL q >>= fun r ↦ lazyOps.lift (k r) >>= f := by
      simp only [lazyOps, Rpm.Free.interp_query, bind_assoc]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askL]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [callCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **The choice and the masks cost at most the distinguisher's calls**: they call neither `H`
nor its programming. -/
theorem lazyPre_cost {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyPre lazyOps distinguisher) callCost Q := by
  unfold lazyPre
  refine lift_bind_cost distinguisher Q 0 _ hD _ fun choice r _ ↦ ?_
  split
  · refine ((lift_liftCoins_cost _).bind (b := 0) fun a ↦
      ((lift_liftCoins_cost _).bind (b := 0) fun b ↦ Common.isWeightBound_pure _ _ _).mono
        (by omega)).mono (by omega)
  · exact Common.isWeightBound_pure _ _ _

/-- The costs of the game's oracles in entries of the states: a call of the tree hash and a call
of `π` cost one. -/
theorem hashCost_callCost : HashCost callCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inl data)))).mono
    (by simp [callCost, blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inr (.forward x))))

/-- A planted tree of `2^height` leaves costs at most `2^height` entries. -/
theorem plantLevels_callCost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) callCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ cost_bind (Calls.levelsH_cost hashCost_callCost _ _)
      (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := callCost) (fun _ ↦ lazyOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ lift_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-- **The commitment of one masks costs at most `2^32` entries** on an admitted layout: the hashes
of a planted tree of at most `2^30` leaves and the calls of the out-of-domain point, twice. -/
theorem lazyCommit_callCost {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Common.QueryCostAtMost (lazyCommit lazyOps pick logInvRate [m]) callCost (2 ^ 32) := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.2
  have hh := levelHeight_first hv hl
  obtain ⟨⟨-, h2, -, h4⟩, h5⟩ := hv
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  have hn : n + 2 ≤ 32 := h2
  have hp : 2 ^ levelHeight (n + 2) first.whir ≤ 2 ^ 30 := by
    rw [hh]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [lazyCommit, hmin, hl, ite_false]
  refine cost_bind (a := 0) (b := 2 ^ 32)
    (Common.isWeightBound_query (spec := LSpec) callCost (.inr (.inr _))) (fun _ ↦ ?_) le_rfl
  refine cost_bind (a := 2 ^ 30) (b := 64) ((plantLevels_callCost _).mono hp) (fun levels ↦ ?_)
    (by norm_num)
  refine cost_bind (a := 32) (b := 32)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
  refine cost_bind (a := 32) (b := 0)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
  split
  · exact cost_pure _ _
  · exact cost_pure _ _

/-! ## The states a computation reaches -/

/-- **A state of the oracles reached by a computation of cost at most `N`** from the first
state: at most `N` calls of `π`, `π⁻¹` and `H` and programmed points (`callCost`). -/
def Reachable (N : Nat) (s : RomSim) (c : RomCache) : Prop :=
  ∃ (γ : Type) (X : OracleComp LSpec γ) (a : γ), Common.QueryCostAtMost X callCost N ∧
    ((a, s), c) ∈ support (runS X (Common.SimState.init Common.KState320.zero) ∅)

/-- A state reached by a computation of cost at most `N` has size at most `N`. -/
theorem Reachable.sized {N : Nat} {s : RomSim} {c : RomCache} (h : Reachable N s c) :
    Sized N s c := by
  obtain ⟨γ, X, a, hX, hmem⟩ := h
  simpa using sized_of_mem_support_runS X hX sized_init _ hmem

/-! ## One attempt -/

/-- **The bound on one attempt** on a table of `2^(n + 2)` words whose tree has height `h`, from
states of size at most `N`:

* `(n + 2) coordError`: a coordinate of the out-of-domain point in `K`, `2^-128`, or an answer of
  the point with the zero capacity, `2^-512`;
* `h (N + 2^h + 1) / 2^320`: for each level of the planted tree below the root, the last pair of
  the level asked before, among at most `N + 2^h + 1` points of `H`;
* `(n + 2) (2 N + 2^h + 1) / 2^320`: an input of the out-of-domain point of the fresh root an
  edge of the simulator, `N`, or asked of `H` or `F` before, `N + 2^h + 1`. -/
noncomputable def attemptBound (n h N : Nat) : ℝ≥0∞ :=
  ((n + 2 : ℕ) : ℝ≥0∞) * coordError +
    (((h : ℕ) : ℝ≥0∞) * (((N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
      ((n + 2 : ℕ) : ℝ≥0∞) * (((2 * N + 2 ^ h + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))

/-- **The out-of-domain point of a fresh root has new inputs**: for a root drawn uniformly and
written in a cache of at most `M` answers, beside a simulator of at most `N` edges, each of the
inputs is an edge or is asked at a point that holds an answer with probability at most
`(N + M + 1) / 2^320`. -/
theorem prEvent_not_ready_le (shape : Shape) (hn : shape.n ≤ 256) (s : RomSim) {N M : Nat}
    (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain)
    (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ Ready s (c2.cacheQuery (.inl key) d)
        ((List.range shape.n).map fun b ↦ oodState shape (digest320Equiv.symm d) b)] ≤
      ((shape.n : ℕ) : ℝ≥0∞) * (((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) := by
  have hinj : ∀ b, b < 256 → Function.Injective fun d : Common.DigestBytes320 ↦
      oodState shape (digest320Equiv.symm d) b := fun b hb d d' h ↦
    digest320Equiv.symm.injective (oodState_inj hb hb h).1
  have hstep : ∀ b ∈ List.range shape.n, Pr{let d ← $ᵗ Common.DigestBytes320}[
      ¬ FreshAt s (c2.cacheQuery (.inl key) d) (oodState shape (digest320Equiv.symm d) b)] ≤
        ((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
    intro b hb
    have hb' : b < 256 := (List.mem_range.mp hb).trans_le hn
    have hkinj : Function.Injective fun d : Common.DigestBytes320 ↦
        simKey s (oodState shape (digest320Equiv.symm d) b) := fun d d' h ↦
      hinj b hb' (simKey_inj (by rw [oodState_cap, oodState_cap]) h)
    have h1 := prEvent_mem_list_le_of_point _ prEvent_uniform_sDigest_eq (hinj b hb')
      (s.edges.map Prod.fst)
    have h2 := prEvent_mem_list_le_of_point _ prEvent_uniform_sDigest_eq hkinj
      (Sum.inl key :: L2)
    refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
      ((add_le_add h1 h2).trans ?_))
    · by_contra hc
      rw [not_or] at hc
      refine hd ⟨Common.fwdLookup_eq_none_iff.mpr hc.1, ?_⟩
      by_contra hk
      exact hc.2 ((hL.cacheQuery (.inl key) d) _ hk)
    · rw [← add_mul, one_div, div_eq_mul_inv]
      gcongr
      rw [List.length_map, List.length_cons]
      exact_mod_cast (by omega : s.edges.length + (L2.length + 1) ≤ N + M + 1)
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans
    ((Common.Interactive.prEvent_exists_mem_list_le _ (List.range shape.n)
      (fun b d ↦ ¬ FreshAt s (c2.cacheQuery (.inl key) d)
        (oodState shape (digest320Equiv.symm d) b)) hstep).trans (by rw [List.length_range]))
  by_contra hc
  exact hd fun x hx ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    by_contra hf
    exact hc ⟨b, hb, hf⟩

/-- **One attempt is refused rarely, from states of bounded size.** From states of the oracles of
size at most `N`, on an admitted layout, the first attempt of the commitment (`lazyCommit` on
one masks) is refused with probability at most `attemptBound`. -/
theorem attempt_refused_le_exact {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      attemptBound n (n - 4 + logInvRate) N := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.2
  have hh := levelHeight_first hv hl
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv
  dsimp only at h2
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [hk]
  rw [hk] at hh
  simp only [lazyCommit, hmin, hl, ite_false, hh, oodPointWith_eq]
  rw [runS_bind, runS_note, pure_bind, runS_bind, runS_plantLevels, bind_map_left]
  dsimp only
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦ ¬ Ready s t.2
      ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) _
    (ε := ((n + 2 : ℕ) : ℝ≥0∞) * coordError) fun t ht ↦ ?_).trans ?_
  · have hready := not_not.mp ht
    refine (prEvent_ood_twice_le (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
      Common.KState320.zero.2 (List.range (n + 2)) s t.2 ?_ ?_ hready
      (fun p1 p2 ↦ if (p2.all fun x ↦ !inK x) = true then
        pure (some (⟨m, t.1.toArray, ⟨rootAt (k + 1) t.1, evalWords (pick.committed m) p1⟩⟩ :
          LazyCommitted n)) else pure none)
      (fun r ↦ r = none) fun p1 p2 s' c' hp ↦ ?_).trans (by rw [List.length_range])
    · exact List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj
        ((List.mem_range.mp hb).trans_le (by omega))
        ((List.mem_range.mp hb').trans_le (by omega)) e).2
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact oodState_cap _ _ _
    · have hall : (p2.all fun x ↦ !inK x) = true := by
        rw [List.all_eq_true]
        intro x hx
        rw [hp x hx]
        rfl
      simp only [hall, ↓reduceIte]
      rw [runS_pure]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha
      simp
  · have hroot := plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬ Ready s c' ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ root b))
      (((n + 2 : ℕ) : ℝ≥0∞) * (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_ready_le ⟨n + 2, logInvRate⟩ (by
        show n + 2 ≤ 256
        omega) s hs c2 key L2 hL2 hM2) k c L hL (by omega)
    refine (add_le_add hroot le_rfl).trans (le_of_eq ?_)
    rw [attemptBound, show N + (N + 2 ^ (k + 1)) + 1 = 2 * N + 2 ^ (k + 1) + 1 by omega]
    exact add_comm _ _

/-! ## The bound in closed form -/

/-- A natural number over a power of two, as a real. -/
theorem natCast_div_two_pow (a b : ℕ) :
    (a : ℝ≥0∞) / 2 ^ b = ENNReal.ofReal ((a : ℝ) / 2 ^ b) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **The bound on one attempt, in closed form**, on a table of `2^(n + 2)` words from states of
size at most `N`: `(n + 2) / 2^128` for a coordinate of the out-of-domain point in `K`, and
`(94 N + 2^37) / 2^320` for all the rest of `attemptBound`, the freshness of the planted root and
of the inputs of the point. -/
noncomputable def attemptErrorSharp (n N : Nat) : ℝ :=
  ((n : ℝ) + 2) / 2 ^ 128 + (94 * (N : ℝ) + 2 ^ 37) / 2 ^ 320

set_option exponentiation.threshold 400 in
/-- `attemptBound` is within the closed form, at the sizes of the layout. -/
theorem attemptBound_le_sharp {n h N : Nat} (hn : n ≤ 30) (hh : h ≤ 30) :
    attemptBound n h N ≤ ENNReal.ofReal (attemptErrorSharp n N) := by
  have h30 : 2 ^ h ≤ 1073741824 := (Nat.pow_le_pow_right (by norm_num) hh).trans (by norm_num)
  have a1 : h * (N + 2 ^ h + 1) ≤ 30 * (N + 1073741824 + 1) := Nat.mul_le_mul hh (by omega)
  have a2 : (n + 2) * (2 * N + 2 ^ h + 1) ≤ 32 * (2 * N + 1073741824 + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hF : h * (N + 2 ^ h + 1) + (n + 2) * (2 * N + 2 ^ h + 1) ≤ 94 * N + 68719476736 := by
    omega
  have p1 : ((n + 2 : ℕ) : ℝ≥0∞) * coordError =
      ENNReal.ofReal (((n + 2 : ℕ) : ℝ) / 2 ^ 128 + ((n + 2 : ℕ) : ℝ) / 2 ^ 512) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← natCast_div_two_pow,
      ← natCast_div_two_pow, coordError, mul_add, mul_one_div, mul_one_div]
  have p2 : ∀ a b : ℕ, (a : ℝ≥0∞) * ((b : ℝ≥0∞) / 2 ^ 320) =
      ENNReal.ofReal (((a * b : ℕ) : ℝ) / 2 ^ 320) := by
    intro a b
    rw [← natCast_div_two_pow, Nat.cast_mul, mul_div_assoc]
  rw [attemptBound, p1, p2, p2, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold attemptErrorSharp
  have hF' : ((h * (N + 2 ^ h + 1) : ℕ) : ℝ) + (((n + 2) * (2 * N + 2 ^ h + 1) : ℕ) : ℝ) ≤
      94 * N + 68719476736 := by exact_mod_cast hF
  have hn2 : ((n + 2 : ℕ) : ℝ) ≤ 32 := by exact_mod_cast (by omega : n + 2 ≤ 32)
  have hc : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by rw [Nat.cast_add, Nat.cast_ofNat]
  have t1 : ((n + 2 : ℕ) : ℝ) / 2 ^ 512 ≤ 2 ^ 36 / 2 ^ 320 :=
    div_le_div₀ (by positivity) (hn2.trans (by norm_num)) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : ((h * (N + 2 ^ h + 1) : ℕ) : ℝ) / 2 ^ 320 +
      (((n + 2) * (2 * N + 2 ^ h + 1) : ℕ) : ℝ) / 2 ^ 320 ≤ (94 * (N : ℝ) + 2 ^ 36) / 2 ^ 320 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hF'.trans (by norm_num)) (by positivity)
  rw [hc] at t1
  rw [add_assoc, hc]
  refine add_le_add le_rfl ((add_le_add t1 t2).trans (le_of_eq ?_))
  ring

/-- **The bound on one attempt, in closed form**, on a table of `2^(n + 2)` words from states of
size at most `N`: `(n + 2) / 2^128` for a coordinate of the out-of-domain point in `K`, and
`(N + 2^40) / 2^200` for all the rest of `attemptBound`, the freshness of the planted root and of
the inputs of the point. -/
noncomputable def attemptErrorTight (n N : Nat) : ℝ :=
  ((n : ℝ) + 2) / 2 ^ 128 + ((N : ℝ) + 2 ^ 40) / 2 ^ 200

set_option exponentiation.threshold 400 in
/-- The first closed form is within the second. -/
theorem attemptErrorSharp_le_tight (n N : Nat) :
    attemptErrorSharp n N ≤ attemptErrorTight n N := by
  unfold attemptErrorSharp attemptErrorTight
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),
    show (2 : ℝ) ^ 320 = 2 ^ 120 * 2 ^ 200 by rw [← pow_add], ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith [hN0]

/-- `attemptBound` is within the second closed form, at the sizes of the layout. -/
theorem attemptBound_le {n h N : Nat} (hn : n ≤ 30) (hh : h ≤ 30) :
    attemptBound n h N ≤ ENNReal.ofReal (attemptErrorTight n N) :=
  (attemptBound_le_sharp hn hh).trans (ENNReal.ofReal_le_ofReal (attemptErrorSharp_le_tight n N))

/-- **One attempt is refused rarely, in the first closed form.** From states of the oracles of
size at most `N`, on an admitted layout, the first attempt of the commitment is refused with
probability at most `(n + 2) / 2^128 + (94 N + 2^37) / 2^320`. -/
theorem attempt_refused_le_sharp {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptErrorSharp n N) := by
  have hb := attempt_refused_le_exact h hv pick m
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hv
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  exact hb.trans (attemptBound_le_sharp (by omega) (by omega))

/-- **One attempt is refused rarely, in closed form.** From states of the oracles of size at
most `N`, on an admitted layout, the first attempt of the commitment is refused with probability
at most `(n + 2) / 2^128 + (N + 2^40) / 2^200`. -/
theorem attempt_refused_le_tight {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptErrorTight n N) := by
  have hb := attempt_refused_le_exact h hv pick m
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hv
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  exact hb.trans (attemptBound_le (by omega) (by omega))

/-- **The bound on one attempt** from a state reached by a computation of cost at most `N`,
whatever the layout. -/
noncomputable def attemptError (N : Nat) : ℝ := 1 / 2 ^ 120 + ((N : ℝ) + 2 ^ 40) / 2 ^ 200

/-- The closed form is within `attemptError`, at the sizes of the layout. -/
theorem attemptErrorTight_le {n : Nat} (hn : n ≤ 30) (N : Nat) :
    attemptErrorTight n N ≤ attemptError N := by
  unfold attemptErrorTight attemptError
  have hn' : (n : ℝ) + 2 ≤ 32 := by exact_mod_cast (by omega : n + 2 ≤ 32)
  have : ((n : ℝ) + 2) / 2 ^ 128 ≤ 1 / 2 ^ 120 :=
    (div_le_div_of_nonneg_right hn' (by positivity)).trans (by norm_num)
  linarith

/-- **One attempt is refused rarely.** From a state of the oracles that a computation of cost at
most `N` reaches, on an admitted layout, the first attempt of the commitment (`lazyCommit` on
one masks) is refused with probability at most `attemptError N`. -/
theorem attempt_refused_le {N : Nat} {s : RomSim} {c : RomCache} (h : Reachable N s c)
    {n logInvRate : Nat} (hv : ZkValid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptError N) := by
  have hn : n ≤ 30 := by
    have h2 := hv.1.2.1
    dsimp only at h2
    unfold LeanPcs.maxVariables at h2
    omega
  exact (attempt_refused_le_tight h.sized hv pick m).trans
    (ENNReal.ofReal_le_ofReal (attemptErrorTight_le hn N))

/-! ## The commitment stage -/

private theorem lazyOps_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

private theorem lazyOps_pure {α : Type} (a : α) :
    lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-- The commitment stage from the first states of the two random oracles. -/
noncomputable def headRunS (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp ((HeadResult × RomSim) × RomCache) :=
  runS (lazyHead lazyOps pick distinguisher) (Common.SimState.init Common.KState320.zero) ∅

/-- An event computed after a draw, zero where the draw is outside a set and at most `c` inside
it, for each value the draw takes, is at most the probability of the set times `c`. -/
theorem prEvent_bind_le_mul_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : α → Prop) (q : β → Prop) {c : ℝ≥0∞}
    (h0 : ∀ a ∈ support mx, ¬p a → Pr{let y ← f a}[q y] = 0)
    (h1 : ∀ a ∈ support mx, p a → Pr{let y ← f a}[q y] ≤ c) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[p a] * c := by
  classical
  rw [map_bind, prEvent_bind_eq_tsum_prEvent, prEvent_eq_tsum_ite mx p,
    ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support mx
  · by_cases hp : p a
    · simp only [hp, ↓reduceIte]
      exact mul_le_mul' le_rfl (h1 a ha hp)
    · simp only [hp, ↓reduceIte, zero_mul, h0 a ha hp, mul_zero, le_refl]
  · rw [prEvent_eq_zero_of_not_mem_support mx ha, zero_mul]
    exact zero_le

set_option exponentiation.threshold 400 in
/-- The product of the bounds of the two attempts is within the refusals' error, where it is
below one. -/
theorem refuse_arith (n Q : Nat) (hn : n ≤ 30) (hQ : (Q : ℝ) + 2 ^ 41 < 2 ^ 200) :
    attemptErrorSharp n Q * attemptErrorSharp n (Q + 2 ^ 32) ≤ ((Q : ℝ) + 2 ^ 41) / 2 ^ 200 := by
  unfold attemptErrorSharp
  have hn' : ((n : ℝ) + 2) ≤ 32 := by exact_mod_cast (by omega : n + 2 ≤ 32)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hL' : (94 * ((Q + 2 ^ 32 : ℕ) : ℝ) + 2 ^ 37) / 2 ^ 320 =
      (94 * (Q : ℝ) + 2 ^ 37) / 2 ^ 320 + 94 * 2 ^ 32 / 2 ^ 320 := by
    push_cast
    ring
  rw [hL']
  generalize hu : ((n : ℝ) + 2) / 2 ^ 128 = u
  generalize hL : (94 * (Q : ℝ) + 2 ^ 37) / 2 ^ 320 = L
  have hu0 : 0 ≤ u := by rw [← hu]; positivity
  have hu1 : u ≤ 1 / 2 ^ 123 := by
    rw [← hu]
    exact (div_le_div_of_nonneg_right hn' (by positivity)).trans (by norm_num)
  have hL0 : 0 ≤ L := by rw [← hL]; positivity
  have hL1 : L ≤ 1 / 2 ^ 100 := by
    rw [← hL, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hk : (94 * 2 ^ 32 / 2 ^ 320 : ℝ) ≤ 1 / 2 ^ 100 := by norm_num
  have hk0 : (0 : ℝ) ≤ 94 * 2 ^ 32 / 2 ^ 320 := by positivity
  generalize hkv : (94 * 2 ^ 32 / 2 ^ 320 : ℝ) = k at hk hk0 ⊢
  have e1 : u * L ≤ L := mul_le_of_le_one_left hL0 (hu1.trans (by norm_num))
  have e2 : L * L ≤ L := mul_le_of_le_one_right hL0 (hL1.trans (by norm_num))
  have e3 : u * k ≤ k := mul_le_of_le_one_left hk0 (hu1.trans (by norm_num))
  have e4 : L * k ≤ k := mul_le_of_le_one_left hk0 (hL1.trans (by norm_num))
  have e5 : u * u ≤ 1 / 2 ^ 246 := by
    have := mul_le_mul hu1 hu1 hu0 (by positivity)
    norm_num at this ⊢
    exact this
  have hfin : 1 / 2 ^ 246 + 3 * L + 2 * k ≤ ((Q : ℝ) + 2 ^ 41) / 2 ^ 200 := by
    rw [← hL, ← hkv]
    linarith
  have e : (u + L) * (u + (L + k)) = u * u + 2 * (u * L) + u * k + L * L + L * k := by ring
  rw [e]
  linarith

/-- **The commitment stage is refused rarely**: the first attempt is refused with probability at
most `c + L` and the second, from any state the first leaves, with probability at most `c + L'`,
so both are, with probability at most the product. -/
theorem headRefused_le {distinguisher : ZeroKnowledgeDistinguisher} {Q : Nat}
    (hD : distinguisher.CallsAtMost Q) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) :
    Pr{let w ← headRunS pick distinguisher}[Refused w.1.1] ≤
      ENNReal.ofReal (((Q : ℝ) + 2 ^ 41) / 2 ^ 200) := by
  by_cases hQ : (2 : ℝ) ^ 200 ≤ (Q : ℝ) + 2 ^ 41
  · refine (prEvent_le_one _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).mpr hQ)
  have hQ' := not_le.mp hQ
  unfold headRunS
  rw [lazyHead_eq lazyOps lazyOps_bind lazyOps_pure, runS_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
  obtain ⟨⟨r, s⟩, c⟩ := w
  have hreach : Reachable Q s c := ⟨_, lazyPre lazyOps distinguisher, r, lazyPre_cost hD, hw⟩
  rcases r with _ | ⟨choice, a, b⟩
  · simp [lazyPost, runS, Refused]
  · by_cases hv : ZkValid choice.n choice.logInvRate
    · simp only [lazyPost, hv, ite_true]
      rw [lazyCommit_cons lazyOps _ hv, bind_assoc, runS_bind]
      have hn : choice.n ≤ 30 := by
        have h2 := hv.1.2.1
        dsimp only at h2
        unfold LeanPcs.maxVariables at h2
        omega
      refine (prEvent_bind_le_mul_of_support _ _ (fun w ↦ w.1.1 = none) _
        (c := ENNReal.ofReal (attemptErrorSharp choice.n (Q + 2 ^ 32))) ?_ ?_).trans ?_
      · intro w hw hnp
        obtain ⟨⟨x, s'⟩, c'⟩ := w
        rcases x with _ | x
        · exact absurd rfl hnp
        · simp [runS, Refused]
      · intro w hw hp
        obtain ⟨⟨x, s'⟩, c'⟩ := w
        have hsz := sized_of_mem_support_runS _ (lazyCommit_callCost hv _ a) hreach.sized _ hw
        have hx : x = none := hp
        subst hx
        have hs := attempt_refused_le_sharp hsz hv (pick choice.n choice.data) b
        refine le_trans (le_of_eq ?_) hs
        simp only [bind_pure_comp, runS_map]
        simp only [prEvent_map]
        refine prEvent_congr _ _ _ fun w ↦ ?_
        obtain ⟨⟨x, -⟩, -⟩ := w
        cases x <;> simp [Refused]
      · have hx0 : 0 ≤ attemptErrorSharp choice.n Q := by unfold attemptErrorSharp; positivity
        calc _ ≤ ENNReal.ofReal (attemptErrorSharp choice.n Q) *
              ENNReal.ofReal (attemptErrorSharp choice.n (Q + 2 ^ 32)) :=
            mul_le_mul' (attempt_refused_le_sharp hreach.sized hv _ a) le_rfl
          _ = ENNReal.ofReal (attemptErrorSharp choice.n Q *
              attemptErrorSharp choice.n (Q + 2 ^ 32)) := (ENNReal.ofReal_mul hx0).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (refuse_arith choice.n Q hn hQ')
    · simp [lazyPost, hv, runS, Refused]

end LeanPcs.Zk

end
