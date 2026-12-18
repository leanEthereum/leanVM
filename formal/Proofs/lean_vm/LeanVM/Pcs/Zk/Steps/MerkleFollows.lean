module

public import LeanVM.Pcs.Zk.Steps.MerkleWalk
public import LeanVM.Pcs.Complete.Honest
public import LeanVM.Pcs.Complete.ExpCoins

/-!
# The honest prover's script follows the verifier's program until the program ends

`proveWhir_weakFollows`: the script `proveWhir` follows the program `verifyWhir` until the
program returns or fails (`WeakFollows`), whether the claims hold of the words or not. In the
random-oracle run the out-of-domain points `prove` computes again need not be those of `commit`
(the simulated permutation may give another answer after an inverse call), so the claims of an
opening need not hold.

The script reads the claims' points only, and it follows the program of the claims that hold at
these points (`Complete.follows_verifyWhir`). The programs of two lists of claims at the same
points have one shape (`Skel`, `skel_verifyWhir`): the claimed values enter the claim of the
sumchecks only, which is checked once, at the end.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec

/-! ## Programs of one shape -/

/-- **Two programs have one shape** until one fails: the same steps in the same order, a
commitment of the same height and an opening of the same commitment at the same positions, the
values they return related by `R`. A program that fails has the shape of any. -/
def Skel {A B : Type} (R : A → B → Prop) : PcsProgram A → PcsProgram B → Prop
  | .fail, _ => True
  | _, .fail => True
  | .ret a, .ret b => R a b
  | .read k, .read k' => ∀ x, Skel R (k x) (k' x)
  | .sample k, .sample k' => ∀ x, Skel R (k x) (k' x)
  | .grind _ k, .grind _ k' => Skel R k k'
  | .commit height _ _ k, .commit height' _ _ k' => height = height' ∧ Skel R k k'
  | .query i ps _ k, .query i' ps' _ k' => i = i' ∧ ps = ps' ∧ ∀ rows, Skel R (k rows) (k' rows)
  | _, _ => False

namespace Skel

variable {A B C D : Type}

/-- A program that fails has the shape of any. -/
theorem fail_right {R : A → B → Prop} (P : PcsProgram A) : Skel R P .fail := by
  cases P <;> trivial

/-- A program has its own shape. -/
theorem refl {R : A → A → Prop} (hR : ∀ a, R a a) : ∀ P : PcsProgram A, Skel R P P
  | .ret a => hR a
  | .fail => trivial
  | .read k => fun x ↦ refl hR (k x)
  | .sample k => fun x ↦ refl hR (k x)
  | .grind _ k => refl hR k
  | .commit _ _ _ k => ⟨rfl, refl hR k⟩
  | .query _ _ _ k => ⟨rfl, rfl, fun rows ↦ refl hR (k rows)⟩

/-- **Shapes compose along `bind`.** -/
theorem bind {R : A → B → Prop} {S : C → D → Prop} {f : A → PcsProgram C}
    {g : B → PcsProgram D} (hf : ∀ a b, R a b → Skel S (f a) (g b)) :
    ∀ (P : PcsProgram A) (P' : PcsProgram B), Skel R P P' → Skel S (P.bind f) (P'.bind g) := by
  intro P
  induction P with
  | ret a =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    · exact hf _ _ h
    · exact fail_right _
  | fail => intro P' h; trivial
  | read k ih =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    exact fun x ↦ ih x _ (h x)
  | sample k ih =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    exact fun x ↦ ih x _ (h x)
  | grind bits k ih =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    exact ih _ h
  | commit height width row k ih =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | query i ps c k ih =>
    intro P' h
    cases P' <;> simp only [Skel, PcsProgram.bind] at h ⊢
    exact ⟨h.1, h.2.1, fun rows ↦ ih rows _ (h.2.2 rows)⟩

/-- The same program, then programs of one shape. -/
theorem bind_same {S : C → D → Prop} (P : PcsProgram A) {f : A → PcsProgram C}
    {g : A → PcsProgram D} (hf : ∀ a, Skel S (f a) (g a)) : Skel S (P.bind f) (P.bind g) :=
  bind (R := Eq) (fun a _ hab ↦ hab ▸ hf a) P P (refl (fun _ ↦ rfl) P)

end Skel

/-- **A script that follows a program follows every program of its shape until it ends.** -/
theorem WeakFollows.of_follows {α β β' : Type} {R : Complete.Commits → α → β → Prop}
    {R' : β → β' → Prop} (S : Script α) :
    ∀ (P₀ : PcsProgram β) (P : PcsProgram β') (cs : Complete.Commits),
      Complete.Follows R S P₀ cs → Skel R' P₀ P →
      WeakFollows S P (cs.map fun C ↦ (C.1, C.2.2.2)) := by
  induction S with
  | ret a =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
  | send x k ih =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
    exact ih _ _ _ hF (hS x)
  | sample k ih =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
    exact fun c ↦ ih c _ _ _ (hF c) (hS c)
  | grind k ih =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
    exact ih _ _ _ hF.2 hS
  | commit W k ih =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
    have := ih _ _ _ hF hS.2
    simpa [hS.1] using this
  | query k ih =>
    intro P₀ P cs hF hS
    cases P₀ <;> cases P <;> simp only [Complete.Follows, Skel, WeakFollows] at hF hS ⊢
    obtain ⟨C, hC, hps, hF⟩ := hF
    obtain ⟨rfl, rfl, hS⟩ := hS
    intro C' hC'
    obtain rfl : C' = (C.1, C.2.2.2) := by simpa [hC] using hC'.symm
    have hrows : (List.map (fun q ↦ C.2.2.2 (q % 2 ^ C.1)) _) = List.map C.2.2.2 _ :=
      List.map_congr_left fun q hq ↦ by rw [Nat.mod_eq_of_lt (hps q hq).1]
    rw [hrows]
    exact ih _ _ _ _ hF (hS _)

/-! ## The verifier's program has one shape, whatever the claimed values -/

/-- Two states of the verifier that differ in the claim only. -/
def StateRel (s s' : WhirState) : Prop :=
  s.alphas = s'.alphas ∧ s.glued = s'.glued ∧ s.auxWeight = s'.auxWeight ∧
    s.auxQueryWeight = s'.auxQueryWeight

/-- A round polynomial's program has one shape, whatever its claim. -/
theorem skel_sumcheckRoundPoly (count : ℕ) (claim claim' : E) (mode : Option E) :
    Skel (fun _ _ ↦ True) (PcsProgram.lift (sumcheckRoundPoly count claim mode))
      (PcsProgram.lift (sumcheckRoundPoly count claim' mode)) := by
  cases mode with
  | none =>
    simp only [sumcheckRoundPoly, Calls.lift_bind]
    exact Skel.bind_same _ fun a ↦ Skel.bind_same _ fun tail ↦ trivial
  | some eqFactor =>
    simp only [sumcheckRoundPoly, Calls.lift_bind]
    exact Skel.bind_same _ fun tail ↦ trivial

/-- The sumcheck's program has one shape and samples the same challenges, whatever its claim. -/
theorem skel_sumcheck (count : ℕ) : ∀ (modes : List (Option E)) (claim claim' : E),
    Skel (fun r r' ↦ r.1 = r'.1) (PcsProgram.lift (sumcheck claim count modes))
      (PcsProgram.lift (sumcheck claim' count modes))
  | [], claim, claim' => by
    simp only [sumcheck]
    exact (rfl : ([] : List E) = [])
  | mode :: modes, claim, claim' => by
    simp only [sumcheck, Calls.lift_bind]
    refine Skel.bind (R := fun _ _ ↦ True) (fun message message' _ ↦ ?_) _ _
      (skel_sumcheckRoundPoly count claim claim' mode)
    refine Skel.bind_same _ fun challenge ↦ ?_
    refine Skel.bind (R := fun r r' ↦ r.1 = r'.1) (fun r r' hr ↦ ?_) _ _
      (skel_sumcheck count modes _ _)
    obtain ⟨point, final⟩ := r
    obtain ⟨point', final'⟩ := r'
    exact congrArg (challenge :: ·) hr

/-- Two checks have one shape. -/
theorem skel_require (c c' : Prop) [Decidable c] [Decidable c'] :
    Skel (fun _ _ ↦ True) (PcsProgram.lift (VerifierProgram.require c))
      (PcsProgram.lift (VerifierProgram.require c')) := by
  unfold VerifierProgram.require
  split_ifs <;> trivial

/-- The rounds' program of a level has one shape and returns the same fold challenges, whatever
the claim of its state. -/
theorem skel_sumcheckRounds (level : Level) (stateOf stateOf' : E → WhirState)
    (h : ∀ epsilon, StateRel (stateOf epsilon) (stateOf' epsilon)) :
    Skel (fun r r' ↦ r.1 = r'.1 ∧ StateRel r.2 r'.2) (LeanPcs.sumcheckRounds level stateOf)
      (LeanPcs.sumcheckRounds level stateOf') := by
  simp only [LeanPcs.sumcheckRounds]
  refine Skel.bind_same _ fun maskSum ↦ Skel.bind_same _ fun epsilon ↦ ?_
  refine Skel.bind (R := fun r r' ↦ r.1 = r'.1) (fun r r' hr ↦ ?_) _ _ (skel_sumcheck 3 _ _ _)
  obtain ⟨h1, h2, h3, h4⟩ := h epsilon
  obtain ⟨alphas, claim⟩ := r
  obtain ⟨alphas', claim'⟩ := r'
  obtain rfl : alphas = alphas' := hr
  refine ⟨rfl, ?_⟩
  simp only [StateRel, h1, h2, h3, h4, and_self]

/-- A code switch's program has one shape and returns the same pad weights, whatever the claim of
its state. -/
theorem skel_codeSwitch (index : ℕ) (level next : Level) (eqs : List E) (s s' : WhirState)
    (h : StateRel s s') :
    Skel (fun r r' ↦ StateRel r.1 r'.1 ∧ r.2 = r'.2) (LeanPcs.codeSwitch index level next eqs s)
      (LeanPcs.codeSwitch index level next eqs s') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [LeanPcs.codeSwitch]
  refine Skel.bind_same _ fun _ ↦ Skel.bind_same _ fun oodPoint ↦ Skel.bind_same _ fun betas ↦
    Skel.bind_same _ fun oodValue ↦ Skel.bind_same _ fun _ ↦ Skel.bind_same _ fun queries ↦
    Skel.bind_same _ fun lam ↦ Skel.bind_same _ fun leaves ↦ ?_
  refine ⟨?_, rfl⟩
  simp only [StateRel, h1, h2, h3, and_self]

/-- The base case's program has one shape, whatever its state. -/
theorem skel_baseCase (index : ℕ) (level : Level) (eqs : List E) (s s' : WhirState) :
    Skel (fun _ _ ↦ True) (LeanPcs.baseCase index level eqs s)
      (LeanPcs.baseCase index level eqs s') := by
  simp only [LeanPcs.baseCase]
  refine Skel.bind_same _ fun muStar ↦ Skel.bind_same _ fun gammaStar ↦
    Skel.bind_same _ fun answer ↦ Skel.bind_same _ fun _ ↦ Skel.bind_same _ fun queries ↦ ?_
  refine Skel.bind (R := fun r r' ↦ r.1 = r'.1) (fun r r' hr ↦ ?_) _ _ (skel_sumcheck 3 _ _ _)
  refine Skel.bind (R := fun _ _ ↦ True) (fun _ _ _ ↦ ?_) _ _ (skel_require _ _)
  exact Skel.bind_same _ fun _ ↦ trivial

/-- **The levels' program has one shape**, whatever the claims of its states. -/
theorem skel_whirLevels : ∀ (levels : List Level) (index : ℕ) (stateOf stateOf' : E → WhirState),
    (∀ epsilon, StateRel (stateOf epsilon) (stateOf' epsilon)) →
    Skel (fun _ _ ↦ True) (LeanPcs.whirLevels index levels stateOf)
      (LeanPcs.whirLevels index levels stateOf')
  | [], _, _, _, _ => trivial
  | level :: rest, index, stateOf, stateOf', h => by
    simp only [LeanPcs.whirLevels]
    refine Skel.bind (fun r r' hr ↦ ?_) _ _ (skel_sumcheckRounds level stateOf stateOf' h)
    obtain ⟨eqs, s⟩ := r
    obtain ⟨eqs', s'⟩ := r'
    obtain ⟨rfl, hs⟩ := hr
    cases rest with
    | nil => exact Skel.bind (fun _ _ _ ↦ trivial) _ _ (skel_baseCase index level eqs s s')
    | cons next tail =>
      refine Skel.bind (fun r r' hr ↦ ?_) _ _ (skel_codeSwitch index level next eqs s s' hs)
      obtain ⟨s₂, betas⟩ := r
      obtain ⟨s₂', betas'⟩ := r'
      obtain ⟨hs₂, rfl⟩ := hr
      exact Skel.bind (fun _ _ _ ↦ trivial) _ _
        (skel_whirLevels (next :: tail) (index + 1) _ _ fun _ ↦ hs₂)

/-- **The verifier's program has one shape**, whatever the claimed values at the same points. -/
theorem skel_verifyWhir (levels : List Level) (claims claims' : List (List E × E))
    (h : claims.map Prod.fst = claims'.map Prod.fst) :
    Skel (fun _ _ ↦ True) (verifyWhir levels claims) (verifyWhir levels claims') := by
  have hlen : claims.length = claims'.length := by simpa using congrArg List.length h
  have hglued : ∀ (scalars : List E) (cl : List (List E × E)),
      List.zipWith (fun scalar (x : List E × E) ↦
        (⟨scalar, 0, eqEval x.1⟩ : GluedClaim)) scalars cl =
      List.zipWith (fun scalar point ↦ (⟨scalar, 0, eqEval point⟩ : GluedClaim)) scalars
        (cl.map Prod.fst) := fun scalars cl ↦ by rw [List.zipWith_map_right]
  refine skel_whirLevels levels 0 _ _ fun epsilon ↦ ⟨rfl, ?_, rfl, rfl⟩
  show List.zipWith _ _ claims = List.zipWith _ _ claims'
  rw [hlen]
  exact (hglued _ claims).trans ((congrArg _ h).trans (hglued _ claims').symm)

/-- A value coins can give satisfies what all their values satisfy. -/
theorem allOut_of_mem_support {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Coins α} {a : α}, a ∈ support c.toProbComp → Complete.AllOut P c → P a
  | .pure b, a, ha, h => by
    simp only [Rpm.Coins.toProbComp_pure, support_pure, Set.mem_singleton_iff] at ha
    exact ha ▸ h
  | .query n k, a, ha, h => by
    simp only [Rpm.Coins.toProbComp_query, mem_support_bind_iff] at ha
    obtain ⟨i, -, ha⟩ := ha
    exact allOut_of_mem_support ha (h i)

/-- **The honest prover's script follows the verifier's program until the program ends**, at a
valid shape, on the lanes of any words with coins the samplers can give, for any claims at points
of `n` coordinates, whether they hold of the words or not: the script follows the program of the
claims that hold at these points (`Complete.follows_verifyWhir`), which has the shape of the
program of the given claims until one of them fails (`skel_verifyWhir`). -/
theorem proveWhir_weakFollows {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) {randomness : LaneRandomness K}
    (hr : randomness ∈ support (sampleCommitRandomness shape).toProbComp)
    (claims : List (List E × E)) (hclaims : ∀ c ∈ claims, c.1.length = shape.n)
    {coins : List SwitchRandomness}
    (hc : coins ∈ support (sampleProveRandomness shape).toProbComp) :
    WeakFollows (proveWhir (first :: rest) (levelLanes first words.toArray randomness) claims coins)
      (verifyWhir (first :: rest) claims)
      [(first.logDomain, encodeFirst first (levelLanes first words.toArray randomness))] := by
  set held : List (List E × E) :=
    claims.map fun c ↦ (c.1, multilinearEval (words.toList.map ofK) c.1) with hheld
  have hfst : held.map Prod.fst = claims.map Prod.fst := by
    simp [hheld, List.map_map, Function.comp_def]
  have hF := Complete.follows_verifyWhir hvalid hl rfl words randomness
    (allOut_of_mem_support hr (Complete.allOut_commitCoins shape) _ _ hl rfl) held
    (fun c hc ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact ⟨hclaims c' hc', rfl⟩)
    coins (allOut_of_mem_support hc (Complete.allOut_proveCoins shape) _ hl)
  have hprove : proveWhir (first :: rest) (levelLanes first words.toArray randomness) held coins =
      proveWhir (first :: rest) (levelLanes first words.toArray randomness) claims coins := by
    have hlen : held.length = claims.length := by simp [hheld]
    have hker : held.map (fun c ↦ eqKernel c.1) = claims.map (fun c ↦ eqKernel c.1) := by
      simp [hheld, List.map_map, Function.comp_def]
    have hw : inputWeights first held = inputWeights first claims := by
      funext epsilon
      simp only [inputWeights, hlen, hker]
    simp only [proveWhir, hw]
  rw [hprove] at hF
  exact WeakFollows.of_follows _ _ _ _ hF (skel_verifyWhir _ held claims hfst)

end LeanPcs.Zk

end
