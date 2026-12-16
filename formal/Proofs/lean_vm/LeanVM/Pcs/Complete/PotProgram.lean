module

public import Spec.Schemes.LeanPcsVerifier

/-!
# Two facts about the verifier's program

Facts about `verifyWhir levels claims` that need no run:

* `grinds_verifyWhir`: every proof of work of the program asks for `Whir.queryGrindingBits` bits
  (`Grinds`);
* `draws_verifyWhir`: on levels whose all but the last have a pad, every list the program returns
  is nonempty and each of its entries is a challenge the program sampled (`Draws`): a run that
  only continues with challenges in `T` returns lists of entries in `T`.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

variable {A B : Type}

/-! ## The proofs of work of a program -/

/-- **Every proof of work of the stock program asks for `b` bits.** -/
def VGrinds (b : Nat) : VerifierProgram A → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, VGrinds b (k x)
  | .sample k => ∀ c, VGrinds b (k c)
  | .grind bits k => bits = b ∧ VGrinds b k
  | .commit _ _ _ k => VGrinds b k
  | .query _ _ k => ∀ l, VGrinds b (k l)

/-- **Every proof of work of the program asks for `b` bits.** -/
def Grinds (b : Nat) : PcsProgram A → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, Grinds b (k x)
  | .sample k => ∀ c, Grinds b (k c)
  | .grind bits k => bits = b ∧ Grinds b k
  | .commit _ _ _ k => Grinds b k
  | .query _ _ _ k => ∀ l, Grinds b (k l)

theorem VGrinds.bind {b : Nat} {P : VerifierProgram A} {f : A → VerifierProgram B}
    (hP : VGrinds b P) (hf : ∀ a, VGrinds b (f a)) : VGrinds b (P >>= f) := by
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind bits k ih => exact ⟨hP.1, ih hP.2⟩
  | commit h w r k ih => exact ih hP
  | query i ps k ih => exact fun l ↦ ih l (hP l)

theorem Grinds.bind {b : Nat} {P : PcsProgram A} {f : A → PcsProgram B}
    (hP : Grinds b P) (hf : ∀ a, Grinds b (f a)) : Grinds b (P >>= f) := by
  induction P with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x ↦ ih x (hP x)
  | grind bits k ih => exact ⟨hP.1, ih hP.2⟩
  | commit h w r k ih => exact ih hP
  | query i ps c k ih => exact fun l ↦ ih l (hP l)

theorem Grinds.lift {b : Nat} {P : VerifierProgram A} (h : VGrinds b P) :
    Grinds b (PcsProgram.lift P) := by
  induction P with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind bits k ih => exact ⟨h.1, ih h.2⟩
  | commit h' w r k ih => exact ih h
  | query i ps k ih => exact fun l ↦ ih l (h l)

theorem vGrinds_pure (b : Nat) (a : A) : VGrinds b (pure a : VerifierProgram A) := trivial

theorem vGrinds_readScalar (b : Nat) : VGrinds b VerifierProgram.readScalar := fun _ ↦ trivial

theorem vGrinds_sampleChallenge (b : Nat) : VGrinds b VerifierProgram.sampleChallenge :=
  fun _ ↦ trivial

theorem vGrinds_readScalars (b : Nat) : ∀ n, VGrinds b (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 =>
    (vGrinds_readScalar b).bind fun _ ↦ (vGrinds_readScalars b n).bind fun _ ↦ trivial

theorem vGrinds_sampleChallenges (b : Nat) : ∀ n, VGrinds b (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 =>
    (vGrinds_sampleChallenge b).bind fun _ ↦ (vGrinds_sampleChallenges b n).bind fun _ ↦ trivial

theorem vGrinds_grindProofOfWork {bits : Nat} (h : bits ≠ 0) :
    VGrinds bits (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact absurd ‹_› h
  · exact ⟨rfl, trivial⟩

theorem vGrinds_readCommitment (b h w r : Nat) :
    VGrinds b (VerifierProgram.readCommitment h w r) := trivial

theorem vGrinds_queryOpenings (b i : Nat) (ps : List Nat) :
    VGrinds b (VerifierProgram.queryOpenings i ps) := fun _ ↦ trivial

theorem vGrinds_require (b : Nat) (c : Prop) [Decidable c] : VGrinds b (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem vGrinds_sumcheckRoundPoly (b count : Nat) (claim : E) :
    ∀ eq, VGrinds b (sumcheckRoundPoly count claim eq)
  | none =>
    (vGrinds_readScalar b).bind fun _ ↦ (vGrinds_readScalars b _).bind fun _ ↦ trivial
  | some _ => (vGrinds_readScalars b _).bind fun _ ↦ trivial

theorem vGrinds_sumcheck (b count : Nat) :
    ∀ (eqs : List (Option E)) (claim : E), VGrinds b (sumcheck claim count eqs)
  | [], _ => trivial
  | _ :: eqs, claim =>
    (vGrinds_sumcheckRoundPoly b count claim _).bind fun _ ↦
      (vGrinds_sampleChallenge b).bind fun _ ↦
        (vGrinds_sumcheck b count eqs _).bind fun _ ↦ trivial

theorem vGrinds_sampleQueriesAux (b depth : Nat) :
    ∀ fuel remaining, VGrinds b (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    split
    · trivial
    · exact (vGrinds_sampleChallenge b).bind fun _ ↦
        (vGrinds_sampleQueriesAux b depth fuel _).bind fun _ ↦ trivial

theorem grinds_sampleQueries (b depth count : Nat) :
    VGrinds b (sampleQueries depth count) := vGrinds_sampleQueriesAux b depth count count

theorem grinds_sumcheckRounds (level : Level) (stateOf : E → WhirState) :
    Grinds Whir.queryGrindingBits (sumcheckRounds level stateOf) := by
  unfold sumcheckRounds
  refine Grinds.bind (Grinds.lift (vGrinds_readScalar _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sampleChallenge _)) fun _ ↦ ?_
  dsimp only
  refine Grinds.bind (Grinds.lift (vGrinds_sumcheck _ _ _ _)) fun _ ↦ ?_
  trivial

theorem grinds_codeSwitch (index : Nat) (level next : Level) (eqs : List E) (s : WhirState) :
    Grinds Whir.queryGrindingBits (codeSwitch index level next eqs s) := by
  unfold codeSwitch
  refine Grinds.bind (Grinds.lift (vGrinds_readCommitment _ _ _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sampleChallenges _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sampleChallenges _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_readScalar _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_grindProofOfWork (by decide))) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (grinds_sampleQueries _ _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sampleChallenge _)) fun _ ↦ ?_
  dsimp only
  refine Grinds.bind (Grinds.lift (vGrinds_queryOpenings _ _ _)) fun _ ↦ ?_
  trivial

theorem grinds_baseCase (index : Nat) (level : Level) (eqs : List E) (s : WhirState) :
    Grinds Whir.queryGrindingBits (baseCase index level eqs s) := by
  unfold baseCase
  refine Grinds.bind (Grinds.lift (vGrinds_readScalar _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sampleChallenge _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_readScalars _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_grindProofOfWork (by decide))) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (grinds_sampleQueries _ _ _)) fun _ ↦ ?_
  refine Grinds.bind (Grinds.lift (vGrinds_sumcheck _ _ _ _)) fun _ ↦ ?_
  dsimp only
  refine Grinds.bind (Grinds.lift (vGrinds_require _ _)) fun _ ↦ ?_
  refine Grinds.bind (fun _ ↦ trivial) fun _ ↦ ?_
  trivial

theorem grinds_whirLevels :
    ∀ (levels : List Level) (index : Nat) (stateOf : E → WhirState),
      Grinds Whir.queryGrindingBits (whirLevels index levels stateOf)
  | [], index, stateOf => by simp only [whirLevels]; trivial
  | level :: rest, index, stateOf => by
    simp only [whirLevels]
    refine Grinds.bind (grinds_sumcheckRounds level stateOf) fun ⟨eqs, s⟩ ↦ ?_
    cases rest with
    | nil =>
      exact Grinds.bind (grinds_baseCase index level eqs s) fun _ ↦ trivial
    | cons next tail =>
      refine Grinds.bind (grinds_codeSwitch index level next eqs s) fun ⟨s', betas⟩ ↦ ?_
      exact Grinds.bind (grinds_whirLevels (next :: tail) (index + 1) _) fun _ ↦ trivial

/-- **Every proof of work of the verifier's program asks for `Whir.queryGrindingBits` bits.** -/
theorem grinds_verifyWhir (levels : List Level) (claims : List (List E × E)) :
    Grinds Whir.queryGrindingBits (verifyWhir levels claims) :=
  grinds_whirLevels levels 0 _

/-! ## The challenges of a program -/

/-- **The returns of a program meet `Q` if it only continues with challenges in `T`**: along every
path whose samples are in `T`, the returned value meets `Q`. -/
def Draws (T : E → Prop) (Q : A → Prop) : PcsProgram A → Prop
  | .ret a => Q a
  | .fail => True
  | .read k => ∀ x, Draws T Q (k x)
  | .sample k => ∀ c, T c → Draws T Q (k c)
  | .grind _ k => Draws T Q k
  | .commit _ _ _ k => Draws T Q k
  | .query _ _ _ k => ∀ l, Draws T Q (k l)

variable {T : E → Prop}

theorem Draws.mono {Q Q' : A → Prop} (hQ : ∀ a, Q a → Q' a) {P : PcsProgram A}
    (h : Draws T Q P) : Draws T Q' P := by
  induction P with
  | ret a => exact hQ a h
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x hx ↦ ih x (h x hx)
  | grind bits k ih => exact ih h
  | commit h' w r k ih => exact ih h
  | query i ps c k ih => exact fun l ↦ ih l (h l)

theorem Draws.trivial' {P : PcsProgram A} : Draws T (fun _ ↦ True) P := by
  induction P with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x
  | sample k ih => exact fun x _ ↦ ih x
  | grind bits k ih => exact ih
  | commit h' w r k ih => exact ih
  | query i ps c k ih => exact fun l ↦ ih l

theorem Draws.bind {Q₁ : A → Prop} {Q₂ : B → Prop} {P : PcsProgram A} {f : A → PcsProgram B}
    (hP : Draws T Q₁ P) (hf : ∀ a, Q₁ a → Draws T Q₂ (f a)) : Draws T Q₂ (P >>= f) := by
  induction P with
  | ret a => exact hf a hP
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x hx ↦ ih x (hP x hx)
  | grind bits k ih => exact ih hP
  | commit h' w r k ih => exact ih hP
  | query i ps c k ih => exact fun l ↦ ih l (hP l)

/-- A layer whose return is unconstrained. -/
theorem Draws.bind_univ {Q : B → Prop} {P : PcsProgram A} {f : A → PcsProgram B}
    (hf : ∀ a, Draws T Q (f a)) : Draws T Q (P >>= f) :=
  Draws.bind Draws.trivial' fun a _ ↦ hf a

theorem Draws.lift_bind {Q₁ : A → Prop} {Q₂ : B → Prop} {P : VerifierProgram A}
    {f : A → VerifierProgram B} (hP : Draws T Q₁ (PcsProgram.lift P))
    (hf : ∀ a, Q₁ a → Draws T Q₂ (PcsProgram.lift (f a))) :
    Draws T Q₂ (PcsProgram.lift (P >>= f)) := by
  induction P with
  | ret a => exact hf a hP
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hP x)
  | sample k ih => exact fun x hx ↦ ih x (hP x hx)
  | grind bits k ih => exact ih hP
  | commit h' w r k ih => exact ih hP
  | query i ps k ih => exact fun l ↦ ih l (hP l)

/-- **The challenges a sampling returns are the ones it sampled.** -/
theorem draws_sampleChallenges (T : E → Prop) : ∀ n : Nat,
    Draws T (fun xs : List E ↦ xs.length = n ∧ ∀ x ∈ xs, T x)
      (PcsProgram.lift (VerifierProgram.sampleChallenges n))
  | 0 => by simp [VerifierProgram.sampleChallenges, PcsProgram.lift, Draws]
  | n + 1 => by
    unfold VerifierProgram.sampleChallenges
    refine Draws.lift_bind (Q₁ := T) (fun c hc ↦ hc) fun c hc ↦ ?_
    refine Draws.lift_bind (draws_sampleChallenges T n) fun xs hxs ↦ ?_
    refine ⟨by simp [hxs.1], ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hc
    · exact hxs.2 x hx

/-- **A code switch returns the `β` it sampled**: a nonempty list of challenges, if the level has a
pad. -/
theorem draws_codeSwitch (T : E → Prop) (index : Nat) (level next : Level) (eqs : List E)
    (s : WhirState) (hpad : 1 ≤ level.padLen) :
    Draws T (fun a : WhirState × List E ↦ a.2 ≠ [] ∧ ∀ x ∈ a.2, T x)
      (codeSwitch index level next eqs s) := by
  unfold codeSwitch
  refine Draws.bind_univ fun _ ↦ ?_
  refine Draws.bind_univ fun _ ↦ ?_
  refine Draws.bind (draws_sampleChallenges T level.padLen) fun betas ⟨hlen, hT⟩ ↦ ?_
  refine Draws.bind_univ fun _ ↦ ?_
  refine Draws.bind_univ fun _ ↦ ?_
  refine Draws.bind_univ fun _ ↦ ?_
  refine Draws.bind_univ fun _ ↦ ?_
  dsimp only
  refine Draws.bind_univ fun _ ↦ ?_
  exact ⟨by rintro rfl; simp at hlen; omega, hT⟩

/-- **A run of the levels returns the `β` it sampled.** -/
theorem draws_whirLevels (T : E → Prop) :
    ∀ (levels : List Level) (index : Nat) (stateOf : E → WhirState),
      (∀ level ∈ levels.dropLast, 1 ≤ level.padLen) →
      Draws T (fun a : List (List E) ↦ ∀ b ∈ a, b ≠ [] ∧ ∀ x ∈ b, T x)
        (whirLevels index levels stateOf)
  | [], index, stateOf, _ => by simp only [whirLevels]; trivial
  | level :: rest, index, stateOf, hpad => by
    simp only [whirLevels]
    refine Draws.bind_univ fun ⟨eqs, s⟩ ↦ ?_
    cases rest with
    | nil =>
      refine Draws.bind_univ fun _ ↦ ?_
      exact fun b hb ↦ (List.not_mem_nil hb).elim
    | cons next tail =>
      have hl : 1 ≤ level.padLen := hpad level (by simp [List.dropLast_cons_cons])
      refine Draws.bind (draws_codeSwitch T index level next eqs s hl) fun ⟨s', betas⟩ hb ↦ ?_
      refine Draws.bind (draws_whirLevels T (next :: tail) (index + 1) _ fun l hl' ↦
        hpad l (by simp [List.dropLast_cons_cons, hl'])) fun r hr ↦ ?_
      intro b hb'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · exact hb
      · exact hr b hb'

/-- **The `β` of the verifier's program are challenges it sampled**, on levels whose all but the
last have a pad. -/
theorem draws_verifyWhir (T : E → Prop) (levels : List Level) (claims : List (List E × E))
    (hpad : ∀ level ∈ levels.dropLast, 1 ≤ level.padLen) :
    Draws T (fun a : List (List E) ↦ ∀ b ∈ a, b ≠ [] ∧ ∀ x ∈ b, T x)
      (verifyWhir levels claims) :=
  draws_whirLevels T levels 0 _ hpad

end LeanPcs.Complete

end
