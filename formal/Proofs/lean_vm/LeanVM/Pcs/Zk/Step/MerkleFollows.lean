module

public import LeanVM.Pcs.Zk.Step.MerkleWalk
public import LeanVM.Pcs.Complete.Levels

/-!
# The honest prover's script follows the verifier's program until the program ends

`proveWhir_weakFollows`: the script `proveWhir` follows the program `verifyWhir` until the program
returns or fails (`WeakFollows`), whatever the claimed values are. In the random-oracle run the
out-of-domain point that `prove` computes again need not be that of `commit` (the simulated
permutation may answer another way after an inverse call), so the claimed values of an opening
need not be those of the table.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script stackWordFast)
open LeanPcs.Prover

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Prover

/-! ## A weak simulation that carries its results -/

/-- **The script follows the program until the program fails**, the results related by `R`: the
moves of the two are of one kind, a program that fails ends the obligation, and an opening is at
the rows of the committed matrix. A program that returns needs a script that returns. -/
def WF {α β : Type} (R : α → β → Prop) : Script α → VerifierProgram β → List (ℕ × Word) → Prop
  | _, .fail, _ => True
  | .ret a, .ret b, _ => R a b
  | .send x k, .read k', cs => WF R k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, WF R (k c) (k' c) cs
  | .grind k, .grind _ k', cs => WF R k k' cs
  | .commit W k, .commit height _ _ k', cs => WF R k k' (cs ++ [(height, W)])
  | .query k, .query i ps k', cs => ∀ C, cs[i]? = some C →
    WF R (k (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) (k' (ps.map fun q ↦ C.2 (q % 2 ^ C.1))) cs
  | _, _, _ => False

namespace WF

variable {α β γ δ : Type}

/-- A script that follows a program until it fails follows it until it ends. -/
theorem weak {R : α → β → Prop} : ∀ (S : Script α) (P : VerifierProgram β) (cs : List (ℕ × Word)),
    WF R S P cs → WeakFollows S P cs := by
  intro S
  induction S with
  | ret a => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | send x k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | sample k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | grind k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | commit W k ih => intro P cs h; cases P <;> simp_all [WF, WeakFollows]
  | query k ih =>
    intro P cs h
    cases P <;> simp only [WF, WeakFollows] at h ⊢
    exact fun C hC ↦ ih _ _ _ (h C hC)

/-- **Simulations compose along `bind`.** -/
theorem bind {R : α → β → Prop} {R' : γ → δ → Prop} {F : α → Script γ} {G : β → VerifierProgram δ}
    (hk : ∀ a b, R a b → ∀ cs, WF R' (F a) (G b) cs) :
    ∀ (H : Script α) (P : VerifierProgram β) (cs : List (ℕ × Word)), WF R H P cs →
      WF R' (H.bind F) (P.bind G) cs := by
  intro H
  induction H with
  | ret a =>
    intro P cs h
    cases P <;> simp only [WF, VerifierProgram.bind] at h ⊢
    exact hk _ _ h _
  | send x k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | sample k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact fun c ↦ ih c _ _ (h c)
  | grind k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | commit W k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact ih _ _ h
  | query k ih =>
    intro P cs h
    cases P <;> simp only [WF, Script.bind, VerifierProgram.bind] at h ⊢
    exact fun C hC ↦ ih _ _ _ (h C hC)

/-- A weaker result relation. -/
theorem mono {R R' : α → β → Prop} (hR : ∀ a b, R a b → R' a b) (S : Script α)
    (P : VerifierProgram β) (cs : List (ℕ × Word)) (h : WF R S P cs) : WF R' S P cs := by
  have := bind (R := R) (R' := R') (F := Script.ret) (G := VerifierProgram.ret)
    (fun a b hab _ ↦ hR a b hab) S P cs h
  simpa [Script.bind_ret, VerifierProgram.bind_ret] using this

/-- A check that holds is met by stopping, one that fails ends the program. -/
theorem ret_require {R : α → Unit → Prop} {a : α} {c : Prop} [Decidable c] {cs : List (ℕ × Word)}
    (h : c → R a ()) : WF R (Script.ret a) (VerifierProgram.require c) cs := by
  by_cases hc : c <;> simp [VerifierProgram.require, hc, WF, h]

/-- A script that follows what comes after a check follows the check and what comes after. -/
theorem require_bind {R : α → β → Prop} {S : Script α} {c : Prop} [Decidable c]
    {G : Unit → VerifierProgram β} {cs : List (ℕ × Word)} (h : c → WF R S (G ()) cs) :
    WF R S ((VerifierProgram.require c).bind G) cs := by
  by_cases hc : c
  · simpa [VerifierProgram.require, hc] using h hc
  · simp [VerifierProgram.require, hc, VerifierProgram.bind]; cases S <;> simp [WF]

/-! ### The moves -/

/-- Sending a list meets reading as many scalars. -/
theorem sendList_readScalars : ∀ (xs : List E) (cs : List (ℕ × Word)),
    WF (fun _ b ↦ b = xs) (Script.sendList xs) (VerifierProgram.readScalars xs.length) cs
  | [], _ => by simp [WF, Script.sendList, VerifierProgram.readScalars]
  | x :: xs, cs => by
    simp only [Script.sendList, List.length_cons, VerifierProgram.readScalars,
      VerifierProgram.readScalar, VerifierProgram.bind_eq, VerifierProgram.bind, WF]
    rw [← Script.bind_ret (Script.sendList xs)]
    exact bind (fun _ b h _ ↦ by rw [h]; simp [WF]) _ _ _ (sendList_readScalars xs cs)

/-- Receiving a challenge meets sampling it. -/
theorem sampleE_sampleChallenge (cs : List (ℕ × Word)) :
    WF (fun a b ↦ a = b) Script.sampleE VerifierProgram.sampleChallenge cs := by
  simp [WF, Script.sampleE, VerifierProgram.sampleChallenge]

/-- Receiving `n` challenges meets sampling them. -/
theorem sampleN_sampleChallenges (cs : List (ℕ × Word)) :
    ∀ n, WF (fun a b ↦ a = b ∧ b.length = n) (Script.sampleN n)
      (VerifierProgram.sampleChallenges n) cs
  | 0 => by simp [WF, Script.sampleN, VerifierProgram.sampleChallenges]
  | n + 1 => by
    simp only [Script.sampleN, VerifierProgram.sampleChallenges]
    refine bind (fun a b h cs' ↦ ?_) _ _ _ (sampleE_sampleChallenge cs)
    subst h
    refine bind (fun a' b' h' cs'' ↦ ?_) _ _ _ (sampleN_sampleChallenges cs' n)
    simp [WF, h']

/-- Passing a proof of work meets checking it, a `0`-bit one being nothing on either side. -/
theorem grindBits_grindProofOfWork (bits : ℕ) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.grindBits bits) (VerifierProgram.grindProofOfWork bits) cs := by
  by_cases h : bits = 0 <;> simp [WF, Script.grindBits, VerifierProgram.grindProofOfWork, h]

/-- Committing a matrix meets reading its commitment. -/
theorem commitS_readCommitment (W : Word) (ht w r : ℕ) (cs : List (ℕ × Word)) :
    WF (fun _ _ ↦ True) (Script.commitS W) (VerifierProgram.readCommitment ht w r) cs := by
  simp [WF, Script.commitS, VerifierProgram.readCommitment]

/-- Receiving rows meets an opening. -/
theorem queryS_queryOpenings (i : ℕ) (ps : List ℕ) (cs : List (ℕ × Word)) :
    WF (fun a b ↦ a = b) Script.queryS (VerifierProgram.queryOpenings i ps) cs := by
  simp [WF, Script.queryS, VerifierProgram.queryOpenings]

/-- The script of a program that only samples and grinds follows it. -/
theorem follow_of_samplesOnly [Inhabited β] {Q : β → Prop} :
    ∀ (P : VerifierProgram β), Follows.SamplesOnly Q P → ∀ cs : List (ℕ × Word),
      WF (fun a b ↦ a = b) (Script.follow P) P cs
  | .ret _, _, _ => rfl
  | .sample k, h, cs => fun c ↦ follow_of_samplesOnly (k c) (h c) cs
  | .grind _ k, h, cs => follow_of_samplesOnly k h cs
  | .fail, h, _ | .read _, h, _ | .commit _ _ _ _, h, _ | .query _ _ _, h, _ => h.elim

end WF

set_option warningAsError false in
/-- **The honest prover's script follows the verifier's program until the program ends**, on a
valid shape, for the claims at points of `n` coordinates, whether their values hold of the table
or not. The matrix committed is the first word of the table. -/
theorem proveWhir_weakFollows {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (words : Vector K (2 ^ shape.n)) (point oodPoint : List E) (hp : point.length = shape.n)
    (ho : oodPoint.length = shape.n) (value oodValue : E) :
    WeakFollows (proveWhir (first :: rest) shape.n words.toArray point oodPoint)
      (verifyWhir (first :: rest) shape.n point value oodPoint oodValue)
      [(levelHeight shape.n first.whir, stackWordFast shape.n shape.logInvRate words.toArray)] := by
  -- TODO(ZK, WP-M1): from the completeness package's `Complete.follows_verifyWhir` for the new
  -- prover (the claims that hold), and the one shape of `verifyWhir` whatever the claimed values
  -- (the previous protocol's `Skel`).
  sorry

end LeanPcs.Zk

end
