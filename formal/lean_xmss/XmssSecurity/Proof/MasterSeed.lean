module

public import Common.PermutationProgramming
public import Common.KeccakSingleBlock
public import LeanXmss.Naturality
import XmssSecurity.Proof.HonestWork

/-!
# The master seed in the leanXMSS permutation game

The first key-derivation call absorbs one block. Its entire permutation answer may be sampled
independently and installed by exchanging two permutation outputs. The public key and every
signature can then use the same supplied scheme seed.
-/

public section
namespace LeanXmss.MasterSeed
open HashSig HashSig.OverPermutation
open Rpm Rpm.SufCma Rpm.PermutationCompletion Rpm.PermutationProgramming
open LeanVM.Semantics (KeccakState)
open KeyGenerationAndSigning RandomPermutationModel

abbrev Adversary := SufCma.Adversary PublicKey SigningRequest (Option Signature) Forgery
abbrev Perm := Equiv.Perm KeccakState

@[expose] def masterState (sk : SecretKey) : KeccakState := blockState (seedTag ++ sk.bytes.toList)

/-- The actual master derivation reads the 256-bit projection of the programmed answer. -/
theorem master_read (p : Perm) (sk : SecretKey) :
    (schemeSeedOf queryPermutation sk).interp (withPermutation p) =
      pure (stateOutput (p (masterState sk))) := by
  rw [schemeSeedOf, keccakHash_of_lt _ _ (by simp [seedTag])]
  rfl

private theorem interpSeq {α β : Type} (p : Perm) (c : Comp α) (k : α → Comp β) :
    (c >>= k).interp (withPermutation p) = c.interp (withPermutation p) >>= fun a ↦
      (k a).interp (withPermutation p) :=
  Free.interp_bind _ _ _

private def seededKeys (seed : HashOutput) : Comp PublicKey := do
  let parameter ← publicParameterOf queryPermutation seed
  let root ← treeNode queryPermutation parameter seed logLifetime 0
  return PublicKeyFields.toPublicKey ⟨root, parameter⟩

private def seededSign (seed : HashOutput) (r : SigningRequest) : Comp (Option Signature) := do
  let parameter ← publicParameterOf queryPermutation seed
  Option.map SignatureFields.toSignature <$>
    signWithSchemeSeed queryPermutation seed parameter r.leafIndex r.message

private def handler (reply : SigningRequest → Comp (Option Signature)) :
    (q : AdversaryQuery SigningRequest) →
      StateT (SigningLog SigningRequest (Option Signature)) Comp (q.Answer (Option Signature))
  | .inl q => StateT.lift (Free.ask q)
  | .inr r => fun log ↦ (fun v ↦ (v, log ++ [(r, v)])) <$> reply r

/-- Run the remaining game with explicit key generation and signing computations. Verification
and the transcript condition are those of the public scheme. -/
def play (keys : Comp PublicKey) (reply : SigningRequest → Comp (Option Signature))
    (a : Adversary) : Comp Bool := do
  let pk ← keys
  let (f, transcript) ← ((a pk).interp (handler reply)).run []
  let ok ← sufCmaScheme.verify pk f
  pure (sufCmaScheme.winningCondition transcript f && ok)

/-- The public verifier and transcript condition with supplied key generation and signing. -/
@[expose] def schemeOf (keys : Comp PublicKey) (reply : SigningRequest → Comp (Option Signature)) :
    Scheme Unit PublicKey Unit SigningRequest (Option Signature) Forgery where
  sampleSeed := pure ()
  generateKeys _ := (·, ()) <$> keys
  sign _ := reply
  verify := sufCmaScheme.verify
  winningCondition := sufCmaScheme.winningCondition

/-- Running the supplied algorithms in the signature game preserves every oracle call and reply. -/
theorem play_eq_forgeryGame (keys : Comp PublicKey) (reply : SigningRequest → Comp (Option Signature))
    (a : Adversary) : play keys reply a = forgeryGame (schemeOf keys reply) a := by
  have seed : (schemeOf keys reply).sampleSeed.toComp = pure () := rfl
  have ans : answerAdversary (schemeOf keys reply) () = handler reply := by
    funext i; cases i <;> rfl
  simp only [play, forgeryGame, seed, pure_bind,
    show (schemeOf keys reply).generateKeys () = (·, ()) <$> keys from rfl, bind_map_left, ans]
  rfl

/-- All honest accesses to the master seed are factored out of this program. -/
def seededGame (seed : HashOutput) (a : Adversary) : Comp Bool :=
  play (seededKeys seed) (seededSign seed) a

private theorem interaction_cost {α : Type} (c : Free (AdversaryQuery SigningRequest)
    (AdversaryQuery.Answer (Option Signature)) α) (reply : SigningRequest → Comp (Option Signature))
    (S : Nat) (hs : ∀ r, (reply r).QueryCostAtMost permutationCallCost S)
    (q R : Nat) (hd : c.QueryCostAtMost adversaryPermutationCost q)
    (hr : c.QueryCostAtMost signingRequestCost R) (log : SigningLog SigningRequest (Option Signature)) :
    ((c.interp (handler reply)).run log).QueryCostAtMost permutationCallCost (q + R*S) := by
  induction c generalizing q R log with
  | pure => trivial
  | query u k ih =>
    rw [Free.interp_query, StateT.run_bind]
    cases u with
    | inl u =>
      have cost := hd.1
      change permutationCallCost u ≤ q at cost
      have step : ((handler reply (.inl u)).run log).QueryCostAtMost permutationCallCost
          (permutationCallCost u) := (Free.QueryCostAtMost.ask u).map _
      refine (step.bind (b := q - permutationCallCost u + R*S) ?_).mono (by omega)
      intro v
      exact ih v.1 (q-permutationCallCost u) R (hd.2 v.1) (hr.2 v.1) v.2
    | inr r =>
      cases R with
      | zero => cases hr.1
      | succ R =>
        have step : ((handler reply (.inr r)).run log).QueryCostAtMost permutationCallCost S :=
          (hs r).map _
        refine (step.bind (b := q+R*S) ?_).mono (by rw [Nat.succ_mul]; omega)
        intro v
        exact ih v.1 q R (hd.2 v.1) (hr.2 v.1) v.2

section
attribute [local irreducible] treeNode signWithSchemeSeed publicParameterOf Verification.verify

/-- Combine independent structural bounds on public calls and signing requests with
the costs of the supplied honest computations. -/
theorem play_cost (keys : Comp PublicKey) (reply : SigningRequest → Comp (Option Signature))
    (a : Adversary) (q R K S : Nat)
    (hk : keys.QueryCostAtMost permutationCallCost K) (hs : ∀ r, (reply r).QueryCostAtMost permutationCallCost S)
    (hd : ∀ pk, (a pk).QueryCostAtMost adversaryPermutationCost q)
    (hr : ∀ pk, (a pk).QueryCostAtMost signingRequestCost R) :
    (play keys reply a).QueryCostAtMost permutationCallCost (K + (q + R*S + 120)) := by
  apply hk.bind
  intro pk
  apply (interaction_cost (a pk) reply S hs q R (hd pk) (hr pk) []).bind
  intro v
  exact (HonestWork.verify pk v.1).map _

/-- Total primitive work under separate caps on direct calls and signing requests. -/
theorem seededGame_cost (s : HashOutput) (a : Adversary) (q R : Nat)
    (direct : ∀ pk, (a pk).QueryCostAtMost adversaryPermutationCost q)
    (requests : ∀ pk, (a pk).QueryCostAtMost signingRequestCost R) :
    (seededGame s a).QueryCostAtMost permutationCallCost
      (307*2^32 + (q + R*(308*2^32) + 120)) := by
  have keys : (seededKeys s).QueryCostAtMost permutationCallCost (307*2^32) :=
    (HonestWork.parameter s).bind (b := 307*2^32-1) fun p ↦ (HonestWork.tree p s logLifetime 0).map _
  have sign (r : SigningRequest) : (seededSign s r).QueryCostAtMost permutationCallCost (308*2^32) :=
    (HonestWork.parameter s).bind (b := 308*2^32-1) fun p ↦ (HonestWork.sign p s r).map _
  exact play_cost _ _ _ q R _ _ keys sign direct requests

end

private def actual (sk : SecretKey) (a : Adversary) : Comp Bool :=
  play (keygen queryPermutation sk) (fun r ↦ sign queryPermutation sk r.leafIndex r.message) a

private theorem game_eq (a : Adversary) :
    forgeryGame sufCmaScheme a = sampleSecretKey.toComp >>= fun sk ↦ actual sk a := by
  have he (sk : SecretKey) : answerAdversary sufCmaScheme sk =
      handler (fun r ↦ sign queryPermutation sk r.leafIndex r.message) := by
    funext q
    cases q <;> rfl
  simp only [forgeryGame, actual, play, he]
  simp only [sufCmaScheme, bind_map_left]

private theorem interp_answer {Q : Type} {A : Q → Type} {σ α : Type}
    (p : Perm) (a b : (q : Q) → StateT σ Comp (A q))
    (h : ∀ q s, ((a q).run s).interp (withPermutation p) = ((b q).run s).interp (withPermutation p))
    (c : Free Q A α) (s : σ) :
    ((c.interp a).run s).interp (withPermutation p) =
      ((c.interp b).run s).interp (withPermutation p) := by
  induction c generalizing s with
  | pure => rfl
  | query q k ih =>
    simp only [Free.interp_query, StateT.run_bind, interpSeq, h]
    exact bind_congr fun z ↦ ih z.1 z.2

/-- Interpreted key and signing computations determine the interpreted forgery game. -/
theorem play_congr (p : Perm) (k k' : Comp PublicKey)
    (s s' : SigningRequest → Comp (Option Signature)) (a : Adversary)
    (hk : k.interp (withPermutation p) = k'.interp (withPermutation p))
    (hs : ∀ r, (s r).interp (withPermutation p) = (s' r).interp (withPermutation p)) :
    (play k s a).interp (withPermutation p) = (play k' s' a).interp (withPermutation p) := by
  unfold play
  simp only [interpSeq, hk]
  apply bind_congr
  intro pk
  refine congrArg (fun c : Coins _ ↦ c >>= _) (interp_answer p _ _ ?_ (a pk) [])
  intro q log
  cases q with
  | inl => rfl
  | inr r => simp only [handler, StateT.run, map_eq_bind_pure_comp, interpSeq, hs]

/-- Replace the two honest algorithms after fixing the permutation. The adversary and final
verification continue to use that same permutation. -/
theorem seededGame_congr (p : Perm) (seed : HashOutput) (a : Adversary)
    (keys : Comp PublicKey) (reply : SigningRequest → Comp (Option Signature))
    (hk : (do
      let parameter ← publicParameterOf queryPermutation seed
      let root ← treeNode queryPermutation parameter seed logLifetime 0
      pure (PublicKeyFields.toPublicKey ⟨root, parameter⟩) : Comp PublicKey).interp (withPermutation p) =
      keys.interp (withPermutation p))
    (hs : ∀ r : SigningRequest, (do
      let parameter ← publicParameterOf queryPermutation seed
      Option.map SignatureFields.toSignature <$>
        signWithSchemeSeed queryPermutation seed parameter r.leafIndex r.message).interp (withPermutation p) =
      (reply r).interp (withPermutation p)) :
    (seededGame seed a).interp (withPermutation p) = (play keys reply a).interp (withPermutation p) :=
  play_congr p _ _ _ _ a hk hs

private theorem actual_seeded (p : Perm) (sk : SecretKey) (a : Adversary) :
    ((actual sk a).interp (withPermutation p)) =
      (seededGame (stateOutput (p (masterState sk))) a).interp (withPermutation p) := by
  have hk : keygen queryPermutation sk = schemeSeedOf queryPermutation sk >>= seededKeys := by
    simp only [keygen, keygenFields, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_apply]
    rfl
  have hs (r : SigningRequest) : sign queryPermutation sk r.leafIndex r.message =
      schemeSeedOf queryPermutation sk >>= fun seed ↦ seededSign seed r := by
    simp only [sign, signFields, seededSign, map_eq_bind_pure_comp, bind_assoc]
  apply play_congr
  · rw [hk, interpSeq, master_read, pure_bind]
  · intro r
    rw [hs, interpSeq, master_read, pure_bind]

private theorem run_coins_bind {α β : Type} (d : Coins α) (k : α → Comp β) :
    run (d.toComp >>= k) = d >>= fun u ↦ run (k u) := by
  induction d with
  | pure u => rfl
  | query n c ih =>
    exact congrArg (Free.query n) (funext ih)

private theorem pr_coins_bind {α β : Type} (d : Coins α) (k : α → Coins β) (e : β → Prop) :
    Pr (d >>= k) e = expect d (fun u ↦ Pr (k u) e) := by
  induction d with
  | pure u => rfl
  | query n c ih =>
    change Pr (.query n (fun i ↦ c i >>= k)) e = _
    simp only [Pr_query, List.sum_ofFn, ih, expect, mean, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- The full byte-level SUF-CMA game. Draw the master key with its own coins and independently
draw a uniform permutation and a uniform state. The signer and key generation use the digest of
that state; the oracle installs the full state as the image of the master input. -/
theorem forgery_probability_programmed (a : Adversary) :
    Pr (run (forgeryGame sufCmaScheme a)) (· = true) =
      expect sampleSecretKey (fun sk ↦ mean (fun py : Perm × KeccakState ↦
        Pr ((seededGame (stateOutput py.2) a).interp
          (withPermutation (program py.1 (masterState sk) py.2))) (· = true))) := by
  rw [game_eq, run_coins_bind, pr_coins_bind]
  apply congrArg (expect sampleSecretKey)
  funext sk
  rw [pr_run_eq_uniform]
  change mean _ = mean _
  calc
    _ = mean (fun p : Perm ↦ Pr ((seededGame (stateOutput (p (masterState sk))) a).interp
        (withPermutation p)) (· = true)) := congrArg mean (funext fun p ↦ by rw [actual_seeded])
    _ = _ := average_program (masterState sk) (fun p y ↦
      Pr ((seededGame (stateOutput y) a).interp (withPermutation p)) (· = true))

/-- The seed supplied to the unmodified permutation is independent of the master key.
A loss in this comparison requires an affected forward or inverse observation in the unmodified
execution, including observations made by key generation, signing and verification. -/
theorem forgery_probability_le_seeded (a : Adversary) :
    Pr (run (forgeryGame sufCmaScheme a)) (· = true) ≤
      mean (fun py : Perm × KeccakState ↦
        Pr ((seededGame (stateOutput py.2) a).interp (withPermutation py.1)) (· = true)) +
      expect sampleSecretKey (fun sk ↦ mean (fun py : Perm × KeccakState ↦
        Pr (touches py.1 (masterState sk) py.2 (seededGame (stateOutput py.2) a)) (· = true))) := by
  rw [forgery_probability_programmed, ← expect_const_add]
  apply expect_mono
  intro sk
  rw [← mean_add]
  exact mean_mono fun py ↦ pr_program_le py.1 (masterState sk) py.2 (seededGame _ a) _

end LeanXmss.MasterSeed
