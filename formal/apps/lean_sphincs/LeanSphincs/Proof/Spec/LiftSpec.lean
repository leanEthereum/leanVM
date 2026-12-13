module

public import LeanSphincs.Proof.Spec.Twin
public import LeanSphincs.Proof.Spec.Eager

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` under a fixed permutation: each algorithm, its calls of `π`
answered by a permutation `σ`, returns the value of the twin (`Proof/Spec/Twin.lean`) at the two
sponges over `σ`. -/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model

/-- Keccak-256 and SHAKE256 over a fixed permutation, as functions. -/
def hashesOf (σ : Equiv.Perm KeccakState) : Hashes Id where
  keccak256 data := Keccak.digestBytes (Id.run (Keccak.keccak256With (fun x ↦ pure (σ x)) data))
  shake256 data length := (Id.run (Keccak.shake256With (fun x ↦ pure (σ x)) data length)).toList

/-- The computation `x` of the model, its calls of `π` answered by `σ`, returns the value of `y`. -/
def Lifts (σ : Equiv.Perm KeccakState) {α : Type} (x : Perm α) (y : Id α) : Prop :=
  simulateQ (permutationImpl σ) x = pure (Id.run y)

section Lifts

variable {σ : Equiv.Perm KeccakState} {α β γ : Type}

/-- A value lifts to itself. -/
theorem Lifts.of_pure (a : α) : Lifts σ (Pure.pure a) (Pure.pure a) := by
  simp only [Lifts, simulateQ_pure]
  rfl

/-- A sequence lifts when its two parts do. -/
theorem Lifts.bind {x : Perm α} {y : Id α} {f : α → Perm β} {g : α → Id β}
    (hx : Lifts σ x y) (hf : ∀ a, Lifts σ (f a) (g a)) : Lifts σ (x >>= f) (y >>= g) := by
  unfold Lifts at *
  rw [simulateQ_bind, hx, pure_bind, hf]
  rfl

/-- The image of a lifted computation by a function. -/
theorem Lifts.map {x : Perm α} {y : Id α} (hx : Lifts σ x y) (f : α → β) :
    Lifts σ (f <$> x) (f <$> y) := by
  unfold Lifts at *
  rw [simulateQ_map, hx, map_pure]
  rfl

/-- A conditional lifts when its two branches do. -/
theorem Lifts.ite {c : Prop} {_ : Decidable c} {x x' : Perm α} {y y' : Id α}
    (h : Lifts σ x y) (h' : Lifts σ x' y') :
    Lifts σ (if c then x else x') (if c then y else y') := by
  split <;> assumption

/-- `List.mapM` of a function whose every value lifts. -/
theorem Lifts.mapM {f : γ → Perm β} {g : γ → Id β} (h : ∀ a, Lifts σ (f a) (g a)) (l : List γ) :
    Lifts σ (l.mapM f) (l.mapM g) := by
  induction l with
  | nil =>
    simp only [List.mapM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.mapM_cons]
    exact (h a).bind fun _ ↦ ih.bind fun _ ↦ Lifts.of_pure _

/-- `List.foldlM` of a step whose every value lifts. -/
theorem Lifts.foldlM {f : β → γ → Perm β} {g : β → γ → Id β} (h : ∀ s a, Lifts σ (f s a) (g s a))
    (l : List γ) (s : β) : Lifts σ (l.foldlM f s) (l.foldlM g s) := by
  induction l generalizing s with
  | nil =>
    simp only [List.foldlM_nil]
    exact Lifts.of_pure _
  | cons a l ih =>
    simp only [List.foldlM_cons]
    exact (h s a).bind fun b ↦ ih b

/-! ### The sponges -/

/-- A call `π x` returns `σ x`. -/
theorem Lifts.queryPermutation (x : KeccakState) :
    Lifts σ (queryPermutation x) (Pure.pure (σ x)) := by
  simp only [Lifts, Model.queryPermutation, simulateQ_spec_query]
  rfl

/-- Absorbing over a lifted permutation. -/
theorem Lifts.absorbWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → Id KeccakState}
    (h : ∀ x, Lifts σ (π x) (π' x)) (first : UInt8) : ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
      Lifts σ (Keccak.absorbWith π first n s d) (Keccak.absorbWith π' first n s d)
  | 0, _, _ => h _
  | n + 1, _, _ => (h _).bind fun _ ↦ Lifts.absorbWith h first n _ _

/-- Squeezing over a lifted permutation. -/
theorem Lifts.squeezeWith {π : KeccakState → Perm KeccakState} {π' : KeccakState → Id KeccakState}
    (h : ∀ x, Lifts σ (π x) (π' x)) : ∀ (more : ℕ) (s : KeccakState),
      Lifts σ (Keccak.squeezeWith π more s) (Keccak.squeezeWith π' more s)
  | 0, _ => Lifts.of_pure _
  | more + 1, _ => (h _).bind fun _ ↦ (Lifts.squeezeWith h more _).bind fun _ ↦ Lifts.of_pure _

/-- Keccak-256 over a lifted permutation. -/
theorem Lifts.keccak256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → Id KeccakState} (h : ∀ x, Lifts σ (π x) (π' x)) (data : List UInt8) :
    Lifts σ (Keccak.keccak256With π data) (Keccak.keccak256With π' data) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ Lifts.of_pure _

/-- SHAKE256 over a lifted permutation. -/
theorem Lifts.shake256With {π : KeccakState → Perm KeccakState}
    {π' : KeccakState → Id KeccakState} (h : ∀ x, Lifts σ (π x) (π' x)) (data : List UInt8)
    (length : ℕ) :
    Lifts σ (Keccak.shake256With π data length) (Keccak.shake256With π' data length) :=
  (Lifts.absorbWith h _ _ _ _).bind fun _ ↦ (Lifts.squeezeWith h _ _).bind fun _ ↦ Lifts.of_pure _

end Lifts

section Scheme

variable (σ : Equiv.Perm KeccakState)

/-- Keccak-256 over `π` returns Keccak-256 over `σ`. -/
theorem lifts_keccak256 (data : Bytes) :
    Lifts σ (keccak256 data) ((hashesOf σ).keccak256 data) :=
  (Lifts.keccak256With Lifts.queryPermutation data).map Keccak.digestBytes

/-- SHAKE256 over `π` returns SHAKE256 over `σ`. -/
theorem lifts_shake256 (data : Bytes) (length : ℕ) :
    Lifts σ (shake256 data length) ((hashesOf σ).shake256 data length) :=
  (Lifts.shake256With Lifts.queryPermutation data length).map Vector.toList

/-! ### The scheme, function by function: each returns the value of its twin over `hashesOf σ` -/

theorem lifts_th (P address x : Bytes) :
    Lifts σ (th P address x) (Gen.th (hashesOf σ) P address x) :=
  (lifts_keccak256 σ _).map _

theorem lifts_secrets (P S : Bytes) (count : ℕ) (address : Bytes) :
    Lifts σ (secrets P S count address) (Gen.secrets (hashesOf σ) P S count address) :=
  (lifts_shake256 σ _ _).map _

/-- `merkle` over a node function whose every value lifts. -/
theorem lifts_merkle {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, Lifts σ (node z i x) (node' z i x)) : ∀ (height : ℕ) (leaves : List Bytes),
      Lifts σ (merkle node height leaves) (Gen.merkle node' height leaves)
  | 0, _ => Lifts.of_pure _
  | height + 1, leaves => by
    rw [merkle, Gen.merkle]
    exact (lifts_merkle h height leaves).bind fun _ ↦
      (Lifts.mapM (fun _ ↦ h _ _ _) _).bind fun _ ↦ Lifts.of_pure _

/-- `climb` over a node function whose every value lifts. -/
theorem lifts_climb {node : ℕ → ℕ → Bytes → Perm Bytes} {node' : ℕ → ℕ → Bytes → Id Bytes}
    (h : ∀ z i x, Lifts σ (node z i x) (node' z i x)) (value : Bytes) (index : ℕ)
    (path : List Bytes) :
    Lifts σ (climb node value index path) (Gen.climb node' value index path) :=
  Lifts.foldlM (fun _ ⟨_, _⟩ ↦ h _ _ _) _ _

theorem lifts_chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) :
    Lifts σ (chain P layer tree leaf i value start stop)
      (Gen.chain (hashesOf σ) P layer tree leaf i value start stop) :=
  Lifts.foldlM (fun _ _ ↦ lifts_th σ _ _ _) _ _

theorem lifts_digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) :
    Lifts σ (digits P layer tree leaf M counter)
      (Gen.digits (hashesOf σ) P layer tree leaf M counter) :=
  ((lifts_keccak256 σ _).map _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) :
    Lifts σ (wotsSecrets P S layer tree leaf) (Gen.wotsSecrets (hashesOf σ) P S layer tree leaf) :=
  lifts_secrets σ _ _ _ _

theorem lifts_wotsPk (P S : Bytes) (layer tree leaf : ℕ) :
    Lifts σ (wotsPk P S layer tree leaf) (Gen.wotsPk (hashesOf σ) P S layer tree leaf) :=
  (lifts_wotsSecrets σ _ _ _ _ _).bind fun _ ↦
    (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦ lifts_th σ _ _ _

theorem lifts_wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : ∀ attempts c : ℕ,
    Lifts σ (wotsCounter P layer tree leaf M attempts c)
      (Gen.wotsCounter (hashesOf σ) P layer tree leaf M attempts c)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, c => by
    rw [wotsCounter, Gen.wotsCounter]
    exact (lifts_digits σ _ _ _ _ _ _).bind fun _ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_wotsCounter P layer tree leaf M attempts (c + 1))

theorem lifts_wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) :
    Lifts σ (wotsSign P S layer tree leaf M) (Gen.wotsSign (hashesOf σ) P S layer tree leaf M) := by
  unfold wotsSign Gen.wotsSign
  exact (lifts_wotsCounter σ _ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some (_, _) => (lifts_wotsSecrets σ _ _ _ _ _).bind fun _ ↦
        (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) :
    Lifts σ (wotsPkFromSig P layer tree leaf M sig)
      (Gen.wotsPkFromSig (hashesOf σ) P layer tree leaf M sig) :=
  (lifts_digits σ _ _ _ _ _ _).bind fun _ ↦
    Lifts.ite (Lifts.of_pure _)
      ((Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_chain σ _ _ _ _ _ _ _ _) _).bind fun _ ↦
        (lifts_th σ _ _ _).map _)

theorem lifts_treeNode (P : Bytes) (layer tree z i : ℕ) (x : Bytes) :
    Lifts σ (treeNode P layer tree z i x) (Gen.treeNode (hashesOf σ) P layer tree z i x) :=
  lifts_th σ _ _ _

theorem lifts_forsNode (P : Bytes) (tree leaf c z i : ℕ) (x : Bytes) :
    Lifts σ (forsNode P tree leaf c z i x) (Gen.forsNode (hashesOf σ) P tree leaf c z i x) :=
  lifts_th σ _ _ _

theorem lifts_forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) :
    Lifts σ (forsSign P S tree leaf indices) (Gen.forsSign (hashesOf σ) P S tree leaf indices) :=
  (Lifts.foldlM (fun ⟨_, _⟩ ⟨_, c⟩ ↦
    (lifts_secrets σ _ _ _ _).bind fun _ ↦
      (Lifts.mapM (fun ⟨_, _⟩ ↦ lifts_forsNode σ P tree leaf c _ _ _) _).bind fun _ ↦
        (lifts_merkle σ (lifts_forsNode σ P tree leaf c) _ _).bind fun _ ↦ Lifts.of_pure _)
    _ _).bind fun ⟨_, _⟩ ↦ (lifts_th σ _ _ _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) :
    Lifts σ (forsPkFromSig P tree leaf indices sig)
      (Gen.forsPkFromSig (hashesOf σ) P tree leaf indices sig) :=
  (Lifts.mapM (fun ⟨⟨_, _⟩, c⟩ ↦
    (lifts_forsNode σ P tree leaf c _ _ _).bind fun _ ↦
      lifts_climb σ (lifts_forsNode σ P tree leaf c) _ _ _) _).bind fun _ ↦ lifts_th σ _ _ _

theorem lifts_digest (R P root m : Bytes) :
    Lifts σ (digest R P root m) (Gen.digest (hashesOf σ) R P root m) :=
  (lifts_keccak256 σ _).bind fun _ ↦ Lifts.of_pure _

theorem lifts_keygen (S : Bytes) (b : ℕ) :
    Lifts σ (keygen S b) (Gen.keygen (hashesOf σ) S b) := by
  unfold keygen Gen.keygen
  refine (lifts_shake256 σ _ _).bind fun _ ↦
    (Lifts.mapM (fun _ ↦ lifts_wotsPk σ _ _ _ _ _) _).bind fun _ ↦
      (lifts_merkle σ (lifts_treeNode σ _ _ _) _ _).bind fun _ ↦
        Lifts.ite ((lifts_secrets σ _ _ _ _).bind fun _ ↦ ?_) ((Lifts.of_pure _).bind fun _ ↦ ?_)
  all_goals
    exact (Lifts.foldlM (fun _ ⟨_, _⟩ ↦ lifts_treeNode σ _ _ _ _ _ _) _ _).bind fun _ ↦
      Lifts.of_pure _

theorem lifts_randomizer (sk : SecretKey) (m : Bytes) : ∀ attempts R : ℕ,
    Lifts σ (randomizer sk m attempts R) (Gen.randomizer (hashesOf σ) sk m attempts R)
  | 0, _ => Lifts.of_pure _
  | attempts + 1, R => by
    rw [randomizer, Gen.randomizer]
    exact (lifts_digest σ _ _ _ _).bind fun ⟨_, _⟩ ↦
      Lifts.ite (Lifts.of_pure _) (lifts_randomizer sk m attempts _)

theorem lifts_signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) :
    Lifts σ (signLayer sk index layer M) (Gen.signLayer (hashesOf σ) sk index layer M) := by
  unfold signLayer Gen.signLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsSign σ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => Lifts.ite
        ((Lifts.mapM (fun _ ↦ lifts_wotsPk σ _ _ _ _ _) _).bind fun _ ↦
          (lifts_merkle σ (lifts_treeNode σ _ _ _) _ _).bind fun _ ↦ Lifts.of_pure _)
        (Lifts.of_pure _)

theorem lifts_sign (sk : SecretKey) (m : Bytes) :
    Lifts σ (sign sk m) (Gen.sign (hashesOf σ) sk m) := by
  unfold sign Gen.sign
  refine Lifts.ite (Lifts.of_pure _) ((lifts_keccak256 σ _).bind fun _ ↦
    (lifts_randomizer σ _ _ _ _).bind fun r ↦ ?_)
  rcases r with _ | ⟨R, index, indices⟩
  · exact Lifts.of_pure _
  · dsimp only
    rcases position index 0 with ⟨tree, leaf⟩
    exact (lifts_forsSign σ _ _ _ _ _).bind fun ⟨_, _⟩ ↦
      (lifts_signLayer σ _ _ _ _).bind fun r0 ↦
        match r0 with
        | none => Lifts.of_pure _
        | some (_, _) => (lifts_signLayer σ _ _ _ _).bind fun r1 ↦
            match r1 with
            | none => Lifts.of_pure _
            | some (_, _) => (lifts_signLayer σ _ _ _ _).bind fun r2 ↦
                match r2 with
                | none => Lifts.of_pure _
                | some (_, _) => Lifts.of_pure _

theorem lifts_verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) :
    Lifts σ (verifyLayer P index layer M sig)
      (Gen.verifyLayer (hashesOf σ) P index layer M sig) := by
  unfold verifyLayer Gen.verifyLayer
  rcases position index layer with ⟨tree, leaf⟩
  exact (lifts_wotsPkFromSig σ _ _ _ _ _ _).bind fun r ↦
    match r with
    | none => Lifts.of_pure _
    | some _ => (lifts_climb σ (lifts_treeNode σ _ _ _) _ _ _).map _

theorem lifts_verify (pk m sig : Bytes) :
    Lifts σ (verify pk m sig) (Gen.verify (hashesOf σ) pk m sig) := by
  unfold verify Gen.verify
  refine Lifts.ite (Lifts.of_pure _) ((lifts_digest σ _ _ _ _).bind fun ⟨index, indices⟩ ↦ ?_)
  dsimp only
  rcases position index 0 with ⟨tree, leaf⟩
  exact (lifts_forsPkFromSig σ _ _ _ _ _).bind fun _ ↦
    (lifts_verifyLayer σ _ _ _ _ _).bind fun r0 ↦
      match r0 with
      | none => Lifts.of_pure _
      | some _ => (lifts_verifyLayer σ _ _ _ _ _).bind fun r1 ↦
          match r1 with
          | none => Lifts.of_pure _
          | some _ => (lifts_verifyLayer σ _ _ _ _ _).bind fun r2 ↦
              match r2 with
              | none => Lifts.of_pure _
              | some _ => Lifts.of_pure _

end Scheme

/-! ### The three algorithms -/

theorem simulateQ_keygen (σ : Equiv.Perm KeccakState) (S : Bytes) (b : ℕ) :
    simulateQ (permutationImpl σ) (keygen S b) = pure (Id.run (Gen.keygen (hashesOf σ) S b)) :=
  lifts_keygen σ S b

theorem simulateQ_sign (σ : Equiv.Perm KeccakState) (sk : SecretKey) (m : Bytes) :
    simulateQ (permutationImpl σ) (sign sk m) = pure (Id.run (Gen.sign (hashesOf σ) sk m)) :=
  lifts_sign σ sk m

theorem simulateQ_verify (σ : Equiv.Perm KeccakState) (pk m sig : Bytes) :
    simulateQ (permutationImpl σ) (verify pk m sig) =
      pure (Id.run (Gen.verify (hashesOf σ) pk m sig)) :=
  lifts_verify σ pk m sig

end leanSphincs.Spec
