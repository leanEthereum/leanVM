module

public import LeanVM.Pcs.Zk.Stop.Defs
public import LeanVM.Pcs.Zk.Step.LazyTrees
public import LeanVM.Pcs.Complete.Coupling
public import LeanVM.Pcs.Complete.Moves
import LeanVM.Protocol.KeccakHash

/-!
# The Merkle-lazy run of a script that follows the verifier's program

`lazyWalk`: in the run of the Merkle-lazy game, a script that follows the verifier's program
(leanVM's `Follows`), its moves answered by `driveLazy` from the planted tree of level `0`, ends
with a grind that found no nonce, or leaves bytes that the verifier's run accepts in `Id`, over
every hash and permutation that answer as the oracles do at the end of the run, every byte read,
at a result that the challenges of the history determine as the program says (`Tracks`).

* `IsHP`, `IsHP.frozen`: the computations of the duplex, the grinds and the verifier's run call
  `H` and the forward permutation only, so they return what they return in `Id`.
* `Tracks`: a predicate on the verifier's programs, of the challenges sampled so far, the widths
  of the commitments read and the value returned. `tracks_verifyWhir`: the fold challenges of
  level `0` that the opening's program returns are its challenges `1` to `6`.
* `tracks_stopInK`: the stopped program reports its challenges as the program does.
* `lazyWalk`: the walk, by induction on the program.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanPcs.Natural (absorb_natural squeeze_natural absorbNonce_natural
  findNonceBelow_natural claimSeedWith_natural oodPointWith_natural)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete (Follows Commits answerOf)
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_sumcheckRoundPoly moves_sumcheck
  moves_sampleQueriesAux)
open LeanVM.Prover (Script findNonceBelow)
open LeanPcs.Prover
open OracleComp OracleSpec

variable {α β : Type}

/-! ## Computations of calls of `H` and of forward calls of the permutation, in the game -/

/-- **A computation of the game that calls `H` and the forward permutation only**, with its form
in `Id` over a hash and a permutation. -/
def IsHP (X : OracleComp LSpec α)
    (XI : (Bytes → Id Digest320) → (KeccakState → Id KeccakState) → Id α) : Prop :=
  ∃ Z : OracleComp HPSpec α, X = hpGame Z ∧ ∀ H π, hpId H π Z = XI H π

/-- **Such a computation, in the run**: the oracles keep what they held, and it returns what its
form in `Id` returns over every hash and permutation that answer as the oracles do at its end. -/
theorem IsHP.frozen {X : OracleComp LSpec α}
    {XI : (Bytes → Id Digest320) → (KeccakState → Id KeccakState) → Id α} (h : IsHP X XI)
    (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runR X σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
        HashExt z.2 H → PermExt z.1.2 π → XI H π = z.1.1 := by
  obtain ⟨Z, rfl, hZ⟩ := h
  intro z hz
  obtain ⟨h1, h2, h3⟩ := LeanPcs.Zk.frozen Z σ c z hz
  exact ⟨h1, h2, fun H π hH hπ ↦ (hZ H π).symm.trans (h3 H π hH hπ)⟩

/-- Such a computation that calls the permutation only, in the run. -/
theorem IsHP.frozen_perm {X : OracleComp LSpec α} {XI : (KeccakState → Id KeccakState) → Id α}
    (h : IsHP X fun _ π ↦ XI π) (σ : RomSim) (c : RomCache) :
    ∀ z ∈ support (runR X σ c), EdgesLe σ z.1.2 ∧ c ≤ z.2 ∧
      ∀ π : KeccakState → Id KeccakState, PermExt z.1.2 π → XI π = z.1.1 := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := h.frozen σ c z hz
  obtain ⟨H, -, hH, -⟩ := exists_ext z.1.2 z.2
  exact ⟨h1, h2, fun π hπ ↦ h3 H π hH hπ⟩

theorem lazyOps_perm_hp : lazyOps.perm = fun x ↦ hpGame (hpPerm x) :=
  funext fun x ↦ (hpGame_perm x).symm

theorem lazyOps_hash_hp : lazyOps.hash = fun data ↦ hpGame (hpHash data) :=
  funext fun data ↦ (hpGame_hash data).symm

/-- An absorption calls the permutation only. -/
theorem isHP_absorb (sp : Sponge) (x : E) (t : ℕ) :
    IsHP (absorb lazyOps.perm sp x t) fun _ π ↦ absorb (m := Id) π sp x t :=
  ⟨absorb hpPerm sp x t, by
    rw [lazyOps_perm_hp]
    exact (absorb_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp x t).symm,
    fun H π ↦ (absorb_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm sp x
      t).trans (by simp only [hpId_perm])⟩

/-- A squeeze calls the permutation only. -/
theorem isHP_squeeze (sp : Sponge) :
    IsHP (squeeze lazyOps.perm sp) fun _ π ↦ squeeze (m := Id) π sp :=
  ⟨squeeze hpPerm sp, by
    rw [lazyOps_perm_hp]
    exact (squeeze_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp).symm,
    fun H π ↦ (squeeze_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      sp).trans (by simp only [hpId_perm])⟩

/-- The absorption of a nonce calls the permutation only. -/
theorem isHP_absorbNonce (sp : Sponge) (x : E) :
    IsHP (absorbNonce lazyOps.perm sp x) fun _ π ↦ absorbNonce (m := Id) π sp x :=
  ⟨absorbNonce hpPerm sp x, by
    rw [lazyOps_perm_hp]
    exact (absorbNonce_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm sp x).symm,
    fun H π ↦ (absorbNonce_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm sp
      x).trans (by simp only [hpId_perm])⟩

/-- A proof-of-work search calls the permutation only. -/
theorem isHP_findNonceBelow (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    IsHP (findNonceBelow lazyOps.perm bits sp fuel)
      fun _ π ↦ findNonceBelow (m := Id) π bits sp fuel :=
  ⟨findNonceBelow hpPerm bits sp fuel, by
    rw [lazyOps_perm_hp]
    exact (findNonceBelow_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm bits sp
      fuel).symm,
    fun H π ↦ (findNonceBelow_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      bits sp fuel).trans (by simp only [hpId_perm])⟩

/-- The out-of-domain point of a root calls the permutation only. -/
theorem isHP_oodPoint (shape : Shape) (root : Digest320) :
    IsHP (oodPointWith lazyOps.perm shape root) fun _ π ↦ oodPointWith (M := Id) π shape root :=
  ⟨oodPointWith hpPerm shape root, by
    rw [lazyOps_perm_hp]
    exact (oodPointWith_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm shape
      root).symm,
    fun H π ↦ (oodPointWith_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      shape root).trans (by simp only [hpId_perm])⟩

/-- The seed of an opening calls the permutation only. -/
theorem isHP_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    IsHP (claimSeedWith lazyOps.perm shape commitment claim)
      fun _ π ↦ claimSeedWith (M := Id) π shape commitment claim :=
  ⟨claimSeedWith hpPerm shape commitment claim, by
    rw [lazyOps_perm_hp]
    exact (claimSeedWith_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpPerm shape
      commitment claim).symm,
    fun H π ↦ (claimSeedWith_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpPerm
      shape commitment claim).trans (by simp only [hpId_perm])⟩

/-- The verifier's folds call `H` and the forward permutation only. -/
theorem isHP_verifyFoldsH (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    IsHP (verifyFoldsH lazyOps.hash lazyOps.perm shape commitment claim proof)
      fun H π ↦ verifyFoldsH (M := Id) H π shape commitment claim proof :=
  ⟨verifyFoldsH hpHash hpPerm shape commitment claim proof, by
    rw [lazyOps_hash_hp, lazyOps_perm_hp]
    exact (verifyFoldsH_natural (fun X ↦ hpGame X) hpGame_pure hpGame_bind hpHash hpPerm shape
      commitment claim proof).symm,
    fun H π ↦ (verifyFoldsH_natural (fun X ↦ hpId H π X) (hpId_pure H π) (hpId_bind H π) hpHash
      hpPerm shape commitment claim proof).trans (by simp only [hpId_hash, hpId_perm])⟩

/-- An absorption in the run keeps the waiting challenge. -/
theorem ground_of_absorb {sp : Sponge} {x : E} {t : ℕ} {σ : RomSim} {c : RomCache}
    {y : (Sponge × RomSim) × RomCache} (hy : y ∈ support (runR (absorb lazyOps.perm sp x t) σ c)) :
    y.1.1.ground = sp.ground := by
  obtain ⟨-, π, -, hπ⟩ := exists_ext y.1.2 y.2
  obtain ⟨-, -, h⟩ := (isHP_absorb sp x t).frozen_perm σ c y hy
  rw [← h π hπ]
  exact LeanPcs.Complete.absorb_ground π sp x t

/-- A squeeze in the run leaves no challenge waiting. -/
theorem ground_of_squeeze {sp : Sponge} {σ : RomSim} {c : RomCache}
    {y : ((E × Sponge) × RomSim) × RomCache}
    (hy : y ∈ support (runR (squeeze lazyOps.perm sp) σ c)) : y.1.1.2.ground = none := by
  obtain ⟨-, π, -, hπ⟩ := exists_ext y.1.2 y.2
  obtain ⟨-, -, h⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
  rw [← h π hπ]
  exact LeanPcs.Complete.squeeze_ground π sp

/-! ## The challenges of a history -/

theorem challengesOf_snoc_send (h : History) (x : E) :
    challengesOf (h ++ [⟨.send x, ()⟩]) = challengesOf h := by simp [challengesOf]

theorem challengesOf_snoc_sample (h : History) (c : E) :
    challengesOf (h ++ [⟨.sample, c⟩]) = challengesOf h ++ [c] := by simp [challengesOf]

theorem challengesOf_snoc_grind (h : History) :
    challengesOf (h ++ [⟨.grind, ()⟩]) = challengesOf h := by simp [challengesOf]

theorem challengesOf_snoc_commit (h : History) (word : Word) :
    challengesOf (h ++ [⟨.commit word, ()⟩]) = challengesOf h := by simp [challengesOf]

theorem challengesOf_snoc_query (h : History) (r : ℕ × List ℕ) :
    challengesOf (h ++ [⟨.query, r⟩]) = challengesOf h := by simp [challengesOf]

theorem challengesOf_snoc_rows (h : History) (opened : List (List K)) :
    challengesOf (h ++ [⟨.rows opened, ()⟩]) = challengesOf h := by simp [challengesOf]

/-! ## What a program returns of its challenges -/

section Tracks

variable {A B : Type} {p : ℕ → Prop}

/-- **The program returns values that `Q` relates to its challenges, and reads commitments of
widths in `p`**: from the challenges `cs` sampled so far, every value returned satisfies `Q` with
the challenges sampled by then, in order. -/
def Tracks (p : ℕ → Prop) (Q : List E → A → Prop) : List E → VerifierProgram A → Prop
  | cs, .ret a => Q cs a
  | _, .fail => True
  | cs, .read k => ∀ x, Tracks p Q cs (k x)
  | cs, .sample k => ∀ c, Tracks p Q (cs ++ [c]) (k c)
  | cs, .grind _ k => Tracks p Q cs k
  | cs, .commit _ w _ k => p w ∧ Tracks p Q cs k
  | cs, .query _ _ k => ∀ rows, Tracks p Q cs (k rows)

/-- **Sequencing.** -/
theorem Tracks.bind {Q' : List E → A → Prop} {Q : List E → B → Prop} {f : A → VerifierProgram B}
    (hf : ∀ cs a, Q' cs a → Tracks p Q cs (f a)) :
    ∀ (P : VerifierProgram A) (cs : List E), Tracks p Q' cs P → Tracks p Q cs (P.bind f) := by
  intro P
  induction P with
  | ret a => intro cs h; exact hf cs a h
  | fail => intro cs _; trivial
  | read k ih => intro cs h x; exact ih x cs (h x)
  | sample k ih => intro cs h c; exact ih c _ (h c)
  | grind b k ih => intro cs h; exact ih cs h
  | commit ht w r k ih => intro cs h; exact ⟨h.1, ih cs h.2⟩
  | query i ps k ih => intro cs h rows; exact ih rows cs (h rows)

/-- A weaker relation. -/
theorem Tracks.mono {Q Q' : List E → A → Prop} (hQ : ∀ cs a, Q cs a → Q' cs a) :
    ∀ (P : VerifierProgram A) (cs : List E), Tracks p Q cs P → Tracks p Q' cs P := by
  intro P
  induction P with
  | ret a => intro cs h; exact hQ cs a h
  | fail => intro cs _; trivial
  | read k ih => intro cs h x; exact ih x cs (h x)
  | sample k ih => intro cs h c; exact ih c _ (h c)
  | grind b k ih => intro cs h; exact ih cs h
  | commit ht w r k ih => intro cs h; exact ⟨h.1, ih cs h.2⟩
  | query i ps k ih => intro cs h rows; exact ih rows cs (h rows)

/-- **A program that reads no commitment only adds challenges**, and returns what its moves
say. -/
theorem tracks_of_moves {g : ℕ → Prop} {R G : A → Prop} :
    ∀ (P : VerifierProgram A) (cs₀ cs : List E), Moves g False R G P → cs₀ <+: cs →
      Tracks p (fun cs' a ↦ cs₀ <+: cs' ∧ R a) cs P := by
  intro P
  induction P with
  | ret a => intro cs₀ cs h hc; exact ⟨hc, h⟩
  | fail => intro cs₀ cs _ _; trivial
  | read k ih => intro cs₀ cs h hc x; exact ih x cs₀ cs (h x) hc
  | sample k ih =>
    intro cs₀ cs h hc c
    exact ih c cs₀ _ (h c) (hc.trans (List.prefix_append _ _))
  | grind b k ih => intro cs₀ cs h hc; exact ih cs₀ cs h.2.2 hc
  | commit ht w r k ih => intro cs₀ cs h; exact h.1.elim
  | query i ps k ih => intro cs₀ cs h hc rows; exact ih rows cs₀ cs (h rows) hc

/-- A commitment of a width in `p` adds no challenge. -/
theorem tracks_readCommitment {w : ℕ} (hw : p w) (ht r : ℕ) {cs₀ cs : List E} (hc : cs₀ <+: cs) :
    Tracks p (fun cs' (_ : Unit) ↦ cs₀ <+: cs' ∧ True) cs
      (VerifierProgram.readCommitment ht w r) :=
  ⟨hw, hc, trivial⟩

/-- A challenge sampled is the next challenge. -/
theorem tracks_sample (cs : List E) :
    Tracks p (fun cs' c ↦ cs' = cs ++ [c]) cs VerifierProgram.sampleChallenge :=
  fun _ ↦ rfl

/-- A proof of work adds no challenge. -/
theorem tracks_grind (bits : ℕ) (cs : List E) :
    Tracks p (fun cs' (_ : Unit) ↦ cs' = cs) cs (VerifierProgram.grindProofOfWork bits) := by
  by_cases h : bits = 0 <;> simp [Tracks, VerifierProgram.grindProofOfWork, h]

/-- A round polynomial read adds no challenge. -/
theorem tracks_roundPoly (claim : E) (cs : List E) :
    Tracks p (fun cs' (_ : List E) ↦ cs' = cs) cs (sumcheckRoundPoly 3 claim none) := by
  simp [Tracks, sumcheckRoundPoly, VerifierProgram.readScalar, VerifierProgram.readScalars,
    VerifierProgram.bind_eq, VerifierProgram.bind]

/-- **The fold rounds add their challenges**, in order, and return them. -/
theorem tracks_foldRounds (bits : ℕ) : ∀ (n : ℕ) (claim : E) (cs : List E),
    Tracks p (fun cs' (r : List E × E) ↦ cs' = cs ++ r.1 ∧ r.1.length = n) cs
      (LeanPcs.foldRounds bits n claim)
  | 0, claim, cs => by simp [LeanPcs.foldRounds, Tracks]
  | n + 1, claim, cs => by
    unfold LeanPcs.foldRounds
    simp only [VerifierProgram.bind_eq]
    refine Tracks.bind (fun cs₁ m h₁ ↦ ?_) _ _ (tracks_roundPoly claim cs)
    subst h₁
    refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _ (tracks_grind bits cs₁)
    subst h₂
    refine Tracks.bind (fun cs₃ c h₃ ↦ ?_) _ _ (tracks_sample cs₂)
    subst h₃
    refine Tracks.bind (fun cs₄ r h₄ ↦ ?_) _ _ (tracks_foldRounds bits n _ _)
    obtain ⟨pt, fin⟩ := r
    obtain ⟨rfl, hl⟩ := h₄
    exact ⟨by simp, by simp [hl]⟩

/-- **The levels return fold challenges that start with those they were given, then the head
level's, which are the next challenges.** Every commitment they read is three times a power of
two wide. -/
theorem tracks_whirLevels (hp : ∀ f, p (3 * 2 ^ f)) (logN lf : ℕ) (basis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState) (cs : List E),
      Tracks p (fun cs' a ↦ ∃ αs : List E, (cs ++ αs) <+: cs' ∧ (s.alphas ++ αs) <+: a ∧
          αs.length = (levels.head?.map (·.whir.fold)).getD 0) cs
        (LeanPcs.whirLevels logN lf basis index levels s)
  | [], _, _, _ => trivial
  | ⟨level, bits⟩ :: rest, index, s, cs => by
    unfold LeanPcs.whirLevels
    simp only [VerifierProgram.bind_eq]
    refine Tracks.bind (fun cs₁ r h ↦ ?_) _ _ (tracks_foldRounds bits level.fold s.claim cs)
    obtain ⟨αs, claim'⟩ := r
    obtain ⟨rfl, hl⟩ := h
    refine Tracks.mono (Q := fun cs' a ↦ (cs ++ αs) <+: cs' ∧ (s.alphas ++ αs) <+: a)
      (fun cs' a h ↦ ⟨αs, h.1, h.2, by simpa using hl⟩) _ _ ?_
    cases rest with
    | nil =>
      dsimp only
      refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.readN (g := fun _ ↦ True) _) (List.prefix_refl _))
      refine Tracks.bind (fun cs₃ _ h₃ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial) h₂.1)
      refine Tracks.bind (fun cs₄ _ h₄ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sampleQueriesAux (g := fun _ ↦ True) _ _ _) h₃.1)
      refine Tracks.bind (fun cs₅ _ h₅ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.queryP (g := fun _ ↦ True) _ _) h₄.1)
      refine Tracks.bind (fun cs₆ _ h₆ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.require (g := fun _ ↦ True) _) h₅.1)
      refine Tracks.bind (fun cs₇ b h₇ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sumcheck (g := fun _ ↦ True) _ _ _) h₆.1)
      obtain ⟨tail, claim''⟩ := b
      refine Tracks.bind (fun cs₈ _ h₈ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.require (g := fun _ ↦ True) _) h₇.1)
      exact ⟨h₈.1, List.prefix_refl _⟩
    | cons next rest' =>
      obtain ⟨next, nextBits⟩ := next
      dsimp only
      refine Tracks.bind (fun cs₂ _ h₂ ↦ ?_) _ _
        (tracks_readCommitment (hp _) _ _ (List.prefix_refl _))
      refine Tracks.bind (fun cs₃ _ h₃ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.sampleN (g := fun _ ↦ True) _) h₂.1)
      refine Tracks.bind (fun cs₄ _ h₄ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.readE (g := fun _ ↦ True) (G := fun _ ↦ False)) h₃.1)
      refine Tracks.bind (fun cs₅ _ h₅ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial) h₄.1)
      refine Tracks.bind (fun cs₆ _ h₆ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (moves_sampleQueriesAux (g := fun _ ↦ True) _ _ _) h₅.1)
      refine Tracks.bind (fun cs₇ _ h₇ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.sampleE (g := fun _ ↦ True) (G := fun _ ↦ False)) h₆.1)
      refine Tracks.bind (fun cs₈ _ h₈ ↦ ?_) _ _ (tracks_of_moves _ _ _
        (Moves.queryP (g := fun _ ↦ True) _ _) h₇.1)
      refine Tracks.mono (fun cs' a h ↦ ?_) _ _
        (tracks_whirLevels hp logN lf basis (⟨next, nextBits⟩ :: rest') (index + 1) _ cs₈)
      obtain ⟨βs, h1, h2, -⟩ := h
      exact ⟨h₈.1.trans ((List.prefix_append _ _).trans h1), (List.prefix_append _ _).trans h2⟩

/-- **The fold challenges of level `0` that the opening's program returns are its challenges `1`
to `6`**: the first is the batching challenge. Every commitment it reads is three times a power
of two wide. -/
theorem tracks_verifyWhir (hp : ∀ f, p (3 * 2 ^ f)) (first : Level) (rest : List Level)
    (hfold : first.whir.fold = Whir.initialFold) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    Tracks p (fun cs a ↦ a.take Whir.initialFold = (cs.drop 1).take Whir.initialFold) []
      (LeanPcs.verifyWhir (first :: rest) n point value oodPoint oodValue) := by
  unfold LeanPcs.verifyWhir
  simp only [VerifierProgram.bind_eq]
  refine Tracks.bind (fun cs ε h ↦ ?_) _ _ (tracks_sample [])
  subst h
  refine Tracks.mono (fun cs' a h ↦ ?_) _ _ (tracks_whirLevels hp _ _ _ (first :: rest) 0 _ _)
  obtain ⟨αs, ⟨t₁, rfl⟩, ⟨t₂, rfl⟩, hl⟩ := h
  have hα : αs.length = Whir.initialFold := by simpa [hfold] using hl
  show List.take Whir.initialFold (αs ++ t₂) = List.take Whir.initialFold (αs ++ t₁)
  rw [List.take_left' hα, List.take_left' hα]

end Tracks

/-! ## The trees of the walk -/

/-- **The stopped program reports its challenges as the program does**, where it returns. -/
theorem tracks_stopInK {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop} (P : VerifierProgram A) :
    ∀ (s n : Nat) (cs : List E), Tracks p Q cs P → Tracks p Q cs (stopInK s n P) := by
  induction P with
  | ret a => intro s n cs h; exact h
  | fail => intro s n cs _; trivial
  | read k ih => intro s n cs h x; exact ih x s n cs (h x)
  | sample k ih =>
    intro s n cs h
    rcases s with _ | s
    · rcases n with _ | n
      · exact h
      · intro x
        show Tracks p Q (cs ++ [x]) (if inK x then .fail else stopInK 0 n (k x))
        split
        · trivial
        · exact ih x 0 n _ (h x)
    · exact fun x ↦ ih x s n _ (h x)
  | grind bits k ih => intro s n cs h; exact ih s n cs h
  | commit ht w r k ih => intro s n cs h; exact ⟨h.1, ih s n cs h.2⟩
  | query i ps k _ => intro s n cs h; exact h

/-- The bytes of `l` words are `8` a word. -/
theorem length_flatMap_toBytes (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have : (K.toBytes a).length = 8 := wordBytes_length _
    omega

/-- The bytes of leaf `x` of a tree. -/
def leafBytesOf (T : Tree) (x : ℕ) : Bytes := (T.word x).flatMap K.toBytes

/-- The digest of leaf `x` of a tree. -/
def leafDigestOf (T : Tree) (x : ℕ) : Digest320 := (T.levels.getD 0 #[]).getD x default

/-- **A tree the opening built, with its width and the words of a leaf the proof carries, is in
the cache of `H`**: its leaves and nodes, its matrix fits its commitment, and its leaves have not
`len` bytes. -/
def BuiltOK (len : ℕ) (c : RomCache) (b : Tree × ℕ × ℕ) : Prop :=
  LeavesIn c b.1.height b.1.word b.1.levels ∧ NodesIn c b.1.height b.1.levels ∧
    RowShaped b.2.1 b.2.2 b.1.word ∧ 8 * b.2.1 ≠ len

/-- The nodes of a tree stay in the cache under what the opening keeps, if its planted leaves
have not the `80` bytes of two nodes. -/
theorem NodesIn.frame {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    {height : ℕ} {levels : Array (Array Digest320)} (h : NodesIn c height levels)
    (hf : CFrame len lb ld n c c') (h80 : len ≠ 80) : NodesIn c' height levels :=
  fun l hl j hj ↦ hf.off _ _
    (by rw [List.length_append, digestBytes_length, digestBytes_length]; omega) (h l hl j hj)

theorem BuiltOK.mono {len : ℕ} {c c' : RomCache} {b : Tree × ℕ × ℕ} (h : BuiltOK len c b)
    (hc : c ≤ c') : BuiltOK len c' b :=
  ⟨h.1.mono hc, fun l hl j hj ↦ hc (h.2.1 l hl j hj), h.2.2⟩

/-- A built tree stays in the cache under what the opening keeps. -/
theorem BuiltOK.frame {len : ℕ} {lb : ℕ → Bytes} {ld : ℕ → Digest320} {n : ℕ} {c c' : RomCache}
    {b : Tree × ℕ × ℕ} (h : BuiltOK len c b) (hf : CFrame len lb ld n c c') (h80 : len ≠ 80) :
    BuiltOK len c' b :=
  ⟨fun x hx ↦ hf.off _ _
      (by rw [length_flatMap_toBytes, h.2.2.1.wellShaped x]; exact h.2.2.2) (h.1 x hx),
    h.2.1.frame hf h80, h.2.2⟩

/-- The trees of the Merkle-lazy run: the planted tree, its matrix unknown, then the built
ones. -/
def drvTrees (T : Tree) (row₀ : ℕ) (rest : List (Tree × ℕ × ℕ)) : List (Tree × ℕ) :=
  eraseTrees (T, row₀) (rest.map fun b ↦ (b.1, b.2.2))

/-- The commitments of the trees, the planted tree's with its true matrix. -/
def cmts (T : Tree) (width₀ : ℕ) (rest : List (Tree × ℕ × ℕ)) : Commits :=
  (T.height, width₀, T.word) :: rest.map fun b ↦ (b.1.height, b.2.1, b.1.word)

/-- The verifier's roots of the trees. -/
def vRoots (T : Tree) (width₀ row₀ : ℕ) (rest : List (Tree × ℕ × ℕ)) :
    List (Digest320 × ℕ × ℕ × ℕ) :=
  (T.root, T.height, width₀, row₀) :: rest.map fun b ↦ (b.1.root, b.1.height, b.2.1, b.2.2)

/-- The matrices of the trees. -/
def scriptWords (T : Tree) (rest : List (Tree × ℕ × ℕ)) : List Word :=
  T.word :: rest.map (·.1.word)

/-! ## The walk -/

section Walk

variable {A B : Type} (fuel : ℕ) (fallback : History → ℕ × List ℕ)

/-- **The Merkle-lazy run of a script that follows the verifier's program.** The planted tree
`T` of level `0` holds its true matrix, whose leaves have `len` bytes, two leaves with the same
bytes the same digest; the cache of `H` holds its nodes, and the trees built so far. In every
outcome of the run of the script's moves in `driveLazy`, a grind found no nonce, or: the oracles
keep the forward calls and what the opening keeps of the cache of `H`, the driver wrote bytes `F`
at the front and `Bk` at the back, and over every hash and permutation that answer as the oracles
do at the end, the verifier's run of the program on `F ++ Bk` returns, every byte read, a value
that `Qc` relates to the challenges of the history. -/
theorem lazyWalk {g : ℕ → Prop} {cP : Prop} {Qm : A → Prop} {R : Commits → B → A → Prop}
    {Qc : List E → A → Prop} (T : Tree) (width₀ row₀ len : ℕ)
    (hshape : RowShaped width₀ row₀ T.word) (hlen : ∀ x, (leafBytesOf T x).length = len)
    (h80 : len ≠ 80)
    (hclash : ∀ x < 2 ^ T.height, ∀ x' < 2 ^ T.height, leafBytesOf T x = leafBytesOf T x' →
      leafDigestOf T x = leafDigestOf T x')
    (P : VerifierProgram A) :
    ∀ (S : Script B) (sp : Sponge) (rest : List (Tree × ℕ × ℕ)) (front back : Bytes)
      (heard : History) (σ : RomSim) (c : RomCache),
      Follows R S P (cmts T width₀ rest) → Moves g cP Qm (fun _ ↦ False) P →
      Tracks (fun w ↦ 8 * w ≠ len) Qc (challengesOf heard) P →
      (sp.ground = none ∨ P.StartsSample fun _ ↦ False) →
      NodesIn c T.height T.levels → (∀ b ∈ rest, BuiltOK len c b) →
      ∀ z ∈ support (runR (((S.moves id (scriptWords T rest)).interp
          (driveLazy lazyOps fuel fallback)).run
          ⟨P, sp, drvTrees T row₀ rest, front, back, heard, false, false, false⟩) σ c),
        z.1.1.2.failed = true ∨
          (EdgesLe σ z.1.2 ∧
            CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c z.2 ∧
            ∃ (F Bk : Bytes) (a : A) (st : PcsState),
              z.1.1.2.failed = false ∧ z.1.1.2.front = front ++ F ∧
              z.1.1.2.back = Bk ++ back ∧ st.proof = [] ∧ Qc (challengesOf z.1.1.2.heard) a ∧
              ∀ (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState),
                HashExt z.2 H → PermExt z.1.2 π →
                runH (M := Id) H π P ⟨sp, F ++ Bk, vRoots T width₀ row₀ rest⟩ = some (a, st)) := by
  induction P with
  | ret b =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    simp only [Script.moves, Rpm.Free.interp_pure, StateT.run_pure, runR_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inr ⟨EdgesLe.refl _, CFrame.refl _ _ _ _ _, [], [], b,
      ⟨sp, [], vRoots T width₀ row₀ rest⟩, rfl, (List.append_nil _).symm, rfl, rfl, hT,
      fun H π _ _ ↦ rfl⟩
  | fail =>
    intro S sp rest front back heard σ c hF
    cases S <;> simp only [Follows] at hF
  | read k ih =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i x S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveLazy_send, bind_assoc,
      pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_absorb sp x dsObserve).frozen_perm σ c y hy
    have hgr := ground_of_absorb hy
    rcases ih x S y.1.1 rest (front ++ x.toBytes) back
        (heard ++ [(⟨.send x, ()⟩ : (q : Move Word) × q.Answer)]) y.1.2 y.2 hF
        (hM x) (by rw [challengesOf_snoc_send]; exact hT x) (.inl (hgr.trans hg0))
        (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
      hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · refine Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, x.toBytes ++ F, Bk, a, st, hnf,
        by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩
      have h := hrun H π hH hπ
      rw [← hfz π (hπ.mono he)] at h
      rw [List.append_assoc]
      simp only [runH, takeScalar_toBytes_append, hg0]
      exact h
  | sample k ih =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveLazy_sample, bind_assoc,
      pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_squeeze sp).frozen_perm σ c y hy
    have hgr := ground_of_squeeze hy
    rcases ih y.1.1.1 (S y.1.1.1) y.1.1.2 rest front back
        (heard ++ [(⟨.sample, y.1.1.1⟩ : (q : Move Word) × q.Answer)]) y.1.2
        y.2 (hF _) (hM _) (by rw [challengesOf_snoc_sample]; exact hT _) (.inl hgr)
        (fun l hl j hj ↦ hc₁ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁) z hz with
      hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · refine Or.inr ⟨he₁.trans he, (CFrame.of_le hc₁).trans hcf, F, Bk, a, st, hnf, hfront,
        hback, hst, hQ, fun H π hH hπ ↦ ?_⟩
      have h := hrun H π hH hπ
      rw [← hfz π (hπ.mono he)] at h
      simp only [runH]
      exact h
  | grind bits k ih =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveLazy_grind,
      bind_assoc] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨he₁, hc₁, hfz⟩ := (isHP_findNonceBelow bits sp fuel).frozen_perm σ c y hy
    rcases hn : y.1.1 with _ | n
    · rw [hn] at hz
      simp only [pure_bind] at hz
      obtain ⟨a', heard', hrun'⟩ := interp_driveLazy_stopped fuel fallback
        (S.moves id (scriptWords T rest))
        (LazyDriver.hear (⟨.grind bits k, sp, drvTrees T row₀ rest, front, back, heard, false,
          true, true⟩ : LazyDriver A) .grind ()) rfl
      rw [hrun', runR_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl rfl
    · rw [hn] at hz
      simp only [bind_assoc, pure_bind] at hz
      rw [runR_bind, mem_support_bind_iff] at hz
      obtain ⟨y', hy', hz⟩ := hz
      obtain ⟨he₂, hc₂, hfz'⟩ := (isHP_absorbNonce sp n).frozen_perm y.1.2 y.2 y' hy'
      have hc₁₂ : c ≤ y'.2 := hc₁.trans hc₂
      rcases ih S y'.1.1.2 rest (front ++ n.toBytes) back
          (heard ++ [(⟨.grind, ()⟩ : (q : Move Word) × q.Answer)]) y'.1.2 y'.2 hF
          hM.2.2 (by rw [challengesOf_snoc_grind]; exact hT) (.inr hM.2.1)
          (fun l hl j hj ↦ hc₁₂ (hN l hl j hj)) (fun b hb ↦ (hB b hb).mono hc₁₂) z hz with
        hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
      · exact Or.inl hfail
      · refine Or.inr ⟨(he₁.trans he₂).trans he, (CFrame.of_le hc₁₂).trans hcf, n.toBytes ++ F,
          Bk, a, st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩
        have hfind := hfz π (hπ.mono (he₂.trans he))
        rw [hn, findNonceBelow_id] at hfind
        have hpow := powOk_of_findNonce π hfind
        have h := hrun H π hH hπ
        rw [← hfz' π (hπ.mono he)] at h
        rw [List.append_assoc]
        simp only [runH, takeScalar_toBytes_append, hg0]
        change (if powOk bits (absorbNonce (m := Id) π sp n).1 = true then _ else _) = _
        simp only [powStep, Id.run] at hpow
        simp only [hpow, ↓reduceIte]
        exact h
  | commit ht w r k ih =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i W S
    obtain ⟨hW, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveLazy_commit, bind_assoc,
      pure_bind, id_eq] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₁, hy₁, hz⟩ := hz
    obtain ⟨hs₁, hc₁, hht, hwd, hLv, hNd⟩ := mem_support_runR_buildTreeH ht W hy₁
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₂, hy₂, hz⟩ := hz
    obtain ⟨he₂, hc₂, hfz₂⟩ := (isHP_absorb sp (rootScalars y₁.1.1.root).1 dsObserve).frozen_perm
      y₁.1.2 y₁.2 y₂ hy₂
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y₃, hy₃, hz⟩ := hz
    obtain ⟨he₃, hc₃, hfz₃⟩ := (isHP_absorb y₂.1.1 (rootScalars y₁.1.1.root).2
      dsObserve).frozen_perm y₂.1.2 y₂.2 y₃ hy₃
    rw [hs₁] at he₂
    have hgr : y₃.1.1.ground = none :=
      ((ground_of_absorb hy₃).trans (ground_of_absorb hy₂)).trans hg0
    have hc₂₃ : y₁.2 ≤ y₃.2 := hc₂.trans hc₃
    have hc₁₃ : c ≤ y₃.2 := hc₁.trans hc₂₃
    have hwords : scriptWords T (rest ++ [(y₁.1.1, w, r)]) = scriptWords T rest ++ [W] := by
      simp [scriptWords, hwd]
    have htrees : drvTrees T row₀ (rest ++ [(y₁.1.1, w, r)]) =
        drvTrees T row₀ rest ++ [(y₁.1.1, r)] := by
      simp [drvTrees, eraseTrees]
    have hcm : cmts T width₀ (rest ++ [(y₁.1.1, w, r)]) = cmts T width₀ rest ++ [(ht, w, W)] := by
      simp [cmts, hht, hwd]
    have hroots : vRoots T width₀ row₀ (rest ++ [(y₁.1.1, w, r)]) =
        vRoots T width₀ row₀ rest ++ [(y₁.1.1.root, ht, w, r)] := by
      simp [vRoots, hht]
    have hB' : ∀ b ∈ rest ++ [(y₁.1.1, w, r)], BuiltOK len y₃.2 b := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hB b hb).mono hc₁₃
      · obtain rfl := List.mem_singleton.mp hb
        refine ⟨?_, ?_, ?_, hT.1⟩
        · show LeavesIn y₃.2 y₁.1.1.height y₁.1.1.word y₁.1.1.levels
          rw [hht, hwd]
          exact hLv.mono hc₂₃
        · show NodesIn y₃.2 y₁.1.1.height y₁.1.1.levels
          rw [hht]
          exact fun l hl j hj ↦ hc₂₃ (hNd l hl j hj)
        · show RowShaped w r y₁.1.1.word
          rw [hwd]
          exact hW
    rcases ih S y₃.1.1 (rest ++ [(y₁.1.1, w, r)])
        (front ++ ((rootScalars y₁.1.1.root).1.toBytes ++ (rootScalars y₁.1.1.root).2.toBytes))
        back (heard ++ [(⟨.commit W, ()⟩ : (q : Move Word) × q.Answer)]) y₃.1.2 y₃.2
        (by rw [hcm]; exact hF) hM.2
        (by rw [challengesOf_snoc_commit]; exact hT.2) (.inl hgr)
        (fun l hl j hj ↦ hc₁₃ (hN l hl j hj)) hB' z (by rw [hwords, htrees]; exact hz) with
      hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · refine Or.inr ⟨(he₂.trans he₃).trans he, (CFrame.of_le hc₁₃).trans hcf,
        ((rootScalars y₁.1.1.root).1.toBytes ++ (rootScalars y₁.1.1.root).2.toBytes) ++ F, Bk, a,
        st, hnf, by rw [hfront, List.append_assoc], hback, hst, hQ, fun H π hH hπ ↦ ?_⟩
      have h := hrun H π hH hπ
      rw [hroots, ← hfz₃ π (hπ.mono he), ← hfz₂ π (hπ.mono (he₃.trans he))] at h
      rw [List.append_assoc ((rootScalars y₁.1.1.root).1.toBytes ++
        (rootScalars y₁.1.1.root).2.toBytes) F Bk]
      simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg0]
      exact h
  | query i ps k ih =>
    intro S sp rest front back heard σ c hF hM hT hg hN hB z hz
    cases S <;> simp only [Follows] at hF
    rename_i S
    obtain ⟨rows, hans, hlt, hF⟩ := hF
    have hg0 : sp.ground = none := hg.resolve_right fun h ↦ h
    rw [answerOf] at hans
    obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hans
    have hlt' := hlt C hC
    obtain ⟨tr, wd, rw', tl, hCeq, hdrv, hroot, hword, hth, htl, hsh, hcases⟩ :
        ∃ (tr : Tree) (wd rw' : ℕ) (tl : Tree), C = (tr.height, wd, tr.word) ∧
          (drvTrees T row₀ rest)[i]? = some (tl, rw') ∧
          (vRoots T width₀ row₀ rest)[i]? = some (tr.root, tr.height, wd, rw') ∧
          (scriptWords T rest).getD i (fun _ ↦ []) = tr.word ∧
          tl.height = tr.height ∧ tl.levels = tr.levels ∧ RowShaped wd rw' tr.word ∧
          ((i = 0 ∧ T = tr) ∨ (i ≠ 0 ∧ ∃ b ∈ rest, b.1 = tr ∧ b.2.1 = wd)) := by
      cases i with
      | zero =>
        simp only [cmts, List.getElem?_cons_zero, Option.some.injEq] at hC
        subst hC
        exact ⟨T, width₀, row₀, ⟨T.height, fun _ ↦ [], T.levels⟩, rfl, rfl, rfl, rfl, rfl, rfl,
          hshape, Or.inl ⟨rfl, rfl⟩⟩
      | succ j =>
        simp only [cmts, List.getElem?_cons_succ, List.getElem?_map] at hC
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hC
        exact ⟨b.1, b.2.1, b.2.2, b.1, rfl, by simp [drvTrees, eraseTrees, hb],
          by simp [vRoots, hb], by simp [scriptWords, List.getD_eq_getElem?_getD, hb], rfl, rfl,
          (hB b (List.mem_of_getElem? hb)).2.2.1,
          Or.inr ⟨Nat.succ_ne_zero j, b, List.mem_of_getElem? hb, rfl, rfl⟩⟩
    subst hCeq
    have hrows : (ps.map (· % 2 ^ tl.height)).map tr.word =
        ps.map fun q ↦ tr.word (q % 2 ^ tr.height) := by
      rw [hth, List.map_map]
      rfl
    simp only [Script.moves] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_query_some fuel fallback i ps k sp _ front back heard tl rw' hdrv, pure_bind] at hz
    simp only [hword] at hz
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveLazy_rows fuel fallback _ i ps k sp _ front back _ tl rw' hdrv, bind_assoc] at hz
    simp only [hword, pure_bind] at hz
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have key : y.1.2 = σ ∧ CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) c y.2 ∧
        ∀ c', CFrame len (leafBytesOf T) (leafDigestOf T) (2 ^ T.height) y.2 c' →
          (∀ q ∈ ps, c' (.inl (hKey ((tr.word q).flatMap K.toBytes))) =
            some (digest320Equiv ((tr.levels.getD 0 #[]).getD q default))) ∧
          NodesIn c' tr.height tr.levels := by
      rcases hcases with ⟨rfl, rfl⟩ | ⟨hi, b, hb, rfl, rfl⟩
      · simp only [ite_true] at hy
        rw [htl, forM_zip_map] at hy
        obtain ⟨h1, h2, h3⟩ := CFrame.of_program (n := 2 ^ T.height) hlen hclash
          (ps.map (· % 2 ^ tl.height)) (fun x hx ↦ by
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
            rw [hth]
            exact Nat.mod_lt _ (Nat.two_pow_pos _)) hy
        refine ⟨h1, h2, fun c' hc' ↦ ⟨fun q hq ↦ hc'.leaf q (hlt' q hq) (h3 q ?_),
          (hN.frame h2 h80).frame hc' h80⟩⟩
        exact List.mem_map.mpr ⟨q, hq, Nat.mod_eq_of_lt (by rw [hth]; exact hlt' q hq)⟩
      · simp only [hi, ite_false] at hy
        rw [runR_pure, support_pure, Set.mem_singleton_iff] at hy
        subst hy
        have hb' := hB b hb
        refine ⟨rfl, CFrame.refl _ _ _ _ _, fun c' hc' ↦ ⟨fun q hq ↦ hc'.off _ _ ?_
          (hb'.1 q (hlt' q hq)), hb'.2.1.frame hc' h80⟩⟩
        rw [length_flatMap_toBytes, hsh.wellShaped q]
        exact hb'.2.2.2
    obtain ⟨hσ, hcf₁, hkeep⟩ := key
    have hob : Tree.openingBytes { tl with word := fun x ↦
        ((((ps.map (· % 2 ^ tl.height)).zip ((ps.map (· % 2 ^ tl.height)).map tr.word)).lookup
          x).getD []) } rw' ps = tr.openingBytes rw' ps := by
      show Tree.openingBytes ⟨tl.height, _, tl.levels⟩ rw' ps =
        Tree.openingBytes ⟨tr.height, tr.word, tr.levels⟩ rw' ps
      rw [htl]
      simp only [hth]
      refine openingBytes_congr tr.height tr.levels _ tr.word rw' ps fun q hq ↦ ?_
      rw [lookup_zip_map tr.word (ps.map (· % 2 ^ tr.height)) (q % 2 ^ tr.height)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)]
      rfl
    rcases ih ((ps.map (· % 2 ^ tl.height)).map tr.word)
        (S ((ps.map (· % 2 ^ tl.height)).map tr.word)) sp rest front _ _ y.1.2 y.2
        (by rw [hrows]; exact hF) (hM _)
        (by rw [challengesOf_snoc_rows, challengesOf_snoc_query]; exact hT _) (.inl hg0)
        (hN.frame hcf₁ h80) (fun b hb ↦ (hB b hb).frame hcf₁ h80) z hz with
      hfail | ⟨he, hcf, F, Bk, a, st, hnf, hfront, hback, hst, hQ, hrun⟩
    · exact Or.inl hfail
    · rw [hσ] at he
      refine Or.inr ⟨he, hcf₁.trans hcf, F, Bk ++ tr.openingBytes rw' ps, a, st, hnf, hfront,
        (hback.trans (congrArg (fun t ↦ Bk ++ (t ++ back)) hob)).trans
          (List.append_assoc _ _ _).symm, hst, hQ, fun H π hH hπ ↦ ?_⟩
      obtain ⟨hleaf, hnode⟩ := hkeep z.2 hcf
      have hopen := openH_openingBytes H tr hsh ps hlt'
        (fun q hq ↦ hH.eq_of_holds (hleaf q hq))
        (fun l hl j hj ↦ hH.eq_of_holds (hnode l hl j hj)) (F ++ Bk)
      have h := hrun H π hH hπ
      rw [hrows] at h
      simp only [runH, hroot]
      change (match openH (M := Id) H tr.root tr.height wd rw' ps
          (F ++ (Bk ++ tr.openingBytes rw' ps)) with
        | some (leaves, rem) =>
          runH (M := Id) H π (k leaves) ⟨sp, rem, vRoots T width₀ row₀ rest⟩
        | none => none) = _
      rw [← List.append_assoc, hopen]
      exact h

end Walk

end LeanPcs.Zk

end
