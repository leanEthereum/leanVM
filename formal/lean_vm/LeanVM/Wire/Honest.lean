module

public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.Verifier.Deferred
public import LeanVM.Wire.Spec
public import LeanVM.Protocol.Compile.Prover
public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Protocol.Compile.Rom.Prover
public import LeanVM.Prover.Assemble

-- LeanVM/Wire/HonestShape.lean
section

/-!
# The verifier program's openings are within the wire bounds

`Wired p shapes n Q`: along every run of `p`, from commitments of the shapes `shapes` (height,
width) and with at most `n` openings left, every opening asks `1` to `wireMaxQueries` positions
below `2^height` of a commitment of height at most `wireMaxHeight` and width at most
`wireMaxLeafWords` (`QueryShape`), there are at most `n` of them, and every value returned
satisfies `Q` at the shapes and the openings left then.

The leanVM verifier program is `Wired` from no commitment with `wireMaxPhases` openings left
(`wired_leanVmProgram`). Its only commitments are the stack's and the WHIR levels', its only
openings the WHIR levels', one per level; every phase before the stacked opening commits and
opens nothing (`NoOpen`). The bounds are decided over the `56` admissible ladders
(`ladder_wire`): at most `6` levels, `13` to `234` queries per level, query depths (the
commitments' heights) `9` to `26`, the stack's width `64` and the deeper levels' at most `32`.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

variable {α β : Type}

/-! ## Programs that commit and open nothing -/

/-- No `commit` and no `query` on any path (the recursion). -/
def NoOpenA : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoOpenA (k x)
  | .sample k => ∀ c, NoOpenA (k c)
  | .grind _ k => NoOpenA k
  | .commit _ _ _ => False
  | .query _ _ _ => False

/-- **No `commit` and no `query` on any path.** Irreducible: unfolding it on a large program would
evaluate the program. -/
@[irreducible] def NoOpen (p : VerifierProgram α) : Prop := NoOpenA p

theorem noOpen_iff (p : VerifierProgram α) : NoOpen p ↔ NoOpenA p := by
  unfold NoOpen; rfl

theorem NoOpenA.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoOpenA p)
    (hf : ∀ a, NoOpenA (f a)) : NoOpenA (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit _ _ _ _ => exact hp.elim
  | query _ _ _ _ => exact hp.elim

theorem NoOpen.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoOpen p)
    (hf : ∀ a, NoOpen (f a)) : NoOpen (p.bind f) :=
  (noOpen_iff _).2 (NoOpenA.bind ((noOpen_iff _).1 hp) fun a ↦ (noOpen_iff _).1 (hf a))

theorem noOpen_ret (a : α) : NoOpen (VerifierProgram.ret a) := (noOpen_iff _).2 trivial

theorem noOpen_fail : NoOpen (VerifierProgram.fail : VerifierProgram α) := (noOpen_iff _).2 trivial

theorem noOpen_readE : NoOpen VerifierProgram.readScalar := (noOpen_iff _).2 fun _ ↦ trivial

theorem noOpen_sampleE : NoOpen VerifierProgram.sampleChallenge :=
  (noOpen_iff _).2 fun _ ↦ trivial

theorem noOpen_grind (bits : ℕ) : NoOpen (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact noOpen_ret _
  · exact (noOpen_iff _).2 trivial

theorem noOpen_readN : ∀ n, NoOpen (VerifierProgram.readScalars n)
  | 0 => noOpen_ret _
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind (noOpen_readN n) fun _ ↦ noOpen_ret _

theorem noOpen_sampleN : ∀ n, NoOpen (VerifierProgram.sampleChallenges n)
  | 0 => noOpen_ret _
  | n + 1 => by
    simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq]
    exact NoOpen.bind noOpen_sampleE fun _ ↦ NoOpen.bind (noOpen_sampleN n) fun _ ↦ noOpen_ret _

theorem noOpen_require (c : Prop) [Decidable c] : NoOpen (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  · exact noOpen_ret _
  · exact noOpen_fail

theorem noOpen_liftOption (o : Option α) : NoOpen (liftOption o) := by
  cases o
  · exact noOpen_fail
  · exact noOpen_ret _

theorem noOpen_sumcheckRoundPoly (count : ℕ) (claim : E) (e : Option E) :
    NoOpen (sumcheckRoundPoly count claim e) := by
  cases e <;> (unfold sumcheckRoundPoly; simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq])
  · exact NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind (noOpen_readN _) fun _ ↦
      NoOpen.bind (noOpen_grind _) fun _ ↦ noOpen_ret _
  · exact NoOpen.bind (noOpen_readN _) fun _ ↦ NoOpen.bind (noOpen_grind _) fun _ ↦ noOpen_ret _

theorem noOpen_sumcheck (claim : E) (count : ℕ) : ∀ eqs : List (Option E),
    NoOpen (sumcheck claim count eqs) := by
  intro eqs
  induction eqs generalizing claim with
  | nil => exact noOpen_ret _
  | cons e eqs ih =>
    unfold sumcheck
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoOpen.bind (noOpen_sumcheckRoundPoly _ _ _) fun _ ↦ NoOpen.bind noOpen_sampleE
      fun _ ↦ NoOpen.bind (ih _) fun _ ↦ noOpen_ret _

/-- A search for `NoOpen` through binds, the primitives, matches and `if`s. -/
macro "no_open" : tactic => `(tactic| repeat (first
  | exact noOpen_ret _
  | exact noOpen_readE
  | exact noOpen_sampleE
  | exact noOpen_grind _
  | exact noOpen_readN _
  | exact noOpen_sampleN _
  | exact noOpen_require _
  | exact noOpen_liftOption _
  | exact noOpen_fail
  | exact (noOpen_iff _).2 trivial
  | exact noOpen_sumcheckRoundPoly _ _ _
  | exact noOpen_sumcheck _ _ _
  | (refine NoOpen.bind ?_ fun _ ↦ ?_)
  | (simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq])
  | split
  | (intro _)))

/-! ## The phases before the stacked opening -/

theorem noOpen_readSizes (bytecode : List K) : NoOpen (readAnnouncedSizes bytecode) := by
  unfold readAnnouncedSizes
  no_open

theorem noOpen_gkrStep (step : ℕ) (last : Bool) (s : GkrState) : NoOpen (gkrStep step last s) := by
  unfold gkrStep
  no_open

theorem noOpen_gkrLayers : ∀ (n : ℕ) (s : GkrState), NoOpen (gkrLayers n s)
  | 0, _ => noOpen_ret _
  | 1, s => by
    unfold gkrLayers
    simp only [VerifierProgram.bind_eq]
    exact NoOpen.bind (noOpen_gkrStep _ _ _) fun _ ↦ noOpen_gkrLayers 0 _
  | n + 2, s => by
    unfold gkrLayers
    split
    · simp only [VerifierProgram.bind_eq]
      exact NoOpen.bind (noOpen_gkrStep _ _ _) fun _ ↦ noOpen_gkrLayers (n + 1) _
    · simp only [VerifierProgram.bind_eq]
      exact NoOpen.bind (noOpen_gkrStep _ _ _) fun _ ↦ noOpen_gkrLayers n _

theorem noOpen_verifyGkr (depth : ℕ) : NoOpen (verifyGkrGrandProducts depth) := by
  unfold verifyGkrGrandProducts
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind noOpen_readE fun _ ↦
    NoOpen.bind (noOpen_gkrLayers _ _) fun _ ↦ noOpen_ret _

theorem noOpen_bytecodeShare (weights bytecodeLow : List E) :
    NoOpen (bytecodeShare weights bytecodeLow) := by
  unfold bytecodeShare
  no_open

theorem noOpen_verifyBusBalance (layout : Layout) :
    NoOpen (verifyBusBalance computedBytecodeValue layout) := by
  unfold verifyBusBalance computedBytecodeValue
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_require _) fun _ ↦ NoOpen.bind (noOpen_grind _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_sampleN _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ ?_
  refine NoOpen.bind (noOpen_verifyGkr _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_require _) fun _ ↦ NoOpen.bind (noOpen_readN _) fun _ ↦ ?_
  refine NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind noOpen_readE fun _ ↦ ?_
  refine NoOpen.bind (noOpen_bytecodeShare _ _) fun _ ↦ ?_
  no_open

theorem noOpen_tableTerms (cP fP point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim), NoOpen (tableTermsClaims cP fP point rows cursor final claims)
  | [], _, _, _ => noOpen_ret _
  | (table, height, forms, weight) :: rest, cursor, final, claims => by
    unfold tableTermsClaims
    simp only [VerifierProgram.bind_eq]
    exact NoOpen.bind (noOpen_readN _) fun _ ↦ noOpen_tableTerms cP fP point rest _ _ _

theorem noOpen_tablePhase (layout : Layout) (bus : BusResult) :
    NoOpen (tablePhaseClaims layout bus) := by
  unfold tablePhaseClaims tableSumcheckClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ ?_
  refine NoOpen.bind (NoOpen.bind (noOpen_sumcheck _ _ _) fun x ↦ ?_) fun _ ↦ noOpen_ret _
  obtain ⟨_, _⟩ := x
  refine NoOpen.bind (noOpen_tableTerms _ _ _ _ _ _ _) fun y ↦ ?_
  obtain ⟨_, _⟩ := y
  exact NoOpen.bind (noOpen_require _) fun _ ↦ noOpen_ret _

theorem noOpen_publicInputPhase (layout : Layout) (pi : Digest256) :
    NoOpen (publicInputPhase layout pi) := by
  unfold publicInputPhase
  no_open

theorem noOpen_keccakPackRounds : ∀ (rs : List E) (value : E),
    NoOpen (keccakPackRounds rs value)
  | [], _ => noOpen_ret _
  | r :: rs, value => by
    unfold keccakPackRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoOpen.bind (noOpen_sumcheckRoundPoly _ _ _) fun _ ↦ NoOpen.bind noOpen_sampleE
      fun _ ↦ NoOpen.bind (noOpen_keccakPackRounds rs _) fun _ ↦ noOpen_ret _

theorem noOpen_verifyKeccakLayer (logSteps step : ℕ) (claim : KeccakClaim) :
    NoOpen (verifyKeccakLayer logSteps step claim) := by
  rw [verifyKeccakLayer_packed]
  unfold verifyKeccakLayerPacked
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_readN _) fun _ ↦ NoOpen.bind (noOpen_require _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ ?_
  refine NoOpen.bind (noOpen_keccakPackRounds _ _) fun x ↦ ?_
  obtain ⟨_, _⟩ := x
  refine NoOpen.bind (noOpen_sumcheck _ _ _) fun y ↦ ?_
  obtain ⟨_, _⟩ := y
  refine NoOpen.bind (noOpen_readN _) fun _ ↦ NoOpen.bind (noOpen_require _) fun _ ↦ ?_
  exact NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind noOpen_sampleE fun _ ↦ noOpen_ret _

theorem noOpen_keccakLayers (logSteps : ℕ) (steps : List ℕ) :
    ∀ claim : KeccakClaim, NoOpen (keccakLayers logSteps steps claim) := by
  induction steps with
  | nil => intro _; exact noOpen_ret _
  | cons step steps ih =>
    intro claim
    unfold keccakLayers
    simp only [VerifierProgram.bind_eq]
    exact NoOpen.bind (noOpen_verifyKeccakLayer logSteps step claim) fun _ ↦ ih _

theorem noOpen_keccakOpen (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    NoOpen (keccakOpen logSteps claim first count value) := by
  unfold keccakOpen
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_sumcheck _ _ _) fun x ↦ ?_
  obtain ⟨_, _⟩ := x
  exact noOpen_ret _

theorem noOpen_verifyKeccak (logSteps : ℕ) (inst output : List E) :
    NoOpen (verifyKeccak logSteps inst output) := by
  have h1 : 1 < keccakSegments := by decide
  unfold verifyKeccak
  simp only [h1, ↓reduceIte]
  refine NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind (noOpen_sampleN _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_sampleN _) fun _ ↦ NoOpen.bind noOpen_readE fun _ ↦ ?_
  refine NoOpen.bind (noOpen_keccakLayers _ _ _) fun _ ↦ ?_
  -- `refine` names the `q_keccak` openings' programs only by a goal of their own: unified inside a
  -- bind, `keccakOpen` is unfolded.
  refine NoOpen.bind ?_ fun _ ↦ ?_
  · exact noOpen_keccakOpen _ _ _ _ _
  refine NoOpen.bind noOpen_readE fun _ ↦ NoOpen.bind (noOpen_require _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_ret _) fun _ ↦ NoOpen.bind (noOpen_sumcheck _ _ _) fun _ ↦ ?_
  refine NoOpen.bind ?_ fun _ ↦ ?_
  · exact noOpen_keccakOpen _ _ _ _ _
  exact NoOpen.bind (noOpen_readN _) fun _ ↦ NoOpen.bind (noOpen_require _) fun _ ↦ noOpen_ret _

theorem noOpen_keccakPhase (layout : Layout) (claims : List ColumnClaim) :
    NoOpen (keccakPhaseClaims layout claims) := by
  unfold keccakPhaseClaims
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_require _) fun _ ↦ NoOpen.bind (noOpen_verifyKeccak _ _ _) fun x ↦ ?_
  obtain ⟨_, _, _⟩ := x
  exact noOpen_ret _

theorem noOpen_ringSwitch (point s : List E) : NoOpen (ringSwitch point s) := by
  rw [ringSwitch_eq]
  exact NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind (noOpen_sampleN _) fun _ ↦ noOpen_liftOption _

/-- The phases between the stack's commitment and the stacked opening. -/
def claimsPhase (layout : Layout) (publicInput : Digest256) : VerifierProgram (List StackClaim) := do
  let bus ← verifyBusBalance computedBytecodeValue layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout publicInput
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaims layout (claims ++ publicClaims)
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  return ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout)

theorem noOpen_claimsPhase (layout : Layout) (pi : Digest256) : NoOpen (claimsPhase layout pi) := by
  unfold claimsPhase
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  refine NoOpen.bind (noOpen_verifyBusBalance _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_tablePhase _ _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_publicInputPhase _ _) fun _ ↦ ?_
  refine NoOpen.bind (noOpen_keccakPhase _ _) fun x ↦ ?_
  obtain ⟨cl, kp, ks⟩ := x
  exact NoOpen.bind (noOpen_ringSwitch _ _) fun _ ↦ noOpen_ret _

theorem noOpen_readOod (stackLog : ℕ) : NoOpen (readOod stackLog) := by
  rw [readOod_eq]
  exact NoOpen.bind (noOpen_grind _) fun _ ↦ NoOpen.bind (noOpen_sampleN _) fun _ ↦
    NoOpen.bind noOpen_readE fun _ ↦ noOpen_liftOption _

/-- The verifier program, regrouped: the sizes, the stack's commitment, its out-of-domain sample,
the claims, the stacked opening. -/
theorem leanVmProgram_regroup (bytecode : List K) (publicInput : Digest256) :
    leanVmVerifierProgram bytecode publicInput =
      (readAnnouncedSizes bytecode).bind fun ls ↦
      (commitStack ls.1.stackLog ls.2).bind fun _ ↦
      (readOod ls.1.stackLog).bind fun ood ↦
      (claimsPhase ls.1 publicInput).bind fun cl ↦
      (verifyStackedOpening ls.1.stackLog ls.2 (cl ++ [ood])).bind fun _ ↦
        VerifierProgram.ret true := by
  rw [leanVmProgram_eq]
  simp only [verifyExecutionClaims, claimsPhase, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, List.cons_append]

/-! ## The calculus -/

/-- **An opening within the wire bounds**: `1` to `wireMaxQueries` positions, below `2^height`, of
a commitment `(height, width)` of height at most `wireMaxHeight` and width at most
`wireMaxLeafWords`. -/
def QueryShape (shape : ℕ × ℕ) (positions : List ℕ) : Prop :=
  positions ≠ [] ∧ positions.length ≤ wireMaxQueries ∧ shape.1 ≤ wireMaxHeight ∧
    shape.2 ≤ wireMaxLeafWords ∧ ∀ q ∈ positions, q < 2 ^ shape.1

/-- **Openings within the wire bounds**: along every run of `p` from commitments of the shapes
`shapes`, with at most `n` openings left, every opening is within the bounds (`QueryShape`), there
are at most `n`, and every value returned satisfies `Q` at the shapes and openings left then. -/
def Wired : VerifierProgram α → List (ℕ × ℕ) → ℕ → (α → List (ℕ × ℕ) → ℕ → Prop) → Prop
  | .ret a, shapes, n, Q => Q a shapes n
  | .fail, _, _, _ => True
  | .read k, shapes, n, Q => ∀ x, Wired (k x) shapes n Q
  | .sample k, shapes, n, Q => ∀ c, Wired (k c) shapes n Q
  | .grind _ k, shapes, n, Q => Wired k shapes n Q
  | .commit height width k, shapes, n, Q => Wired k (shapes ++ [(height, width)]) n Q
  | .query i ps k, shapes, n, Q =>
    0 < n ∧ QueryShape (shapes.getD i (0, 0)) ps ∧ ∀ rows, Wired (k rows) shapes (n - 1) Q

namespace Wired

theorem mono {p : VerifierProgram α} {shapes : List (ℕ × ℕ)} {n : ℕ}
    {Q R : α → List (ℕ × ℕ) → ℕ → Prop} (h : Wired p shapes n Q)
    (hQR : ∀ a shapes' n', Q a shapes' n' → R a shapes' n') : Wired p shapes n R := by
  induction p generalizing shapes n with
  | ret a => exact hQR a shapes n h
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h
  | commit ht w k ih => exact ih h
  | query i ps k ih => exact ⟨h.1, h.2.1, fun r ↦ ih r (h.2.2 r)⟩

theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} {shapes : List (ℕ × ℕ)} {n : ℕ}
    {Q : α → List (ℕ × ℕ) → ℕ → Prop} {R : β → List (ℕ × ℕ) → ℕ → Prop}
    (hp : Wired p shapes n Q) (hf : ∀ a shapes' n', Q a shapes' n' → Wired (f a) shapes' n' R) :
    Wired (p.bind f) shapes n R := by
  induction p generalizing shapes n with
  | ret a => exact hf a shapes n hp
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact ih hp
  | query i ps k ih => exact ⟨hp.1, hp.2.1, fun r ↦ ih r (hp.2.2 r)⟩

/-- A program that commits and opens nothing keeps the shapes and the openings left. -/
theorem of_noOpenA : ∀ {p : VerifierProgram α} {shapes : List (ℕ × ℕ)} {n : ℕ}, NoOpenA p →
    Wired p shapes n fun a shapes' n' ↦ shapes' = shapes ∧ n' = n ∧ VerifierProgram.Returns p a := by
  intro p
  induction p with
  | ret a => intro shapes n _; exact ⟨rfl, rfl, .ret a⟩
  | fail => intro shapes n _; trivial
  | read k ih =>
    intro shapes n h x
    exact (ih x (h x)).mono fun a _ _ hr ↦ ⟨hr.1, hr.2.1, .read x hr.2.2⟩
  | sample k ih =>
    intro shapes n h x
    exact (ih x (h x)).mono fun a _ _ hr ↦ ⟨hr.1, hr.2.1, .sample x hr.2.2⟩
  | grind b k ih =>
    intro shapes n h
    exact (ih h).mono fun a _ _ hr ↦ ⟨hr.1, hr.2.1, .grind b hr.2.2⟩
  | commit _ _ _ _ => intro shapes n h; exact h.elim
  | query _ _ _ _ => intro shapes n h; exact h.elim

/-- A program that commits and opens nothing, followed by a wired one. -/
theorem no_bind {p : VerifierProgram α} {f : α → VerifierProgram β} {shapes : List (ℕ × ℕ)}
    {n : ℕ} {R : β → List (ℕ × ℕ) → ℕ → Prop} (hp : NoOpen p)
    (hf : ∀ a, VerifierProgram.Returns p a → Wired (f a) shapes n R) :
    Wired (p.bind f) shapes n R :=
  bind (of_noOpenA ((noOpen_iff _).1 hp)) fun a _ _ h ↦ h.1 ▸ h.2.1 ▸ hf a h.2.2

end Wired

/-! ## The WHIR ladders -/

/-- The levels from a message of `μ` variables are within the wire bounds: each queries `1` to
`wireMaxQueries` positions at a depth (its commitment's height) of `1` to `wireMaxHeight` bits,
and each deeper level's commitment is at most `wireMaxLeafWords` wide. -/
def levelsWired : ℕ → List Whir.Level → Bool
  | _, [] => true
  | μ, level :: rest =>
    decide (1 ≤ level.queries ∧ level.queries ≤ wireMaxQueries ∧
        1 ≤ μ - level.fold + level.logInvRate ∧ μ - level.fold + level.logInvRate ≤ wireMaxHeight) &&
      (match rest with
        | [] => true
        | next :: _ => decide (2 * 2 ^ next.fold ≤ wireMaxLeafWords)) &&
      levelsWired (μ - level.fold) rest

/-- The stack's commitment is at most `wireMaxLeafWords` wide. -/
def stackWired : List Whir.Level → Bool
  | [] => true
  | level :: _ => decide (2 ^ level.fold ≤ wireMaxLeafWords)

/-- **Every admissible ladder is within the wire bounds**: at most `wireMaxPhases` levels, each
within the bounds; decided over the `60` admissible pairs. -/
theorem ladder_wire (μ logInvRate : ℕ) (levels : List Whir.Level)
    (h : Whir.ladder μ logInvRate = some levels) :
    levels.length ≤ wireMaxPhases ∧ levelsWired μ levels = true ∧ stackWired levels = true := by
  by_cases hadm : Whir.Admissible μ logInvRate
  · have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible μ r →
        ∀ levels, Whir.ladder μ r = some levels →
          (decide (levels.length ≤ wireMaxPhases) && levelsWired μ levels &&
            stackWired levels) = true := by
      decide +kernel
    have hk := key μ (Nat.lt_succ_of_le hadm.2.1) logInvRate (Nat.lt_succ_of_le hadm.2.2.2)
      hadm levels h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    exact ⟨hk.1.1, hk.1.2, hk.2⟩
  · simp [Whir.ladder, hadm] at h

/-! ## The WHIR levels -/

theorem foldRound_returns (s : WhirState) {r : WhirState × FoldRound}
    (h : VerifierProgram.Returns (foldRound s) r) : r.1.alphas.length = s.alphas.length + 1 := by
  unfold foldRound at h
  repeat obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  rw [VerifierProgram.returns_ret h]
  simp

theorem foldRounds_returns : ∀ (n : ℕ) (s : WhirState) {r : WhirState × List FoldRound},
    VerifierProgram.Returns (foldRounds n s) r → r.1.alphas.length = s.alphas.length + n
  | 0, s, r, h => by
    have := VerifierProgram.returns_ret h
    subst this
    rfl
  | n + 1, s, r, h => by
    unfold foldRounds at h
    obtain ⟨c, hc, h⟩ := VerifierProgram.returns_bind h
    obtain ⟨d, hd, h⟩ := VerifierProgram.returns_bind h
    have h1 := foldRound_returns s hc
    have h2 := foldRounds_returns n _ hd
    rw [VerifierProgram.returns_ret h]
    simp only at h2 ⊢
    omega

theorem noOpen_foldRound (s : WhirState) : NoOpen (foldRound s) := by
  unfold foldRound
  no_open

theorem noOpen_foldRounds : ∀ (n : ℕ) (s : WhirState), NoOpen (foldRounds n s)
  | 0, _ => noOpen_ret _
  | n + 1, s => by
    unfold foldRounds
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    refine NoOpen.bind (noOpen_foldRound s) fun x ↦ ?_
    obtain ⟨_, _⟩ := x
    refine NoOpen.bind (noOpen_foldRounds n _) fun y ↦ ?_
    obtain ⟨_, _⟩ := y
    exact noOpen_ret _

theorem noOpen_sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    NoOpen (sampleQueriesAux depth fuel remaining)
  | 0, _ => noOpen_ret _
  | fuel + 1, remaining => by
    unfold sampleQueriesAux
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    split
    · exact noOpen_ret _
    · exact NoOpen.bind noOpen_sampleE fun _ ↦ NoOpen.bind
        (noOpen_sampleQueriesAux depth fuel _) fun _ ↦ noOpen_ret _

/-- The positions `sampleQueriesAux` returns: at most `remaining`, below `2^depth`, and at least
one when `1 ≤ remaining`, `1 ≤ depth ≤ 128` and there is fuel. -/
theorem sampleQueriesAux_returns (depth : ℕ) : ∀ (fuel remaining : ℕ) {qs : List ℕ},
    VerifierProgram.Returns (sampleQueriesAux depth fuel remaining) qs →
      qs.length ≤ remaining ∧ (∀ q ∈ qs, q < 2 ^ depth) ∧
        (1 ≤ fuel → 1 ≤ remaining → 1 ≤ depth → depth ≤ 128 → qs ≠ [])
  | 0, _, qs, h => by
    have := VerifierProgram.returns_ret h
    subst this
    simp
  | fuel + 1, remaining, qs, h => by
    unfold sampleQueriesAux at h
    split at h
    · have := VerifierProgram.returns_ret h
      subst this
      simp only [List.length_nil, Nat.zero_le, List.not_mem_nil, false_implies,
        implies_true, true_and]
      intro _ hr
      omega
    · obtain ⟨c, -, h⟩ := VerifierProgram.returns_bind h
      obtain ⟨rest, hrest, h⟩ := VerifierProgram.returns_bind h
      have := VerifierProgram.returns_ret h
      subst this
      obtain ⟨hl, hlt, -⟩ := sampleQueriesAux_returns depth fuel _ hrest
      refine ⟨?_, fun q hq ↦ ?_, fun _ _ hd1 hd2 ↦ ?_⟩
      · simp only [List.length_append, List.length_map, List.length_range]
        omega
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact hlt q hq
      · have h128 : 1 ≤ 128 / depth := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        have hn : 1 ≤ min (128 / depth) remaining := by omega
        intro he
        have := congrArg List.length he
        simp only [List.length_append, List.length_map, List.length_range, List.length_nil] at this
        omega

/-- **The WHIR levels are wired**: at level `index`, the shapes so far end with the current
level's commitment, of height `logN − |α| − fold + rate` and width at most `wireMaxLeafWords`, and
as many openings are left as levels. -/
theorem wired_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState) (shapes : List (ℕ × ℕ)) (n : ℕ),
      shapes.length = index + 1 → levels.length ≤ n →
      levelsWired (logN - s.alphas.length) levels = true →
      (∀ level ∈ levels.head?,
        (shapes.getD index (0, 0)).1 = logN - s.alphas.length - level.fold + level.logInvRate ∧
          (shapes.getD index (0, 0)).2 ≤ wireMaxLeafWords) →
      Wired (whirLevels logN laneFolds evaluateBasis index levels s) shapes n
        fun _ _ _ ↦ True
  | [], _, _, _, _, _, _, _, _ => trivial
  | level :: rest, index, s, shapes, n, hl, hn, hw, hh => by
    obtain ⟨hh1, hh2⟩ := hh level rfl
    simp only [levelsWired, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hq1, hq2, hd1, hd2⟩, hnext⟩, hrest⟩ := hw
    unfold whirLevels
    refine Wired.no_bind (noOpen_foldRounds _ _) fun r hr ↦ ?_
    obtain ⟨s', rounds⟩ := r
    have hf := foldRounds_returns _ _ hr
    simp only at hf
    have hdepth : logN - s'.alphas.length + level.logInvRate = (shapes.getD index (0, 0)).1 := by
      rw [hh1, hf]; omega
    have hn1 : 0 < n := by simp only [List.length_cons] at hn; omega
    have hq : ∀ queries, VerifierProgram.Returns
        (sampleQueries (logN - s'.alphas.length + level.logInvRate) level.queries) queries →
        QueryShape (shapes.getD index (0, 0)) queries := by
      intro queries hqs
      obtain ⟨hlen, hlt, hne⟩ := sampleQueriesAux_returns _ _ _ hqs
      rw [hdepth] at hlt hne
      exact ⟨hne hq1 hq1 (by rw [hh1]; omega) (by rw [hh1]; unfold wireMaxHeight at hd2; omega),
        hlen.trans hq2, by rw [hh1]; exact hd2, hh2, hlt⟩
    cases rest with
    | nil =>
      refine Wired.no_bind (noOpen_readN _) fun _ _ ↦ ?_
      refine Wired.no_bind (p := VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
        (noOpen_grind _) fun _ _ ↦ ?_
      refine Wired.no_bind (p := sampleQueries _ level.queries)
        (noOpen_sampleQueriesAux _ _ _) fun queries hqs ↦ ?_
      refine ⟨hn1, hq queries hqs, fun words ↦ ?_⟩
      refine Wired.no_bind (noOpen_ret words) fun _ _ ↦ ?_
      refine Wired.no_bind (noOpen_require _) fun _ _ ↦ ?_
      refine Wired.no_bind (noOpen_sumcheck _ _ _) fun r _ ↦ ?_
      obtain ⟨tail, claim⟩ := r
      exact (Wired.of_noOpenA ((noOpen_iff _).1 (noOpen_require _))).mono fun _ _ _ _ ↦ trivial
    | cons next rest' =>
      simp only [levelShape]
      simp only [decide_eq_true_eq] at hnext
      have hc : Wired (VerifierProgram.readCommitment (logN - s'.alphas.length - next.fold +
          next.logInvRate) (2 * 2 ^ next.fold)) shapes n
          (fun _ shapes' n' ↦ shapes' = shapes ++ [(logN - s'.alphas.length - next.fold +
            next.logInvRate, 2 * 2 ^ next.fold)] ∧ n' = n) :=
        ⟨rfl, rfl⟩
      refine Wired.bind hc fun _ _ _ e ↦ ?_
      obtain ⟨rfl, rfl⟩ := e
      have hgi : (shapes ++ [(logN - s'.alphas.length - next.fold + next.logInvRate,
          2 * 2 ^ next.fold)]).getD index (0, 0) = shapes.getD index (0, 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
      refine Wired.no_bind (noOpen_readN _) fun _ _ ↦ ?_
      refine Wired.no_bind (p := VerifierProgram.grindProofOfWork Whir.oodGrindingBits)
        (noOpen_grind _) fun _ _ ↦ ?_
      refine Wired.no_bind (noOpen_sampleN _) fun _ _ ↦ ?_
      refine Wired.no_bind noOpen_readE fun _ _ ↦ ?_
      refine Wired.no_bind (p := VerifierProgram.grindProofOfWork Whir.queryGrindingBits)
        (noOpen_grind _) fun _ _ ↦ ?_
      refine Wired.no_bind (p := sampleQueries _ level.queries)
        (noOpen_sampleQueriesAux _ _ _) fun queries hqs ↦ ?_
      refine Wired.no_bind (p := VerifierProgram.sampleChallenge) noOpen_sampleE fun lam _ ↦ ?_
      refine ⟨hn1, by rw [hgi]; exact hq queries hqs, fun words ↦ ?_⟩
      refine wired_whirLevels logN laneFolds evaluateBasis (next :: rest') (index + 1) _ _ _
        (by simp [hl]) (by simp only [List.length_cons] at hn ⊢; omega) ?_ fun lv hlv ↦ ?_
      · rw [glueLevel_alphas, hf]
        rw [show logN - (s.alphas.length + level.fold) = logN - s.alphas.length - level.fold by
          omega]
        exact hrest
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlv
        subst hlv
        rw [glueLevel_alphas]
        simp [List.getD_eq_getElem?_getD, hl, hnext]

/-- The stack's commitment: the shape of the ladder's first level. -/
theorem wired_commitStack (μ r : ℕ) (shapes : List (ℕ × ℕ)) (n : ℕ) :
    Wired (commitStack μ r) shapes n fun _ shapes' n' ↦ n' = n ∧ ∃ level rest,
      Whir.ladder μ r = some (level :: rest) ∧
        shapes' = shapes ++ [(μ - level.fold + level.logInvRate, 2 ^ level.fold)] := by
  rw [commitStack_eq]
  refine Wired.no_bind (noOpen_liftOption _) fun shape hc ↦ ?_
  have hs : commitShapeOf μ r = some shape := by
    unfold Verifier.liftOption at hc
    split at hc
    · cases hc
    · next a ha => rw [VerifierProgram.returns_ret hc]; exact ha
  obtain ⟨level, rest, hl, rfl⟩ := commitShapeOf_spec hs
  exact ⟨rfl, level, rest, hl, rfl⟩

/-- **The verifier program's openings are within the wire bounds**, from no commitment, with
`wireMaxPhases` openings left. -/
theorem wired_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    Wired (leanVmVerifierProgram bytecode publicInput) [] wireMaxPhases fun _ _ _ ↦ True := by
  rw [leanVmProgram_regroup]
  refine Wired.no_bind (noOpen_readSizes _) fun ls _ ↦ ?_
  refine Wired.bind (wired_commitStack _ _ [] _) fun _ shapes' n' hc ↦ ?_
  obtain ⟨rfl, level, rest, hcfg, rfl⟩ := hc
  obtain ⟨hlen, hlw, hsw⟩ := ladder_wire _ _ _ hcfg
  refine Wired.no_bind (noOpen_readOod _) fun _ _ ↦ ?_
  refine Wired.no_bind (noOpen_claimsPhase _ _) fun cl _ ↦ ?_
  refine Wired.bind (Q := fun _ _ _ ↦ True) ?_ fun _ _ _ _ ↦ trivial
  rw [verifyStackedOpening_nf]
  refine Wired.no_bind (noOpen_require _) fun _ _ ↦ ?_
  refine Wired.no_bind noOpen_sampleE fun _ _ ↦ ?_
  unfold verifyWhir
  refine Wired.no_bind (noOpen_liftOption _) fun config hc ↦ ?_
  have hc' : Whir.ladder ls.1.stackLog ls.2 = some config := by
    unfold Verifier.liftOption at hc
    split at hc
    · cases hc
    · next a ha => rw [VerifierProgram.returns_ret hc]; exact ha
  rw [hcfg] at hc'
  cases hc'
  refine wired_whirLevels _ _ _ _ 0 _ _ _ rfl hlen (by simpa using hlw) fun lv hlv ↦ ?_
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hlv
  subst hlv
  simp only [stackWired, decide_eq_true_eq] at hsw
  simp [hsw]

end LeanVM.Wire

end

end

-- LeanVM/Wire/HonestTree.lean
section

/-!
# One tree's openings are decodable

The honest prover opens a committed word's tree at the queried positions,
`ps.map (openingAt h ht word)` (`LeanVM.Protocol.Compile.openingAt`). The tree's node at level `l`
and position `j` is `honestNode h word l j` (the leaves at level `0`). Climbing an opening at
`q < 2^ht` for `l` levels reaches `honestNode h word l (q / 2^l)` (`climbTo_openingAt`), and its
`l`-th sibling is `honestNode h word l (sibling (q / 2^l))` (`getD_openingAt`); so two openings
through one node carry the same sibling and climb to the same digest there, and an opening's
sibling at a node another opening passes through is that opening's digest
(`phaseDecodable_openingAt`).

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.MerkleTree

section Generic

variable {D : Type} (hp : D → D → D) (N : ℕ → ℕ → D)
  (hN : ∀ l j, N (l + 1) j = hp (N l (2 * j)) (N l (2 * j + 1)))
include hN

theorem getElem_parents_honest {k l : ℕ} (level : Vector D (2 ^ (k + 1)))
    (hl : ∀ j (hj : j < 2 ^ (k + 1)), level[j] = N l j) :
    ∀ j (hj : j < 2 ^ k), (parents hp level)[j] = N (l + 1) j := by
  intro j hj
  rw [getElem_parents, hl, hl, hN]

/-- The path's `m`-th sibling is the tree's node at level `l + m`, next to the path's. -/
theorem getD_pathOfLevel_honest (d0 : D) :
    ∀ (k : ℕ) (level : Vector D (2 ^ k)) (l : ℕ) (i : Fin (2 ^ k)),
      (∀ j (hj : j < 2 ^ k), level[j] = N l j) → ∀ m < k,
        (pathOfLevel hp k level i).getD m d0 = N (l + m) (sibling (i.val / 2 ^ m))
  | 0, _, _, _, _, m, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, level, l, i, hl, 0, _ => by
    simp only [pathOfLevel, List.getD_cons_zero, Nat.add_zero, pow_zero, Nat.div_one]
    exact hl _ _
  | k + 1, level, l, i, hl, m + 1, hm => by
    simp only [pathOfLevel, List.getD_cons_succ]
    rw [getD_pathOfLevel_honest d0 k (parents hp level) (l + 1) _
      (getElem_parents_honest hp N hN level hl) m (by omega)]
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    congr 1
    omega

end Generic

variable (h : Bytes → Digest256)

/-- The node at level `l` and position `j` of the tree of `word` over `h` (leaves at level
`0`). -/
def honestNode (word : Word) : ℕ → ℕ → Digest256
  | 0, j => leafHash h (word j)
  | l + 1, j => nodeHash h (honestNode word l (2 * j)) (honestNode word l (2 * j + 1))

theorem honestNode_succ (word : Word) (l j : ℕ) :
    honestNode h word (l + 1) j =
      nodeHash h (honestNode h word l (2 * j)) (honestNode h word l (2 * j + 1)) := rfl

variable {h}

/-- **An honest opening's siblings** are the tree's nodes. -/
theorem getD_openingAt {ht : ℕ} {word : Word} {q : ℕ} (hq : q < 2 ^ ht) {l : ℕ} (hl : l < ht) :
    (openingAt h ht word q).path.getD l default =
      honestNode h word l (sibling (q / 2 ^ l)) := by
  have hmod : q % 2 ^ ht = q := Nat.mod_eq_of_lt hq
  have := getD_pathOfLevel_honest (nodeHash h) (honestNode h word) (honestNode_succ h word)
    default ht ((leavesOf ht word).map (leafHash h)) 0 ⟨q, hq⟩
    (fun j hj ↦ by simp [leavesOf, honestNode]) l hl
  simp only [Nat.zero_add] at this
  simp only [openingAt, path, hmod]
  exact this

/-- **An honest opening's climb** reaches the tree's node. -/
theorem climbTo_openingAt {ht : ℕ} {word : Word} {q : ℕ} (hq : q < 2 ^ ht) :
    ∀ {l : ℕ}, l ≤ ht → climbTo h (openingAt h ht word q) l = honestNode h word l (q / 2 ^ l)
  | 0, _ => by
    simp [climbTo, openingAt, honestNode, leafHash, Nat.mod_eq_of_lt hq]
  | l + 1, hl => by
    simp only [climbTo]
    rw [climbTo_openingAt hq (by omega), getD_openingAt hq (by omega),
      show (openingAt h ht word q).leafIndex = q from rfl, Nat.shiftRight_eq_div_pow,
      honestNode_succ, nodeHash, pow_succ, ← Nat.div_div_eq_div_mul]
    generalize q / 2 ^ l = x
    unfold sibling
    split
    · rw [show 2 * (x / 2) = x by omega]
    · rw [show 2 * (x / 2) = x - 1 by omega, show x - 1 + 1 = x by omega]

theorem sibling_eq_xor_one (x : ℕ) : sibling x = x ^^^ 1 := by
  unfold sibling
  split
  · exact (Nat.xor_one_of_even (Nat.even_iff.2 (by assumption))).symm
  · exact (Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega))).symm

/-- **One tree's openings are a decodable phase**: at positions below `2^ht`, nonempty and within
the decoding's bounds, of a word whose rows are `w` words. -/
theorem phaseDecodable_openingAt {ht w : ℕ} {word : Word} {ps : List ℕ}
    (hw : WellShaped w word) (hne : ps ≠ []) (hlen : ps.length ≤ wireMaxQueries)
    (hht : ht ≤ wireMaxHeight) (hwl : w ≤ wireMaxLeafWords) (hps : ∀ q ∈ ps, q < 2 ^ ht) :
    PhaseDecodable h (ps.map (openingAt h ht word)) ht w where
  nonempty := by simpa using hne
  queries_le := by simpa using hlen
  height_le := hht
  leafWords_le := hwl
  shape := by
    intro path hpath
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hpath
    exact ⟨length_path _ _ _ _, hw _⟩
  position_lt := by
    intro path hpath
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpath
    exact hps q hq
  same_position := by
    intro a ha b hb hab
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hb
    cases hab
    rfl
  same_node := by
    intro a ha b hb level hlevel hab
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hb
    simp only [show ∀ x, (openingAt h ht word x).leafIndex = x from fun _ ↦ rfl,
      Nat.shiftRight_eq_div_pow] at hab
    rw [climbTo_openingAt (hps q hq) hlevel.le, climbTo_openingAt (hps q' hq') hlevel.le,
      getD_openingAt (hps q hq) hlevel, getD_openingAt (hps q' hq') hlevel, hab]
    exact ⟨rfl, rfl⟩
  sibling_node := by
    intro a ha b hb level hlevel hab
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hb
    simp only [show ∀ x, (openingAt h ht word x).leafIndex = x from fun _ ↦ rfl,
      Nat.shiftRight_eq_div_pow] at hab
    rw [climbTo_openingAt (hps q' hq') hlevel.le, getD_openingAt (hps q hq) hlevel,
      sibling_eq_xor_one, hab]

end LeanVM.Wire

end

end

-- LeanVM/Wire/HonestRun.lean
section

/-!
# The honest prover's run

From a history whose strategy wins (`S.AcceptsFrom p hist`), with its commitments well shaped
and `p` wired from their shapes (`Wired`, `LeanVM.Wire.Honest`):

* `proveFrom_phases`: every phase of the honest prover's output (`proveFrom`) is the openings of
  one committed word's tree at positions within the bounds (`QueryShape`), at most as many phases
  as openings were left;
* `proveFrom_stream_le`: its stream is at most the program's cost (`VerifierProgram.Costs`), a
  read, a nonce and a root half each costing at least one.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.MerkleTree
open LeanVM.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash
  searchM findNonceM)

/-- The shapes (height, width) of a list of commitments. -/
def shapesOf (cs : List (ℕ × ℕ × Word)) : List (ℕ × ℕ) := cs.map fun c ↦ (c.1, c.2.1)

theorem commits_append_single_of {hist : List Ev} {e : Ev} (he : commits [e] = []) :
    commits (hist ++ [e]) = commits hist := by
  rw [commits_append, he, List.append_nil]

/-! ## The phases and the stream -/

section Pure

variable (h : Bytes → Digest256) (F : KeccakState → KeccakState) (S : Strategy) (fuel : ℕ)

/-- **The honest prover's phases**: each opens one committed word's tree at positions within the
wire bounds, the word well shaped, and there are at most as many as openings left. -/
theorem proveFrom_phases :
    ∀ (p : VerifierProgram Bool) (sp : Sponge) (hist : List Ev) (n : ℕ)
      {Q : Bool → List (ℕ × ℕ) → ℕ → Prop} {xs : List E} {os : List (List Opening)},
      S.AcceptsFrom p hist → (∀ c ∈ commits hist, WellShaped c.2.1 c.2.2) →
      Wired p (shapesOf (commits hist)) n Q →
      proveFrom h F S fuel p sp hist = some (xs, os) →
      os.length ≤ n ∧ ∀ phase ∈ os, ∃ (ht w : ℕ) (word : Word) (ps : List ℕ),
        phase = ps.map (openingAt h ht word) ∧ WellShaped w word ∧ QueryShape (ht, w) ps := by
  intro p
  induction p with
  | ret b =>
    intro sp hist n Q xs os _ _ _ hp
    simp only [proveFrom, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp
  | fail =>
    intro sp hist n Q xs os _ _ _ hp
    simp only [proveFrom, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp
  | read k ih =>
    intro sp hist n Q xs os hacc hws hw hp
    simp only [proveFrom, Option.map_eq_some_iff] at hp
    obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have hc := commits_append_single_of (hist := hist) (e := Ev.read (S.msg hist)) rfl
    refine ih _ _ _ n hacc (hc ▸ hws) (hc ▸ hw (S.msg hist)) hp
  | sample k ih =>
    intro sp hist n Q xs os hacc hws hw hp
    simp only [proveFrom] at hp
    have hc := commits_append_single_of (hist := hist) (e := Ev.sample (squeezeI F sp).1) rfl
    exact ih _ _ _ n (hacc _) (hc ▸ hws) (hc ▸ hw _) hp
  | grind bits k ih =>
    intro sp hist n Q xs os hacc hws hw hp
    simp only [proveFrom] at hp
    split at hp
    · cases hp
    · simp only [Option.map_eq_some_iff] at hp
      obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have hc := commits_append_single_of (hist := hist) (e := Ev.grind bits) rfl
      exact ih _ _ n hacc (hc ▸ hws) (hc ▸ hw) hp
  | commit ht w k ih =>
    intro sp hist n Q xs os hacc hws hw hp
    simp only [proveFrom, Option.map_eq_some_iff] at hp
    obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    have hc : commits (hist ++ [Ev.commit ht w (S.word hist)]) =
        commits hist ++ [(ht, w, S.word hist)] := by
      rw [commits_append]; rfl
    refine ih _ _ n (Q := Q) hacc.2 (fun c hcm ↦ ?_) ?_ hp
    · rw [hc] at hcm
      rcases List.mem_append.mp hcm with hcm | hcm
      · exact hws c hcm
      · simp only [List.mem_singleton] at hcm
        subst hcm
        exact hacc.1
    · rw [hc, shapesOf, List.map_append]
      exact hw
  | query i ps k ih =>
    intro sp hist n Q xs os hacc hws hw hp
    obtain ⟨rows, hrows, hacc'⟩ := hacc
    simp only [proveFrom] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      simp
    · next ht w' word hci =>
      simp only [Option.map_eq_some_iff] at hp
      obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, rfl⟩ := he
      have hrows' : rows = ps.map fun q ↦ word (q % 2 ^ ht) := by
        simp only [answer, hci, Option.map_some, Option.some.injEq] at hrows
        exact hrows.symm
      subst hrows'
      have hshape : (shapesOf (commits hist)).getD i (0, 0) = (ht, w') := by
        simp [shapesOf, List.getD_eq_getElem?_getD, hci]
      obtain ⟨hn, hq, hk⟩ := hw
      have hc := commits_append_single_of (hist := hist)
        (e := Ev.query (ps.map fun q ↦ word (q % 2 ^ ht))) rfl
      obtain ⟨hlen, hph⟩ := ih _ _ _ (n - 1) hacc' (hc ▸ hws) (hc ▸ hk _) hp
      refine ⟨by simp only [List.length_cons]; omega, fun phase hphase ↦ ?_⟩
      rcases List.mem_cons.mp hphase with rfl | hphase
      · exact ⟨ht, w', word, ps, rfl, hws _ (List.mem_of_getElem? hci), hshape ▸ hq⟩
      · exact hph phase hphase

/-- **The honest prover's stream is at most the program's cost.** -/
theorem proveFrom_stream_le {height : ℕ} {α : Type} :
    ∀ (p : VerifierProgram α) (sp : Sponge) (hist : List Ev) (n : ℕ) {Q : α → Prop}
      {xs : List E} {os : List (List Opening)},
      VerifierProgram.Costs height p n Q → proveFrom h F S fuel p sp hist = some (xs, os) →
      xs.length ≤ n := by
  intro p
  induction p with
  | ret b =>
    intro sp hist n Q xs os _ hp
    simp only [proveFrom, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    simp
  | fail =>
    intro sp hist n Q xs os _ hp
    simp only [proveFrom, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, -⟩ := hp
    simp
  | read k ih =>
    intro sp hist n Q xs os hc hp
    simp only [proveFrom, Option.map_eq_some_iff] at hp
    obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := ih _ _ _ _ (hc.2 _) hp
    simp only [List.length_cons]
    have := hc.1
    omega
  | sample k ih =>
    intro sp hist n Q xs os hc hp
    simp only [proveFrom] at hp
    have := ih _ _ _ _ (hc.2 _) hp
    omega
  | grind bits k ih =>
    intro sp hist n Q xs os hc hp
    simp only [proveFrom] at hp
    split at hp
    · cases hp
    · simp only [Option.map_eq_some_iff] at hp
      obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have := ih _ _ _ hc.2 hp
      simp only [List.length_cons]
      have := hc.1
      omega
  | commit ht w k ih =>
    intro sp hist n Q xs os hc hp
    simp only [proveFrom, Option.map_eq_some_iff] at hp
    obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have := ih _ _ _ hc.2.2 hp
    simp only [List.length_cons]
    have := hc.2.1
    omega
  | query i ps k ih =>
    intro sp hist n Q xs os hc hp
    simp only [proveFrom] at hp
    split at hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, -⟩ := hp
      simp
    · simp only [Option.map_eq_some_iff] at hp
      obtain ⟨⟨xs', os'⟩, hp, he⟩ := hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      have := ih _ _ _ _ (hc.2 _) hp
      omega

end Pure

end LeanVM.Wire

end

end

-- LeanVM/Wire/Honest.lean
section

@[expose] public section

/-!
# The honest prover's proofs are decodable

`Prover.proveWithHash`, on a valid execution within the cap at a valid rate, is the
specification's honest prover (`proveM`) at the execution's witness with the strategy
`leanVmProver` (`proveWithHash_eq_proveM`, from `corr_honestScript` as `prove_eq_honestComp`
uses it), in any monad; otherwise it makes no proof (`proveWithHash_eq_none`). The strategy wins
against every challenge (`runI_leanVmProgram`), so along its run every committed word is well
shaped (`Strategy.AcceptsFrom`), and the verifier program's openings are within the wire bounds
(`wired_leanVmProgram`). Hence (`proveFrom_phases`, `phaseDecodable_openingAt`,
`proveFrom_stream_le`):

* `proveWithHash_wireDecodable`: a proof of `Prover.proveWithHash (m := Id) h F` is
  `WireDecodable h`: its stream is at most `leanVmCost = 54825` elements, at most
  `wireMaxPhases` phases, each the openings of one tree over `h` within the bounds.

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open LeanVM.Prover (proveWithHash witness? witness?_spec isSome_witness?_iff corr_honestScript
  runScript_corr runScript_eq_proveM traceSizes traceWitness childFor_trace)

section Monadic

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
  {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {ρ : ℕ}

/-- **The honest prover is the specification's** at the execution's witness, in any monad: on a
valid execution within the cap at a valid rate, `proveWithHash` is `proveM` with the strategy
`leanVmProver` from the seed. -/
theorem proveWithHash_eq_proveM (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ 2 ^ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (fuel : ℕ) :
    proveWithHash H F prog input t ρ fuel =
      seedWithHash H F (bytecodeWords prog) (publicInputDigest input) >>= fun seed ↦
        proveM H F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
          (leanVmProver prog (traceSizes prog input t) ρ
            (stackOf prog (traceSizes prog input t) (traceWitness prog input t))) seed fuel := by
  obtain ⟨W, hW, hspec⟩ := witness?_spec hv hcap
  simp only [proveWithHash, hW, hρ, and_self, ↓reduceIte]
  refine congrArg (fun k : KeccakState → m (Option Proof) ↦
    seedWithHash H F (bytecodeWords prog) (publicInputDigest input) >>= k)
    (funext fun seed ↦ ?_)
  rw [runScript_corr H F fuel _ (corr_honestScript hv hcap hρ hspec) seed, runScript_eq_proveM]
  rfl

/-- **Otherwise the honest prover makes no proof.** -/
theorem proveWithHash_eq_none
    (h : ¬ (ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 ∧ 1 ≤ ρ ∧ ρ ≤ 4))
    (fuel : ℕ) : proveWithHash H F prog input t ρ fuel = pure none := by
  unfold proveWithHash
  cases hW : witness? prog input t with
  | none => rfl
  | some W =>
    have hs := (isSome_witness?_iff prog input t).mp (by rw [hW]; rfl)
    have hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4) := fun hρ ↦ h ⟨hs.1, hs.2, hρ⟩
    simp only [hρ, ↓reduceIte]

end Monadic

/-- The facts of the leanVM verifier program and the strategy `leanVmProver` the proofs below
use, on a valid execution within the cap at a valid rate: the strategy wins every interactive run
with well-shaped words, the program's openings are within the wire bounds, and its cost is at
most `leanVmCost`. Stated for any program equal to the verifier's, so that the proofs below work
on an abstract program (unfolding the concrete one is costly). -/
theorem leanVm_honest_facts {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} {ρ : ℕ} (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ 2 ^ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    ∃ P, P = leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input) ∧
      (∀ chal, runI P (leanVmProver prog (traceSizes prog input t) ρ
          (stackOf prog (traceSizes prog input t) (traceWitness prog input t))) chal =
          some true) ∧
      (∀ chal, shapedI P (leanVmProver prog (traceSizes prog input t) ρ
          (stackOf prog (traceSizes prog input t) (traceWitness prog input t))) chal) ∧
      Wired P [] wireMaxPhases (fun _ _ _ ↦ True) ∧ P.CostLE costHeight leanVmCost := by
  obtain ⟨⟨-, hw, hs, hadm, -⟩, -⟩ := childFor_trace hv hcap hρ
  have hq := m3Honest_stackOf hw hs
  -- The run's two parts are taken only once the program is abstract: under 4.35 a local of type
  -- `shapedI` on the concrete program makes the elaborator unfold it.
  have hr := fun chal ↦ runI_leanVmProgram (input := input) hadm hρ hq chal
  have hwi := wired_leanVmProgram (bytecodeWords prog) (publicInputDigest input)
  have hc := costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input)
  generalize hP : leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input) = P
    at hr hwi hc
  exact ⟨P, rfl, fun chal ↦ (hr chal).1, fun chal ↦ (hr chal).2, hwi, hc⟩

theorem id_run_eq {α : Type} (x : Id α) : Id.run x = x := rfl

/-- **The honest prover at `Id` is the pure prover** `prove` with the strategy `leanVmProver`,
from the seed. -/
theorem proveWithHash_id_eq_prove (h : Bytes → Digest256) (F : KeccakState → KeccakState)
    {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {ρ : ℕ}
    (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (fuel : ℕ) :
    Prover.proveWithHash (m := Id) h F prog input t ρ fuel =
      prove h F (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (leanVmProver prog (traceSizes prog input t) ρ
          (stackOf prog (traceSizes prog input t) (traceWitness prog input t)))
        (F (seedInput (h (versionTag ++ (bytecodeWords prog).flatMap K.toBytes))
          (publicInputDigest input))) fuel := by
  rw [proveWithHash_eq_proveM (m := Id) h F hv hcap hρ fuel]
  change Id.run (_ >>= _) = _
  rw [Id.run_bind, proveM_id, id_run_eq]
  rfl

section Abstract

variable {h : Bytes → Digest256} {F : KeccakState → KeccakState} {S : Strategy}
  {P : VerifierProgram Bool} {fuel : ℕ} {Q : Bool → List (ℕ × ℕ) → ℕ → Prop}

/-- **A proof of the pure honest prover is decodable**, for a winning strategy against a program
whose openings are within the wire bounds and whose cost is at most `leanVmCost`. -/
theorem prove_wireDecodable (h1 : ∀ chal, runI P S chal = some true)
    (h2 : ∀ chal, shapedI P S chal) (hw : Wired P [] wireMaxPhases Q)
    (hc : P.CostLE costHeight leanVmCost) {seed : KeccakState} {p : Proof}
    (hp : prove h F P S seed fuel = some p) : WireDecodable h p := by
  have hacc : S.AcceptsFrom P [] := Strategy.acceptsFrom_of_runFrom P [] h1 h2
  obtain ⟨⟨xs, os⟩, hpf, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hlen, hph⟩ := proveFrom_phases h F S fuel _ _ [] wireMaxPhases hacc
    (by simp [commits]) hw hpf
  have hxs := proveFrom_stream_le h F S fuel _ _ [] _ hc hpf
  have hcost : leanVmCost = 54825 := by decide
  refine ⟨lt_of_le_of_lt (hcost ▸ hxs) (by norm_num), hlen, fun phase hphase ↦ ?_⟩
  obtain ⟨ht, w, word, ps, rfl, hws, hne, hql, hht, hwl, hps⟩ := hph phase hphase
  exact ⟨ht, w, phaseDecodable_openingAt hws hne hql hht hwl hps⟩

end Abstract

/-- **The honest prover's proofs are decodable** with the hash they were proved with. -/
theorem proveWithHash_wireDecodable {h : Bytes → Digest256} {F : KeccakState → KeccakState}
    {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {ρ fuel : ℕ} {p : Proof}
    (hp : Prover.proveWithHash (m := Id) h F prog input t ρ fuel = some p) : WireDecodable h p := by
  by_cases hcond : ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 ∧ 1 ≤ ρ ∧ ρ ≤ 4
  · obtain ⟨hv, hcap, hρ⟩ := hcond
    rw [proveWithHash_id_eq_prove h F hv hcap hρ fuel] at hp
    obtain ⟨P, hP, h1, h2, hw, hc⟩ := leanVm_honest_facts hv hcap hρ
    rw [← hP] at hp
    exact prove_wireDecodable h1 h2 hw hc hp
  · rw [proveWithHash_eq_none (m := Id) h F hcond fuel] at hp
    cases hp

end LeanVM.Wire

end

end
