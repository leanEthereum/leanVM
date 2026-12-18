module

public import LeanVM.Pcs.Complete.CostCalls
public import LeanVM.Pcs.Complete.CostProgram
public import LeanVM.Protocol.Compile.Cost
public import LeanVM.Protocol.OpenWithHash

/-!
# The calls of the verifier's run

`calls_run`: the verifier's run of a program of cost `n` (`LeanPcs.run`) makes at most `n` calls of
the permutation, if the matrices of its commitments, and of the roots it starts from, have at most
`64` words a row (`WidthsLE`, which `widthsLE_whirLevels` proves of the levels of a valid ladder),
and heights at most those the cost allows. A read costs one, a challenge four, a proof of work
five, a commitment two and an opening `4 k (1 + height)`, and each makes at most so many calls
(`calls_openWith`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-! ## The calls of an opening -/

/-- `mapM` over a list of items of at most `c` calls each makes at most the length times `c`. -/
theorem calls_mapM_mem {α β : Type} (f : α → OracleComp KeccakCalls β) (c : ℕ) :
    ∀ l : List α, (∀ a ∈ l, Calls (f a) c) → Calls (l.mapM f) (l.length * c)
  | [], _ => by simpa using Calls.pure' (α := List β) [] 0
  | a :: l, hf => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Calls.mono (N := c + ((l.length * c) + 0)) ((hf a List.mem_cons_self).bind fun _ ↦
      (calls_mapM_mem f c l fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)).bind fun _ ↦
        Calls.pure' _ 0) (by omega)

/-- A list hashed with each element's position is the positions zipped with the hashes. -/
theorem mapM_tagged {α : Type} (idx : α → ℕ) (g : α → OracleComp KeccakCalls Digest320) :
    ∀ l : List α, (l.mapM fun a ↦ do pure (idx a, ← g a)) =
      (fun ds ↦ (l.map idx).zip ds) <$> l.mapM g
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, mapM_tagged idx g l, bind_assoc, pure_bind, map_bind, map_pure,
      bind_map_left, List.map_cons, List.zip_cons_cons]

/-- A level of an opening has at most a pair for each node. -/
theorem pairUp_length_le : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes)
    {pairs : List (ℕ × Digest320 × Digest320)} {rest : Bytes},
    pairUp nodes bytes = some (pairs, rest) → pairs.length ≤ nodes.length
  | [], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl
  | [(i, node)], bytes, pairs, rest, h => by
    rw [pairUp] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨s, b0⟩, hs, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact le_rfl
  | (i, node) :: (j, next) :: tl, bytes, pairs, rest, h => by
    rw [pairUp] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ps, b0⟩, hps, h⟩ := h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := pairUp_length_le tl bytes hps
      simp only [List.length_cons]
      omega
    · simp only [bind, Option.bind_eq_some_iff, pure] at h
      obtain ⟨⟨s, b0⟩, hs, ⟨ps, b1⟩, hps, h⟩ := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl := pairUp_length_le ((j, next) :: tl) b0 hps
      simp only [List.length_cons] at hl ⊢
      omega
termination_by nodes => nodes.length

/-- **Climbing `h` levels from at most `N` nodes makes at most `h N` calls**: a node a call. -/
theorem calls_climbLevels (N : ℕ) : ∀ (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    nodes.length ≤ N → Calls (climbLevels callKeccakF1600 height nodes bytes) (height * N)
  | 0, nodes, bytes, _ => by
    unfold climbLevels
    simpa using Calls.pure' _ 0
  | height + 1, nodes, bytes, hN => by
    unfold climbLevels
    rcases hpu : pairUp nodes bytes with _ | ⟨pairs, b0⟩
    · exact Calls.pure' _ _
    · have hlen := pairUp_length_le nodes bytes hpu
      simp only
      rw [show (pairs.mapM fun (x : ℕ × Digest320 × Digest320) ↦ match x with
            | (i, l, r) => do pure (i, ← hashPairWith callKeccakF1600 l r)) =
          (fun ds ↦ (pairs.map (·.1)).zip ds) <$>
            pairs.mapM fun p ↦ hashPairWith callKeccakF1600 p.2.1 p.2.2 from
        mapM_tagged (·.1) _ pairs, bind_map_left]
      refine Calls.mono (N := pairs.length * 1 + height * N)
        ((calls_mapM _ 1 (fun p ↦ calls_hashPair _ _) pairs).bind fun ds ↦
          calls_climbLevels N height _ b0 (by
            simp only [List.length_zip, List.length_map]; omega)) ?_
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_le_mul_right height (Nat.le_trans hlen hN)
      rw [Nat.mul_comm pairs.length height] at *
      omega

/-- **An opening of `k` positions of a tree of height `ht` makes at most `k (8 W / 136 + 1) + k ht`
calls**, over leaves of at most `W` words: a leaf hash for each distinct position, a node hash for
each of them and each level. -/
theorem calls_openWith (root : Digest320) (ht width row W : ℕ) (hw : width ≤ W) (hr : row ≤ W)
    (ps : List ℕ) (bytes : Bytes) :
    Calls (openWith callKeccakF1600 root ht width row ps bytes)
      (ps.length * (8 * W / 136 + 1) + ps.length * ht) := by
  unfold openWith
  dsimp only
  split
  · exact Calls.pure' _ _
  · next leaves b h =>
    have h' : readLeaves width row (distinctPositions ps) [] bytes = some (leaves, b) := h
    obtain ⟨new, hnew, hpos, hshape, -⟩ := readLeaves_eq_some _ h'
    rw [List.nil_append] at hnew
    subst hnew
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), hpos]
      exact length_distinctPositions_le ps
    rw [show (leaves.mapM fun (x : ℕ × List K) ↦ match x with
          | (q, leaf) => do pure (q, ← hashLeafWith callKeccakF1600 leaf)) =
        (fun ds ↦ (leaves.map (·.1)).zip ds) <$>
          leaves.mapM fun p ↦ hashLeafWith callKeccakF1600 p.2 from
      mapM_tagged (·.1) _ leaves, bind_map_left]
    have hleaves : Calls (leaves.mapM fun p ↦ hashLeafWith callKeccakF1600 p.2)
        (leaves.length * (8 * W / 136 + 1)) :=
      calls_mapM_mem _ _ leaves fun p hp ↦ by
        obtain ⟨words, hwl, he⟩ := hshape p hp
        exact calls_hashLeaf _ (W := W)
          (by rw [he, List.length_append, List.length_replicate, hwl]; omega)
    refine Calls.mono (N := leaves.length * (8 * W / 136 + 1) + (ht * ps.length + 0))
      (hleaves.bind fun ds ↦ (calls_climbLevels ps.length ht ((leaves.map (·.1)).zip ds) b (by
        simp only [List.length_zip, List.length_map]; omega)).bind fun r ↦ ?_) ?_
    · split
      · exact Calls.pure' _ _
      · split <;> exact Calls.pure' _ _
    · have := Nat.mul_le_mul_right (8 * W / 136 + 1) hlen
      have := Nat.mul_comm ht ps.length
      omega

/-! ## The programs whose commitments are short -/

/-- **Every commitment of the program has at most `W` words in a leaf.** -/
def WidthsLE {α : Type} (W : ℕ) : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, WidthsLE W (k x)
  | .sample k => ∀ c, WidthsLE W (k c)
  | .grind _ k => WidthsLE W k
  | .commit _ w _ k => w ≤ W ∧ WidthsLE W k
  | .query _ _ k => ∀ rows, WidthsLE W (k rows)

namespace WidthsLE

variable {α β : Type} {W : ℕ}

/-- A bind of two verifier programs within the width bound stays within it. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p)
    (hf : ∀ a, WidthsLE W (f a)) : WidthsLE W (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit h w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- Reading a scalar stays within the width bound. -/
theorem readE : WidthsLE W VerifierProgram.readScalar := fun _ ↦ trivial

/-- Sampling a challenge stays within the width bound. -/
theorem sampleE : WidthsLE W VerifierProgram.sampleChallenge := fun _ ↦ trivial

/-- Reading `n` scalars stays within the width bound. -/
theorem readN : ∀ n, WidthsLE W (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => bind readE fun _ ↦ bind (readN n) fun _ ↦ trivial

/-- Sampling `n` challenges stays within the width bound. -/
theorem sampleN : ∀ n, WidthsLE W (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => bind sampleE fun _ ↦ bind (sampleN n) fun _ ↦ trivial

/-- A proof-of-work grind stays within the width bound. -/
theorem grindP (bits : ℕ) : WidthsLE W (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> exact trivial

/-- Query openings stay within the width bound. -/
theorem queryP (i : ℕ) (ps : List ℕ) : WidthsLE W (VerifierProgram.queryOpenings i ps) :=
  fun _ ↦ trivial

/-- A requirement stays within the width bound. -/
theorem require (c : Prop) [Decidable c] : WidthsLE W (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> exact trivial

/-- Reading a commitment of width at most the bound stays within it. -/
theorem commitP {ht r w : ℕ} (hw : w ≤ W) : WidthsLE W (VerifierProgram.readCommitment ht w r) :=
  ⟨hw, trivial⟩

/-- A sumcheck round polynomial stays within the width bound. -/
theorem sumcheckRoundPoly (count : ℕ) (claim : E) (eq : Option E) :
    WidthsLE W (sumcheckRoundPoly count claim eq) := by
  cases eq with
  | none => exact bind readE fun _ ↦ bind (readN _) fun _ ↦ trivial
  | some e => exact bind (readN _) fun _ ↦ trivial

/-- A sumcheck stays within the width bound. -/
theorem sumcheck (count : ℕ) : ∀ (claim : E) (eqs : List (Option E)),
    WidthsLE W (sumcheck claim count eqs)
  | _, [] => trivial
  | claim, e :: es =>
    bind (sumcheckRoundPoly count claim e) fun _ ↦ bind sampleE fun _ ↦
      bind (sumcheck count _ es) fun _ ↦ trivial

/-- The fold rounds stay within the width bound. -/
theorem foldRounds (bits : ℕ) : ∀ (rounds : ℕ) (claim : E), WidthsLE W (foldRounds bits rounds claim)
  | 0, _ => trivial
  | rounds + 1, claim =>
    bind (sumcheckRoundPoly 3 claim none) fun _ ↦ bind (grindP bits) fun _ ↦
      bind sampleE fun _ ↦ bind (foldRounds bits rounds _) fun _ ↦ trivial

/-- The query sampling loop stays within the width bound. -/
theorem sampleQueriesAux (depth : ℕ) : ∀ (fuel remaining : ℕ),
    WidthsLE W (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    unfold Verifier.sampleQueriesAux
    split
    · exact trivial
    · exact bind sampleE fun _ ↦ bind (sampleQueriesAux depth fuel _) fun _ ↦ trivial

/-- Query sampling stays within the width bound. -/
theorem sampleQueries (depth count : ℕ) : WidthsLE W (sampleQueries depth count) :=
  sampleQueriesAux depth count count

end WidthsLE

/-- Every level after the first of the levels reads rows of at most `64` words. -/
def foldsLE : List Level → Prop
  | [] => True
  | [_] => True
  | _ :: next :: rest => 3 * 2 ^ next.whir.fold ≤ 64 ∧ foldsLE (next :: rest)

/-- A ladder within the height bound has folds within the bound. -/
theorem foldsLE_of_pcsHeightsLE (height : ℕ) :
    ∀ (levels : List Level) (mu : ℕ), pcsHeightsLE height mu levels = true → foldsLE levels
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | level :: next :: rest, mu, h => by
    simp only [pcsHeightsLE, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.2, foldsLE_of_pcsHeightsLE height (next :: rest) _ h.2⟩

/-- **The levels of the opening commit rows of at most `64` words**, on levels whose folds are
short. -/
theorem widthsLE_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : ℕ) (s : WhirState), foldsLE levels →
      WidthsLE 64 (whirLevels logN laneFolds evaluateBasis index levels s)
  | [], _, _, _ => by unfold whirLevels; exact trivial
  | ⟨level, bits⟩ :: rest, index, s, h => by
    unfold whirLevels
    refine WidthsLE.bind (WidthsLE.foldRounds _ _ _) fun r ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    cases rest with
    | nil =>
      refine WidthsLE.bind (WidthsLE.readN _) fun _ ↦ WidthsLE.bind (WidthsLE.grindP _) fun _ ↦
        WidthsLE.bind (WidthsLE.sampleQueries _ _) fun _ ↦ WidthsLE.bind (WidthsLE.queryP _ _)
        fun _ ↦ WidthsLE.bind (WidthsLE.require _) fun _ ↦ WidthsLE.bind
        (WidthsLE.sumcheck _ _ _) fun r ↦ ?_
      obtain ⟨tail, c⟩ := r
      exact WidthsLE.bind (WidthsLE.require _) fun _ ↦ trivial
    | cons next rest =>
      refine WidthsLE.bind (WidthsLE.commitP h.1) fun _ ↦ WidthsLE.bind (WidthsLE.sampleN _)
        fun _ ↦ WidthsLE.bind WidthsLE.readE fun _ ↦ WidthsLE.bind (WidthsLE.grindP _) fun _ ↦
        WidthsLE.bind (WidthsLE.sampleQueries _ _) fun _ ↦ WidthsLE.bind WidthsLE.sampleE
        fun _ ↦ WidthsLE.bind (WidthsLE.queryP _ _) fun _ ↦ ?_
      exact widthsLE_whirLevels logN laneFolds evaluateBasis (next :: rest) _ _ h.2

/-- **The opening's program commits rows of at most `64` words** on a ladder whose folds are
short. -/
theorem widthsLE_verifyWhir (levels : List Level) (n : ℕ) (point : List E) (value : E)
    (ood : List E) (oodValue : E) (h : foldsLE levels) :
    WidthsLE 64 (verifyWhir levels n point value ood oodValue) := by
  unfold verifyWhir
  exact WidthsLE.bind WidthsLE.sampleE fun _ ↦ widthsLE_whirLevels _ _ _ _ _ _ h

/-! ## The run -/

/-- **`run` makes at most `n` calls** on a program of cost `n` whose commitments, and the roots it
starts from, have at most `64` words a row and height at most `height`. -/
theorem calls_run (height : ℕ) {α : Type} :
    ∀ (P : VerifierProgram α) (s : PcsState) (n : ℕ) (Q : α → Prop), P.Costs height n Q →
      WidthsLE 64 P → (∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.1 ≤ 64 ∧ r.2.2.2 ≤ 64) →
      Calls (run callKeccakF1600 P s) n
  | .ret _, s, _, _, _, _, _ => by
    unfold run
    exact Calls.pure' _ _
  | .fail, s, _, _, _, _, _ => by
    unfold run
    exact Calls.pure' _ _
  | .read k, s, n, Q, hp, hW, hs => by
    unfold run
    split
    · have h1 := hp.1
      refine Calls.mono (N := 1 + (n - 1))
        ((calls_absorb _ _ _).bind fun sp ↦
          calls_run height _ _ (n - 1) Q (hp.2 _) (hW _) (by exact hs)) ?_
      omega
    · exact Calls.pure' _ _
  | .sample k, s, n, Q, hp, hW, hs => by
    unfold run
    have h1 := hp.1
    refine Calls.mono (N := 1 + (n - 4))
      ((calls_squeeze _).bind fun r ↦ ?_) ?_
    · obtain ⟨c, sp⟩ := r
      exact calls_run height (k c) _ (n - 4) Q (hp.2 _) (hW _) (by exact hs)
    · omega
  | .grind bits k, s, n, Q, hp, hW, hs => by
    unfold run
    split
    · have h1 := hp.1
      refine Calls.mono (N := 2 + (n - 5))
        ((calls_absorbNonce _ _).bind fun r ↦ ?_) ?_
      · obtain ⟨pow, sp⟩ := r
        dsimp only
        split
        · exact calls_run height k _ (n - 5) Q hp.2 hW (by exact hs)
        · exact Calls.pure' _ _
      · omega
    · exact Calls.pure' _ _
  | .commit ht w row k, s, n, Q, hp, hW, hs => by
    unfold run
    split
    · have h2 := hp.2.2.1
      refine Calls.mono (N := 1 + (1 + (n - 2)))
        ((calls_absorb _ _ _).bind fun sp ↦ (calls_absorb _ _ _).bind fun sp' ↦ ?_) ?_
      · dsimp only
        refine calls_run height k _ (n - 2) Q hp.2.2.2 hW.2 ?_
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hs r hr
        · rw [List.mem_singleton.mp hr]
          exact ⟨hp.1, hW.1, hp.2.1⟩
      · omega
    · exact Calls.pure' _ _
  | .query i ps k, s, n, Q, hp, hW, hs => by
    unfold run
    split
    · next root ht w row hroot =>
      obtain ⟨hht, hw, hr⟩ := hs _ (List.mem_of_getElem? hroot)
      dsimp only at hht hw hr
      have hle : VerifierProgram.openCost height ps.length ≤ n := hp.1
      have hO := calls_openWith root ht w row 64 hw hr ps s.proof
      refine Calls.mono (N := (ps.length * (8 * 64 / 136 + 1) + ps.length * ht) +
        (n - VerifierProgram.openCost height ps.length))
        (hO.bind fun o ↦ ?_) ?_
      · split
        · exact calls_run height (k _) _ _ Q (hp.2 _) (hW _) (by exact hs)
        · exact Calls.pure' _ _
      · have h3 : ps.length * ht ≤ ps.length * height := Nat.mul_le_mul_left _ hht
        have e : ps.length * (1 + height) = ps.length + ps.length * height := by ring
        have e2 : 8 * 64 / 136 = 3 := by norm_num
        unfold VerifierProgram.openCost at hle ⊢
        rw [e] at hle ⊢
        rw [e2]
        omega
    · exact Calls.pure' _ _

end LeanPcs.Complete

end
