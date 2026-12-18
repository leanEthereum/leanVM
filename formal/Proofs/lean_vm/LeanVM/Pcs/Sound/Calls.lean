module

public import LeanVM.Pcs.Sound.Verifier
public import LeanVM.Pcs.Ladder
public import LeanVM.Protocol.OpenWithHashC
public import Common.QueryCost

/-!
# The permutation calls of leanPCS's verifier: the counting

Worst-case counts of the permutation calls of the verifier's run (`runWithHashC kit`), over any
oracles whose hash costs the blocks of its padded message and whose permutation costs one:

* the pieces: the duplex, an absorption, a squeeze, a nonce, an opening (`openWithHashC_cost`);
* `PCost`: a worst-case budget of a program of the stock language, and the budget of leanPCS's
  `verifyWhir` (`whirCost`, `verifyWhir_cost`);
* the run within such a budget (`runWithHashC_cost`);
* the numbers at each valid shape (`checkShape_all`, `shape_budget`).
-/

@[expose] public section

namespace LeanPcs.VCalls

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open OracleComp OracleSpec

/-- The blocks of the padded message of `len` bytes, the permutation calls of its hash. -/
def blocks (len : Nat) : Nat := len / 136 + 1

/-- More bytes, no fewer blocks. -/
theorem blocks_mono {a b : Nat} (h : a ≤ b) : blocks a ≤ blocks b :=
  Nat.add_le_add_right (Nat.div_le_div_right h) 1

section Generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}

/-- A bind within a budget. -/
theorem cost_bind {α β : Type} {x : OracleComp spec α} {f : α → OracleComp spec β} {a b c : Nat}
    (hx : Common.QueryCostAtMost x w a) (hf : ∀ v, Common.QueryCostAtMost (f v) w b)
    (h : a + b ≤ c) : Common.QueryCostAtMost (x >>= f) w c :=
  (hx.bind hf).mono h

/-- A value costs nothing. -/
theorem cost_pure {α : Type} (a : α) (n : Nat) :
    Common.QueryCostAtMost (pure a : OracleComp spec α) w n :=
  Common.isWeightBound_pure a w n

/-- A list's `mapM` costs at most its length times the cost of one element. -/
theorem mapM_cost {β γ : Type} (f : β → OracleComp spec γ) (c : Nat) :
    ∀ l : List β, (∀ b ∈ l, Common.QueryCostAtMost (f b) w c) →
      Common.QueryCostAtMost (l.mapM f) w (l.length * c)
  | [], _ => by simpa using cost_pure [] 0
  | b :: l, h => by
    rw [List.mapM_cons]
    refine cost_bind (h b (by simp)) (fun _ ↦ cost_bind (mapM_cost f c l fun b hb ↦
      h b (by simp [hb])) (fun _ ↦ cost_pure _ 0) le_rfl) ?_
    simp only [List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- The costs of the oracles: a hash of `data` costs at most its blocks, a permutation call at
most one. -/
structure HashCost {dw : Nat} (w : ι → Nat) (S : Bytes → OracleComp spec (Digest dw))
    (F : KeccakState → OracleComp spec KeccakState) : Prop where
  hash : ∀ data : Bytes, Common.QueryCostAtMost (S data) w (blocks data.length)
  perm : ∀ x, Common.QueryCostAtMost (F x) w 1

/-! ## The sponge -/

variable {dw : Nat} {S : Bytes → OracleComp spec (Digest dw)}
  {F : KeccakState → OracleComp spec KeccakState}

/-- A duplexing costs one call. -/
theorem duplex_cost (hc : HashCost w S F) (sp : Sponge) : Common.QueryCostAtMost (duplex F sp) w 1 :=
  cost_bind (hc.perm _) (fun _ ↦ cost_pure _ 0) le_rfl

/-- An absorption costs at most one call. -/
theorem absorb_cost (hc : HashCost w S F) (sp : Sponge) (x : E) (t : Nat) :
    Common.QueryCostAtMost (absorb F sp x t) w 1 := by
  by_cases hp : sp.pending.length = rateScalars
  · simp only [absorb, hp, ite_true]
    exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl
  · simp only [absorb, hp, ite_false]
    exact cost_pure _ 1

/-- A squeeze costs at most one call. -/
theorem squeeze_cost (hc : HashCost w S F) (sp : Sponge) : Common.QueryCostAtMost (squeeze F sp) w 1 := by
  unfold squeeze
  split
  · exact cost_pure _ 1
  · exact cost_bind (duplex_cost hc sp) (fun _ ↦ cost_pure _ 0) le_rfl

/-- A nonce's absorption costs at most two calls. -/
theorem absorbNonce_cost (hc : HashCost w S F) (sp : Sponge) (x : E) :
    Common.QueryCostAtMost (absorbNonce F sp x) w 2 :=
  cost_bind (absorb_cost hc sp x _) (fun _ ↦ cost_bind (duplex_cost hc _)
    (fun _ ↦ cost_pure _ 0) le_rfl) le_rfl

/-! ## The openings -/

/-- The bytes of `l` words are `8` a word. -/
theorem flatMap_toBytes_length (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, kBytes_length, ih,
      List.length_cons]; omega

/-- The bytes of a digest of `dw` words are `8 dw`. -/
theorem digestBytes_length (d : Digest dw) : (Merkle.digestBytes d).length = 8 * dw := by
  unfold Merkle.digestBytes
  have : ∀ l : List UInt64, (l.flatMap wordBytes).length = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, wordBytes_length, ih,
        List.length_cons]; omega
  rw [this, Vector.length_toList]

/-- **An opening** of leaves of `width` words at `ps` in a tree of height `height` costs at most
`blocks (8 width) + height` for each position, when the digests are small enough for one block a
node. -/
theorem openWithHashC_cost (hS : ∀ data : Bytes, Common.QueryCostAtMost (S data) w (blocks data.length))
    (hdw : 16 * dw < 136) (root : Digest dw) (height width row : Nat)
    (hrow : row ≤ width) (ps : List Nat) (bytes : Bytes) :
    Common.QueryCostAtMost (openWithHashC S root height width row (fun _ leaf ↦ leaf) ps bytes) w
      (ps.length * (blocks (8 * width) + height)) := by
  rw [openWithHashC_eq]
  rcases hl : readLeavesC width row (fun _ leaf ↦ leaf) (distinctPositions ps) [] bytes with
    _ | ⟨leaves, b0⟩
  · exact (cost_pure _ 0).mono (Nat.zero_le _)
  · obtain ⟨new, hnew, hpos, hshape, -⟩ := readLeavesC_eq_some _ hl
    rw [List.nil_append] at hnew
    subst hnew
    have hlen : leaves.length ≤ ps.length := by
      rw [← List.length_map (f := (·.1)), hpos]
      exact length_distinctPositions_le ps
    simp only
    rw [show (leaves.mapM fun (x : ℕ × List K) ↦ match x with
          | (q, leaf) => do pure (q, ← S (leaf.flatMap K.toBytes))) =
        (fun ds ↦ (leaves.map (·.1)).zip ds) <$>
          leaves.mapM fun p ↦ S (p.2.flatMap K.toBytes) from
      mapM_tagged (·.1) _ leaves, bind_map_left]
    have h1 := Nat.mul_le_mul_right (blocks (8 * width)) hlen
    have h2 := Nat.mul_le_mul_left height hlen
    refine cost_bind (a := leaves.length * blocks (8 * width)) (b := height * leaves.length)
      (mapM_cost _ _ leaves fun p hp ↦ ?_) (fun ds ↦ ?_) (by rw [Nat.mul_add]; nlinarith)
    · obtain ⟨words, hw, he⟩ := hshape p hp
      have hp2 : p.2.length = width := by
        rw [he]; simp only [List.length_append, List.length_replicate, hw]; omega
      exact (hS _).mono (blocks_mono (by rw [flatMap_toBytes_length, hp2]))
    · refine cost_bind (a := height * leaves.length) (b := 0) ?_ (fun r ↦ ?_) (by omega)
      · exact Merkle.climbLevels_induction S (fun {_} x n ↦ Common.QueryCostAtMost x w n)
          (fun a ↦ cost_pure a 0) (fun x f a b hx hf ↦ cost_bind hx hf le_rfl)
          (fun x a b hab h ↦ h.mono hab)
          (fun l r ↦ (hS _).mono (by
            simp only [List.length_append, digestBytes_length, blocks]; omega))
          leaves.length height _ b0
          (by simp only [List.length_zip, List.length_map]; omega)
      · split
        · exact cost_pure _ _
        · split <;> exact cost_pure _ _

end Generic

/-! ## A budget for a program -/

/-- **A program within a budget**, for commitments of heights at most `H` and widths at most `W`:
on every path its moves cost at most `b` (a read or a sample one call, a grind two, a commitment
two, an opening at `p` positions `p (blocks (8 W) + H)`), its commitments have heights at most
`H`, rows at most their widths and widths at most `W`, and its value satisfies `post`. -/
def PCost (H W : Nat) {α : Type} (post : α → Prop) : VerifierProgram α → Nat → Prop
  | .ret a, _ => post a
  | .fail, _ => True
  | .read k, b => 1 ≤ b ∧ ∀ x, PCost H W post (k x) (b - 1)
  | .sample k, b => 1 ≤ b ∧ ∀ x, PCost H W post (k x) (b - 1)
  | .grind _ k, b => 2 ≤ b ∧ PCost H W post k (b - 2)
  | .commit height width row k, b => height ≤ H ∧ row ≤ width ∧ width ≤ W ∧ 2 ≤ b ∧
      PCost H W post k (b - 2)
  | .query _ ps k, b => ps.length * (blocks (8 * W) + H) ≤ b ∧
      ∀ leaves, PCost H W post (k leaves) (b - ps.length * (blocks (8 * W) + H))

namespace PCost

variable {H W : Nat} {α β : Type}

/-- A larger budget and a weaker value condition. -/
theorem mono {post post' : α → Prop} (hp : ∀ a, post a → post' a) :
    ∀ {P : VerifierProgram α} {b b' : Nat}, PCost H W post P b → b ≤ b' → PCost H W post' P b'
  | .ret a, _, _, h, _ => hp a h
  | .fail, _, _, _, _ => trivial
  | .read _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .sample _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩
  | .grind _ _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, mono hp h2 (by omega)⟩
  | .commit _ _ _ _, _, _, ⟨h0, h0', h0'', h1, h2⟩, hb =>
    ⟨h0, h0', h0'', by omega, mono hp h2 (by omega)⟩
  | .query _ _ _, _, _, ⟨h1, h2⟩, hb => ⟨by omega, fun x ↦ mono hp (h2 x) (by omega)⟩

/-- **A program, then a continuation**: the continuation runs on the rest of the budget. -/
theorem bind {Q : α → Prop} {post : β → Prop} {f : α → VerifierProgram β} :
    ∀ {P : VerifierProgram α} {a b : Nat}, PCost H W Q P a → a ≤ b →
      (∀ x, Q x → PCost H W post (f x) (b - a)) → PCost H W post (P >>= f) b
  | .ret x, a, b, h, _, hf => (hf x h).mono (fun _ h ↦ h) (by omega)
  | .fail, _, _, _, _, _ => trivial
  | .read k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .sample k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .grind _ k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, bind h2 (by omega) fun y hy ↦
      (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .commit _ _ _ k, a, b, ⟨h0, h0', h0'', h1, h2⟩, hab, hf => ⟨h0, h0', h0'', by omega,
      bind h2 (by omega) fun y hy ↦ (hf y hy).mono (fun _ h ↦ h) (by omega)⟩
  | .query _ _ k, a, b, ⟨h1, h2⟩, hab, hf => ⟨by omega, fun x ↦ bind (h2 x) (by omega)
      fun y hy ↦ (hf y hy).mono (fun _ h ↦ h) (by omega)⟩

end PCost

section Pieces

variable {H W : Nat}

/-- A read. -/
theorem readScalar_cost : PCost H W (fun _ ↦ True) VerifierProgram.readScalar 1 :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- A sample. -/
theorem sampleChallenge_cost : PCost H W (fun _ ↦ True) VerifierProgram.sampleChallenge 1 :=
  ⟨le_rfl, fun _ ↦ trivial⟩

/-- `n` reads. -/
theorem readScalars_cost : ∀ n,
    PCost H W (fun _ ↦ True) (VerifierProgram.readScalars n) n
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.readScalars]
    refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
    exact PCost.bind (readScalars_cost n) (by omega) fun _ _ ↦ trivial

/-- `n` samples. -/
theorem sampleChallenges_cost : ∀ n,
    PCost H W (fun _ ↦ True) (VerifierProgram.sampleChallenges n) n
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.sampleChallenges]
    refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
    exact PCost.bind (sampleChallenges_cost n) (by omega) fun _ _ ↦ trivial

/-- A grind, or nothing at `0` bits. -/
theorem grindProofOfWork_cost (bits : Nat) :
    PCost H W (fun _ ↦ True) (VerifierProgram.grindProofOfWork bits) 2 := by
  unfold VerifierProgram.grindProofOfWork
  split
  · trivial
  · exact ⟨le_rfl, trivial⟩

/-- A check costs nothing. -/
theorem require_cost (p : Prop) [Decidable p] :
    PCost H W (fun _ ↦ True) (VerifierProgram.require p) 0 := by
  unfold VerifierProgram.require
  split <;> trivial

/-- A sumcheck of `k` plain rounds of degree two: two reads and a sample a round. -/
theorem sumcheck_cost : ∀ (k : Nat) (claim : E),
    PCost H W (fun _ ↦ True) (sumcheck claim 3 (List.replicate k none)) (3 * k)
  | 0, _ => trivial
  | k + 1, claim => by
    rw [List.replicate_succ, sumcheck]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2) ?_ (by omega) fun _ _ ↦ ?_
    · rw [sumcheckRoundPoly]
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      exact PCost.bind (readScalars_cost 1) (by omega) fun _ _ ↦ trivial
    · refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
      exact PCost.bind (sumcheck_cost k _) (by omega) fun _ _ ↦ trivial

/-- The loop of `sampleQueries`: a sample a round, at most `remaining` positions. -/
theorem sampleQueriesAux_cost (depth : Nat) : ∀ (fuel remaining : Nat),
    PCost H W (fun qs : List Nat ↦ qs.length ≤ remaining) (sampleQueriesAux depth fuel remaining)
      fuel
  | 0, _ => Nat.zero_le _
  | fuel + 1, remaining => by
    rw [sampleQueriesAux]
    split
    · exact Nat.zero_le _
    · refine PCost.bind sampleChallenge_cost (by omega) fun x _ ↦ ?_
      refine PCost.bind (sampleQueriesAux_cost depth fuel _) (by omega) fun rest hrest ↦ ?_
      show _ ≤ _
      simp only [List.length_append, List.length_map, List.length_range]
      omega

/-- **The query positions**: one sample a round, at most `count` positions. -/
theorem sampleQueries_cost (depth count : Nat) :
    PCost H W (fun qs : List Nat ↦ qs.length ≤ count) (sampleQueries depth count) count :=
  sampleQueriesAux_cost depth count count

/-- The fold rounds of a level: two reads, a grind and a sample a round, `rounds` challenges. -/
theorem foldRounds_cost (bits : Nat) : ∀ (rounds : Nat) (claim : E),
    PCost H W (fun r : List E × E ↦ r.1.length = rounds) (foldRounds bits rounds claim)
      (5 * rounds)
  | 0, _ => rfl
  | rounds + 1, claim => by
    rw [foldRounds]
    refine PCost.bind (Q := fun _ ↦ True) (a := 2) ?_ (by omega) fun _ _ ↦ ?_
    · rw [sumcheckRoundPoly]
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      exact PCost.bind (readScalars_cost 1) (by omega) fun _ _ ↦ trivial
    · refine PCost.bind (grindProofOfWork_cost bits) (by omega) fun _ _ ↦ ?_
      refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind (foldRounds_cost bits rounds _) (by omega) fun r hr ↦ ?_
      show r.1.length + 1 = rounds + 1
      omega

end Pieces

/-! ## The verifier's program -/

/-- **The moves of the levels of `verifyWhir`** after `a` folds, on `2^n` words, for commitments
of heights at most `H` and widths at most `W`: the fold rounds, then for a level before the last
the next commitment, the out-of-domain point (`μ` samples after the folds), the value, the grind,
the queries' samples, `λ` and the openings, and for the last level the `2^μ` scalars, the grind,
the queries' samples, the openings and the sumcheck on the `μ` variables left. -/
def whirCost (H W n : Nat) : Nat → List Level → Nat
  | _, [] => 0
  | a, [level] => 5 * level.whir.fold + 2 ^ (n - (a + level.whir.fold)) + 2 + level.whir.queries +
      level.whir.queries * (blocks (8 * W) + H) + 3 * (n - (a + level.whir.fold))
  | a, level :: next :: rest => 5 * level.whir.fold + 2 + (n - (a + level.whir.fold)) + 1 + 2 +
      level.whir.queries + 1 + level.whir.queries * (blocks (8 * W) + H) +
      whirCost H W n (a + level.whir.fold) (next :: rest)

/-- Whether the commitments of `levels`, after `a` folds on `2^n` words, have heights at most
`H`. -/
def heightsOk (H n : Nat) : Nat → List Level → Bool
  | _, [] => true
  | _, [_] => true
  | a, level :: next :: rest => decide (levelHeight (n - (a + level.whir.fold)) next.whir ≤ H) &&
      heightsOk H n (a + level.whir.fold) (next :: rest)

/-- **The verifier's program of the opening** within `whirCost`, for levels whose commitments have
heights at most `H` and whose later commitments have leaves of at most `64` words. -/
theorem whirLevels_cost (H n : Nat) (laneFolds : Nat) (evaluateBasis : List E → E) :
    ∀ (levels : List Level) (index : Nat) (s : WhirState) (a : Nat),
      s.alphas.length = a → heightsOk H n a levels = true →
      (∀ l ∈ levels.tail, 3 * 2 ^ l.whir.fold ≤ 64) →
      PCost H 64 (fun _ ↦ True) (LeanPcs.whirLevels n laneFolds evaluateBasis index levels s)
        (whirCost H 64 n a levels) := by
  intro levels
  induction levels with
  | nil => intros; exact trivial
  | cons L rest ih =>
    intro index s a ha hho hw
    obtain ⟨level, bits⟩ := L
    cases rest with
    | nil =>
      rw [LeanPcs.whirLevels]
      simp only [whirCost]
      have z1 := Nat.zero_le (2 ^ (n - (a + level.fold)))
      refine PCost.bind (foldRounds_cost bits level.fold s.claim) (by omega) fun r hr' ↦ ?_
      obtain ⟨alphas, claim⟩ := r
      dsimp only at hr' ⊢
      simp only [List.length_append, ha, hr']
      refine PCost.bind (readScalars_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sampleQueries_cost _ _) (by omega) fun queries hq ↦ ?_
      have hm := Nat.mul_le_mul_right (blocks (8 * 64) + H) hq
      have z3 := Nat.zero_le (queries.length * (blocks (8 * 64) + H))
      refine PCost.bind (Q := fun _ ↦ True) (a := queries.length * (blocks (8 * 64) + H))
        ⟨le_rfl, fun _ ↦ trivial⟩ (by omega) fun _ _ ↦ ?_
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sumcheck_cost _ _) (by omega) fun r _ ↦ ?_
      obtain ⟨tail, claim'⟩ := r
      dsimp only
      refine PCost.bind (require_cost _) (by omega) fun _ _ ↦ ?_
      exact trivial
    | cons next rest' =>
      obtain ⟨nlevel, nbits⟩ := next
      rw [LeanPcs.whirLevels]
      simp only [whirCost]
      have z2 := Nat.zero_le (level.queries * (blocks (8 * 64) + H))
      refine PCost.bind (foldRounds_cost bits level.fold s.claim) (by omega) fun r hr' ↦ ?_
      obtain ⟨alphas, claim⟩ := r
      dsimp only at hr' ⊢
      simp only [List.length_append, ha, hr']
      simp only [heightsOk, Bool.and_eq_true, decide_eq_true_eq] at hho
      obtain ⟨hh, hho⟩ := hho
      have hnw := hw ⟨nlevel, nbits⟩ (by simp)
      simp only at hnw
      refine PCost.bind (Q := fun _ ↦ True) (a := 2)
        ⟨hh, le_rfl, hnw, le_rfl, trivial⟩ (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sampleChallenges_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind readScalar_cost (by omega) fun _ _ ↦ ?_
      refine PCost.bind (grindProofOfWork_cost _) (by omega) fun _ _ ↦ ?_
      refine PCost.bind (sampleQueries_cost _ _) (by omega) fun queries hq ↦ ?_
      refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
      have hm := Nat.mul_le_mul_right (blocks (8 * 64) + H) hq
      have z3 := Nat.zero_le (queries.length * (blocks (8 * 64) + H))
      refine PCost.bind (Q := fun _ ↦ True) (a := queries.length * (blocks (8 * 64) + H))
        ⟨le_rfl, fun _ ↦ trivial⟩ (by omega) fun _ _ ↦ ?_
      refine (ih (index + 1) _ (a + level.fold) (by simp [glueLevel, ha, hr']) hho
        (fun l hl ↦ hw l (List.mem_cons_of_mem _ (by simpa using hl)))).mono (fun _ h ↦ h) (by omega)

/-- **The verifier's program** within `1 + whirCost`. -/
theorem verifyWhir_cost (H : Nat) (levels : List Level) (n : Nat) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) (hr : heightsOk H n 0 levels = true)
    (hw : ∀ l ∈ levels.tail, 3 * 2 ^ l.whir.fold ≤ 64) :
    PCost H 64 (fun _ ↦ True) (verifyWhir levels n point value oodPoint oodValue)
      (1 + whirCost H 64 n 0 levels) := by
  unfold verifyWhir
  refine PCost.bind sampleChallenge_cost (by omega) fun _ _ ↦ ?_
  exact (whirLevels_cost H n _ _ levels 0 _ 0 rfl hr hw).mono (fun _ h ↦ h) (by omega)

/-! ## The run -/

/-- **A root a run holds** has a height at most `H`, a row of at most its width and a width at
most `W`. -/
def RootOk (H W : Nat) {dw : Nat} (r : Digest dw × Nat × Nat × Nat) : Prop :=
  r.2.1 ≤ H ∧ r.2.2.2 ≤ r.2.2.1 ∧ r.2.2.1 ≤ W

section Run

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat} {dw : Nat}
  {S : Bytes → OracleComp spec (Digest dw)} {F : KeccakState → OracleComp spec KeccakState}

/-- **A run of a program within its budget** costs at most the budget, from a state whose roots are
within `H` and `W`, whatever history it carries. -/
theorem runWithHashC_cost (hc : HashCost w S F) (hdw : 16 * dw < 136) (kit : HashKit dw)
    (H W : Nat) {α : Type} (post : α → Prop) :
    ∀ (P : VerifierProgram α) (s : RunState dw) (h : List Ev) (b : Nat),
      PCost H W post P b → (∀ r ∈ s.roots, RootOk H W r) →
      Common.QueryCostAtMost (runWithHashC kit Completion.stock S F P s h) w b := by
  intro P
  induction P with
  | ret a => intros; exact cost_pure _ _
  | fail => intros; exact cost_pure _ _
  | read k ih =>
    intro s h b hP hr
    obtain ⟨hb, hk⟩ := hP
    simp only [runWithHashC]
    split
    · rename_i x rest hs hg
      exact cost_bind (a := 1) (b := b - 1) (absorb_cost hc _ _ _)
        (fun sp ↦ ih x _ _ (b - 1) (hk x) hr) (by omega)
    · exact cost_pure _ _
  | sample k ih =>
    intro s h b hP hr
    obtain ⟨hb, hk⟩ := hP
    simp only [runWithHashC]
    refine cost_bind (a := 1) (b := b - 1) (squeeze_cost hc _) (fun r ↦ ?_) (by omega)
    obtain ⟨c, sp⟩ := r
    exact ih c _ _ (b - 1) (hk c) hr
  | grind bits k ih =>
    intro s h b hP hr
    obtain ⟨hb, hk⟩ := hP
    simp only [runWithHashC]
    split
    · rename_i n rest hs hg
      refine cost_bind (a := 2) (b := b - 2) (absorbNonce_cost hc _ _) (fun r ↦ ?_) (by omega)
      obtain ⟨pow, sp⟩ := r
      dsimp only
      split
      · exact ih _ _ (b - 2) hk hr
      · exact cost_pure _ _
    · exact cost_pure _ _
  | commit height width row k ih =>
    intro s h b hP hr
    obtain ⟨h1, h2, h3, hb, hk⟩ := hP
    simp only [runWithHashC]
    split
    · rename_i root rest hs hg
      refine cost_bind (a := 1) (b := b - 1) (absorb_cost hc _ _ _) (fun sp0 ↦ ?_) (by omega)
      refine cost_bind (a := 1) (b := b - 2) (absorb_cost hc _ _ _) (fun sp1 ↦ ?_) (by omega)
      refine ih _ _ (b - 2) hk fun r hrr ↦ ?_
      rcases List.mem_append.1 hrr with hrr | hrr
      · exact hr r hrr
      · obtain rfl := List.mem_singleton.1 hrr
        exact ⟨h1, h2, h3⟩
    · exact cost_pure _ _
  | query i ps k ih =>
    intro s h b hP hr
    obtain ⟨hq, hk⟩ := hP
    simp only [runWithHashC]
    split
    · rename_i root height width row hri
      obtain ⟨hh, hrow, hww⟩ := hr _ (List.mem_of_getElem? hri)
      have ho := openWithHashC_cost hc.hash hdw root height width row hrow ps s.proof
      have hle : ps.length * (blocks (8 * width) + height) ≤
          ps.length * (blocks (8 * W) + H) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (blocks_mono (Nat.mul_le_mul_left _ hww)) hh)
      refine cost_bind (a := ps.length * (blocks (8 * W) + H))
        (b := b - ps.length * (blocks (8 * W) + H)) (ho.mono hle) (fun r ↦ ?_) (by omega)
      rcases r with _ | ⟨openings, rest⟩
      · exact cost_pure _ _
      · exact ih _ _ _ _ (hk _) hr
    · exact cost_pure _ _

end Run


/-! ## The verifier of an opening -/

/-- The bytes of `l` elements of `E` are `24` an element. -/
theorem flatMap_elementBytes_length (l : List E) :
    (l.flatMap LeanPcs.elementBytes).length = 24 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
      LeanPcs.elementBytes, List.length_reverse, E.toBytes, kBytes_length]
    omega

/-- An element of `E` is `24` bytes. -/
theorem elementBytes_length (x : E) : (LeanPcs.elementBytes x).length = 24 := by
  simp only [LeanPcs.elementBytes, List.length_reverse, E.toBytes, List.length_append,
    kBytes_length]

/-- A claim's bytes: `90 + 24 n`. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 90 + 24 * shape.n := by
  have h : (LeanPcs.digestBytes commitment.root).length = 8 * 5 :=
    digestBytes_length (dw := 5) commitment.root
  simp only [claimBytes, Commitment.bytes, List.length_append, flatMap_elementBytes_length,
    Vector.length_toList, h, elementBytes_length, List.length_cons, List.length_nil]
  omega

section Verify

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
  {S : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
  {Kc : Bytes → OracleComp spec Digest256}

/-- **The out-of-domain point** costs one block for each of its `n` coordinates. -/
theorem oodPointWithHash_cost (hK : ∀ data : Bytes, Common.QueryCostAtMost (Kc data) w
    (blocks data.length)) (shape : Shape) (root : Digest320) :
    Common.QueryCostAtMost (oodPointWithHash Kc shape root) w shape.n := by
  unfold oodPointWithHash
  have h := mapM_cost (w := w) (fun b : Nat ↦ do
      let digest ← Kc ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ LeanPcs.digestBytes root ++ [b.toUInt8])
      pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24)))) 1
    (List.range shape.n) fun b _ ↦ by
      refine cost_bind ((hK _).mono ?_) (fun _ ↦ cost_pure _ 0) le_rfl
      have hd : (LeanPcs.digestBytes root).length = 8 * 5 :=
        digestBytes_length (dw := 5) root
      have hs : "leanPCS-ood".toUTF8.toList.length = 11 := by decide +kernel
      simp only [blocks, List.length_append, hs, hd, List.length_cons, List.length_nil]
      omega
  rwa [List.length_range, Nat.mul_one] at h

/-- **The claim's seed** costs the blocks of the claim's bytes and one call. -/
theorem claimSeedWithHash_cost (hc : HashCost w S F) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    Common.QueryCostAtMost (claimSeedWithHash S F shape commitment claim) w
      (blocks (90 + 24 * shape.n) + 1) :=
  cost_bind (by
    have := hc.hash (claimBytes shape commitment claim)
    rwa [claimBytes_length] at this) (fun _ ↦ hc.perm _) le_rfl

end Verify

/-! ## The numbers at each shape -/

/-- The bound on the heights of the commitments of a shape: level `0`'s, `n - ℓ_0 + ν_0`, at most
`n + ν_0`. -/
def heightBound (n logInvRate : Nat) : Nat := n + logInvRate

/-- **The calls of the verifier at `levels`**, at most: the out-of-domain point, the seed, and the
run. -/
def totalCalls (n logInvRate : Nat) (levels : List Level) : Nat :=
  n + (blocks (90 + 24 * n) + 1) + (1 + whirCost (heightBound n logInvRate) 64 n 0 levels)

/-- Whether the levels of the shape `(n, logInvRate)` have commitments of heights at most
`heightBound`, later commitments of at most `64` words a leaf, and the verifier at most `2^15 - 2`
calls. -/
def checkCalls (n logInvRate : Nat) : Bool :=
  match ladder n logInvRate with
  | some levels => heightsOk (heightBound n logInvRate) n 0 levels &&
      (levels.take 1).all (fun l ↦ decide (levelHeight n l.whir ≤ heightBound n logInvRate)) &&
      levels.tail.all (fun l ↦ decide (3 * 2 ^ l.whir.fold ≤ 64)) &&
      decide (totalCalls n logInvRate levels ≤ 2 ^ 15 - 2)
  | none => false

theorem checkCalls_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkCalls n)) = true := by
  decide +kernel

/-- **The levels of a valid shape**: commitments of heights at most `heightBound`, later
commitments of at most `64` words a leaf, and at most `2^15 - 2` calls. -/
theorem calls_facts {shape : Shape} (hv : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) :
    heightsOk (heightBound shape.n shape.logInvRate) shape.n 0 levels = true ∧
      (∀ l ∈ levels.take 1, levelHeight shape.n l.whir ≤ heightBound shape.n shape.logInvRate) ∧
      (∀ l ∈ levels.tail, 3 * 2 ^ l.whir.fold ≤ 64) ∧
      totalCalls shape.n shape.logInvRate levels ≤ 2 ^ 15 - 2 := by
  obtain ⟨n, r⟩ := shape
  obtain ⟨h1, h2, h3, h4⟩ := hv
  dsimp only at h1 h2 h3 h4 hl ⊢
  unfold minVariables at h1
  unfold maxVariables at h2
  have hc := List.all_eq_true.1 checkCalls_all n (List.mem_range'_1.2 (by omega))
  have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
  unfold checkCalls at hc
  rw [hl] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- **The verifier's run of an opening** makes at most `verifierCallBound` calls. -/
theorem verifyFoldsWithHash_cost {ι : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
    {S : Bytes → OracleComp spec Digest320} {F : KeccakState → OracleComp spec KeccakState}
    {Kc : Bytes → OracleComp spec Digest256} (hc : HashCost w S F)
    (hK : ∀ data : Bytes, Common.QueryCostAtMost (Kc data) w (blocks data.length))
    (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof) :
    Common.QueryCostAtMost (verifyFoldsWithHash S Kc F shape commitment claim proof) w
      verifierCallBound := by
  unfold verifyFoldsWithHash
  split
  · rename_i levels first rest hl
    have hv : shape.Valid := valid_of_ladder hl
    obtain ⟨hh, hf, hw, ht⟩ := calls_facts hv hl
    unfold totalCalls at ht
    unfold verifierCallBound
    refine cost_bind (a := shape.n) (b := (blocks (90 + 24 * shape.n) + 1) +
      (1 + whirCost (heightBound shape.n shape.logInvRate) 64 shape.n 0 (first :: rest)))
      (oodPointWithHash_cost hK shape _) (fun oodPoint ↦ ?_) (by omega)
    refine cost_bind (a := blocks (90 + 24 * shape.n) + 1)
      (b := 1 + whirCost (heightBound shape.n shape.logInvRate) 64 shape.n 0 (first :: rest))
      (claimSeedWithHash_cost hc shape commitment claim) (fun seed ↦ ?_) le_rfl
    refine cost_bind (a := 1 + whirCost (heightBound shape.n shape.logInvRate) 64 shape.n 0
      (first :: rest)) (b := 0) (runWithHashC_cost hc (by norm_num) LeanPcs.kit
      (heightBound shape.n shape.logInvRate) 64 (fun _ ↦ True) _ _ _ _
      (verifyWhir_cost _ _ _ _ _ _ _ hh hw) ?_) (fun r ↦ ?_) (by omega)
    · intro r hr
      obtain rfl := List.mem_singleton.1 hr
      exact ⟨hf first (by simp), le_rfl, by simp [Shape.lanes, Whir.initialFold]⟩
    · rcases r with _ | ⟨⟨folds, s⟩⟩ <;> exact cost_pure _ _
  · exact cost_pure _ _

end LeanPcs.VCalls

end
