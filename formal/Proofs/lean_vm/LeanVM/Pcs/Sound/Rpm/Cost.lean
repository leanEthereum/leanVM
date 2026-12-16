module

public import LeanVM.Pcs.Sound.Rpm.WithHash
public import LeanVM.Protocol.Rpm.Cost
import LeanVM.Protocol.OpenWithHash
import LeanVM.Protocol.KeccakHash
import Common.QueryCost

/-!
# The permutation calls of leanPCS's verifier

In the random-permutation model a Keccak-256 hash of `m` bytes costs `⌊m / 136⌋ + 1` calls of the
permutation and a direct call one (`LeanVM.RpmVcv.hashBlocks`). leanPCS's verifier makes, on every
proof:

* the claim's IV, one hash of `106 + 24 n` bytes (`claimBytes_length`), and the seed, one call;
* the `2n` coordinates of the out-of-domain points, each a hash of `47` bytes (`oodInput_length`),
  one call each;
* the run of its program (`PcsProgram.Costs`): at most one call for each scalar read or challenge
  sampled (an absorption permutes at most once, a squeeze once), two for a proof of work and two for
  a commitment; and an opening of `k` positions of a commitment of height `h`, each leaf completed
  to at most `L` words, at most `k (⌊8 L / 136⌋ + 1 + h)`: a hash per distinct position for its
  leaf, and on each of the `h` levels a hash per pair, at most as many pairs as nodes
  (`openWithHash_cost`).

`whirCost` adds these up level by level (`whirLevels_costs`), and `pcsCalls` for the whole
verifier (`pcsVerifier_cost`). Over the `68` valid shapes it is at most `11818`, at `n = 32` and
the rate exponent `1` (`pcsCalls_le`, by one kernel check), so the verifier makes at most
`2^15 - 20950` permutation calls on every proof (`pcsVerifier_calls_le`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-! ## The cost calculus -/

/-- The shapes of the commitments read so far: height, width and row of each. -/
abbrev RootShapes : Type := List (Nat × Nat × Nat)

/-- The permutation calls of a hash of a leaf of at most `L` words. -/
def leafBlocks (L : Nat) : Nat := 8 * L / 136 + 1

/-- The permutation calls of an opening of `k` positions of a commitment of height `h`, each leaf
completed to at most `L` words. -/
def openCost (h L k : Nat) : Nat := k * (leafBlocks L + h)

namespace PcsProgram

variable {A B : Type}

/-- **The cost of a program in permutation calls**, from the shapes `rs` of the commitments read
before it: every run costs at most `n` (a read or a sample `1`, a proof of work or a commitment `2`,
an opening `openCost`), and every value it returns satisfies `Q` with the shapes at its end. -/
def Costs : RootShapes → PcsProgram A → Nat → (A → RootShapes → Prop) → Prop
  | rs, .ret a, _, Q => Q a rs
  | _, .fail, _, _ => True
  | rs, .read k, n, Q => 1 ≤ n ∧ ∀ x, Costs rs (k x) (n - 1) Q
  | rs, .sample k, n, Q => 1 ≤ n ∧ ∀ c, Costs rs (k c) (n - 1) Q
  | rs, .grind _ k, n, Q => 2 ≤ n ∧ Costs rs k (n - 2) Q
  | rs, .commit h w r k, n, Q => 2 ≤ n ∧ Costs (rs ++ [(h, w, r)]) k (n - 2) Q
  | rs, .query i ps c k, n, Q => ∀ h w r, rs[i]? = some (h, w, r) →
      ∃ L, (∀ q (leaf : List K), leaf.length = w - r + r → (c q leaf).length ≤ L) ∧
        openCost h L ps.length ≤ n ∧ ∀ leaves, Costs rs (k leaves) (n - openCost h L ps.length) Q

/-- The postcondition that keeps the shapes and holds `P` of the value. -/
def Stays (rs : RootShapes) (P : A → Prop) : A → RootShapes → Prop := fun a rs' ↦ rs' = rs ∧ P a

theorem Costs.mono {rs : RootShapes} {p : PcsProgram A} {n m : Nat} {Q R : A → RootShapes → Prop}
    (h : Costs rs p n Q) (hnm : n ≤ m) (hQR : ∀ a rs', Q a rs' → R a rs') : Costs rs p m R := by
  induction p generalizing rs n m with
  | ret a => exact hQR a rs h
  | fail => trivial
  | read k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | sample k ih => exact ⟨by have := h.1; omega, fun x ↦ ih x (h.2 x) (by omega)⟩
  | grind b k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | commit ht w r k ih => exact ⟨by have := h.1; omega, ih h.2 (by omega)⟩
  | query i ps c k ih =>
    intro ht w r hr
    obtain ⟨L, hc, hle, hk⟩ := h ht w r hr
    exact ⟨L, hc, by omega, fun l ↦ ih l (hk l) (by omega)⟩

/-- **Sequencing**: the costs add, the continuation charged at what the first part returns. -/
theorem Costs.bind {rs : RootShapes} {p : PcsProgram A} {f : A → PcsProgram B} {n m : Nat}
    {Q : A → RootShapes → Prop} {R : B → RootShapes → Prop} (hp : Costs rs p n Q)
    (hf : ∀ a rs', Q a rs' → Costs rs' (f a) m R) : Costs rs (p >>= f) (n + m) R := by
  change Costs rs (p.bind f) (n + m) R
  induction p generalizing rs n with
  | ret a => exact (hf a rs hp).mono (by omega) fun _ _ h ↦ h
  | fail => trivial
  | read k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | sample k ih =>
    refine ⟨by have := hp.1; omega, fun x ↦ ?_⟩
    have := ih x (hp.2 x)
    rwa [show n - 1 + m = n + m - 1 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - 2 + m = n + m - 2 by have := hp.1; omega] at this
  | commit ht w r k ih =>
    refine ⟨by have := hp.1; omega, ?_⟩
    have := ih hp.2
    rwa [show n - 2 + m = n + m - 2 by have := hp.1; omega] at this
  | query i ps c k ih =>
    intro ht w r hr
    obtain ⟨L, hc, hle, hk⟩ := hp ht w r hr
    refine ⟨L, hc, by omega, fun l ↦ ?_⟩
    have := ih l (hk l)
    rwa [show n - openCost ht L ps.length + m = n + m - openCost ht L ps.length by omega] at this

/-- Sequencing a part that keeps the shapes. -/
theorem Costs.bindS {rs : RootShapes} {p : PcsProgram A} {f : A → PcsProgram B} {n m : Nat}
    {P : A → Prop} {R : B → RootShapes → Prop} (hp : Costs rs p n (Stays rs P))
    (hf : ∀ a, P a → Costs rs (f a) m R) : Costs rs (p >>= f) (n + m) R :=
  hp.bind fun a _ h ↦ h.1 ▸ hf a h.2

/-- Sequencing against a budget `n`: the first part spends `a`, the continuation the rest. -/
theorem Costs.seq {rs : RootShapes} {p : PcsProgram A} {f : A → PcsProgram B} {a n : Nat}
    {Q : A → RootShapes → Prop} {R : B → RootShapes → Prop} (hp : Costs rs p a Q)
    (hf : ∀ x rs', Q x rs' → Costs rs' (f x) (n - a) R) (ha : a ≤ n) :
    Costs rs (p >>= f) n R :=
  (hp.bind hf).mono (by omega) fun _ _ h ↦ h

/-- Sequencing against a budget `n`, the first part keeping the shapes. -/
theorem Costs.seqS {rs : RootShapes} {p : PcsProgram A} {f : A → PcsProgram B} {a n : Nat}
    {P : A → Prop} {R : B → RootShapes → Prop} (hp : Costs rs p a (Stays rs P))
    (hf : ∀ x, P x → Costs rs (f x) (n - a) R) (ha : a ≤ n) : Costs rs (p >>= f) n R :=
  (hp.bindS hf).mono (by omega) fun _ _ h ↦ h

theorem lift_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β) :
    lift (p >>= f) = lift p >>= fun a ↦ lift (f a) := by
  change lift (p.bind f) = (lift p).bind fun a ↦ lift (f a)
  induction p with
  | ret a => rfl
  | fail => rfl
  | read k ih => simp only [VerifierProgram.bind, lift, PcsProgram.bind, ih]
  | sample k ih => simp only [VerifierProgram.bind, lift, PcsProgram.bind, ih]
  | grind b k ih => simp only [VerifierProgram.bind, lift, PcsProgram.bind, ih]
  | commit h w r k ih => simp only [VerifierProgram.bind, lift, PcsProgram.bind, ih]
  | query i ps k ih => simp only [VerifierProgram.bind, lift, PcsProgram.bind, ih]

end PcsProgram

open PcsProgram

/-! ## The verifier's steps -/

section Steps

variable {rs : RootShapes}

theorem costs_ret {A : Type} (a : A) {n : Nat} {P : A → Prop} (h : P a) :
    Costs rs (lift (.ret a : VerifierProgram A)) n (Stays rs P) := ⟨rfl, h⟩

theorem costs_readScalar : Costs rs (lift VerifierProgram.readScalar) 1 (Stays rs fun _ ↦ True) :=
  ⟨le_rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

theorem costs_sampleChallenge :
    Costs rs (lift VerifierProgram.sampleChallenge) 1 (Stays rs fun _ ↦ True) :=
  ⟨le_rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

theorem costs_readScalars : ∀ k : Nat,
    Costs rs (lift (VerifierProgram.readScalars k)) k (Stays rs fun _ ↦ True)
  | 0 => ⟨rfl, trivial⟩
  | k + 1 => by
    simp only [VerifierProgram.readScalars, lift_bind]
    exact costs_readScalar.seqS (fun _ _ ↦ (costs_readScalars k).seqS (fun _ _ ↦ ⟨rfl, trivial⟩)
      (by omega)) (by omega)

theorem costs_sampleChallenges : ∀ k : Nat,
    Costs rs (lift (VerifierProgram.sampleChallenges k)) k (Stays rs fun _ ↦ True)
  | 0 => ⟨rfl, trivial⟩
  | k + 1 => by
    simp only [VerifierProgram.sampleChallenges, lift_bind]
    exact costs_sampleChallenge.seqS (fun _ _ ↦ (costs_sampleChallenges k).seqS
      (fun _ _ ↦ ⟨rfl, trivial⟩) (by omega)) (by omega)

/-- A round polynomial of three coefficients reads two of them. -/
theorem costs_sumcheckRoundPoly (claim : E) (eq : Option E) :
    Costs rs (lift (sumcheckRoundPoly 3 claim eq)) 2 (Stays rs fun _ ↦ True) := by
  cases eq with
  | none =>
    simp only [sumcheckRoundPoly, lift_bind]
    exact costs_readScalar.seqS (fun _ _ ↦ (costs_readScalars 1).seqS (fun _ _ ↦ ⟨rfl, trivial⟩)
      (by omega)) (by omega)
  | some e =>
    simp only [sumcheckRoundPoly, lift_bind]
    exact (costs_readScalars 2).seqS (fun _ _ ↦ ⟨rfl, trivial⟩) (by omega)

/-- A sumcheck of degree two costs three calls a round. -/
theorem costs_sumcheck : ∀ (eqs : List (Option E)) (claim : E),
    Costs rs (lift (sumcheck claim 3 eqs)) (3 * eqs.length) (Stays rs fun _ ↦ True)
  | [], _ => ⟨rfl, trivial⟩
  | e :: eqs, claim => by
    simp only [sumcheck, lift_bind]
    refine (costs_sumcheckRoundPoly claim e).seqS (fun _ _ ↦ costs_sampleChallenge.seqS
      (fun _ _ ↦ (costs_sumcheck eqs _).seqS (fun r _ ↦ ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      exact ⟨rfl, trivial⟩
    all_goals simp only [List.length_cons]; omega

/-- The rounds of `sampleQueriesAux`: a challenge for each chunk of at most `192 / depth`
positions. -/
def sampleCost (depth : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, remaining =>
    if remaining = 0 then 0 else 1 + sampleCost depth fuel (remaining - min (192 / depth) remaining)

theorem costs_sampleQueriesAux (depth : Nat) : ∀ fuel remaining : Nat,
    Costs rs (lift (sampleQueriesAux depth fuel remaining)) (sampleCost depth fuel remaining)
      (Stays rs fun ps ↦ ps.length ≤ remaining)
  | 0, _ => ⟨rfl, by simp⟩
  | fuel + 1, remaining => by
    unfold sampleQueriesAux sampleCost
    split
    · exact ⟨rfl, by simp⟩
    · simp only [lift_bind]
      refine costs_sampleChallenge.seqS (fun _ _ ↦ (costs_sampleQueriesAux depth fuel _).seqS
        (fun rest hrest ↦ ⟨rfl, ?_⟩) (by omega)) (by omega)
      simp only [List.length_append, List.length_map, List.length_range]
      omega

theorem costs_sampleQueries (depth count : Nat) :
    Costs rs (lift (sampleQueries depth count)) (sampleCost depth count count)
      (Stays rs fun ps ↦ ps.length ≤ count) :=
  costs_sampleQueriesAux depth count count

theorem costs_grind (bits : Nat) :
    Costs rs (lift (VerifierProgram.grindProofOfWork bits)) 2 (Stays rs fun _ ↦ True) := by
  unfold VerifierProgram.grindProofOfWork
  split
  · exact ⟨rfl, trivial⟩
  · exact ⟨le_rfl, rfl, trivial⟩

theorem costs_require (c : Prop) [Decidable c] {n : Nat} :
    Costs rs (lift (VerifierProgram.require c)) n (Stays rs fun _ ↦ True) := by
  unfold VerifierProgram.require
  split
  · exact ⟨rfl, trivial⟩
  · trivial

/-- An opening of a commitment whose leaves have `w` words, completed to at most `L`. -/
theorem costs_query {i h w r L : Nat} (hrs : rs[i]? = some (h, w, r)) (ps : List Nat)
    (c : Nat → List K → List K)
    (hc : ∀ q (leaf : List K), leaf.length = w - r + r → (c q leaf).length ≤ L) :
    Costs rs (PcsProgram.queryOpenings i ps c) (openCost h L ps.length)
      (Stays rs fun _ ↦ True) := by
  intro h' w' r' e
  rw [hrs, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨L, hc, le_rfl, fun _ ↦ ⟨rfl, trivial⟩⟩

end Steps

/-! ## The levels -/

/-- The width of the leaves of level `index`'s commitment: the `lanes` words of level `0`, three
words a lane after. -/
def levelWidth (lanes index : Nat) (level : Level) : Nat :=
  if index = 0 then lanes else 3 * 2 ^ level.fold

/-- The cost of steps 1 to 3 (`sumcheckRounds`): `μ̃`, `ε` and the fold rounds. -/
def roundsCost (level : Level) : Nat := 2 + 3 * level.fold

/-- The cost of the code switch (`codeSwitch`): the next root, `oodPoint`, `β`, the OOD value,
the grind, the query positions, `λ` and the opening. -/
def switchCost (lanes index : Nat) (level : Level) : Nat :=
  2 + level.logLaneLen + level.padLen + 1 + 2 +
    sampleCost level.logDomain level.queries level.queries + 1 +
    openCost level.logDomain (levelWidth lanes index level) level.queries

/-- The cost of the base case (`baseCase`): `μ*`, `γ*`, `answer`, the grind, the query
positions, the sumcheck on the main cells and the opening of completed leaves. -/
def baseCost (lanes index : Nat) (level : Level) : Nat :=
  1 + 1 + level.laneLen + 2 + sampleCost level.logDomain level.queries level.queries +
    3 * level.mainVars + openCost level.logDomain (levelWidth lanes index level + 3) level.queries

/-- **The cost of the levels** from level `index` on (`whirLevels`). -/
def whirCost (lanes : Nat) : Nat → List Level → Nat
  | _, [] => 0
  | index, level :: rest => roundsCost level + match rest with
    | [] => baseCost lanes index level
    | _ :: _ => switchCost lanes index level + whirCost lanes (index + 1) rest

theorem costs_sumcheckRounds {rs : RootShapes} (level : Level) (stateOf : E → WhirState) :
    Costs rs (sumcheckRounds level stateOf) (roundsCost level) (Stays rs fun _ ↦ True) := by
  unfold sumcheckRounds
  refine costs_readScalar.seqS (fun _ _ ↦ costs_sampleChallenge.seqS (fun _ _ ↦
    (costs_sumcheck _ _).seqS (fun r _ ↦ ?_) ?_) ?_) ?_
  · obtain ⟨alphas, claim⟩ := r
    exact ⟨rfl, trivial⟩
  all_goals simp only [roundsCost, List.length_replicate]; omega

theorem costs_codeSwitch {rs : RootShapes} (lanes index : Nat) (level next : Level)
    (eqs : List E) (s : WhirState) (hlen : rs.length = index + 1)
    (hrs : rs[index]? = some (level.logDomain, levelWidth lanes index level,
      levelWidth lanes index level)) :
    Costs rs (codeSwitch index level next eqs s) (switchCost lanes index level)
      fun _ rs' ↦ rs' = rs ++ [(next.logDomain, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold)] := by
  set rs' := rs ++ [(next.logDomain, 3 * 2 ^ next.fold, 3 * 2 ^ next.fold)]
  have hrs' : rs'[index]? = some (level.logDomain, levelWidth lanes index level,
      levelWidth lanes index level) := by
    rw [List.getElem?_append_left (by omega)]; exact hrs
  have hc : Costs rs (lift (VerifierProgram.readCommitment next.logDomain (3 * 2 ^ next.fold)
      (3 * 2 ^ next.fold))) 2 fun _ r ↦ r = rs' := ⟨le_rfl, rfl⟩
  unfold codeSwitch
  refine hc.seq (fun _ r hr ↦ ?_) (by simp only [switchCost]; omega)
  subst hr
  refine (costs_sampleChallenges _).seqS (fun _ _ ↦ (costs_sampleChallenges _).seqS
    (fun _ _ ↦ costs_readScalar.seqS (fun _ _ ↦ (costs_grind _).seqS (fun _ _ ↦
    (costs_sampleQueries _ _).seqS (fun queries hq ↦ costs_sampleChallenge.seqS (fun _ _ ↦
    (((costs_query (L := levelWidth lanes index level) hrs' queries (fun _ leaf ↦ leaf)
      fun _ leaf h ↦ ?_).mono (Nat.mul_le_mul_right _ hq) fun _ _ h ↦ h).seqS (fun _ _ ↦ rfl)
      ?_)) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [h]; omega
  all_goals simp only [switchCost, openCost]; omega

theorem costs_baseCase {rs : RootShapes} (lanes index : Nat) (level : Level) (eqs : List E)
    (s : WhirState)
    (hrs : rs[index]? = some (level.logDomain, levelWidth lanes index level,
      levelWidth lanes index level)) :
    Costs rs (baseCase index level eqs s) (baseCost lanes index level)
      (Stays rs fun _ ↦ True) := by
  unfold baseCase
  refine costs_readScalar.seqS (fun _ _ ↦ costs_sampleChallenge.seqS (fun _ _ ↦
    (costs_readScalars _).seqS (fun _ _ ↦ (costs_grind _).seqS (fun _ _ ↦
    (costs_sampleQueries _ _).seqS (fun queries hq ↦ (costs_sumcheck _ _).seqS (fun r _ ↦ ?_)
      ?_) ?_) ?_) ?_) ?_) ?_
  · obtain ⟨tail, claim⟩ := r
    refine (costs_require (n := 0) _).seqS (fun _ _ ↦ (((costs_query
      (L := levelWidth lanes index level + 3) hrs queries _ fun _ leaf h ↦ ?_).mono
      (Nat.mul_le_mul_right _ hq) fun _ _ h ↦ h).seqS (fun _ _ ↦ ⟨rfl, trivial⟩) ?_)) ?_
    · simp only [List.length_append, h, List.length_cons, List.length_nil]
      omega
    all_goals simp only [baseCost, openCost, List.length_replicate]; omega
  all_goals simp only [baseCost, openCost, List.length_replicate]; omega

/-- **The levels' cost**, from roots whose last is level `index`'s commitment. -/
theorem costs_whirLevels (lanes : Nat) : ∀ (levels : List Level) (index : Nat) (rs : RootShapes)
    (stateOf : E → WhirState), rs.length = index + 1 →
    (∀ level ∈ levels.head?, rs[index]? = some (level.logDomain, levelWidth lanes index level,
      levelWidth lanes index level)) →
    Costs rs (whirLevels index levels stateOf) (whirCost lanes index levels) fun _ _ ↦ True
  | [], _, _, _, _, _ => trivial
  | [level], index, rs, stateOf, _, hrs => by
    have hw : whirCost lanes index [level] = roundsCost level + baseCost lanes index level := rfl
    rw [hw]
    unfold whirLevels
    refine (costs_sumcheckRounds level stateOf).seqS (fun r _ ↦ ?_) (by omega)
    obtain ⟨eqs, s⟩ := r
    exact (costs_baseCase lanes index level eqs s (hrs level rfl)).seqS (fun _ _ ↦ trivial)
      (by omega)
  | level :: next :: rest, index, rs, stateOf, hlen, hrs => by
    have hw : whirCost lanes index (level :: next :: rest) = roundsCost level +
        (switchCost lanes index level + whirCost lanes (index + 1) (next :: rest)) := rfl
    rw [hw]
    unfold whirLevels
    refine (costs_sumcheckRounds level stateOf).seqS (fun r _ ↦ ?_) (by omega)
    obtain ⟨eqs, s⟩ := r
    refine (costs_codeSwitch lanes index level next eqs s hlen (hrs level rfl)).seq
      (fun r rs' hr ↦ ?_) (by omega)
    obtain ⟨s', betas⟩ := r
    subst hr
    refine (costs_whirLevels lanes (next :: rest) (index + 1) _ _ (by simp [hlen])
      fun l hl ↦ ?_).seq (fun _ _ _ ↦ trivial) (by omega)
    obtain rfl := Option.mem_some_iff.mp hl
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    simp [levelWidth]

/-! ## The run -/

section Run

/-- Sequencing against a budget `n`: the first part spends `a`, the continuation the rest. -/
theorem qc_seq {α β : Type} {oa : OracleComp KeccakCalls α} {ob : α → OracleComp KeccakCalls β}
    {a n : Nat} (ha : Common.QueryCostAtMost oa hashBlocks a)
    (hb : ∀ x, Common.QueryCostAtMost (ob x) hashBlocks (n - a)) (h : a ≤ n) :
    Common.QueryCostAtMost (oa >>= ob) hashBlocks n :=
  (ha.bind hb).mono (by omega)

theorem qc_pure {α : Type} (x : α) (n : Nat) :
    Common.QueryCostAtMost (pure x : OracleComp KeccakCalls α) hashBlocks n :=
  Common.isWeightBound_pure x hashBlocks n

theorem qc_queryF (s : KeccakState) :
    Common.QueryCostAtMost (callKeccakF1600 s) hashBlocks 1 :=
  Common.isWeightBound_query hashBlocks (.inr s)

theorem qc_queryH (x : Bytes) :
    Common.QueryCostAtMost (callKeccak256 x) hashBlocks (x.length / 136 + 1) :=
  Common.isWeightBound_query hashBlocks (.inl x)

theorem qc_duplex (sp : Sponge) :
    Common.QueryCostAtMost (Compile.duplex callKeccakF1600 sp) hashBlocks 1 := by
  unfold Compile.duplex
  exact qc_seq (qc_queryF _) (fun _ ↦ qc_pure _ _) le_rfl

theorem qc_absorb (sp : Sponge) (x : E) (tag : Nat) :
    Common.QueryCostAtMost (Compile.absorb callKeccakF1600 sp x tag) hashBlocks 1 := by
  simp only [Compile.absorb]
  split
  · exact qc_seq (qc_duplex sp) (fun _ ↦ qc_pure _ _) le_rfl
  · exact qc_seq (qc_pure _ 0) (fun _ ↦ qc_pure _ _) (Nat.zero_le _)

theorem qc_squeeze (sp : Sponge) :
    Common.QueryCostAtMost (Compile.squeeze callKeccakF1600 sp) hashBlocks 1 := by
  unfold Compile.squeeze
  split
  · exact qc_pure _ _
  · exact qc_seq (qc_duplex sp) (fun _ ↦ qc_pure _ _) le_rfl

theorem qc_absorbNonce (sp : Sponge) (nonce : E) :
    Common.QueryCostAtMost (absorbNonce callKeccakF1600 sp nonce) hashBlocks 2 := by
  unfold absorbNonce
  exact qc_seq (qc_absorb _ _ _) (fun _ ↦ qc_seq (qc_duplex _) (fun _ ↦ qc_pure _ _) le_rfl)
    (by omega)

/-- A list mapped through queries, then a continuation on a list of its length. -/
theorem qc_mapM_bind {α β γ : Type} (f : α → OracleComp KeccakCalls β)
    (g : List β → OracleComp KeccakCalls γ) (c b : Nat) :
    ∀ l : List α, (∀ a ∈ l, Common.QueryCostAtMost (f a) hashBlocks c) →
      (∀ ys : List β, ys.length = l.length → Common.QueryCostAtMost (g ys) hashBlocks b) →
      Common.QueryCostAtMost (l.mapM f >>= g) hashBlocks (l.length * c + b)
  | [], _, hg => by simpa using hg [] rfl
  | a :: l, hf, hg => by
    rw [List.mapM_cons, bind_assoc]
    refine qc_seq (hf a List.mem_cons_self) (fun y ↦ ?_)
      (by rw [List.length_cons, Nat.succ_mul]; omega)
    simp only [bind_assoc, pure_bind]
    refine (qc_mapM_bind f (fun ys ↦ g (y :: ys)) c b l
      (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)) fun ys hys ↦ hg _ (by simp [hys])).mono ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- **A climb of `h` levels from `k` nodes** costs at most `k h`: a hash per pair, at most as many
pairs as nodes. -/
theorem qc_climbLevels : ∀ (h : Nat) (nodes : List (Nat × Digest256)) (bytes : Bytes),
    Common.QueryCostAtMost (climbLevelsWithHash callKeccak256 h nodes bytes) hashBlocks
      (nodes.length * h)
  | 0, _, _ => trivial
  | h + 1, nodes, bytes => by
    simp only [climbLevelsWithHash]
    split
    · trivial
    · rename_i pairs b hpu
      have hle := (pairUp_prefix nodes bytes hpu).1
      refine (qc_mapM_bind _ _ 1 (pairs.length * h) pairs (fun p _ ↦ ?_) fun ys hys ↦ ?_).mono ?_
      · exact qc_seq (qc_queryH _) (fun _ ↦ qc_pure _ _) (by simp [digestBytes_length])
      · rw [← hys]
        exact qc_seq (qc_climbLevels h ys b) (fun r ↦ by split <;> exact qc_pure _ _) le_rfl
      · have := Nat.mul_le_mul_right (h + 1) hle
        simp only [Nat.mul_succ] at this ⊢
        omega

/-- The leaves read: at most one per position, each a completed leaf. -/
theorem readCompletedLeaves_spec {width row : Nat} {c : Nat → List K → List K} :
    ∀ (qs : List Nat) (acc : List (Nat × List K)) (bytes : Bytes) {leaves : List (Nat × List K)}
      {rest : Bytes},
      qs.foldlM (m := Option) (init := (acc, bytes)) (fun (acc, bytes) q ↦
        (takeRowBack row bytes).map fun (words, bytes) ↦
          (acc ++ [(q, c q (List.replicate (width - row) 0 ++ words))], bytes)) =
        some (leaves, rest) →
      leaves.length = acc.length + qs.length ∧ ∀ e ∈ leaves, e ∈ acc ∨
        ∃ words : List K, words.length = row ∧
          e.2 = c e.1 (List.replicate (width - row) 0 ++ words)
  | [], acc, bytes, leaves, rest, h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, fun e he ↦ Or.inl he⟩
  | q :: qs, acc, bytes, leaves, rest, h => by
    simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨⟨words, b0⟩, hw, rfl⟩, h⟩ := h
    have hlen := (takeRowBack_eq_some hw).1
    obtain ⟨hl, hm⟩ := readCompletedLeaves_spec qs _ _ h
    refine ⟨by simp [hl]; omega, fun e he ↦ ?_⟩
    rcases hm e he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact Or.inl he
      · obtain rfl := List.mem_singleton.mp he
        exact Or.inr ⟨words, hlen, rfl⟩
    · exact Or.inr he

/-- **An opening's cost**: `k` positions, leaves completed to at most `L` words, height `h`. -/
theorem qc_openWithHash (root : Digest256) (h w r L : Nat) (c : Nat → List K → List K)
    (hc : ∀ q (leaf : List K), leaf.length = w - r + r → (c q leaf).length ≤ L)
    (ps : List Nat) (bytes : Bytes) :
    Common.QueryCostAtMost (openWithHash callKeccak256 root h w r c ps bytes) hashBlocks
      (openCost h L ps.length) := by
  unfold openWithHash
  rcases hR : readCompletedLeaves w r c ps bytes with _ | ⟨leaves, b⟩
  · trivial
  · obtain ⟨hl, hm⟩ := readCompletedLeaves_spec _ [] bytes hR
    have hd := length_distinctPositions_le ps
    simp only [distinctPositions] at hd
    simp only [List.length_nil, Nat.zero_add] at hl
    have hd' : leaves.length ≤ ps.length := hl ▸ hd
    refine (qc_mapM_bind _ _ (leafBlocks L) (leaves.length * h) leaves (fun e he ↦ ?_)
      fun ys hys ↦ ?_).mono ?_
    · refine qc_seq (qc_queryH _) (fun _ ↦ qc_pure _ _) ?_
      rcases hm e he with he | ⟨words, hw, he⟩
      · simp at he
      · have hlen : e.2.length ≤ L := he ▸ hc _ _ (by simp [hw])
        simp only [flatMap_kBytes_length, leafBlocks]
        exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    · rw [← hys]
      exact qc_seq (qc_climbLevels h ys b) (fun r ↦ by
        split
        · exact qc_pure _ _
        · split <;> exact qc_pure _ _) le_rfl
    · simp only [openCost]
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd') (Nat.mul_le_mul_right _ hd')

/-- **The run's cost**: a program of cost `n` from the shapes of the state's roots makes at most
`n` permutation calls. -/
theorem qc_runWithHash {A : Type} : ∀ (P : PcsProgram A) (s : VerifierProgramState) (n : Nat)
    (Q : A → RootShapes → Prop), Costs (s.roots.map (·.2)) P n Q →
      Common.QueryCostAtMost (runWithHash callKeccak256 callKeccakF1600 P s) hashBlocks n
  | .ret _, _, _, _, _ => trivial
  | .fail, _, _, _, _ => trivial
  | .read k, s, n, Q, hp => by
    simp only [runWithHash]
    split
    · exact qc_seq (qc_absorb _ _ _) (fun _ ↦ qc_runWithHash (k _) _ (n - 1) Q (hp.2 _)) hp.1
    · trivial
  | .sample k, s, n, Q, hp => by
    simp only [runWithHash]
    exact qc_seq (qc_squeeze _) (fun r ↦ qc_runWithHash (k r.1) _ (n - 1) Q (hp.2 _)) hp.1
  | .grind bits k, s, n, Q, hp => by
    simp only [runWithHash]
    split
    · refine qc_seq (qc_absorbNonce _ _) (fun r ↦ ?_) hp.1
      split
      · exact qc_runWithHash k _ (n - 2) Q hp.2
      · trivial
    · trivial
  | .commit h w r k, s, n, Q, hp => by
    simp only [runWithHash]
    split
    · refine qc_seq (qc_absorb _ _ _) (fun _ ↦ qc_seq (qc_absorb _ _ _) (fun _ ↦
        (qc_runWithHash k _ (n - 2) Q ?_).mono (by omega)) (by have := hp.1; omega)) (by
          have := hp.1; omega)
      simpa using hp.2
    · trivial
  | .query i ps c k, s, n, Q, hp => by
    simp only [runWithHash]
    split
    · rename_i root h w r hr
      obtain ⟨L, hc, hle, hk⟩ := hp h w r (by simp [hr])
      refine qc_seq (qc_openWithHash root h w r L c hc ps s.proof) (fun o ↦ ?_) hle
      split
      · exact qc_runWithHash (k _) _ _ Q (hk _)
      · trivial
    · trivial

end Run

/-! ## The verifier -/

theorem elementBytes_length (x : E) : (elementBytes x).length = 24 := by
  simp only [elementBytes, List.length_reverse, E.toBytes, List.length_append]
  rfl

theorem flatMap_elementBytes_length : ∀ l : List E, (l.flatMap elementBytes).length = 24 * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, elementBytes_length, flatMap_elementBytes_length l,
      List.length_cons]
    omega

/-- The claim's bytes: the header, the root, two values, the point and the value. -/
theorem claimBytes_length (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (claimBytes shape commitment claim).length = 106 + 24 * shape.n := by
  have hp : (claim.point.toList.flatMap elementBytes).length = 24 * shape.n := by
    rw [flatMap_elementBytes_length, Vector.length_toList]
  simp only [claimBytes, Commitment.bytes, List.length_append, List.length_cons, List.length_nil,
    digestBytes_length, elementBytes_length, hp]
  omega

/-- An out-of-domain input has `47` bytes. -/
theorem oodInput_length (shape : Shape) (root : Digest256) (index b : Nat) :
    (oodInput shape root index b).length = 47 := by
  simp only [oodInput, List.length_append, List.length_cons, List.length_nil, digestBytes_length]
  decide +kernel

/-- **The verifier's permutation calls at a shape**: the IV, the seed, the `2n` out-of-domain
coordinates and the levels; none outside the valid shapes. -/
def pcsCalls (shape : Shape) : Nat :=
  match ladder shape.n shape.logInvRate with
  | some levels@(_ :: _) =>
    (106 + 24 * shape.n) / 136 + 1 + 1 + 2 * shape.n + whirCost shape.lanes 0 levels
  | _ => 0

theorem qc_oodPointsWithHash (shape : Shape) (root : Digest256) :
    Common.QueryCostAtMost (oodPointsWithHash callKeccak256 shape root) hashBlocks
      (2 * shape.n) := by
  have hc : ∀ index, ∀ b ∈ List.range shape.n, Common.QueryCostAtMost
      ((fun index b ↦ (do
        let digest ← callKeccak256 (oodInput shape root index b)
        pure (elementOfBytes ((digestBytes digest).drop (32 - 24))) :
          OracleComp KeccakCalls E)) index b) hashBlocks 1 := fun index b _ ↦
    (qc_queryH _).bind (fun _ ↦ Common.isWeightBound_pure _ _ 0) |>.mono
      (by rw [oodInput_length])
  unfold oodPointsWithHash
  refine (qc_mapM_bind _ _ 1 shape.n _ (hc 0) fun _ _ ↦
    (qc_mapM_bind _ _ 1 0 _ (hc 1) fun _ _ ↦ qc_pure _ _).mono ?_).mono ?_
  all_goals simp only [List.length_range]; omega

/-- **The verifier's cost.** -/
theorem pcsVerifier_cost (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Common.QueryCostAtMost (pcsVerifierWithHash shape commitment claim proof) hashBlocks
      (pcsCalls shape) := by
  unfold pcsVerifierWithHash verifyWithHash pcsCalls
  rcases hl : ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · exact qc_pure _ _
  · exact qc_pure _ _
  · dsimp only
    refine qc_seq (qc_oodPointsWithHash shape commitment.root) (fun _ ↦ ?_) (by omega)
    refine qc_seq (a := (claimBytes shape commitment claim).length / 136 + 1 + 1)
      (qc_seq (qc_queryH _) (fun _ ↦ (qc_queryF _).mono (by omega)) (by omega)) (fun _ ↦ ?_)
      (by rw [claimBytes_length]; omega)
    refine qc_seq (qc_runWithHash _ _ (whirCost shape.lanes 0 (first :: rest)) (fun _ _ ↦ True) ?_)
      (fun r ↦ ?_) (by rw [claimBytes_length]; omega)
    · exact costs_whirLevels shape.lanes (first :: rest) 0 _ _ rfl fun l hl ↦ by
        obtain rfl := Option.mem_some_iff.mp hl
        simp [levelWidth]
    · split <;> exact qc_pure _ _

/-- `pcsCalls` at the shape `(n, logInvRate)` is at most `11818`. -/
def checkCalls (n logInvRate : Nat) : Bool := decide (pcsCalls ⟨n, logInvRate⟩ ≤ 11818)

theorem checkCalls_all :
    (List.range' 16 17).all (fun n ↦ (List.range' 1 4).all (checkCalls n)) = true := by
  decide +kernel

/-- **At most `11818` permutation calls at every shape**, the most at `n = 32` and the rate
exponent `1`. -/
theorem pcsCalls_le (shape : Shape) : pcsCalls shape ≤ 11818 := by
  by_cases hv : shape.Valid
  · obtain ⟨n, r⟩ := shape
    obtain ⟨h1, h2, h3, h4⟩ := hv
    dsimp only at h1 h2 h3 h4
    unfold minVariables at h1
    unfold maxVariables at h2
    have hc := List.all_eq_true.1 checkCalls_all n (List.mem_range'_1.2 (by omega))
    have hc := List.all_eq_true.1 hc r (List.mem_range'_1.2 (by omega))
    exact of_decide_eq_true hc
  · unfold pcsCalls ladder
    simp [hv]

/-- **leanPCS's verifier makes at most `2^15 - 20950` permutation calls** on every proof, at
every shape. -/
theorem pcsVerifier_calls_le (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Common.QueryCostAtMost (pcsVerifierWithHash shape commitment claim proof) hashBlocks
      (2 ^ 15 - 20950) :=
  (pcsVerifier_cost shape commitment claim proof).mono (pcsCalls_le shape)

end LeanPcs

end
