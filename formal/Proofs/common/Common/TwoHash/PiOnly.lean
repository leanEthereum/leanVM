module

public import Common.TwoHash.Signature
public import Common.TwoHash.Scheme
public import Common.TwoHash.CostCombinators

@[expose] public section

/-!
# The statement's model: `π` and `π⁻¹`, nothing else

A game of the model with a hash oracle, each hash call expanded into its permutation calls
(`expand`), is a game of the statement's model with the same distribution and permutation calls.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common.TwoHash


open Common.TwoHash.Lane LeanVM.Semantics LeanVM.Protocol
open LeanVM.Semantics.Keccak (lane)
open LeanVM.Protocol.KeccakHash
  (rate padFirst padLast littleEndianLane absorbBlockWith wordBytes digestBytes keccak256With)

local notation "LState" => KeccakState

/-! ## The hash over `π`, through a simulation and in permutation calls -/

section Absorb

variable {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m] [LawfulMonad m]

theorem simulateQ_absorbWith (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (first : UInt8) :
    ∀ (n : ℕ) (s : LState) (d : List UInt8),
      simulateQ impl (Lane.absorbWith π first n s d) =
        Lane.absorbWith (fun x ↦ simulateQ impl (π x)) first n s d
  | 0, s, d => rfl
  | n + 1, s, d => by
    simp only [Lane.absorbWith, simulateQ_bind]
    congr 1
    funext s'
    exact simulateQ_absorbWith impl π first n s' _

theorem simulateQ_squeezeV (impl : QueryImpl spec m) (π : LState → OracleComp spec LState) :
    ∀ (i : ℕ) (s : LState),
      simulateQ impl (squeezeV π i s) = squeezeV (fun x ↦ simulateQ impl (π x)) i s
  | 0, s => rfl
  | i + 1, s => by
    simp only [squeezeV, simulateQ_bind, simulateQ_pure]
    congr 1
    funext s'
    rw [simulateQ_squeezeV impl π i s']

theorem simulateQ_xofHashLanes (impl : QueryImpl spec m) (π : LState → OracleComp spec LState)
    (msg : XofInput) :
    simulateQ impl (xofHashLanes π msg) = xofHashLanes (fun x ↦ simulateQ impl (π x)) msg := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofHashLanes, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]
  · simp only [xofHashLanes, simulateQ_bind, simulateQ_absorbWith, simulateQ_squeezeV]

end Absorb

/-! ## The statement's SHAKE256, block by block -/

theorem length_flatMap_range {α : Type} (f : ℕ → List α) (hf : ∀ i, (f i).length = 8) :
    ∀ n, ((List.range n).flatMap f).length = 8 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f hf n,
      List.flatMap_singleton, hf]
    ring

theorem getD_flatMap_range {α : Type} (f : ℕ → List α) (hf : ∀ i, (f i).length = 8) (d : α) :
    ∀ (n j : ℕ), j < 8 * n → ((List.range n).flatMap f).getD j d = (f (j / 8)).getD (j % 8) d
  | 0, j, h => by omega
  | n + 1, j, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hj : j < 8 * n
    · rw [List.getD_append _ _ _ _ (by rw [length_flatMap_range f hf n]; exact hj),
        getD_flatMap_range f hf d n j hj]
    · rw [List.getD_append_right _ _ _ _ (by rw [length_flatMap_range f hf n]; omega),
        length_flatMap_range f hf n, show j / 8 = n by omega, show j % 8 = j - 8 * n by omega]

/-- The statement's rate bytes are `rateBytes`. -/
theorem rateBytes_toList (s : LState) :
    HashSig.OverPermutation.rateBytes s = (Lane.rateBytes s).toList := by
  have hl : (HashSig.OverPermutation.rateBytes s).length = 136 :=
    length_flatMap_range _ (fun _ ↦ Lanes.wordBytes_len _) 17
  refine List.ext_getElem (by rw [hl]; simp) fun j h1 h2 ↦ ?_
  rw [← List.getD_eq_getElem _ (0 : UInt8) h1, HashSig.OverPermutation.rateBytes,
    getD_flatMap_range _ (fun _ ↦ Lanes.wordBytes_len _) 0 17 j (by omega)]
  simp [Lane.rateBytes]

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem statementSqueeze_eq (π : LState → m LState) : ∀ (more : ℕ) (s : LState),
    HashSig.OverPermutation.squeezeWith π more s =
      (fun bl : List (Vector UInt8 136) ↦ bl.flatMap Vector.toList) <$> Lane.squeezeWith π more s
  | 0, s => by simp [HashSig.OverPermutation.squeezeWith, Lane.squeezeWith, rateBytes_toList]
  | more + 1, s => by
    simp only [HashSig.OverPermutation.squeezeWith, Lane.squeezeWith, map_bind, map_pure,
      statementSqueeze_eq π more, bind_map_left, List.flatMap_cons, rateBytes_toList]

/-- **The statement's SHAKE256 is `shake256With`**, its bytes as a list. -/
theorem shake256_eq (π : LState → m LState) (d : List UInt8) (L : ℕ) :
    HashSig.OverPermutation.shake256 π d L = Vector.toList <$> Lane.shake256With π d L := by
  simp only [HashSig.OverPermutation.shake256, Lane.shake256With, Lane.shakeAbsorbWith_eq,
    statementSqueeze_eq, squeezeWith_eq, map_bind, bind_map_left, map_pure]
  refine bind_congr fun s ↦ bind_congr fun v ↦ ?_
  rw [Vector.toList_ofFn, ofFn_getD_eq_take _ _ (by
    rw [length_flatMap_rateBytes, List.length_ofFn, KeccakHash.rate]; omega)]

/-- The hash in the model, read block by block: the sponge of the input's function over `π`. -/
def xofOverPermutation (msg : XofInput) : OracleComp RandomPermutationOracles (XofAnswer msg) :=
  xofHashLanes queryPermutation msg

/-- A state whose rate is given. -/
def rateState (d : RateBytes) : LState := Vector.ofFn fun i ↦ KeccakHash.littleEndianLane
    d.toList i

theorem rateBytes_rateState (d : RateBytes) : Lane.rateBytes (rateState d) = d := by
  refine Vector.ext fun j hj ↦ ?_
  have h1 : j / 8 < 25 := by omega
  have h2 : j % 8 < 8 := by omega
  have h3 : 8 * (j / 8) + j % 8 = j := by omega
  have hl : (rateState d)[j / 8]'h1 = KeccakHash.littleEndianLane d.toList (j / 8) := by
    rw [rateState, Vector.getElem_ofFn]
  rw [Lane.rateBytes, Vector.getElem_ofFn]
  change (KeccakHash.wordBytes (Keccak.lane (rateState d) (j / 8))).getD
    (j % 8) 0 = d[j]
  rw [Lanes.lane_eq_getElem _ _ h1, hl, Lanes.wordBytes_leLane_getD _ _ _ h2, h3,
    List.getD_eq_getElem _ _ (by rw [Vector.length_toList]; exact hj), Vector.getElem_toList]

theorem isWeightBound_squeezeV_bind {β : Type} :
    ∀ (i : ℕ) {f : (Fin (i + 1) → RateBytes) → OracleComp RandomPermutationOracles β} {Q' : ℕ}
      (_ : ∀ v, QueryCostAtMost (f v) permutationCallCost Q') (s : LState),
      QueryCostAtMost (squeezeV queryPermutation i s >>= f) permutationCallCost (Q' + i)
  | 0, f, Q', hf, s => by
    simpa [squeezeV] using hf _
  | i + 1, f, Q', hf, s => by
    simp only [squeezeV, bind_assoc, pure_bind]
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      squeezeV queryPermutation i s' >>= fun rest ↦ f (Fin.cons _ rest))
      permutationCallCost (Q' + (i + 1))
    rw [isWeightBound_query_bind_iff]
    refine ⟨by simp only [permutationCallCost]; omega, fun u ↦ ?_⟩
    have h := isWeightBound_squeezeV_bind i
      (f := fun rest ↦ f (Fin.cons (Lane.rateBytes s) rest)) (fun rest ↦ hf _) u
    simpa [permutationCallCost, show Q' + (i + 1) - 1 = Q' + i by omega] using h

theorem isWeightBound_squeezeV_bind_inv {β : Type} :
    ∀ (i : ℕ) {f : (Fin (i + 1) → RateBytes) → OracleComp RandomPermutationOracles β} (s : LState)
      (Q : ℕ), QueryCostAtMost (squeezeV queryPermutation i s >>= f) permutationCallCost Q →
        i ≤ Q ∧ ∀ v : Fin (i + 1) → RateBytes, v 0 = Lane.rateBytes s →
          QueryCostAtMost (f v) permutationCallCost (Q - i)
  | 0, f, s, Q, h => by
    refine ⟨Nat.zero_le _, fun v hv ↦ ?_⟩
    have e : v = fun _ ↦ Lane.rateBytes s := by
      funext j
      rw [Fin.eq_zero j, hv]
    simpa [squeezeV, e] using h
  | i + 1, f, s, Q, h => by
    simp only [squeezeV, bind_assoc, pure_bind] at h
    change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr (.forward _))) >>= fun s' ↦
      squeezeV queryPermutation i s' >>= fun rest ↦ f (Fin.cons _ rest)) permutationCallCost Q at h
    rw [isWeightBound_query_bind_iff] at h
    have h1 : 1 ≤ Q := by simpa [permutationCallCost] using h.1
    refine ⟨?_, fun v hv ↦ ?_⟩
    · obtain ⟨hi, -⟩ := isWeightBound_squeezeV_bind_inv i s _ (h.2 s)
      simp only [permutationCallCost] at hi
      omega
    · obtain ⟨-, h2⟩ := isWeightBound_squeezeV_bind_inv i (rateState (v 1)) _
        (h.2 (rateState (v 1)))
      have := h2 (Fin.tail v) (by rw [rateBytes_rateState]; rfl)
      rw [← hv, Fin.cons_self_tail] at this
      simpa [permutationCallCost, show Q - 1 - i = Q - (i + 1) by omega] using this

theorem isWeightBound_xofOverPermutation_bind {β : Type} (msg : XofInput)
    {f : XofAnswer msg → OracleComp RandomPermutationOracles β} {Q' : ℕ}
    (hf : ∀ d, QueryCostAtMost (f d) permutationCallCost Q') :
    QueryCostAtMost (xofOverPermutation msg >>= f) permutationCallCost (Q' + msg.calls) := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc, pure_bind]
    exact isWeightBound_absorbWith _ (fun s ↦ hf _) _ _ _
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc]
    have h := isWeightBound_absorbWith Lane.shakePadFirst
      (g := fun s ↦ squeezeV queryPermutation i s >>= f) (Q' := Q' + i)
      (fun s ↦ isWeightBound_squeezeV_bind i hf s) (msg.length / KeccakHash.rate)
      (Vector.replicate 25 0) msg
    rwa [show Q' + i + (msg.length / KeccakHash.rate + 1) =
      Q' + XofInput.calls (.inr (msg, i)) by simp only [XofInput.calls, KeccakHash.rate]; omega]
      at h

theorem isWeightBound_xofOverPermutation_bind_inv {β : Type} (msg : XofInput)
    {f : XofAnswer msg → OracleComp RandomPermutationOracles β} {Q : ℕ}
    (h : QueryCostAtMost (xofOverPermutation msg >>= f) permutationCallCost Q) :
    msg.calls ≤ Q ∧ ∀ d, QueryCostAtMost (f d) permutationCallCost (Q - msg.calls) := by
  rcases msg with msg | ⟨msg, i⟩
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc, pure_bind] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ _ h
    refine ⟨h1, fun d ↦ ?_⟩
    have := h2 (rateState d)
    rwa [rateBytes_rateState] at this
  · simp only [xofOverPermutation, xofHashLanes, bind_assoc] at h
    obtain ⟨h1, h2⟩ := isWeightBound_absorbWith_inv _ _ _ _ _ h
    have hi : ∀ d : Fin (i + 1) → RateBytes, i ≤ Q - (msg.length / KeccakHash.rate + 1) ∧
        QueryCostAtMost (f d) permutationCallCost (Q - (msg.length / KeccakHash.rate + 1) - i) := by
      intro d
      obtain ⟨h3, h4⟩ := isWeightBound_squeezeV_bind_inv i (rateState (d 0)) _
        (h2 (rateState (d 0)))
      exact ⟨h3, h4 d (rateBytes_rateState _).symm⟩
    have hc : XofInput.calls (.inr (msg, i)) = msg.length / KeccakHash.rate + 1 + i := by
      simp only [XofInput.calls, KeccakHash.rate]
    refine ⟨?_, fun d ↦ ?_⟩
    · have := (hi fun _ ↦ Vector.replicate 136 0).1
      omega
    · have := (hi d).2
      rwa [show Q - (msg.length / KeccakHash.rate + 1) - i = Q - XofInput.calls (.inr (msg, i)) by
        omega] at this

/-! ## Expanding the hash oracle -/

/-- Each hash call expanded into its permutation calls; coins, `π` and `π⁻¹` are unchanged. -/
def expand : QueryImpl KSpecH (OracleComp RandomPermutationOracles)
  | .inl n => liftM (RandomPermutationOracles.query (.inl n))
  | .inr (.inl m) => xofOverPermutation m
  | .inr (.inr q) => liftM (RandomPermutationOracles.query (.inr q))

/-- The statement's oracles among those with the hash oracle. -/
def embed : QueryImpl RandomPermutationOracles (OracleComp KSpecH)
  | .inl n => liftM (KSpecH.query (.inl n))
  | .inr q => liftM (KSpecH.query (.inr (.inr q)))

theorem kImpl_compose_expand : lazyRandomPermutationOracles ∘ₛ expand = kImplH := by
  funext t
  rcases t with n | m | q
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl
  · change simulateQ lazyRandomPermutationOracles (xofHashLanes queryPermutation m) =
      xofHashLanes (fun x ↦ lazyRandomPermutation (.forward x)) m
    rw [simulateQ_xofHashLanes]
    simp only [queryPermutation, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, expand, simulateQ_spec_query]
    rfl

/-- An expanded game has the game's distribution. -/
theorem runK_expand {α : Type} (G : OracleComp KSpecH α) :
    runWithRandomPermutation (simulateQ expand G) = runKH G := by
  rw [runWithRandomPermutation, runKH, ← QueryImpl.simulateQ_compose, kImpl_compose_expand]

theorem simulateQ_expand_embed {α : Type} (A : OracleComp RandomPermutationOracles α) :
    simulateQ expand (simulateQ embed A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with n | q
  · simp [embed, expand]
  · simp [embed, expand]

theorem isWeightBound_expand {α : Type} {G : OracleComp KSpecH α} {Q : ℕ}
    (h : QueryCostAtMost G permCallsH Q) :
    QueryCostAtMost (simulateQ expand G) permutationCallCost Q := by
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    rw [simulateQ_query_bind]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨Nat.zero_le _, fun u ↦ ih u (h.2 u)⟩
    · change QueryCostAtMost (xofOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q
      have h1 : m.calls ≤ Q := h.1
      have := isWeightBound_xofOverPermutation_bind m (fun d ↦ ih d (h.2 d))
      rwa [show Q - permCallsH (.inr (.inl m)) + m.calls = Q by
        simp only [permCallsH]; omega] at this
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q
      exact (isWeightBound_query_bind_iff _ _ _ _).mpr ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- An expanded game is within `Q` permutation calls exactly when the game is. -/
theorem isWeightBound_expand_iff {α : Type} (G : OracleComp KSpecH α) (Q : ℕ) :
    QueryCostAtMost (simulateQ expand G) permutationCallCost Q ↔
      QueryCostAtMost G permCallsH Q := by
  refine ⟨fun h ↦ ?_, isWeightBound_expand⟩
  induction G using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind] at h
    rw [isWeightBound_query_bind_iff]
    rcases t with n | m | q
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨Nat.zero_le _, fun u ↦ ih u _ (h.2 u)⟩
    · change QueryCostAtMost (xofOverPermutation m >>= fun u ↦ simulateQ expand (k u))
        permutationCallCost Q at h
      obtain ⟨h1, h2⟩ := isWeightBound_xofOverPermutation_bind_inv m h
      exact ⟨h1, fun d ↦ ih d _ (h2 d)⟩
    · change QueryCostAtMost (liftM (RandomPermutationOracles.query (.inr q)) >>= fun u ↦
        simulateQ expand (k u)) permutationCallCost Q at h
      rw [isWeightBound_query_bind_iff] at h
      exact ⟨h.1, fun u ↦ ih u _ (h.2 u)⟩

/-! ## The SUF-CMA game -/

section SufCma

variable {R₁ R₂ K Seed PK SK Req Resp F : Type} (e₁ : DigestBytes ≃ R₁) (len : K → ℕ)
  (rd : K → List UInt8 → R₂)

def embedS : QueryImpl (RandomPermutationOracles + (Req →ₒ Resp))
    (OracleComp (KSpecH + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦ liftM ((KSpecH + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl KSpecH (OracleComp (KSpecH + (Req →ₒ Resp)))) (embed t)
  | .inr r => liftM ((KSpecH + (Req →ₒ Resp)).query (.inr r))

def expandS : QueryImpl (KSpecH + (Req →ₒ Resp))
    (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => simulateQ (fun u ↦
      liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
      QueryImpl RandomPermutationOracles
        (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) (expand t)
  | .inr r => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r))

theorem simulateQ_expandS_embedS {α : Type}
    (A : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    simulateQ expandS (simulateQ embedS A) = A := by
  rw [← QueryImpl.simulateQ_compose]
  conv_rhs => rw [← simulateQ_id' A]
  congr 1
  funext t
  rcases t with (n | q) | r
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS, embed, expand]
  · simp [embedS, expandS]

theorem simulateQ_expand_hashKH {β : Type} (X : OracleComp (TwoHashSpec R₁ R₂ K) β) :
    simulateQ expand (simulateQ (hashKH e₁ len rd) X) =
      simulateQ (twoHashOverPermutation e₁ len rd) X := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rcases t with m | ⟨m, k⟩
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, xofOverPermutation,
      Lanes.keccak256With_eq_xof, Functor.map_map, Lanes.toBytes_ofRpm]
  · simp only [QueryImpl.apply_compose, hashKH, twoHashOverPermutation, expand, simulateQ_map,
      simulateQ_spec_query, xofOverPermutation, shake256_eq,
      Lanes.shake256With_eq_xof, Functor.map_map]

/-- The statement's game is the game with the hash oracle, expanded, of the embedded adversary. -/
theorem rpmGame_eq_expand (S : SchemeWithTwoHashes R₁ R₂ K Seed PK SK Req Resp F)
    (main : PK → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F) :
    forgeryGameWithHash e₁ len rd S main =
      simulateQ expand (rpmGameH e₁ len rd S fun pk ↦ simulateQ embedS (main pk)) := by
  have hmid : ∀ (sk : SK) {α : Type} (oa : OracleComp (KSpecH + (Req →ₒ Resp)) α),
      simulateQ expand ((simulateQ (QueryImpl.ofLift KSpecH
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) + signingOracleKH e₁ len rd S sk)
          oa).run) =
      (simulateQ (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
          loggedSigningOracleWithHash e₁ len rd S sk) (simulateQ expandS oa)).run := by
    intro sk α oa
    refine simulateQ_writer_run_comm _ _ _ _ (fun t ↦ ?_) oa
    rcases t with t | r
    · have h2 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ len rd S sk) (.inl t)).run =
            (·, ∅) <$> (liftM (KSpecH.query t) : OracleComp KSpecH _) := rfl
      have h5 : (QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ len rd S sk) ∘ₛ
              (fun u ↦ liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl u)) :
                QueryImpl RandomPermutationOracles
                  (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))) =
          QueryImpl.ofLift RandomPermutationOracles
            (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) := by
        funext u
        simp only [QueryImpl.apply_compose, simulateQ_spec_query]
        rfl
      rw [h2, simulateQ_map, simulateQ_spec_query, expandS, ← QueryImpl.simulateQ_compose, h5,
        run_simulateQ_ofLift_writer]
      rfl
    · have h3 : ((QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
          signingOracleKH e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
            simulateQ (hashKH e₁ len rd) (S.sign sk r) := by
        simp [signingOracleKH]
      have h3' : ((QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
            loggedSigningOracleWithHash e₁ len rd S sk) (.inr r)).run = (fun u ↦ (u, [⟨r, u⟩])) <$>
              simulateQ (twoHashOverPermutation e₁ len rd) (S.sign sk r) := by
        simp [loggedSigningOracleWithHash]
      rw [h3, simulateQ_map, simulateQ_expand_hashKH, expandS, simulateQ_spec_query, h3']
  simp only [forgeryGameWithHash, rpmGameH, simulateQ_bind, simulateQ_pure,
    simulateQ_expand_hashKH, hmid, simulateQ_expandS_embedS]
  rw [simulateQ_liftM_of_coins _ (fun n ↦ rfl)]

end SufCma

end Common.TwoHash
