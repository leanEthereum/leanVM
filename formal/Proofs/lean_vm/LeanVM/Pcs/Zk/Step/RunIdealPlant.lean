module

public import LeanVM.Pcs.Zk.Step.RunIdealHit

/-!
# The run against the ideal opening: a planted tree

`plant_step_proved`: the step S1 of `RunIdealSteps.lean`. From states of size `N` with the
invariant of the simulator, an event computed after `plant` is at most as likely as an event
computed after a uniform point, plus `plantErr N`.

* `prEvent_bind_le_uniform`: an event after a draw against an event after a uniform value, for a
  relation between the draws and the values that holds at each value with probability at most
  that of the value.
* `prEvent_oodCoord_eq`: the coordinate read from a uniform state takes a value with probability
  at most `2^-192`.
* `sized3_of_mem_support_runS`: a computation of cost `Q` takes states of size `N`, the rooted
  states counted, to states of size `N + Q`.
* `held_of_mem_support`, `runS_held`: the calls of `π` at the inputs of a point leave them edges
  of the simulator (`Held`), and are answered again alike.
* `prEvent_point_eq_le`, `prEvent_not_capFree_le`: from new inputs the point takes a value, no
  answer of the capacity of the inputs (`CapFree`), with probability at most `2^-192` for each
  coordinate, and an answer has that capacity with probability at most `2^-512` for each.
* `prEvent_not_ready_once_le`: the inputs of the point of a fresh root are new but with
  probability the size of the states over `2^320`, counted once for all the coordinates.
* `plantRun`, `runS_plantStep`, `gameEnv_plant_run`: the step as the planted tree, then the calls
  of the point once.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost cost_bind cost_pure blocks)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## An event after a draw against a uniform value -/

/-- **An event after a draw, by the values the draw is related to.** If the draw is related to
each value with probability at most `δ`, to no value with probability at most `ε`, and the event
after a draw related to `u` has probability at most `f u`, then the event after the draw has
probability at most `δ` times the sum of `f`, plus `ε`. -/
theorem prEvent_bind_le_sum {W U : Type} [Fintype U] (X : ProbComp W) (K : W → ProbComp Prop)
    (R : W → U → Prop) (f : U → ℝ≥0∞) {δ ε : ℝ≥0∞}
    (h1 : ∀ u, Pr{let w ← X}[R w u] ≤ δ) (h2 : Pr{let w ← X}[¬∃ u, R w u] ≤ ε)
    (h3 : ∀ w ∈ support X, ∀ u, R w u → Pr{let b ← K w}[b] ≤ f u) :
    Pr{let b ← X >>= K}[b] ≤ δ * ∑ u, f u + ε := by
  classical
  have e : Pr{let b ← X >>= K}[b] = ∑' w, Pr{let z ← X}[z = w] * Pr{let b ← K w}[b] :=
    prEvent_bind_eq_tsum_prEvent X K
  have hfin : ∑ u, f u = ∑' u, f u := (tsum_fintype f).symm
  have hpt : ∀ w, Pr{let z ← X}[z = w] * Pr{let b ← K w}[b] ≤
      (if ¬∃ u, R w u then Pr{let z ← X}[z = w] else 0) +
        ∑' u, (if R w u then Pr{let z ← X}[z = w] else 0) * f u := by
    intro w
    by_cases hw : w ∈ support X
    · by_cases hR : ∃ u, R w u
      · obtain ⟨u, hu⟩ := hR
        refine le_trans ?_ le_add_self
        refine le_trans ?_ (le_tsum _ u)
        simp only [hu, ↓reduceIte]
        exact mul_le_mul' le_rfl (h3 w hw u hu)
      · simp only [hR, not_false_eq_true, ↓reduceIte]
        exact le_add_right (mul_le_of_le_one_right' (prEvent_le_one _))
    · rw [prEvent_eq_zero_of_not_mem_support X hw, zero_mul]
      exact zero_le
  rw [e]
  refine (tsum_le_tsum hpt).trans ?_
  rw [tsum_add, tsum_comm, add_comm, hfin, ← ENNReal.tsum_mul_left]
  refine add_le_add (tsum_le_tsum fun u ↦ ?_) ?_
  · rw [ENNReal.tsum_mul_right, ← prEvent_eq_tsum_ite X fun w ↦ R w u]
    exact mul_le_mul' (h1 u) le_rfl
  · rw [← prEvent_eq_tsum_ite X fun w ↦ ¬∃ u, R w u]
    exact h2

/-- **An event after a draw against an event after a uniform value.** Let a relation between the
draws and the values of a finite type hold at each value with probability at most that of the
value, and at no value with probability at most `ε`. If the event after a draw related to `u` is
at most as likely as an event after `u`, up to `η`, and up to `η'` more where `u` is outside `P`,
then the event after the draw is at most as likely as the event after a uniform value, up to
`η`, `η'` as often as a uniform value is outside `P`, and `ε`. -/
theorem prEvent_bind_le_uniform {W U : Type} [Fintype U] [Nonempty U] [SampleableType U]
    (X : ProbComp W) (K : W → ProbComp Prop) (G : U → ProbComp Prop) (P : U → Prop)
    (R : W → U → Prop) {η η' ε : ℝ≥0∞}
    (h1 : ∀ u, Pr{let w ← X}[R w u] ≤ (Fintype.card U : ℝ≥0∞)⁻¹)
    (h2 : Pr{let w ← X}[¬∃ u, R w u] ≤ ε)
    (h3 : ∀ w ∈ support X, ∀ u, R w u →
      (P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η) ∧
        (¬P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η + η')) :
    Pr{let b ← X >>= K}[b] ≤
      Pr{let b ← ($ᵗ U) >>= G}[b] + η + Pr{let u ← $ᵗ U}[¬P u] * η' + ε := by
  classical
  have hc0 : (Fintype.card U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card U : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hG : ∑ u, (Fintype.card U : ℝ≥0∞)⁻¹ * Pr{let b ← G u}[b] =
      Pr{let b ← ($ᵗ U) >>= G}[b] := by
    have e : Pr{let b ← ($ᵗ U) >>= G}[b] =
        ∑' u, Pr{let z ← $ᵗ U}[z = u] * Pr{let b ← G u}[b] :=
      prEvent_bind_eq_tsum_prEvent ($ᵗ U) G
    rw [e, tsum_fintype]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [SampleableType.prEvent_uniformSample_eq_singleton]
  have hη : ∑ _u : U, (Fintype.card U : ℝ≥0∞)⁻¹ * η = η := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hc0 hct, one_mul]
  have hP : ∑ u, (Fintype.card U : ℝ≥0∞)⁻¹ * (if P u then 0 else η') =
      Pr{let u ← $ᵗ U}[¬P u] * η' := by
    rw [prEvent_eq_tsum_ite ($ᵗ U) fun u ↦ ¬P u, tsum_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    by_cases hu : P u <;> simp [hu]
  refine (prEvent_bind_le_sum X K R
    (fun u ↦ Pr{let b ← G u}[b] + η + if P u then 0 else η') h1 h2 fun w hw u hR ↦ ?_).trans
    (add_le_add (le_of_eq ?_) le_rfl)
  · by_cases hu : P u
    · simp only [hu, ↓reduceIte, add_zero]
      exact (h3 w hw u hR).1 hu
    · simp only [hu, ↓reduceIte]
      exact (h3 w hw u hR).2 hu
  · rw [Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [hG, hη, hP]

/-- A list of a length is the list of a function. -/
theorem exists_ofFn_eq {α : Type} {m : Nat} (l : List α) (hl : l.length = m) :
    ∃ u : Fin m → α, List.ofFn u = l := by
  subst hl
  exact ⟨l.get, List.ofFn_get l⟩

/-- A uniform point takes each value with probability `2^-192` for each coordinate. -/
theorem card_point_inv (m : Nat) :
    (Fintype.card (Fin m → E) : ℝ≥0∞)⁻¹ = (1 / 2 ^ 192) ^ m := by
  rw [Fintype.card_fun, E.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    one_div, ENNReal.inv_pow]

/-! ## A coordinate takes a value -/

/-- The `24` bytes of a digest from which the coordinate is read. -/
def coordBytes (d : Common.DigestBytes320) : Vector UInt8 24 :=
  Vector.ofFn fun i : Fin 24 ↦ d[8 + i.val]

/-- A byte of the `24` bytes of a digest. -/
theorem coordBytes_getElem (d : Common.DigestBytes320) (q : Nat) (hq : q < 24) :
    (coordBytes d)[q] = d[8 + q] := by
  simp only [coordBytes, Vector.getElem_ofFn]

/-- The digest as its `24` bytes from byte `8` and the others. -/
def coordEquiv : Common.DigestBytes320 ≃ Vector UInt8 24 × Vector UInt8 16 where
  toFun d := (coordBytes d,
    Vector.ofFn fun i : Fin 16 ↦ if h : i.val < 8 then d[i.val] else d[24 + i.val])
  invFun z := Vector.ofFn fun i : Fin 40 ↦
    if h : i.val < 8 then z.2[i.val]
    else if h' : i.val < 32 then z.1[i.val - 8] else z.2[i.val - 24]
  left_inv d := by
    refine Vector.ext fun i hi ↦ ?_
    simp only [coordBytes, Vector.getElem_ofFn]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  right_inv z := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [coordBytes, Vector.getElem_ofFn]
      split_ifs <;> first | omega | (congr 1; omega)
    · simp only [Vector.getElem_ofFn]
      split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **The `24` bytes of a uniform state take a value with probability `2^-192`.** -/
theorem prEvent_coordBytes_eq (t : Vector UInt8 24) :
    Pr{let y ← $ᵗ Common.KState320}[coordBytes y.1.1 = t] = 1 / 2 ^ 192 := by
  have h1 : Pr{let y ← $ᵗ Common.KState320}[coordBytes y.1.1 = t] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[coordBytes z.1 = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ coordBytes z.1 = t
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[coordBytes z.1 = t] =
      Pr{let d ← $ᵗ Common.DigestBytes320}[coordBytes d = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
      fun d ↦ coordBytes d = t
  have h3 : Pr{let d ← $ᵗ Common.DigestBytes320}[coordBytes d = t] =
      Pr{let z ← $ᵗ (Vector UInt8 24 × Vector UInt8 16)}[z.1 = t] :=
    SampleableType.prEvent_uniformSample_equiv coordEquiv fun z ↦ z.1 = t
  have h4 : Pr{let z ← $ᵗ (Vector UInt8 24 × Vector UInt8 16)}[z.1 = t] =
      Pr{let a ← $ᵗ (Vector UInt8 24)}[a = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Vector UInt8 24) (β := Vector UInt8 16)
      fun a ↦ a = t
  rw [h1, h2, h3, h4, SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) ^ 24 = 2 ^ 192 by norm_num, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- The bytes of the digest of a state from byte `8` are `24`. -/
theorem length_drop_digestBytes (v : KeccakState) :
    ((KeccakHash.digestBytes (stateDigest v)).drop (32 - 24)).length = 24 := by
  simp [KeccakHash.digestBytes, stateDigest, wordBytes_len]

/-- The bytes of the digest of a state from byte `8`, as bytes of its lanes. -/
theorem getD_drop_digestBytes (v : KeccakState) (q : Nat) (hq : q < 24) :
    ((KeccakHash.digestBytes (stateDigest v)).drop (32 - 24)).getD q 0 =
      (wordBytes (v[(8 + q) / 8]'(by omega))).getD ((8 + q) % 8) 0 := by
  have hlist : ∀ i (hi : i < 4), [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2,
      Keccak.lane v 3][i]'(by simpa using hi) = v[i] := by
    intro i hi
    interval_cases i <;> simp [lane_eq_getElem]
  have e : ((KeccakHash.digestBytes (stateDigest v)).drop (32 - 24)).getD q 0 =
      (lanesBytes [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2,
        Keccak.lane v 3]).getD (8 + q) 0 := by
    simp [KeccakHash.digestBytes, stateDigest, lanesBytes, List.getD_eq_getElem?_getD]
  rw [e, getD_lanesBytes _ _ (by simp; omega), hlist _ (by omega)]

/-- A byte of the digest of a state on bytes, as a byte of its lanes. -/
theorem getElem_digest_ofRpm (y : Common.KState320) (j : Nat) (hj : j < 40) :
    y.1.1[j] = (wordBytes ((state320Equiv.symm y)[j / 8]'(by omega))).getD (j % 8) 0 := by
  have := state320_fst_fst (state320Equiv.symm y) j hj
  rwa [state320Equiv.apply_symm_apply] at this

/-- **The bytes the coordinate is read from** are the `24` bytes of the digest from byte `8`. -/
theorem drop_digestBytes_eq (y : Common.KState320) :
    (KeccakHash.digestBytes (stateDigest (state320Equiv.symm y))).drop (32 - 24) =
      (coordBytes y.1.1).toList := by
  refine List.ext_getElem ?_ fun q h1 h2 ↦ ?_
  · rw [length_drop_digestBytes, Vector.length_toList]
  · have hq : q < 24 := by rw [length_drop_digestBytes] at h1; exact h1
    rw [← List.getD_eq_getElem _ 0 h1, getD_drop_digestBytes _ q hq, Vector.getElem_toList,
      coordBytes_getElem _ q hq]
    exact (getElem_digest_ofRpm y (8 + q) (by omega)).symm

/-- **The coordinate read from a state is the element of its `24` bytes.** -/
theorem oodCoord_eq (y : Common.KState320) :
    oodCoord (state320Equiv.symm y) = elementOfBytes (coordBytes y.1.1).toList :=
  congrArg elementOfBytes (drop_digestBytes_eq y)

/-- **`24` bytes are determined by their element.** -/
theorem elementOfBytes_inj24 {B B' : Bytes} (hB : B.length = 24) (hB' : B'.length = 24)
    (h : elementOfBytes B = elementOfBytes B') : B = B' := by
  have h0 : littleEndianLane B.reverse 0 = littleEndianLane B'.reverse 0 :=
    congrArg (fun e : E ↦ K.lane e.c0) h
  have h1 : littleEndianLane B.reverse 1 = littleEndianLane B'.reverse 1 :=
    congrArg (fun e : E ↦ K.lane e.c1) h
  have h2 : littleEndianLane B.reverse 2 = littleEndianLane B'.reverse 2 :=
    congrArg (fun e : E ↦ K.lane e.c2) h
  have hlane : ∀ i < 3, littleEndianLane B.reverse i = littleEndianLane B'.reverse i := by
    intro i hi
    interval_cases i
    exacts [h0, h1, h2]
  have hrev : B.reverse = B'.reverse := by
    refine List.ext_getElem (by simp [hB, hB']) fun p hp1 hp2 ↦ ?_
    have hp : p < 24 := by simpa [hB] using hp1
    have := congrArg (fun w ↦ (wordBytes w).getD (p % 8) 0) (hlane (p / 8) (by omega))
    simp only [wordBytes_leLane_getD _ _ _ (Nat.mod_lt _ (by norm_num)),
      show 8 * (p / 8) + p % 8 = p by omega] at this
    rwa [List.getD_eq_getElem _ _ hp1, List.getD_eq_getElem _ _ hp2] at this
  exact List.reverse_inj.mp hrev

/-- **The coordinate read from a uniform state takes a value with probability at most
`2^-192`.** -/
theorem prEvent_oodCoord_eq (z : E) :
    Pr{let y ← $ᵗ Common.KState320}[oodCoord (state320Equiv.symm y) = z] ≤ 1 / 2 ^ 192 := by
  by_cases hz : ∃ y₀ : Common.KState320, oodCoord (state320Equiv.symm y₀) = z
  · obtain ⟨y₀, rfl⟩ := hz
    refine (prEvent_mono _ _ _ fun y hy ↦ ?_).trans (prEvent_coordBytes_eq (coordBytes y₀.1.1)).le
    rw [oodCoord_eq, oodCoord_eq] at hy
    exact Vector.toList_inj.mp (elementOfBytes_inj24 Vector.length_toList
      Vector.length_toList hy)
  · exact (prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hz ⟨y, hy⟩).le.trans zero_le

/-! ## The rooted states of the simulator -/

/-- **A step of the simulator adds at most one rooted state.** -/
theorem rooted_simStep (q : Common.PermutationQuery Common.KState320) (s : RomSim) (c : RomCache)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) :
    w.1.2.chains.length ≤ s.chains.length + 1 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      simp
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        simp
      · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, rfl⟩ := hw
          simp
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, hv, ec, -, rfl⟩ := hw
          simp
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp

/-- **A call adds at most its cost to the rooted states.** -/
theorem rooted_query (s : RomSim) (c : RomCache) (t : LSpec.Domain) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c),
      w.1.2.chains.length ≤ s.chains.length + callCost t := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [runS_permQuery] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact rooted_simStep _ s c hv
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _

/-- **A computation of cost at most `Q` adds at most `Q` rooted states.** -/
theorem rooted_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) {Q : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) :
    ∀ w ∈ support (runS X s c), w.1.2.chains.length ≤ s.chains.length + Q := by
  induction X using OracleComp.inductionOn generalizing Q s c with
  | pure a =>
    intro w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    have h1 := rooted_query s c t v hv
    have h2 := ih v.1.1 (hX.2 v.1.1) w hw
    have h3 := hX.1
    omega

/-- **A computation of cost at most `Q` takes states of size `N`, the rooted states counted, to
states of size `N + Q`.** -/
theorem sized3_of_mem_support_runS {α : Type} (X : OracleComp LSpec α) {Q N : Nat} {s : RomSim}
    {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) (h : Sized3 N s c) :
    ∀ w ∈ support (runS X s c), Sized3 (N + Q) w.1.2 w.2 := by
  intro w hw
  refine ⟨sized_of_mem_support_runS X hX h.1 w hw, ?_⟩
  have h1 := rooted_of_mem_support_runS X hX w hw
  have h2 := h.2
  omega

/-! ## The calls of a point, on the whole support -/

/-- A new edge keeps the answers of the simulator and answers its input. -/
theorem forwardLookup_cons_new {edges : Common.PermutationEdges Common.KState320}
    {x : Common.KState320} (y : Common.KState320) (hx : Common.forwardLookup edges x = none) :
    (∀ x' y', Common.forwardLookup edges x' = some y' →
      Common.forwardLookup ((x, y) :: edges) x' = some y') ∧
      Common.forwardLookup ((x, y) :: edges) x = some y := by
  refine ⟨fun x' y' h ↦ ?_, forwardLookup_cons_self _ _ _⟩
  rw [forwardLookup_cons_of_ne fun e ↦ by rw [e, h] at hx; cases hx]
  exact h

/-- **A call of `π` keeps the answers of the simulator and leaves its input answered.** -/
theorem simStep_forward_support {s : RomSim} {c : RomCache} {x : Common.KState320}
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep (.forward x) s c)) :
    (∀ x' y', Common.forwardLookup s.edges x' = some y' →
      Common.forwardLookup w.1.2.edges x' = some y') ∧
      Common.forwardLookup w.1.2.edges x = some w.1.1 := by
  rcases hx : Common.forwardLookup s.edges x with _ | y
  · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
    · rw [simStep_of_chain_none c hx hch] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact forwardLookup_cons_new _ hx
    · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
      · rw [simStep_of_unpad_none c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        exact forwardLookup_cons_new _ hx
      · rw [simStep_of_unpad_some c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, hv, ec, -, rfl⟩ := hw
        exact forwardLookup_cons_new _ hx
  · rw [simStep_hit c hx] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ h ↦ h, hx⟩

/-- **The inputs of a list are answered by the simulator with the coordinates of a list**: each
is an edge whose answer gives the coordinate. -/
def Held (s : RomSim) (xs : List Common.KState320) (zs : List E) : Prop :=
  List.Forall₂ (fun x z ↦ ∃ y, Common.forwardLookup s.edges x = some y ∧
    oodCoord (state320Equiv.symm y) = z) xs zs

/-- Inputs answered with coordinates are as many, and each is answered with its own. -/
theorem Held.getD {s : RomSim} {xs : List Common.KState320} {zs : List E} (h : Held s xs zs) :
    zs.length = xs.length ∧ ∀ i (hi : i < xs.length), ∃ y,
      Common.forwardLookup s.edges xs[i] = some y ∧
        oodCoord (state320Equiv.symm y) = zs.getD i 0 := by
  unfold Held at h
  induction h with
  | nil => exact ⟨rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | cons hxz _ ih =>
    refine ⟨by rw [List.length_cons, List.length_cons, ih.1], fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa using hxz
    | succ i => simpa using ih.2 i (by simpa using hi)

/-- The calls of `π` at a list of inputs, the first apart. -/
theorem runS_mapM_perm_cons {ι : Type} (u : ι → KeccakState) (b : ι) (bs : List ι) (s : RomSim)
    (c : RomCache) :
    runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
      simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
        (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
          runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
  rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
  simp only [bind_map_left, bind_pure_comp, runS_map]

/-- **The calls of `π` at a list of inputs keep the answers of the simulator and leave the inputs
answered** with the coordinates they give. -/
theorem held_of_mem_support {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache)
      (w : (List E × RomSim) × RomCache),
      w ∈ support (runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c) →
      (∀ x y, Common.forwardLookup s.edges x = some y →
        Common.forwardLookup w.1.2.edges x = some y) ∧
        Held w.1.2 (bs.map fun b ↦ state320Equiv (u b)) w.1.1
  | [], s, c, w, hw => by
    rw [List.mapM_nil, runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨fun _ _ h ↦ h, List.Forall₂.nil⟩
  | b :: bs, s, c, w, hw => by
    rw [runS_mapM_perm_cons] at hw
    simp only [mem_support_bind_iff, support_map, Set.mem_image] at hw
    obtain ⟨w₁, hw₁, v, hv, rfl⟩ := hw
    obtain ⟨hk₁, hx₁⟩ := simStep_forward_support hw₁
    obtain ⟨hk, hheld⟩ := held_of_mem_support u bs w₁.1.2 w₁.2 v hv
    exact ⟨fun x y h ↦ hk x y (hk₁ x y h), List.Forall₂.cons ⟨w₁.1.1, hk _ _ hx₁, rfl⟩ hheld⟩

/-- **Inputs that the simulator answers are answered again alike**, and nothing changes. -/
theorem runS_held {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (zs : List E) (s : RomSim) (c : RomCache),
      Held s (bs.map fun b ↦ state320Equiv (u b)) zs →
      runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c = pure ((zs, s), c)
  | [], zs, s, c, h => by
    obtain rfl := List.forall₂_nil_left_iff.mp h
    rw [List.mapM_nil, runS_pure]
  | b :: bs, zs, s, c, h => by
    obtain ⟨z, zs', ⟨y, hy, rfl⟩, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [runS_mapM_perm_cons, simStep_hit c hy, pure_bind, runS_held u bs zs' s c hrest, map_pure]

/-! ## The calls of a point, from new inputs -/

/-- **The inputs of a list are answered outside a capacity**: each is an edge of the simulator,
to a state of another capacity. -/
def CapFree (cap : Common.KCap) (s : RomSim) (xs : List Common.KState320) : Prop :=
  ∀ x ∈ xs, ∃ y, Common.forwardLookup s.edges x = some y ∧ y.2 ≠ cap

/-- **After a new input is answered** by a state of another capacity, the other inputs of that
capacity are still new. -/
theorem ready_next {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {xs : List Common.KState320} {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (hxcap : x.2 = cap) (hxn : x ∉ xs) (hcap : ∀ x' ∈ xs, x'.2 = cap) (hready : Ready s c xs)
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t) (hy1 : y.2 ≠ cap) : Ready s' c' xs := by
  intro x' hx'
  have hne : x ≠ x' := fun e ↦ hxn (e ▸ hx')
  have hch : Common.chainOf s'.chains x' = Common.chainOf s.chains x' := by
    rcases hc with hc | ⟨path, hc⟩
    · rw [hc]
    · rw [hc]
      exact chainOf_cons_of_ne (by rw [hcap x' hx']; exact hy1)
  refine ⟨by rw [he, forwardLookup_cons_of_ne hne]; exact (hready x' hx').1, ?_⟩
  rw [simKey_congr hch, hk _ fun e ↦ hne (simKey_inj (by rw [hxcap, hcap x' hx']) e.symm)]
  exact (hready x' hx').2

/-- **The calls of `π` at new inputs of one capacity are answered outside it**, except with
probability `2^-512` for each. -/
theorem prEvent_not_capFree_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ CapFree cap w.1.2 (bs.map fun b ↦ state320Equiv (u b))] ≤
        bs.length * (1 / 2 ^ 512) := by
  intro bs
  induction bs with
  | nil =>
    intro s c _ _ _
    exact (prEvent_eq_zero_of_forall_not _ _ fun w h ↦
      h fun x hx ↦ absurd hx List.not_mem_nil).le.trans zero_le
  | cons b bs ih =>
    intro s c hnd hcap hready
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_perm_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _ (fun y : Common.KState320 ↦ y.2 = cap) _
      (ε := bs.length * (1 / 2 ^ 512)) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      have hr := ready_next (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) (hnext y).1 (hnext y).2.1
        (hnext y).2.2 hy
      refine (prEvent_mono_of_support _ _ _ fun v hv hbad hfree ↦ hbad ?_).trans
        (ih (next y).1 (next y).2 hnd' (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr)
      intro x' hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact ⟨y, (held_of_mem_support u bs _ _ v hv).1 _ _ (by
          rw [(hnext y).1]
          exact forwardLookup_cons_self _ _ _), hy⟩
      · exact hfree x' hx'
    · calc _ ≤ (1 / 2 ^ 512 : ℝ≥0∞) + bs.length * (1 / 2 ^ 512) :=
            add_le_add (prEvent_cap_eq cap) le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * (1 / 2 ^ 512) := by
          rw [List.length_cons]
          push_cast
          ring

/-- **The point of new inputs of one capacity takes a value**, no answer of that capacity, with
probability at most `2^-192` for each coordinate. -/
theorem prEvent_point_eq_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache) (target : List E),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          w.1.1 = target ∧ CapFree cap w.1.2 (bs.map fun b ↦ state320Equiv (u b))] ≤
        (1 / 2 ^ 192) ^ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro s c target _ _ _
    rw [List.length_nil, pow_zero]
    exact prEvent_le_one _
  | cons b bs ih =>
    intro s c target hnd hcap hready
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    rw [runS_mapM_perm_cons, (hdist.bind_left _).prEvent_eq, bind_map_left]
    cases target with
    | nil =>
      refine (prEvent_bind_le_of_forall_le _ _ _ (ε := 0) fun y ↦ ?_).trans zero_le
      rw [prEvent_map]
      exact (prEvent_eq_zero_of_forall_not _ _ fun v h ↦ List.cons_ne_nil _ _ h.1).le
    | cons z tl =>
      refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _
        (fun y : Common.KState320 ↦ oodCoord (state320Equiv.symm y) = z ∧ y.2 ≠ cap) _
        (ε := (1 / 2 ^ 192) ^ bs.length) (fun y hy ↦ ?_) fun y hy ↦ ?_).trans ?_
      · rw [prEvent_map]
        have hr := ready_next (hcap _ List.mem_cons_self) hxn
          (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
          (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) (hnext y).1 (hnext y).2.1
          (hnext y).2.2 hy.2
        refine (prEvent_mono _ _ _ fun v hv ↦ ?_).trans
          (ih (next y).1 (next y).2 tl hnd' (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr)
        exact ⟨(List.cons.inj hv.1).2, fun x' hx' ↦ hv.2 x' (List.mem_cons_of_mem _ hx')⟩
      · rw [prEvent_map]
        refine prEvent_eq_zero_of_forall_mem_support _ _ fun v hv hq ↦ hy ?_
        obtain ⟨y', hy', hcapy⟩ := hq.2 _ List.mem_cons_self
        have hyy : Common.forwardLookup v.1.2.edges (state320Equiv (u b)) = some y :=
          (held_of_mem_support u bs _ _ v hv).1 _ _ (by
            rw [(hnext y).1]
            exact forwardLookup_cons_self _ _ _)
        rw [hyy] at hy'
        obtain rfl := Option.some.inj hy'
        exact ⟨(List.cons.inj hq.1).1, hcapy⟩
      · calc _ ≤ (1 / 2 ^ 192 : ℝ≥0∞) * (1 / 2 ^ 192) ^ bs.length :=
              mul_le_mul' ((prEvent_mono _ _ _ fun y hy ↦ hy.1).trans (prEvent_oodCoord_eq z))
                le_rfl
          _ = (1 / 2 ^ 192) ^ (b :: bs).length := (pow_succ' _ _).symm

/-! ## The inputs of the point of a fresh root -/

/-- The inputs of the out-of-domain point of a root. -/
def oodInputs (shape : Shape) (root : Digest320) : List Common.KState320 :=
  (List.range shape.n).map fun b ↦ state320Equiv (oodInput shape root b)

/-- The inputs of a point are distinct. -/
theorem oodInputs_nodup (shape : Shape) (hn : shape.n ≤ 256) (root : Digest320) :
    (oodInputs shape root).Nodup :=
  List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj (shape := shape) (root := root)
    (root' := root) (b := b) (b' := b') ((List.mem_range.mp hb).trans_le hn)
    ((List.mem_range.mp hb').trans_le hn) e).2

/-- The inputs of a point have the zero capacity. -/
theorem oodInputs_cap (shape : Shape) (root : Digest320) :
    ∀ x ∈ oodInputs shape root, x.2 = Common.KState320.zero.2 := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
  exact oodState_cap _ _ _

/-- **The out-of-domain point of a fresh root has new inputs**, counted once: for a root drawn
uniformly and written in a cache of at most `M` answers, beside a simulator of at most `N` edges,
an input of the point is an edge or is asked at a point that holds an answer with probability at
most `(N + M + 1) / 2^320`, an edge or an answered point being that of at most one root. -/
theorem prEvent_not_ready_once_le (shape : Shape) (hn : shape.n ≤ 256) (s : RomSim) {N M : Nat}
    (hs : s.edges.length ≤ N) (c2 : RomCache) (key : Bytes) (L2 : List HFS.Domain)
    (hL : KeysWithin c2 L2) (hM : L2.length ≤ M) :
    Pr{let d ← $ᵗ Common.DigestBytes320}[¬ Ready s (c2.cacheQuery (.inl key) d)
        (oodInputs shape (digest320Equiv.symm d))] ≤ ((N + M + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  have hone : ∀ {κ : Type} (hit : κ → Common.DigestBytes320 → Prop),
      (∀ g d d', hit g d → hit g d' → d = d') →
        ∀ g, Pr{let d ← $ᵗ Common.DigestBytes320}[hit g d] ≤ 1 / 2 ^ 320 := by
    intro κ hit huniq g
    by_cases hg : ∃ d₀, hit g d₀
    · obtain ⟨d₀, hd₀⟩ := hg
      exact (prEvent_mono _ _ _ fun d hd ↦ huniq g d d₀ hd hd₀).trans
        (prEvent_uniform_sDigest_eq d₀)
    · exact (prEvent_eq_zero_of_forall_not _ _ fun d hd ↦ hg ⟨d, hd⟩).le.trans zero_le
  have h1 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320)
    (s.edges.map Prod.fst)
    (fun x d ↦ ∃ b < shape.n, oodState shape (digest320Equiv.symm d) b = x) (ε := 1 / 2 ^ 320)
    fun x _ ↦ hone (fun x d ↦ ∃ b < shape.n, oodState shape (digest320Equiv.symm d) b = x)
      (fun x d d' ⟨b, hb, e⟩ ⟨b', hb', e'⟩ ↦
      digest320Equiv.symm.injective
        (oodState_inj (hb.trans_le hn) (hb'.trans_le hn) (e.trans e'.symm)).1) x
  have h2 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.DigestBytes320)
    (Sum.inl key :: L2)
    (fun t d ↦ ∃ b < shape.n, simKey s (oodState shape (digest320Equiv.symm d) b) = t)
    (ε := 1 / 2 ^ 320)
    fun t _ ↦ hone
      (fun t d ↦ ∃ b < shape.n, simKey s (oodState shape (digest320Equiv.symm d) b) = t)
      (fun t d d' ⟨b, hb, e⟩ ⟨b', hb', e'⟩ ↦
      digest320Equiv.symm.injective
        (oodState_inj (hb.trans_le hn) (hb'.trans_le hn)
          (simKey_inj (by rw [oodState_cap, oodState_cap]) (e.trans e'.symm))).1) t
  refine (prEvent_mono _ _ _ fun d hd ↦ ?_).trans ((prEvent_or_le _ _ _).trans
    ((add_le_add h1 h2).trans ?_))
  · by_contra hc
    rw [not_or] at hc
    refine hd fun x hx ↦ ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have hb' := List.mem_range.mp hb
    refine ⟨Common.fwdLookup_eq_none_iff.mpr fun hmem ↦ hc.1 ⟨_, hmem, b, hb', rfl⟩, ?_⟩
    by_contra hk
    exact hc.2 ⟨_, (hL.cacheQuery (.inl key) d) _ hk, b, hb', rfl⟩
  · rw [← add_mul, one_div, div_eq_mul_inv]
    gcongr
    rw [List.length_map, List.length_cons]
    exact_mod_cast (by omega : s.edges.length + (L2.length + 1) ≤ N + M + 1)

/-! ## The cost of the step -/

/-- **The height of the planted tree** on an admitted layout: at least one and at most `30`, for
a point of at most `32` coordinates. -/
theorem zkHeight_succ {n logInvRate : Nat} (hv : ZkValid n logInvRate) :
    ∃ k, zkHeight n logInvRate = k + 1 ∧ k + 1 ≤ 30 ∧ n + 2 ≤ 32 := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv
  have hh := levelHeight_first hv hl
  have hz : zkHeight n logInvRate = levelHeight (n + 2) first.whir := by
    simp only [zkHeight, zkLevels, hl, Option.getD_some, List.head?_cons, Option.map_some]
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hv
  dsimp only at h1 h2 h3 h4
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  exact ⟨n - 5 + logInvRate, by omega, by omega, by omega⟩

/-- **The cost of a planted tree and its point twice** on an admitted layout is at most
`plantCost`. -/
theorem plantStep_cost {n logInvRate : Nat} (hv : ZkValid n logInvRate) :
    Common.QueryCostAtMost (plantStep n logInvRate) callCost plantCost := by
  obtain ⟨k, hk, hk30, hn⟩ := zkHeight_succ hv
  have hp : 2 ^ zkHeight n logInvRate ≤ 2 ^ 30 := by
    rw [hk]
    exact Nat.pow_le_pow_right (by norm_num) hk30
  unfold plantStep
  refine cost_bind (a := 2 ^ 30) (b := 64) ((plantLevels_callCost _).mono hp) (fun _ ↦ ?_)
    (by unfold plantCost; norm_num)
  refine cost_bind (a := 32) (b := 32)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) (by omega)
  exact cost_bind (a := 32) (b := 0)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ cost_pure _ 0) (by omega)

/-! ## The step as a planted tree and the calls of its point -/

/-- **The planted tree, then the calls of the point of its root**: the levels and the cache after
the tree, with the point, the simulator and the cache after the calls. -/
noncomputable def plantRun (shape : Shape) (height : Nat) (s : RomSim) (c : RomCache) :
    ProbComp ((List (Array Digest320) × RomCache) × ((List E × RomSim) × RomCache)) :=
  (((List.range (2 ^ height)).mapM fun _ ↦ uniformDigest.toProbComp) >>= fun leaves ↦
      levelsRun height leaves.toArray c) >>= fun t ↦
    (fun w ↦ (t, w)) <$> runS ((List.range shape.n).mapM fun b ↦
      oodCoord <$> lazyOps.perm (oodInput shape (rootAt height t.1) b)) s t.2

/-- The root of planted levels is the root of the tree's height. -/
theorem plantedRoot_toArray (n logInvRate : Nat) (levels : List (Array Digest320)) :
    plantedRoot n logInvRate levels.toArray = rootAt (zkHeight n logInvRate) levels := rfl

/-- **The run of `plantStep`**: the second point is the first, each of its inputs being an edge
of the simulator after the first calls. -/
theorem runS_plantStep (n logInvRate : Nat) (s : RomSim) (c : RomCache) :
    runS (plantStep n logInvRate) s c =
      (fun z ↦ (((z.1.1.toArray, z.2.1.1, z.2.1.1), z.2.1.2), z.2.2)) <$>
        plantRun ⟨n + 2, logInvRate⟩ (zkHeight n logInvRate) s c := by
  unfold plantStep plantRun
  simp only [oodPointWith_eq]
  rw [runS_bind, runS_plantLevels, bind_map_left, map_bind]
  refine bind_congr fun t ↦ ?_
  dsimp only
  rw [plantedRoot_toArray, Functor.map_map, runS_bind, map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun w hw ↦ ?_
  have hheld := (held_of_mem_support _ _ _ _ w hw).2
  rw [runS_bind, runS_held _ _ _ _ _ hheld, pure_bind, runS_pure]
  rfl

/-- The answer and the state that `plant` leaves, from a run of `plantRun`. -/
def plantOut {n : Nat} (st : GState n)
    (z : (List (Array Digest320) × RomCache) × ((List E × RomSim) × RomCache)) :
    (List E × List E) × GState n :=
  ((z.2.1.1, z.2.1.1), ({ st.1 with levels := z.1.1.toArray }, (z.2.1.2, z.2.2)))

/-- **The step `plant` of the environment** is `plantRun`, read by `plantOut`. -/
theorem gameEnv_plant_run (choice : ZeroKnowledgeChoice) (st : GState choice.n) :
    (gameEnv plainBase choice .plant).run st =
      plantOut st <$> plantRun ⟨choice.n + 2, choice.logInvRate⟩
        (zkHeight choice.n choice.logInvRate) st.2.1 st.2.2 := by
  rw [gameEnv_run, gameMove_plant_run, runS_bind, runS_plantStep]
  simp only [runS_pure, bind_pure_comp, Functor.map_map]
  rfl

/-- **What `plant` leaves on the whole support**, where the invariant of the simulator is kept:
`PlantPost` at the point of the answer. -/
theorem plantOut_post {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) :
    ∀ z ∈ support (plantRun ⟨choice.n + 2, choice.logInvRate⟩
        (zkHeight choice.n choice.logInvRate) st.2.1 st.2.2),
      SimInv z.2.1.2 z.2.2 → ∃ u, PlantPost choice N st (plantOut st z) u := by
  intro z hz hinv
  have hsz : Sized3 (N + plantCost) z.2.1.2 z.2.2 := by
    refine sized3_of_mem_support_runS _ (plantStep_cost hvalid) hs
      (((z.1.1.toArray, z.2.1.1, z.2.1.1), z.2.1.2), z.2.2) ?_
    rw [runS_plantStep, support_map]
    exact Set.mem_image_of_mem _ hz
  simp only [plantRun, mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨t, -, w, hw, rfl⟩ := hz
  obtain ⟨hlen, hget⟩ := (held_of_mem_support _ _ _ _ w hw).2.getD
  rw [List.length_map, List.length_range] at hlen
  obtain ⟨u, hu⟩ := exists_ofFn_eq w.1.1 hlen
  refine ⟨u, ?_⟩
  unfold PlantPost PointAt plantOut
  refine ⟨hu.symm, hu.symm, rfl, ⟨List.length_ofFn, fun b hb ↦ ?_⟩, hsz, hinv⟩
  obtain ⟨y, hy1, hy2⟩ := hget b (by rw [List.length_map, List.length_range]; exact hb)
  rw [List.getElem_map, List.getElem_range] at hy1
  exact ⟨y, hy1, by rw [hu]; exact hy2⟩

/-- **The point of the planted root takes a value**, its inputs new after the tree and no answer
of their capacity, with probability at most `2^-192` for each coordinate. -/
theorem plantRun_point_le (shape : Shape) (hn : shape.n ≤ 256) (height : Nat) (s : RomSim)
    (c : RomCache) (target : List E) :
    Pr{let z ← plantRun shape height s c}[
        Ready s z.1.2 (oodInputs shape (rootAt height z.1.1)) ∧ z.2.1.1 = target ∧
          CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs shape (rootAt height z.1.1))] ≤
      (1 / 2 ^ 192) ^ shape.n := by
  unfold plantRun
  refine prEvent_bind_le_of_forall_le _ _ _ fun t ↦ ?_
  rw [prEvent_map]
  by_cases hr : Ready s t.2 (oodInputs shape (rootAt height t.1))
  · have := prEvent_point_eq_le (oodInput shape (rootAt height t.1)) Common.KState320.zero.2
      (List.range shape.n) s t.2 target (oodInputs_nodup shape hn _) (oodInputs_cap shape _) hr
    rw [List.length_range] at this
    exact (prEvent_mono _ _ _ fun w hw ↦ hw.2).trans this
  · exact (prEvent_eq_zero_of_forall_not _ _ fun w hw ↦ hr hw.1).le.trans zero_le

/-- **The inputs of the point of the planted root are new and answered outside their capacity**
but for the root not being a fresh answer of `H`, an input of its point not being new, or an
answer of the zero capacity. -/
theorem plantRun_not_ready_le (shape : Shape) (hn : shape.n ≤ 256) {N : Nat} {s : RomSim}
    {c : RomCache} (hs : Sized N s c) (k : Nat) :
    Pr{let z ← plantRun shape (k + 1) s c}[
        ¬(Ready s z.1.2 (oodInputs shape (rootAt (k + 1) z.1.1)) ∧
          CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs shape (rootAt (k + 1) z.1.1)))] ≤
      ((k + 1 : ℕ) : ℝ≥0∞) * (((N + 2 ^ (k + 1) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 +
          (shape.n : ℝ≥0∞) * (1 / 2 ^ 512) := by
  obtain ⟨hsE, L, hLN, hL⟩ := hs
  unfold plantRun
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦
      ¬Ready s t.2 (oodInputs shape (rootAt (k + 1) t.1))) _
    (ε := (shape.n : ℝ≥0∞) * (1 / 2 ^ 512)) fun t ht ↦ ?_).trans (add_le_add ?_ le_rfl)
  · rw [prEvent_map]
    have hr := not_not.mp ht
    have := prEvent_not_capFree_le (oodInput shape (rootAt (k + 1) t.1)) Common.KState320.zero.2
      (List.range shape.n) s t.2 (oodInputs_nodup shape hn _) (oodInputs_cap shape _) hr
    rw [List.length_range] at this
    exact (prEvent_mono _ _ _ fun w hw hfree ↦ hw ⟨hr, hfree⟩).trans this
  · exact plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬Ready s c' (oodInputs shape root))
      (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320)
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_ready_once_le shape hn s hsE c2 key L2 hL2 hM2)
      k c L hL (by omega)

/-- The terms of the root and of the inputs of its point are within the first term of
`plantErr`, at the sizes of the layout. -/
theorem plantErr_terms_le {k m N : Nat} (hk : k + 1 ≤ 30) (hm : m ≤ 32) :
    ((k + 1 : ℕ) : ℝ≥0∞) * (((N + 2 ^ (k + 1) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) +
        ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + (m : ℝ≥0∞) * (1 / 2 ^ 512) ≤
      ENNReal.ofReal (((N : ℝ) + 2 ^ 32) / 2 ^ 315) := by
  have h30 : 2 ^ (k + 1) ≤ 1073741824 :=
    (Nat.pow_le_pow_right (by norm_num) hk).trans (by norm_num)
  have a1 : (k + 1) * (N + 2 ^ (k + 1) + 1) ≤ 30 * (N + 1073741824 + 1) :=
    Nat.mul_le_mul hk (by omega)
  have hF : (k + 1) * (N + 2 ^ (k + 1) + 1) + (N + (N + 2 ^ (k + 1)) + 1) ≤
      32 * N + 34359738368 := by omega
  have p1 : ((k + 1 : ℕ) : ℝ≥0∞) * (((N + 2 ^ (k + 1) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320) =
      ENNReal.ofReal ((((k + 1) * (N + 2 ^ (k + 1) + 1) : ℕ) : ℝ) / 2 ^ 320) := by
    rw [← natCast_div_two_pow, Nat.cast_mul, mul_div_assoc]
  have p3 : (m : ℝ≥0∞) * (1 / 2 ^ 512) = ENNReal.ofReal ((m : ℝ) / 2 ^ 512) := by
    rw [← natCast_div_two_pow, mul_one_div]
  rw [p1, natCast_div_two_pow, p3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hF' : (((k + 1) * (N + 2 ^ (k + 1) + 1) : ℕ) : ℝ) +
      ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ) ≤ 32 * N + 34359738368 := by exact_mod_cast hF
  have hm' : (m : ℝ) ≤ 34359738368 := by
    have : (m : ℝ) ≤ 32 := by exact_mod_cast hm
    linarith
  have t1 : (m : ℝ) / 2 ^ 512 ≤ 34359738368 / 2 ^ 320 :=
    div_le_div₀ (by positivity) hm' (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t2 : (((k + 1) * (N + 2 ^ (k + 1) + 1) : ℕ) : ℝ) / 2 ^ 320 +
      ((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ) / 2 ^ 320 ≤ (32 * N + 34359738368) / 2 ^ 320 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hF' (by positivity)
  refine (add_le_add t2 t1).trans ?_
  rw [← add_div, show (2 : ℝ) ^ 320 = 2 ^ 5 * 2 ^ 315 by rw [← pow_add], ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hN0]

/-! ## S1 -/

/-- **The planted point against a uniform point** (`plant_step`). From states of size `N` with
the invariant of the simulator, an event computed after `plant` is at most as likely as an event
computed after a uniform point, plus `plantErr N`, if it is so for each answer of `plant` with
what `plant` leaves (`PlantPost`), up to `η`, and up to `η'` more at the points outside `P`,
which is paid only as often as a uniform point is outside `P`. -/
theorem plant_step_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate)
    {N : Nat} (st : GState choice.n) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (K : (List E × List E) × GState choice.n → ProbComp Prop)
    (G : (Fin (choice.n + 2) → E) → ProbComp Prop) (P : (Fin (choice.n + 2) → E) → Prop)
    (η η' : ℝ≥0∞)
    (h : ∀ w ∈ support ((gameEnv plainBase choice .plant).run st), ∀ u, PlantPost choice N st w u →
      (P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η) ∧
        (¬P u → Pr{let b ← K w}[b] ≤ Pr{let b ← G u}[b] + η + η')) :
    Pr{let b ← (gameEnv plainBase choice .plant).run st >>= K}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= G}[b] + η +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬P u] * η' + ENNReal.ofReal (plantErr N) := by
  obtain ⟨k, hk, hk30, hn32⟩ := zkHeight_succ hvalid
  have hn : (⟨choice.n + 2, choice.logInvRate⟩ : Shape).n ≤ 256 := by
    show choice.n + 2 ≤ 256
    omega
  have hpost := plantOut_post hvalid st hs
  rw [gameEnv_plant_run] at h ⊢
  rw [bind_map_left]
  refine prEvent_bind_le_uniform _ _ G P
    (fun z u ↦ (Ready st.2.1 z.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
        (rootAt (zkHeight choice.n choice.logInvRate) z.1.1)) ∧
      CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
        (rootAt (zkHeight choice.n choice.logInvRate) z.1.1))) ∧
      PlantPost choice N st (plantOut st z) u) (fun u ↦ ?_) ?_
    fun z hz u hR ↦ h _ (by rw [support_map]; exact Set.mem_image_of_mem _ hz) u hR.2
  · rw [card_point_inv]
    refine (prEvent_mono _ _ _ fun z hz ↦ ?_).trans
      (plantRun_point_le _ hn _ _ _ (List.ofFn u))
    exact ⟨hz.1.1, hz.2.1, hz.1.2⟩
  · refine (prEvent_mono_of_support _ _
      (fun z ↦ ¬(Ready st.2.1 z.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
          (rootAt (zkHeight choice.n choice.logInvRate) z.1.1)) ∧
        CapFree Common.KState320.zero.2 z.2.1.2 (oodInputs ⟨choice.n + 2, choice.logInvRate⟩
          (rootAt (zkHeight choice.n choice.logInvRate) z.1.1))) ∨ ¬SimInv z.2.1.2 z.2.2)
      fun z hz hno ↦ ?_).trans ((prEvent_or_le _ _ _).trans ?_)
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      obtain ⟨u, hu⟩ := hpost z hz hc.2
      exact hno ⟨u, hc.1, hu⟩
    · have hroot := plantRun_not_ready_le ⟨choice.n + 2, choice.logInvRate⟩ hn hs.1 k
        (s := st.2.1) (c := st.2.2)
      rw [← hk] at hroot
      have hsim := simInv_kept (plantStep choice.n choice.logInvRate) (plantStep_cost hvalid) hs
        hinv
      rw [runS_plantStep, prEvent_map] at hsim
      have h0 : (0 : ℝ) ≤ invErr N plantCost := by unfold invErr; positivity
      rw [plantErr, ENNReal.ofReal_add (by positivity) h0]
      refine add_le_add (hroot.trans ?_) hsim
      rw [hk]
      exact plantErr_terms_le hk30 hn32

end LeanPcs.Zk

end
