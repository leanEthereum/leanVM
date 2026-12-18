module

public import LeanVM.Pcs.Zk.Step.Fresh
public import LeanVM.Pcs.Zk.Calls
public import LeanVM.Protocol.Compile.Rom.Encoding

/-!
# The out-of-domain point of a root, in the random-oracle model

Each coordinate of the out-of-domain point of a root is one call of `π`, at a state that holds
the root and the coordinate's index in one Keccak-padded block absorbed from the zero state
(`oodPointWith_eq`, `oodInput`, `oodCoord`). On bytes that state has the zero capacity
(`oodState_cap`) and determines the root and the index (`oodState_inj`).

* `prEvent_oodCoord_inK`: the coordinate read from a uniform state lies in `K` with probability
  at most `2^-128`; `prEvent_challengeOf_inK`: so does the challenge of a uniform state.
* `prEvent_not_settled_le`: from a state at which the inputs of a list are new (`Ready`), the
  calls of `π` at them leave every input an edge whose answer has its coordinate outside `K`
  (`Settled`), except with probability `2^-128 + 2^-512` for each input.
* `runS_settled`: from such a state, the calls are answered again by the same states.
* `prEvent_ood_twice_le`: so the point computed twice has, the second time, a coordinate in `K`
  with at most that probability.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The point as calls of `π` -/

/-- The bytes hashed for coordinate `b` of the out-of-domain point of a root. -/
def oodBytes (shape : Shape) (root : Digest320) (b : Nat) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ LeanPcs.digestBytes root ++
    [b.toUInt8]

/-- They are `54` bytes: one block. -/
theorem oodBytes_length (shape : Shape) (root : Digest320) (b : Nat) :
    (oodBytes shape root b).length = 54 := by
  have h11 : ("leanPCS-ood".toUTF8.toList).length = 11 := by decide +kernel
  simp only [oodBytes, List.length_append, h11, Calls.digestBytes_length, List.length_cons,
    List.length_nil]

/-- The state Keccak-256 calls `π` at on a message of one block: the padded block absorbed from
the zero state. -/
def blockInput (data : Bytes) : KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦
    if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
    else Keccak.lane (Vector.replicate 25 0) i

/-- The digest Keccak-256 reads from a state. -/
def stateDigest (state : KeccakState) : Digest256 :=
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3]

/-- **Keccak-256 of less than a block is one call of `π`.** -/
theorem keccak256With_short {M : Type → Type} [Monad M] [LawfulMonad M]
    (π : KeccakState → M KeccakState) (data : Bytes) (h : data.length < 136) :
    keccak256With π data = stateDigest <$> π (blockInput data) := by
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt h
  simp only [keccak256With, h0, absorbWith, absorbBlockWith, map_eq_bind_pure_comp]
  rfl

/-- The state `π` is called at for coordinate `b` of the out-of-domain point of a root. -/
def oodInput (shape : Shape) (root : Digest320) (b : Nat) : KeccakState :=
  blockInput (oodBytes shape root b)

/-- The coordinate read from the answer of `π`: the element of the last 24 bytes of its
digest. -/
def oodCoord (state : KeccakState) : E :=
  elementOfBytes ((KeccakHash.digestBytes (stateDigest state)).drop (32 - 24))

/-- **The out-of-domain point is one call of `π` for each coordinate.** -/
theorem oodPointWith_eq {M : Type → Type} [Monad M] [LawfulMonad M]
    (π : KeccakState → M KeccakState) (shape : Shape) (root : Digest320) :
    oodPointWith π shape root =
      (List.range shape.n).mapM fun b ↦ oodCoord <$> π (oodInput shape root b) := by
  unfold oodPointWith
  refine congrArg (fun f ↦ (List.range shape.n).mapM f) (funext fun b ↦ ?_)
  rw [show "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++
      LeanPcs.digestBytes root ++ [b.toUInt8] = oodBytes shape root b from rfl,
    keccak256With_short π _ (by rw [oodBytes_length]; omega)]
  simp only [oodCoord, oodInput, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-! ## The inputs on bytes -/

/-- The input of coordinate `b` on bytes. -/
def oodState (shape : Shape) (root : Digest320) (b : Nat) : Common.KState320 :=
  state320Equiv (oodInput shape root b)

/-- It is the padded block absorbed from the zero state. -/
theorem oodState_eq (shape : Shape) (root : Digest320) (b : Nat) :
    oodState shape root b = Common.absorb Common.KState320.zero
      (block320 (padBlock (oodBytes shape root b))) := by
  rw [oodState, oodInput, blockInput, state320_absorbInput, state320_zero]

/-- **The inputs have the zero capacity.** -/
theorem oodState_cap (shape : Shape) (root : Digest320) (b : Nat) :
    (oodState shape root b).2 = Common.KState320.zero.2 := by
  rw [oodState_eq]
  rfl

/-- The bytes of a digest determine it. -/
theorem digestBytes_injective : Function.Injective LeanPcs.digestBytes := by
  intro d d' h
  have h1 : (digest320Equiv d).toList = (digest320Equiv d').toList := by
    rw [toList_digest320, toList_digest320]
    exact h
  rw [← digest320Equiv.symm_apply_apply d, Vector.toList_inj.mp h1, digest320Equiv.symm_apply_apply]

/-- The hashed bytes determine the root and the index. -/
theorem oodBytes_inj {shape : Shape} {root root' : Digest320} {b b' : Nat} (hb : b < 256)
    (hb' : b' < 256) (h : oodBytes shape root b = oodBytes shape root' b') :
    root = root' ∧ b = b' := by
  unfold oodBytes at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by
    simp only [List.length_append, Calls.digestBytes_length])
  refine ⟨digestBytes_injective (List.append_cancel_left h1), ?_⟩
  have h3 : b.toUInt8 = b'.toUInt8 := by simpa using h2
  have h4 := congrArg UInt8.toNat h3
  simpa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] using h4

/-- **The input determines the root and the index.** -/
theorem oodState_inj {shape : Shape} {root root' : Digest320} {b b' : Nat} (hb : b < 256)
    (hb' : b' < 256) (h : oodState shape root b = oodState shape root' b') :
    root = root' ∧ b = b' := by
  rw [oodState_eq, oodState_eq] at h
  have hl : ∀ r c, (oodBytes shape r c).length < 136 := fun r c ↦ by
    rw [oodBytes_length]; omega
  have h1 := block320_inj (length_padBlock _ (hl _ _)) (length_padBlock _ (hl _ _))
    (Common.absorb_injective _ h)
  rw [← keccakPadBytes_eq_padBlock _ (hl _ _), ← keccakPadBytes_eq_padBlock _ (hl _ _)] at h1
  have h2 := congrArg Common.stripPad h1
  rw [Common.stripPad_keccakPadBytes, Common.stripPad_keccakPadBytes] at h2
  exact oodBytes_inj hb hb' h2

/-! ## A coordinate in `K` -/

/-- The `16` bytes of a digest from which the two high limbs of the coordinate are read. -/
def midBytes (d : Common.DigestBytes320) : Vector UInt8 16 :=
  Vector.ofFn fun i : Fin 16 ↦ d[8 + i.val]

/-- The digest as its `16` bytes from byte `8` and the others. -/
def midEquiv : Common.DigestBytes320 ≃ Vector UInt8 16 × Vector UInt8 24 where
  toFun d := (midBytes d,
    Vector.ofFn fun i : Fin 24 ↦ if h : i.val < 8 then d[i.val] else d[16 + i.val])
  invFun z := Vector.ofFn fun i : Fin 40 ↦
    if h : i.val < 8 then z.2[i.val]
    else if h' : i.val < 24 then z.1[i.val - 8] else z.2[i.val - 16]
  left_inv d := by
    refine Vector.ext fun i hi ↦ ?_
    simp only [midBytes, Vector.getElem_ofFn]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  right_inv z := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [midBytes, Vector.getElem_ofFn]
      split_ifs <;> first | omega | (congr 1; omega)
    · simp only [Vector.getElem_ofFn]
      split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **The `16` bytes of a uniform state take a value with probability `2^-128`.** -/
theorem prEvent_midBytes_eq (t : Vector UInt8 16) :
    Pr{let y ← $ᵗ Common.KState320}[midBytes y.1.1 = t] = 1 / 2 ^ 128 := by
  have h1 : Pr{let y ← $ᵗ Common.KState320}[midBytes y.1.1 = t] =
      Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[midBytes z.1 = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320 × Common.KRest320)
      (β := Common.KCap) fun z ↦ midBytes z.1 = t
  have h2 : Pr{let z ← $ᵗ (Common.DigestBytes320 × Common.KRest320)}[midBytes z.1 = t] =
      Pr{let d ← $ᵗ Common.DigestBytes320}[midBytes d = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Common.DigestBytes320) (β := Common.KRest320)
      fun d ↦ midBytes d = t
  have h3 : Pr{let d ← $ᵗ Common.DigestBytes320}[midBytes d = t] =
      Pr{let z ← $ᵗ (Vector UInt8 16 × Vector UInt8 24)}[z.1 = t] :=
    SampleableType.prEvent_uniformSample_equiv midEquiv fun z ↦ z.1 = t
  have h4 : Pr{let z ← $ᵗ (Vector UInt8 16 × Vector UInt8 24)}[z.1 = t] =
      Pr{let a ← $ᵗ (Vector UInt8 16)}[a = t] :=
    SampleableType.prEvent_uniformSample_fst (α := Vector UInt8 16) (β := Vector UInt8 24)
      fun a ↦ a = t
  rw [h1, h2, h3, h4, SampleableType.prEvent_uniformSample_eq_singleton, Common.card_vector_uInt8,
    show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num, one_div, Nat.cast_pow, Nat.cast_ofNat]

/-- The bytes of the zero lane are zero. -/
theorem wordBytes_zero_getD (k : Nat) : (wordBytes 0).getD k 0 = 0 := by
  rcases Nat.lt_or_ge k 8 with hk | hk
  · rw [wordBytes_getD _ _ hk]
    simp
  · rw [List.getD_eq_default _ _ (by rw [wordBytes_len]; exact hk)]

/-- A list of bytes whose lane `i` is zero has zero bytes there. -/
theorem getD_of_leLane_eq_zero {bs : List UInt8} {i : Nat} (h : littleEndianLane bs i = 0)
    {k : Nat} (hk : k < 8) : bs.getD (8 * i + k) 0 = 0 := by
  rw [← wordBytes_leLane_getD bs i k hk, h, wordBytes_zero_getD]

/-- **A coordinate in `K` has its `16` bytes zero.** -/
theorem midBytes_of_inK {y : Common.KState320} (h : inK (oodCoord (state320Equiv.symm y)) = true) :
    midBytes y.1.1 = Vector.replicate 16 0 := by
  set v := state320Equiv.symm y with hv
  set B : Bytes := (KeccakHash.digestBytes (stateDigest v)).drop (32 - 24) with hB
  have hlen : B.length = 24 := by
    simp [hB, KeccakHash.digestBytes, stateDigest, wordBytes_len]
  -- the two high limbs are zero
  have hc : littleEndianLane B.reverse 1 = 0 ∧ littleEndianLane B.reverse 2 = 0 := by
    have h' : (elementOfBytes B).c1 = 0 ∧ (elementOfBytes B).c2 = 0 := of_decide_eq_true h
    exact ⟨congrArg K.lane h'.1, congrArg K.lane h'.2⟩
  -- so the first sixteen bytes are zero
  have hz : ∀ q, q < 16 → B.getD q 0 = 0 := by
    intro q hq
    have hrev : B.getD q 0 = B.reverse.getD (23 - q) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by rw [hlen]; omega), hlen]
      congr 2
      omega
    rw [hrev]
    rcases Nat.lt_or_ge q 8 with h8 | h8
    · have := getD_of_leLane_eq_zero hc.2 (k := 7 - q) (by omega)
      rwa [show 8 * 2 + (7 - q) = 23 - q by omega] at this
    · have := getD_of_leLane_eq_zero hc.1 (k := 15 - q) (by omega)
      rwa [show 8 * 1 + (15 - q) = 23 - q by omega] at this
  -- and they are the state's bytes from byte `8`
  have hy : ∀ j (hj : j < 40), y.1.1[j] = (wordBytes (v[j / 8]'(by omega))).getD (j % 8) 0 := by
    intro j hj
    have := state320_fst_fst v j hj
    rwa [hv, state320Equiv.apply_symm_apply] at this
  have hlist : ∀ i (hi : i < 4), [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2,
      Keccak.lane v 3][i]'(by simpa using hi) = v[i] := by
    intro i hi
    interval_cases i <;> simp [lane_eq_getElem]
  have hBq : ∀ q (hq : q < 16), B.getD q 0 =
      (wordBytes (v[(8 + q) / 8]'(by omega))).getD ((8 + q) % 8) 0 := by
    intro q hq
    have e : B.getD q 0 = (lanesBytes [Keccak.lane v 0, Keccak.lane v 1, Keccak.lane v 2,
        Keccak.lane v 3]).getD (8 + q) 0 := by
      simp [hB, KeccakHash.digestBytes, stateDigest, lanesBytes, List.getD_eq_getElem?_getD]
    rw [e, getD_lanesBytes _ _ (by simp; omega), hlist _ (by omega)]
  refine Vector.ext fun i hi ↦ ?_
  rw [midBytes, Vector.getElem_ofFn, Vector.getElem_replicate, hy _ (by omega), ← hBq i hi,
    hz i hi]

/-- **The coordinate read from a uniform state lies in `K` with probability at most
`2^-128`.** -/
theorem prEvent_oodCoord_inK :
    Pr{let y ← $ᵗ Common.KState320}[inK (oodCoord (state320Equiv.symm y)) = true] ≤ 1 / 2 ^ 128 :=
  (prEvent_mono _ _ _ fun _ h ↦ midBytes_of_inK h).trans (prEvent_midBytes_eq _).le

/-- At most `2^64` elements of `E` lie in `K`. -/
theorem card_filter_inK_le :
    (Finset.univ.filter fun c : E ↦ inK c = true).card ≤ 2 ^ 64 := by
  rw [← Rom.card_K, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun c ↦ c.c0) (fun _ _ ↦ Finset.mem_univ _) ?_
  intro c hc c' hc' h
  have h1 : c.c1 = 0 ∧ c.c2 = 0 := of_decide_eq_true (Finset.mem_filter.mp hc).2
  have h2 : c'.c1 = 0 ∧ c'.c2 = 0 := of_decide_eq_true (Finset.mem_filter.mp hc').2
  exact E.ext_c h (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)

/-- **The challenge of a uniform state lies in `K` with probability at most `2^-128`.** -/
theorem prEvent_challengeOf_inK :
    Pr{let y ← $ᵗ Common.KState320}[inK (challengeOf (state320Equiv.symm y)) = true] ≤
      1 / 2 ^ 128 := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter fun y : Common.KState320 ↦
      inK (challengeOf (state320Equiv.symm y)) = true).card =
        (Finset.univ.filter fun v : KeccakState ↦ inK (challengeOf v) = true).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (state320Equiv.symm.subtypeEquiv fun _ ↦ Iff.rfl)
  have hsum : ∀ {γ : Type} [Fintype γ] (p : γ → Prop) [DecidablePred p],
      (∑ u : γ, Rom.ind (p u)) = ((Finset.univ.filter p).card : ℝ≥0∞) := by
    intro γ _ p _
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by unfold Rom.ind; split_ifs <;> simp
  have h := Rom.sum_challengeOf_div fun c ↦ Rom.ind (inK c = true)
  rw [hsum, hsum, Rom.card_kstate, E.card] at h
  rw [hcard, Common.card_kState320, h]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr card_filter_inK_le) _).trans (le_of_eq ?_)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 192 = 2 ^ 64 * 2 ^ 128 by rw [← pow_add]]
  have h0 : (2 : ℝ≥0∞) ^ 64 ≠ 0 := pow_ne_zero _ (by norm_num)
  have ht : (2 : ℝ≥0∞) ^ 64 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), mul_right_comm,
    ENNReal.inv_mul_cancel h0 ht, one_mul, one_div]

/-- **The capacity of a uniform state takes a value with probability at most `2^-512`.** -/
theorem prEvent_cap_eq (k : Common.KCap) :
    Pr{let y ← $ᵗ Common.KState320}[y.2 = k] ≤ 1 / 2 ^ 512 := by
  refine SampleableType.prEvent_uniformSample_prod_le_of_forall_fst (fun z ↦ z.2 = k) fun x ↦ ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton, Common.card_kCap, one_div, Nat.cast_pow,
    Nat.cast_ofNat]

/-! ## The calls of the point -/

/-- **The inputs of a list are new** at a state (`FreshAt`). -/
def Ready (s : RomSim) (c : RomCache) (xs : List Common.KState320) : Prop := ∀ x ∈ xs, FreshAt s c x

/-- **The inputs of a list are answered outside `K`**: each is an edge of the simulator, to a
state whose coordinate is not in `K`. -/
def Settled (s : RomSim) (xs : List Common.KState320) : Prop :=
  ∀ x ∈ xs, ∃ y, Common.forwardLookup s.edges x = some y ∧
    inK (oodCoord (state320Equiv.symm y)) = false

/-- **The error of one coordinate**: its answer has the coordinate in `K`, `2^-128`, or the
capacity of the inputs, `2^-512`, after which the simulator would root the next inputs at it. -/
noncomputable def coordError : ℝ≥0∞ := 1 / 2 ^ 128 + 1 / 2 ^ 512

/-- The point the simulator asks at depends on the input's rooted path alone. -/
theorem simKey_congr {s s' : RomSim} {x : Common.KState320}
    (h : Common.chainOf s'.chains x = Common.chainOf s.chains x) : simKey s' x = simKey s x := by
  unfold simKey
  rw [h]

/-- A rooted state of another capacity roots no path of the input. -/
theorem chainOf_cons_of_ne {chains : List (Common.KState320 × List Common.KBlock320)}
    {y x : Common.KState320} {path : List Common.KBlock320} (h : y.2 ≠ x.2) :
    Common.chainOf ((y, path) :: chains) x = Common.chainOf chains x := by
  simp [Common.chainOf, h]

theorem forwardLookup_cons_of_ne {edges : Common.PermutationEdges Common.KState320}
    {x y x' : Common.KState320} (h : x ≠ x') :
    Common.forwardLookup ((x, y) :: edges) x' = Common.forwardLookup edges x' := by
  simp [Common.forwardLookup, h]

theorem forwardLookup_cons_self (edges : Common.PermutationEdges Common.KState320)
    (x y : Common.KState320) : Common.forwardLookup ((x, y) :: edges) x = some y := by
  simp [Common.forwardLookup]

/-- **After a new input is answered** by a state of another capacity whose coordinate is not in
`K`, the other inputs of that capacity are still new, and the input is answered outside `K` with
those that were. -/
theorem ready_settled_next {s : RomSim} {c : RomCache} {x : Common.KState320} {cap : Common.KCap}
    {xs done : List Common.KState320} {s' : RomSim} {c' : RomCache} {y : Common.KState320}
    (hx : Common.forwardLookup s.edges x = none) (hxcap : x.2 = cap) (hxn : x ∉ xs)
    (hcap : ∀ x' ∈ xs, x'.2 = cap) (hready : Ready s c xs) (hsettled : Settled s done)
    (he : s'.edges = (x, y) :: s.edges)
    (hc : s'.chains = s.chains ∨ ∃ path, s'.chains = (y, path) :: s.chains)
    (hk : ∀ t, t ≠ simKey s x → c' t = c t)
    (hy1 : y.2 ≠ cap) (hy2 : inK (oodCoord (state320Equiv.symm y)) = false) :
    Ready s' c' xs ∧ Settled s' (done ++ [x]) := by
  constructor
  · intro x' hx'
    have hne : x ≠ x' := fun e ↦ hxn (e ▸ hx')
    have hch : Common.chainOf s'.chains x' = Common.chainOf s.chains x' := by
      rcases hc with hc | ⟨path, hc⟩
      · rw [hc]
      · rw [hc]
        exact chainOf_cons_of_ne (by rw [hcap x' hx']; exact hy1)
    refine ⟨by rw [he, forwardLookup_cons_of_ne hne]; exact (hready x' hx').1, ?_⟩
    rw [simKey_congr hch, hk _ fun e ↦ hne (simKey_inj (by rw [hxcap, hcap x' hx']) e.symm)]
    exact (hready x' hx').2
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨yd, h1, h2⟩ := hsettled d hd
      refine ⟨yd, ?_, h2⟩
      rw [he, forwardLookup_cons_of_ne fun e ↦ by rw [e, h1] at hx; cases hx]
      exact h1
    · obtain rfl := List.mem_singleton.mp hd
      exact ⟨y, by rw [he]; exact forwardLookup_cons_self _ _ _, hy2⟩

/-- **The calls of `π` at new inputs of one capacity settle them**: from a state at which the
inputs are new and distinct, the calls leave each input an edge whose answer has its coordinate
outside `K`, except with probability `coordError` for each. -/
theorem prEvent_not_settled_le {ι : Type} (u : ι → KeccakState) (cap : Common.KCap) :
    ∀ (bs : List ι) (done : List Common.KState320) (s : RomSim) (c : RomCache),
      (bs.map fun b ↦ state320Equiv (u b)).Nodup →
      (∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap) →
      Ready s c (bs.map fun b ↦ state320Equiv (u b)) → Settled s done →
      Pr{let w ← runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c}[
          ¬ Settled w.1.2 (done ++ bs.map fun b ↦ state320Equiv (u b))] ≤
        bs.length * coordError := by
  intro bs
  induction bs with
  | nil =>
    intro done s c _ _ _ hd
    rw [List.mapM_nil, runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at ha
    subst ha
    simpa using hd
  | cons b bs ih =>
    intro done s c hnd hcap hready hsettled
    simp only [List.map_cons] at hnd hcap hready ⊢
    obtain ⟨hxn, hnd'⟩ := List.nodup_cons.mp hnd
    have hx : FreshAt s c (state320Equiv (u b)) := hready _ List.mem_cons_self
    obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx
    have hrun : runS ((b :: bs).mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c =
        simStep (.forward (state320Equiv (u b))) s c >>= fun w ↦
          (fun v ↦ ((oodCoord (state320Equiv.symm w.1.1) :: v.1.1, v.1.2), v.2)) <$>
            runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) w.1.2 w.2 := by
      rw [List.mapM_cons, runS_bind, runS_map, runS_perm]
      simp only [bind_map_left, bind_pure_comp, runS_map]
    rw [hrun, (hdist.bind_left _).prEvent_eq, bind_map_left]
    refine (prEvent_bind_le_prEvent_add _ _
      (fun y : Common.KState320 ↦ y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true) _
      (ε := bs.length * coordError) fun y hy ↦ ?_).trans ?_
    · rw [prEvent_map]
      obtain ⟨hr, hs⟩ := ready_settled_next hx.1 (hcap _ List.mem_cons_self) hxn
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx'))
        (fun x' hx' ↦ hready x' (List.mem_cons_of_mem _ hx')) hsettled (hnext y).1 (hnext y).2.1
        (hnext y).2.2 (fun h ↦ hy (Or.inl h)) (Bool.eq_false_iff.mpr fun h ↦ hy (Or.inr h))
      have := ih (done ++ [state320Equiv (u b)]) (next y).1 (next y).2 hnd'
        (fun x' hx' ↦ hcap x' (List.mem_cons_of_mem _ hx')) hr hs
      simpa only [List.append_assoc, List.singleton_append] using this
    · have hp : Pr{let y ← $ᵗ Common.KState320}[
          y.2 = cap ∨ inK (oodCoord (state320Equiv.symm y)) = true] ≤ coordError :=
        (prEvent_or_le _ _ _).trans (by
          rw [coordError, add_comm]
          exact add_le_add prEvent_oodCoord_inK (prEvent_cap_eq cap))
      calc _ ≤ coordError + bs.length * coordError := add_le_add hp le_rfl
        _ = ((b :: bs).length : ℝ≥0∞) * coordError := by
          rw [List.length_cons]
          push_cast
          ring

/-- **Inputs answered outside `K` are answered again by the same states**, and nothing
changes. -/
theorem runS_settled {ι : Type} (u : ι → KeccakState) :
    ∀ (bs : List ι) (s : RomSim) (c : RomCache),
      Settled s (bs.map fun b ↦ state320Equiv (u b)) →
      ∃ ys : List E,
        runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) s c = pure ((ys, s), c) ∧
          ∀ y ∈ ys, inK y = false
  | [], s, c, _ => ⟨[], by rw [List.mapM_nil, runS_pure], by simp⟩
  | b :: bs, s, c, h => by
    obtain ⟨y, hy, hk⟩ := h (state320Equiv (u b)) (by simp)
    obtain ⟨ys, hrun, hys⟩ := runS_settled u bs s c fun x hx ↦
      h x (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hx)
    refine ⟨oodCoord (state320Equiv.symm y) :: ys, ?_, ?_⟩
    · rw [List.mapM_cons, runS_bind, runS_map, runS_perm, simStep_hit c hy]
      simp only [map_pure, pure_bind, bind_pure_comp, runS_map, hrun]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [hk, hys z hz]

/-- **The point computed twice from new inputs, then a continuation.** An event that the
continuation never meets when no coordinate of the second point is in `K` has probability at most
`coordError` for each coordinate. -/
theorem prEvent_ood_twice_le {ι α : Type} (u : ι → KeccakState) (cap : Common.KCap)
    (bs : List ι) (s : RomSim) (c : RomCache)
    (hnd : (bs.map fun b ↦ state320Equiv (u b)).Nodup)
    (hcap : ∀ x ∈ bs.map fun b ↦ state320Equiv (u b), x.2 = cap)
    (hready : Ready s c (bs.map fun b ↦ state320Equiv (u b)))
    (K : List E → List E → OracleComp LSpec α) (q : α → Prop)
    (hK : ∀ (p1 p2 : List E) (s' : RomSim) (c' : RomCache), (∀ y ∈ p2, inK y = false) →
      Pr{let w ← runS (K p1 p2) s' c'}[q w.1.1] = 0) :
    Pr{let w ← runS ((bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) >>= fun p1 ↦
        (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (u b)) >>= fun p2 ↦ K p1 p2) s c}[q w.1.1] ≤
      bs.length * coordError := by
  rw [runS_bind]
  refine (prEvent_bind_le_prEvent_of_forall_eq_zero _ _
    (fun w ↦ ¬ Settled w.1.2 (bs.map fun b ↦ state320Equiv (u b))) _ fun w hw ↦ ?_).trans ?_
  · obtain ⟨ys, hrun, hys⟩ := runS_settled u bs w.1.2 w.2 (not_not.mp hw)
    rw [runS_bind, hrun, pure_bind]
    exact hK _ _ _ _ hys
  · have := prEvent_not_settled_le u cap bs [] s c hnd hcap hready
      fun _ h ↦ absurd h List.not_mem_nil
    simpa only [List.nil_append] using this

end LeanPcs.Zk

end
