module

public import LeanVM.Pcs.Sound.Extractor
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanVM.Protocol.Whir.Complete.Tables
import Common.Lanes
import LeanVM.Protocol.Whir.Sound.Tuple

/-!
# The commitment binds: the probabilities of the extractor's events

The events of `extract_of_static` (`Pcs/Sound/ExtractStatic.lean`) are rare in the random-oracle
experiment split at the commitment (`commitExperiment`): the adversary's commit phase `A₁`, its
opening phase `A₂`, then the verifier `V`, against the two lazily sampled random oracles over one
ordered log (`LeanVM.Protocol.Rom.loggedRO`); the outcome holds the commit phase's output, the
length `k` of the log when it ends and the final log. Read without `k`, it is the logged
experiment of `A₁ >>= A₂` (`map_commitExperiment`).

* `prEvent_badFrom_le`: an event "some fresh entry from position `k` on is bad for the entries
  before it" has probability at most `N·δ` over `N` queries, if every fresh hash query has at most
  a `δ` fraction of bad answers and no permutation answer is bad: the engine's potential on logs
  (`prEvent_run_loggedRO_le_of_freshStepBound`) with the event's indicator.
* `prEvent_rootHit_le` (iii): each fresh hash answer after the commitment is the committed root
  with probability `2^-256`, so `RootHit` has probability at most `N/2^256` over the `N` queries
  after it.
* `prEvent_oodColl_le` (iv): a coordinate answer is uniform in `E` (the last 24 bytes of a uniform
  digest, `card_oodCoordinate_preimage_le`), and the multilinear difference of two members,
  restricted to the coordinates still unknown, is affine in it: if it is not identically zero, at
  most one value makes it so (`card_zeroing_le`). So `OodColl` has probability at most
  `N·C(L, 2)/2^192`, `L` a bound on the lists' sizes.
* `prEvent_nonConstFit_le` (v): likewise one member and the committed value, `N·L/2^192` over the
  `N` queries after the commitment.
-/

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The experiment split at the commitment -/

/-- **The logged experiment split at the commitment**: the commit phase `A₁` against the logged
random oracles (`Rom.loggedRO`) from the empty log, then the opening phase `A₂` on its output and
the verifier `V` on the opening, from the log the commit phase left. The outcome is the commit
phase's output, the opening and the verdict, the length of the log at the commitment, and the
final log. -/
noncomputable def commitExperiment {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool) :
    ProbComp ((γ × α × Bool) × ℕ × Compile.Rom.Log) :=
  (simulateQ Rom.loggedRO A₁).run [] >>= fun p ↦
    (fun r : (α × Bool) × Compile.Rom.Log ↦ ((p.1, r.1.1, r.1.2), p.2.length, r.2)) <$>
      (simulateQ Rom.loggedRO (A₂ p.1 >>= fun a ↦ (a, ·) <$> V a)).run p.2

/-- **Read without the split, it is the logged experiment** of the two phases together. -/
theorem map_commitExperiment {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool) :
    (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2)) <$> commitExperiment A₁ A₂ V =
      Rom.logExperiment (A₁ >>= A₂) V := by
  unfold commitExperiment Rom.logExperiment
  rw [bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [Functor.map_map]
  exact id_map _

/-! ## The coordinates -/

/-- **24 bytes are determined by their element** (`elementOfBytes`). -/
theorem eq_of_elementOfBytes {B B' : Compile.Bytes} (hB : B.length = 24) (hB' : B'.length = 24)
    (h : elementOfBytes B = elementOfBytes B') : B = B' := by
  have hlane : ∀ i < 3, littleEndianLane B.reverse i = littleEndianLane B'.reverse i := by
    intro i hi
    have := congrArg (fun e : E ↦ (e.limb ⟨i, hi⟩).lane) h
    interval_cases i <;> simpa [elementOfBytes] using this
  have hrev : B.reverse = B'.reverse := by
    refine List.ext_getElem (by simp [hB, hB']) fun p h1 h2 ↦ ?_
    have hp : p < 24 := by simpa [hB] using h1
    have := congrArg (fun w ↦ (wordBytes w).getD (p % 8) 0) (hlane (p / 8) (by omega))
    simp only [RpmVcv.wordBytes_leLane_getD _ _ _ (Nat.mod_lt _ (by norm_num)),
      show 8 * (p / 8) + p % 8 = p by omega] at this
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact List.reverse_inj.mp hrev

/-- A digest's lanes: its first word, then the words of its bytes after the first eight. -/
theorem toList_digest (d : Digest256) :
    d.toList = Extraction.bytesWord (digestBytes d) ::
      Extraction.bytesLanes 3 ((digestBytes d).drop 8) := by
  have h := Extraction.MerkleProofs.bytesDigest_digestBytes_append d []
  rw [List.append_nil] at h
  conv_lhs => rw [← h]
  rw [Extraction.MerkleProofs.toList_bytesDigest]
  rfl

/-- **A digest is determined by its coordinate and its first word.** -/
theorem eq_of_oodCoordinate {d d' : Digest256} (h0 : d[0] = d'[0])
    (h : oodCoordinate d = oodCoordinate d') : d = d' := by
  have hlen : ∀ d : Digest256, ((digestBytes d).drop (32 - 24)).length = 24 := fun d ↦ by
    simp [Extraction.MerkleProofs.length_digestBytes]
  have hdrop := eq_of_elementOfBytes (hlen d) (hlen d') h
  have hw : ∀ d : Digest256, Extraction.bytesWord (digestBytes d) = d[0] := by
    intro d
    have := congrArg (fun l : List UInt64 ↦ l[0]?) (toList_digest d)
    simp only [List.getElem?_cons_zero, Vector.getElem?_toList] at this
    simpa using this.symm
  apply Vector.toList_inj.mp
  rw [toList_digest d, toList_digest d', hw, hw, h0]
  exact congrArg _ (congrArg _ hdrop)

open Classical in
/-- **A coordinate is uniform**: at most `|T|·2^64` digests give a coordinate in `T`, as the
coordinate is the last 24 bytes of the digest. -/
theorem card_oodCoordinate_preimage_le (T : Finset E) :
    (Finset.univ.filter fun d : Digest256 ↦ oodCoordinate d ∈ T).card ≤ T.card * 2 ^ 64 := by
  calc (Finset.univ.filter fun d : Digest256 ↦ oodCoordinate d ∈ T).card
      ≤ (T ×ˢ (Finset.univ : Finset UInt64)).card := by
        refine Finset.card_le_card_of_injOn (fun d ↦ (oodCoordinate d, d[0]))
          (fun d hd ↦ Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hd).2, Finset.mem_univ _⟩) ?_
        · intro d _ d' _ h
          exact eq_of_oodCoordinate (Prod.mk.inj h).2 (Prod.mk.inj h).1
    _ = T.card * 2 ^ 64 := by
        rw [Finset.card_product, Finset.card_univ, Compile.Rom.card_uint64]

/-! ## One coordinate -/

/-- **The equality kernel is affine in each coordinate.** -/
theorem eqEval_set : ∀ (l r : List E) (b : ℕ) (c : E),
    eqEval l (r.set b c) - eqEval l (r.set b 0) = c * (eqEval l (r.set b 1) - eqEval l (r.set b 0))
  | [], r, b, c => by simp
  | _ :: _, [], b, c => by simp
  | x :: l, z :: r, 0, c => by
    simp only [List.set_cons_zero, Whir.Complete.eqEval_cons]
    ring
  | x :: l, z :: r, b + 1, c => by
    simp only [List.set_cons_succ, Whir.Complete.eqEval_cons]
    linear_combination (1 + x + z) * eqEval_set l r b c

/-- **A multilinear extension is affine in each coordinate.** -/
theorem multilinearEval_set {m : ℕ} {f : List E} (hf : f.length = 2 ^ m) {z : List E}
    (hz : z.length = m) (b : ℕ) (c : E) :
    multilinearEval f (z.set b c) - multilinearEval f (z.set b 0) =
      c * (multilinearEval f (z.set b 1) - multilinearEval f (z.set b 0)) := by
  have hl : ∀ c, (z.set b c).length = m := fun c ↦ by rw [List.length_set, hz]
  rw [Whir.Complete.multilinearEval_eq_sum m f _ hf (hl c),
    Whir.Complete.multilinearEval_eq_sum m f _ hf (hl 0),
    Whir.Complete.multilinearEval_eq_sum m f _ hf (hl 1), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linear_combination f.getD i 0 * eqEval_set (EndToEnd.boolPoint m i) z b c

/-- `F` is affine in coordinate `b` on the points of `n` coordinates. -/
def AffineIn (n b : ℕ) (F : List E → E) : Prop :=
  ∀ z : List E, z.length = n → ∀ c,
    F (z.set b c) - F (z.set b 0) = c * (F (z.set b 1) - F (z.set b 0))

/-- A coordinate `b` unknown in a partial point is below its length. -/
theorem lt_length_of_unknown {p : List (Option E)} {b : ℕ} (hb : p[b]? = some none) :
    b < p.length := by
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hb
  exact absurd hb (by simp)

/-- A completion of a partial point, its unknown coordinate `b` set, completes the point with
`b` known. -/
theorem completes_set {p : List (Option E)} {z : List E} (hz : Completes p z) {b : ℕ}
    (hb : p[b]? = some none) (c : E) : Completes (p.set b (some c)) (z.set b c) := by
  refine ⟨by simp [hz.1], fun b' a h ↦ ?_⟩
  have hbl := lt_length_of_unknown hb
  rw [List.getElem?_set] at h ⊢
  by_cases hbb : b = b'
  · subst hbb
    simp only [↓reduceIte, hbl, hz.1] at h ⊢
    simpa using h
  · simp only [hbb, ↓reduceIte] at h ⊢
    exact hz.2 b' a h

open Classical in
/-- **One coordinate zeroes a nonzero affine restriction at most once**: for `F` affine in an
unknown coordinate `b` of a partial point `p`, at most one value `c` of the coordinate makes `F`
vanish on `p` completed by `c` when it did not vanish on `p`. -/
theorem card_zeroing_le {n b : ℕ} {F : List E → E} (hF : AffineIn n b F)
    {p : List (Option E)} (hp : p.length = n) (hb : p[b]? = some none) :
    (Finset.univ.filter fun c : E ↦ ¬ (∀ z, Completes p z → F z = 0) ∧
      ∀ z, Completes (p.set b (some c)) z → F z = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  by_contra hne
  apply hc₁.1
  intro z hz
  have hzl : z.length = n := hz.1.trans hp
  have h1 := hc₁.2 _ (completes_set hz hb c₁)
  have h2 := hc₂.2 _ (completes_set hz hb c₂)
  have e1 := hF z hzl c₁
  have e2 := hF z hzl c₂
  have hD : F (z.set b 1) - F (z.set b 0) = 0 := by
    have : (c₁ - c₂) * (F (z.set b 1) - F (z.set b 0)) = 0 := by
      linear_combination e2 - e1 + h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have h0 : F (z.set b 0) = 0 := by linear_combination h1 - e1 - c₁ * hD
  have hbl : b < z.length := by rw [hzl, ← hp]; exact lt_length_of_unknown hb
  have ez := hF z hzl z[b]
  rw [List.set_getElem_self] at ez
  linear_combination ez + h0 + z[b] * hD

/-- `f` fitting `v` is a vanishing affine function. -/
theorem affineIn_fit {n : ℕ} {f : List E} (hf : f.length = 2 ^ n) (b : ℕ) (v : E) :
    AffineIn n b fun z ↦ multilinearEval f z - v := by
  intro z hz c
  linear_combination multilinearEval_set hf hz b c

/-- Two tables agreeing is a vanishing affine function. -/
theorem affineIn_agree {n : ℕ} {f g : List E} (hf : f.length = 2 ^ n) (hg : g.length = 2 ^ n)
    (b : ℕ) : AffineIn n b fun z ↦ multilinearEval f z - multilinearEval g z := by
  intro z hz c
  linear_combination multilinearEval_set hf hz b c - multilinearEval_set hg hz b c

open Classical in
/-- **One coordinate makes a table fit a value at most once**: for a table `f` of `2^n` entries,
a value `v` and a partial point `p` of `n` coordinates whose coordinate `b` is unknown, at most
one value `c` of the coordinate makes `f` fit `v` on `p` completed by `c` when it did not fit on
`p`. -/
theorem card_transition_le {n : ℕ} {f : List E} (hf : f.length = 2 ^ n) {p : List (Option E)}
    (hp : p.length = n) {b : ℕ} (hb : p[b]? = some none) (v : E) :
    (Finset.univ.filter fun c : E ↦
      ¬ FitsOn f p v ∧ FitsOn f (p.set b (some c)) v).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (card_zeroing_le (affineIn_fit hf b v) hp hb)
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold FitsOn at hc
  exact ⟨fun h ↦ hc.2.1 fun z hz ↦ sub_eq_zero.mp (h z hz),
    fun z hz ↦ sub_eq_zero.mpr (hc.2.2 z hz)⟩

open Classical in
/-- **One coordinate makes two tables agree at most once** (`card_transition_le` for the
difference). -/
theorem card_agree_transition_le {n : ℕ} {f g : List E} (hf : f.length = 2 ^ n)
    (hg : g.length = 2 ^ n) {p : List (Option E)} (hp : p.length = n) {b : ℕ}
    (hb : p[b]? = some none) :
    (Finset.univ.filter fun c : E ↦
      ¬ AgreeOn f g p ∧ AgreeOn f g (p.set b (some c))).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) (card_zeroing_le (affineIn_agree hf hg b) hp hb)
  intro c hc
  rw [Finset.mem_filter] at hc ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold AgreeOn at hc
  exact ⟨fun h ↦ hc.2.1 fun z hz ↦ sub_eq_zero.mp (h z hz),
    fun z hz ↦ sub_eq_zero.mpr (hc.2.2 z hz)⟩

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {f g : List E} {p : List (Option E)} (h : AgreeOn f g p) : AgreeOn g f p :=
  fun z hz ↦ (h z hz).symm

/-! ## The inputs of the coordinates -/

/-- A natural number below `256` is its byte. -/
theorem eq_of_toUInt8_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : a.toUInt8 = b.toUInt8) :
    a = b := by
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
  omega

/-- **An out-of-domain input names its `n`, root, point and coordinate**, all below `256`. -/
theorem oodInput_inj {s s' : Shape} {root root' : Digest256} {index index' b b' : ℕ}
    (hn : s.n < 256) (hn' : s'.n < 256) (hi : index < 256) (hi' : index' < 256) (hb : b < 256)
    (hb' : b' < 256) (h : oodInput s root index b = oodInput s' root' index' b') :
    s.n = s'.n ∧ root = root' ∧ index = index' ∧ b = b' := by
  unfold oodInput at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by
    simp [Extraction.MerkleProofs.length_digestBytes])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp)
  have hr : root = root' := by
    have := congrArg (fun x ↦ Extraction.bytesDigest (x ++ [])) h4
    simpa only [Extraction.MerkleProofs.bytesDigest_digestBytes_append] using this
  simp only [List.cons.injEq, and_true] at h2
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and, and_true] at h3
  exact ⟨eq_of_toUInt8_eq hn hn' h3, hr, eq_of_toUInt8_eq hi hi' h2.1,
    eq_of_toUInt8_eq hb hb' h2.2⟩

section Fresh

open LeanVM.Protocol.Compile.Rom

/-- **A fresh coordinate answer sets that coordinate of the partial point.** -/
theorem partialPoint_append_fresh {ℓ : Log} {shape : Shape} {root : Digest256} {index b : ℕ}
    {u : Digest256} (hn : shape.n < 256) (hi : index < 256) (hb : b < shape.n)
    (hfresh : lookH ℓ (oodInput shape root index b) = none) :
    partialPoint (lookH (ℓ ++ [.inl (oodInput shape root index b, u)])) shape root index =
      (partialPoint (lookH ℓ) shape root index).set b (some (oodCoordinate u)) := by
  refine List.ext_getElem (by simp [partialPoint]) fun b' h1 h2 ↦ ?_
  have hb' : b' < shape.n := by simpa [partialPoint] using h1
  rw [List.getElem_set]
  simp only [partialPoint, List.getElem_map, List.getElem_range, lookH_append_inl]
  by_cases hbb : b = b'
  · subst hbb
    simp [hfresh]
  · have hne : oodInput shape root index b ≠ oodInput shape root index b' := fun h ↦
      hbb (oodInput_inj hn hn hi hi (by omega) (by omega) h).2.2.2
    simp [hbb, hne]

/-- An unanswered coordinate is unknown in the partial point. -/
theorem partialPoint_getElem?_fresh {H : Compile.Bytes → Option Digest256} {shape : Shape}
    {root : Digest256} {index b : ℕ} (hb : b < shape.n)
    (hfresh : H (oodInput shape root index b) = none) :
    (partialPoint H shape root index)[b]? = some none := by
  simp [partialPoint, hb, hfresh]

/-- A partial point has `n` coordinates. -/
theorem length_partialPoint (H : Compile.Bytes → Option Digest256) (shape : Shape) (root : Digest256)
    (index : ℕ) : (partialPoint H shape root index).length = shape.n := by
  simp [partialPoint]

/-- A shape with a level `0` has at most `32` variables. -/
theorem n_lt_of_levelZero {shape : Shape} {level : Level} (h0 : levelZero shape = some level) :
    shape.n < 256 := by
  unfold levelZero at h0
  cases hl : ladder shape.n shape.logInvRate with
  | none => simp [hl] at h0
  | some levels =>
    have hv : shape.Valid := by
      by_contra hv
      unfold ladder at hl
      simp only [show ¬ Shape.Valid ⟨shape.n, shape.logInvRate⟩ from hv, ↓reduceIte,
        reduceCtorEq] at hl
    have := hv.2.1
    simp only [maxVariables] at this
    omega

/-- The members of a list at level `0` have `2^n` entries. -/
theorem length_of_mem_list0 {shape : Shape} {level : Level} (h0 : levelZero shape = some level)
    {A D : ℕ} {word : ℕ → List K} {f : List E} (hf : f ∈ list0 level A D word) :
    f.length = 2 ^ shape.n := by
  rw [list0_eq (levelZero_facts h0).1] at hf
  obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hf
  rw [length_mainCells, (levelZero_facts h0).2.2.1]

end Fresh

/-! ## The potential of an event of fresh entries -/

section Potential

open LeanVM.Protocol.Compile.Rom

/-- **Some fresh entry from position `k` on is bad** for the entries before it. -/
def BadFrom (bad : Log → Entry → Prop) (k : ℕ) (ℓ : Log) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧ bad (ℓ.take j) ℓ[j]

theorem badFrom_append_left {bad : Log → Entry → Prop} {k : ℕ} {ℓ : Log}
    (h : BadFrom bad k ℓ) (e : Entry) : BadFrom bad k (ℓ ++ [e]) := by
  obtain ⟨j, hj, hk, hb⟩ := h
  refine ⟨j, by simp; omega, hk, ?_⟩
  rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj]

theorem badFrom_of_append {bad : Log → Entry → Prop} {k : ℕ} {ℓ : Log} {e : Entry}
    (h : BadFrom bad k (ℓ ++ [e])) : BadFrom bad k ℓ ∨ bad ℓ e := by
  obtain ⟨j, hj, hk, hb⟩ := h
  rcases Nat.lt_or_ge j ℓ.length with hjl | hjl
  · left
    refine ⟨j, hjl, hk, ?_⟩
    rwa [List.take_append_of_le_length hjl.le, List.getElem_append_left hjl] at hb
  · right
    have hje : j = ℓ.length := by simp at hj; omega
    subst hje
    simpa using hb

open Classical in
/-- **The bound of an event of fresh entries**: if no permutation answer is bad and at most a
`δ` fraction of the answers to each fresh hash query are, the event that some entry from position
`k` on is bad has probability at most `Q·δ` over a run of at most `Q` queries from a log without
it. -/
theorem prEvent_badFrom_le {α : Type} (bad : Log → Entry → Prop) (k : ℕ) (δ : ℝ≥0∞)
    (hF : ∀ ℓ p, ¬ bad ℓ (.inr p))
    (hH : ∀ ℓ x, lookH ℓ x = none →
      ((Finset.univ.filter fun u : Digest256 ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / 2 ^ 256 ≤ δ)
    (oa : OracleComp KeccakCalls α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q) (ℓ₀ : Log)
    (h₀ : ¬ BadFrom bad k ℓ₀) :
    Pr{let z ← (simulateQ Rom.loggedRO oa).run ℓ₀}[BadFrom bad k z.2] ≤ Q * δ := by
  let Φ : Log → ℝ≥0∞ := fun ℓ ↦ if BadFrom bad k ℓ then 1 else 0
  have hΦ : Rom.LogFreshStepBound Φ δ := by
    rw [Rom.logFreshStepBound_iff]
    refine ⟨fun ℓ x hx ↦ ?_, fun ℓ s _ ↦ ?_⟩
    · by_cases hb : BadFrom bad k ℓ
      · have h1 : ∀ u, Φ (ℓ ++ [.inl (x, u)]) = 1 := fun u ↦ ite_eq_left (badFrom_append_left hb _)
        rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, show Φ ℓ = 1 from ite_eq_left hb]
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_left zero_le le_self_add)
      · have hle : ∀ u, Φ (ℓ ++ [.inl (x, u)]) ≤ if bad ℓ (.inl (x, u)) then 1 else 0 := by
          intro u
          by_cases hb' : BadFrom bad k (ℓ ++ [.inl (x, u)])
          · rcases badFrom_of_append hb' with h | h
            · exact absurd h hb
            · rw [ite_eq_left h]; exact (ite_eq_left hb').le
          · exact (ite_eq_right hb').le.trans zero_le
        refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hle u) _).trans ?_
        rw [Finset.sum_boole, card_vec 4 _]
        have := hH ℓ x ((Rom.lookL_eq_none_iff ℓ x).mpr hx)
        rw [show ((2 ^ (64 * 4) : ℕ) : ℝ≥0∞) = 2 ^ 256 by norm_num]
        exact this.trans le_add_self
    · have h1 : ∀ u, Φ (ℓ ++ [.inr (s, u)]) = Φ ℓ := fun u ↦ by
        by_cases hb : BadFrom bad k ℓ
        · rw [show Φ ℓ = 1 from ite_eq_left hb]
          exact ite_eq_left (badFrom_append_left hb _)
        · have : ¬ BadFrom bad k (ℓ ++ [.inr (s, u)]) := fun h ↦
            (badFrom_of_append h).elim hb (hF ℓ (s, u))
          rw [show Φ ℓ = 0 from ite_eq_right hb]
          exact ite_eq_right this
      rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine ENNReal.div_le_of_le_mul ?_
      rw [mul_comm]
      gcongr
      exact le_self_add
  have h := Rom.prEvent_run_loggedRO_le_of_freshStepBound hΦ oa Q hQ ℓ₀
    (fun _ ℓ ↦ BadFrom bad k ℓ) fun z _ hz ↦ (ite_eq_left hz).ge
  rw [show Φ ℓ₀ = 0 from ite_eq_right h₀, zero_add] at h
  exact h

end Potential

/-! ## The counts of one fresh answer -/

section Counts

open LeanVM.Protocol.Compile.Rom

/-- `X / 2^256 ≤ L / 2^192` for `X ≤ L·2^64`. -/
theorem div_two_pow_le {X L : ℕ} (h : X ≤ L * 2 ^ 64) :
    (X : ℝ≥0∞) / 2 ^ 256 ≤ (L : ℝ≥0∞) / 2 ^ 192 := by
  calc (X : ℝ≥0∞) / 2 ^ 256 ≤ ((L * 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 256 := by gcongr
    _ = (L : ℝ≥0∞) / 2 ^ 192 := by
        rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 192 * 2 ^ 64 by norm_num, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (by simp) (by simp)]

open Classical in
/-- **At most `|list|·2^64` answers to a fresh query make a member of `list` fit**, for a list
of tables of `2^n` entries at a shape with a level `0`. -/
theorem card_fitStep_le {shape : Shape} {level : Level} (h0 : levelZero shape = some level)
    {root : Digest256} {values : E × E} {list : Finset (List E)}
    (hlist : ∀ f ∈ list, f.length = 2 ^ shape.n) {ℓ : Log} {x : Compile.Bytes}
    (hx : lookH ℓ x = none) :
    (Finset.univ.filter fun u ↦ FitStep shape root values list ℓ (.inl (x, u))).card ≤
      list.card * 2 ^ 64 := by
  have hn := n_lt_of_levelZero h0
  by_cases hex : ∃ index b, index < 2 ∧ b < shape.n ∧ x = oodInput shape root index b
  · obtain ⟨index, b, hi, hb, rfl⟩ := hex
    set p := partialPoint (lookH ℓ) shape root index
    set v := if index = 0 then values.1 else values.2
    let T := list.biUnion fun f ↦
      Finset.univ.filter fun c ↦ ¬ FitsOn f p v ∧ FitsOn f (p.set b (some c)) v
    have hT : T.card ≤ list.card := by
      refine (Finset.card_biUnion_le_card_mul _ _ 1 fun f hf ↦ ?_).trans (by rw [mul_one])
      exact card_transition_le (hlist f hf) (length_partialPoint _ _ _ _)
        (partialPoint_getElem?_fresh hb hx) v
    refine le_trans (Finset.card_le_card ?_)
      ((card_oodCoordinate_preimage_le T).trans (Nat.mul_le_mul_right _ hT))
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨index', b', hi', hb', hxe, f, hf, hnf, hfit⟩ := hu.2
    obtain ⟨-, -, rfl, rfl⟩ := oodInput_inj hn hn (by omega) (by omega) (by omega) (by omega) hxe
    rw [partialPoint_append_fresh hn (by omega) hb hx] at hfit
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf, hfit⟩⟩
  · refine le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)) zero_le
    rintro u - ⟨index, b, hi, hb, hxe, -⟩
    exact hex ⟨index, b, hi, hb, hxe⟩

open Classical in
/-- **At most `C(L, 2)·2^64` answers to a fresh query make two members of a list collide.** -/
theorem card_collStep_le (logInvRate : ℕ) (A D : Shape → ℕ) (L : ℕ)
    (hL : ∀ (n : ℕ) (level : Level) (word : ℕ → List K), levelZero ⟨n, logInvRate⟩ = some level →
      (list0 level (A ⟨n, logInvRate⟩) (D ⟨n, logInvRate⟩) word).card ≤ L)
    {ℓ : Log} {x : Compile.Bytes} (hx : lookH ℓ x = none) :
    (Finset.univ.filter fun u ↦ CollStep logInvRate A D ℓ (.inl (x, u))).card ≤
      L.choose 2 * 2 ^ 64 := by
  by_cases hex : ∃ (n : ℕ) (level : Level) (root : Digest256) (index b : ℕ),
      levelZero ⟨n, logInvRate⟩ = some level ∧ index < 2 ∧ b < n ∧
      x = oodInput ⟨n, logInvRate⟩ root index b
  · obtain ⟨n, level, root, index, b, h0, hi, hb, rfl⟩ := hex
    have hn : n < 256 := n_lt_of_levelZero h0
    set sh : Shape := ⟨n, logInvRate⟩
    set Lst := list0 level (A sh) (D sh) (wordAt ℓ level sh root)
    set p := partialPoint (lookH ℓ) sh root index
    let bad : Finset (List E) → Finset E := fun s ↦ Finset.univ.filter fun c ↦
      ∃ f ∈ s, ∃ g ∈ s, f ≠ g ∧ ¬ AgreeOn f g p ∧ AgreeOn f g (p.set b (some c))
    let T := (Lst.powersetCard 2).biUnion bad
    have hTs : ∀ s ∈ Lst.powersetCard 2, (bad s).card ≤ 1 := by
      intro s hs
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨f₀, g₀, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      have hf₀ := length_of_mem_list0 h0 (hsub (Finset.mem_insert_self _ _))
      have hg₀ := length_of_mem_list0 h0 (hsub (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
      refine le_trans (Finset.card_le_card ?_)
        (card_agree_transition_le hf₀ hg₀ (length_partialPoint _ _ _ _)
          (partialPoint_getElem?_fresh hb hx))
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨f, hf, g, hg, hfg, hn', ha⟩ := hc.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf hg
      rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
      · exact absurd rfl hfg
      · exact ⟨hn', ha⟩
      · exact ⟨fun h ↦ hn' h.symm, ha.symm⟩
      · exact absurd rfl hfg
    have hT : T.card ≤ L.choose 2 := by
      refine (Finset.card_biUnion_le_card_mul _ _ 1 hTs).trans ?_
      rw [mul_one, Finset.card_powersetCard]
      exact Nat.choose_le_choose 2 (hL n level _ h0)
    refine le_trans (Finset.card_le_card ?_)
      ((card_oodCoordinate_preimage_le T).trans (Nat.mul_le_mul_right _ hT))
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨n', level', root', index', b', h0', hi', hb', hxe, f, hf, g, hg, hfg, hnag, hag⟩ := hu.2
    have hn' : n' < 256 := n_lt_of_levelZero h0'
    obtain ⟨hnn, rfl, rfl, rfl⟩ := oodInput_inj hn hn' (by omega) (by omega) (by omega)
      (by omega) hxe
    simp only at hnn
    subst hnn
    rw [h0] at h0'
    cases h0'
    rw [partialPoint_append_fresh hn (by omega) hb hx] at hag
    refine Finset.mem_biUnion.mpr ⟨{f, g}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hfg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, Finset.mem_insert_self _ _, g,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hfg, hnag, hag⟩⟩
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hf
    · exact hg
  · refine le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)) zero_le
    rintro u - ⟨n, level, root, index, b, h0, hi, hb, hxe, -⟩
    exact hex ⟨n, level, root, index, b, h0, hi, hb, hxe⟩

/-- **The deployed list bound**: at level `0`'s certified threshold and degree, a list has at most
`L₀` members (`card_tlist_le_jl`, the Johnson count). -/
theorem card_list0_le {shape : Shape} {level : Level} (h0 : levelZero shape = some level)
    (word : ℕ → List K) :
    (list0 level (pcsCodes shape 0).A (pcsCodes shape 0).D word).card ≤ (pcsCodes shape 0).L := by
  have hv := valid_of_levelZero h0
  obtain ⟨hlev, hi⟩ := pcsCodes_zero h0
  have hdom := (levelZero_facts h0).1
  rw [list0_eq hdom]
  refine Finset.card_image_le.trans ?_
  have hn : (pcsCodes shape 0).n = 2 ^ level.logDomain := by rw [n_eq hv hi, hlev]
  have h := Whir.Sound.card_tlist_le_jl (dom0 level hdom) (wordQ level word) (pcsCodes shape 0).A
    (pcsCodes shape 0).D (by rw [← hn]; exact gap hv hi)
  refine h.trans (le_of_eq ?_)
  show _ = Whir.jl (pcsCodes shape 0).n (pcsCodes shape 0).A (pcsCodes shape 0).D
  rw [hn]

end Counts

/-! ## The bounds -/

section Bounds

open LeanVM.Protocol.Compile.Rom

/-- The opening phase and the verifier together are bounded. -/
theorem isTotalQueryBound_opening {α : Type} (A₂ : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) {Q QV : ℕ} (hA₂ : IsTotalQueryBound A₂ Q)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    IsTotalQueryBound (A₂ >>= fun a ↦ (a, ·) <$> V a) (Q + QV) :=
  isTotalQueryBound_bind hA₂ fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)

/-- **(iii) The root is hit after the commitment** with probability at most `N/2^256`, `N` the
queries of the opening phase and the verifier. -/
theorem prEvent_rootHit_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (root : γ → Digest256) (Q QV : ℕ) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[RootHit (root z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) / 2 ^ 256 := by
  classical
  unfold commitExperiment
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  have h := prEvent_badFrom_le (fun _ e ↦ ∃ x, e = .inl (x, root p.1)) p.2.length (1 / 2 ^ 256)
    (fun _ _ ⟨_, h⟩ ↦ by cases h) (fun ℓ x _ ↦ by
      have hc : (Finset.univ.filter fun u : Digest256 ↦
          ∃ x', (Sum.inl (x, u) : Entry) = .inl (x', root p.1)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        rw [Finset.mem_filter] at ha hb
        obtain ⟨_, ha⟩ := ha.2
        obtain ⟨_, hb⟩ := hb.2
        rw [(Prod.mk.inj (Sum.inl.inj ha)).2, (Prod.mk.inj (Sum.inl.inj hb)).2]
      gcongr
      exact_mod_cast hc)
    _ (Q + QV) (isTotalQueryBound_opening _ _ (hA₂ p.1) hV) p.2
    (fun ⟨j, hj, hk, _⟩ ↦ by omega)
  rw [ENNReal.div_eq_inv_mul, mul_comm, ← one_div]
  exact h

/-- **(iv) An out-of-domain collision** has probability at most `N·C(L, 2)/2^192`, `N` the
queries of the whole experiment and `L` a bound on the lists' sizes at level `0`. -/
theorem prEvent_oodColl_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (logInvRate : ℕ) (A D : Shape → ℕ) (L : ℕ)
    (hL : ∀ (n : ℕ) (level : Level) (word : ℕ → List K), levelZero ⟨n, logInvRate⟩ = some level →
      (list0 level (A ⟨n, logInvRate⟩) (D ⟨n, logInvRate⟩) word).card ≤ L)
    (Q₁ Q QV : ℕ) (hA₁ : IsTotalQueryBound A₁ Q₁) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q)
    (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[OodColl logInvRate A D z.2.2] ≤
      ((Q₁ + Q + QV : ℕ) : ℝ≥0∞) * (L.choose 2 : ℕ) / 2 ^ 192 := by
  classical
  have e := prEvent_map (commitExperiment A₁ A₂ V) (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2))
    (fun z ↦ OodColl logInvRate A D z.2)
  rw [map_commitExperiment] at e
  rw [show Pr{let z ← commitExperiment A₁ A₂ V}[OodColl logInvRate A D z.2.2] =
    Pr{let z ← Rom.logExperiment (A₁ >>= A₂) V}[OodColl logInvRate A D z.2] from e.symm]
  unfold Rom.logExperiment
  refine (prEvent_mono_of_support _ _ (fun z ↦ BadFrom (CollStep logInvRate A D) 0 z.2)
    fun z _ ⟨j, hj, hb⟩ ↦ ⟨j, hj, Nat.zero_le _, hb⟩).trans ?_
  refine (prEvent_badFrom_le (CollStep logInvRate A D) 0 ((L.choose 2 : ℕ) / 2 ^ 192)
    (fun _ _ h ↦ h) (fun ℓ x hx ↦ div_two_pow_le (card_collStep_le logInvRate A D L hL hx))
    _ (Q₁ + Q + QV) (isTotalQueryBound_opening _ _ (isTotalQueryBound_bind hA₁ hA₂) hV) []
    fun ⟨j, hj, _⟩ ↦ by simp at hj).trans ?_
  rw [mul_div_assoc]

/-- **(v) A non-constant fit after the commitment** has probability at most `N·L/2^192`, `N` the
queries of the opening phase and the verifier and `L` a bound on the lists' sizes at level `0`. -/
theorem prEvent_nonConstFit_le {γ α : Type} (A₁ : OracleComp KeccakCalls γ)
    (A₂ : γ → OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (A D : Shape → ℕ) (L : ℕ)
    (hL : ∀ (shape : Shape) (level : Level) (word : ℕ → List K), levelZero shape = some level →
      (list0 level (A shape) (D shape) word).card ≤ L)
    (shape : γ → Shape) (commitment : γ → Commitment) (Q QV : ℕ)
    (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[
      NonConstFit A D (shape z.1.1) (commitment z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) * L / 2 ^ 192 := by
  classical
  unfold commitExperiment
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  rcases h0 : levelZero (shape p.1) with _ | level
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z _ hz ↦ ?_) zero_le
    obtain ⟨level, hl, -⟩ := hz
    rw [h0] at hl
    cases hl
  set sh := shape p.1
  set cm := commitment p.1
  set k := p.2.length
  let bad : Log → Entry → Prop := fun ℓ' e ↦ FitStep sh cm.root cm.oodValues
    (list0 level (A sh) (D sh) (wordAt (ℓ'.take k) level sh cm.root)) ℓ' e
  refine (prEvent_mono_of_support _ _ (fun z ↦ BadFrom bad k z.2) fun z _ hz ↦ ?_).trans ?_
  · obtain ⟨level', hl, j, hj, hkj, hst⟩ := hz
    rw [h0] at hl
    cases hl
    refine ⟨j, hj, hkj, ?_⟩
    show FitStep sh cm.root cm.oodValues
      (list0 level (A sh) (D sh) (wordAt ((z.2.take j).take k) level sh cm.root)) _ _
    rwa [List.take_take, min_eq_left hkj]
  refine (prEvent_badFrom_le bad k ((L : ℝ≥0∞) / 2 ^ 192)
    (fun _ _ h ↦ h) (fun ℓ x hx ↦ div_two_pow_le ((card_fitStep_le h0
      (fun f hf ↦ length_of_mem_list0 h0 hf) hx).trans (Nat.mul_le_mul_right _ (hL sh level _ h0))))
    _ (Q + QV) (isTotalQueryBound_opening _ _ (hA₂ p.1) hV) p.2
    fun ⟨j, hj, hk, _⟩ ↦ by omega).trans ?_
  rw [mul_div_assoc]

end Bounds

end LeanPcs

end
