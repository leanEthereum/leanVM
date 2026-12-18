module

public import LeanVM.Pcs.RomCalls
public import Security.LeanPcsSoundness
public import LeanVM.Protocol.EndToEnd.Front.OodBind
public import LeanVM.Protocol.Compile.Prog
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanVM.Protocol.Extraction.Merkle
import LeanVM.Protocol.EndToEnd.Complete.TableMath
import LeanVM.Protocol.Whir.Complete.Tables
import Common.Lanes
import LeanVM.Protocol.KeccakHash

/-!
# The out-of-domain point, one coordinate at a time

A commitment's out-of-domain point is fixed by `n` and the root, one Keccak-256 hash for each
coordinate (`oodPointWith`). In the random-oracle model an adversary learns the point one
coordinate at a time, and may commit before it knows all of it. This file is the algebra of a
point known in part, for stacks (`Column μ`) and their multilinear extension (`stackAt`).

* `Completes p z`, `FitsOn q p v`, `AgreeOn q q' p`: a partial point `p` (a coordinate is known
  or not), its completions, a stack whose extension is `v` at every completion, two stacks whose
  extensions are equal at every completion. With every coordinate known they are the value and the
  agreement at the point (`fitsOn_map_some`); with none known, distinct stacks do not agree
  (`not_agreeOn_replicate`).
* `card_fit_le`, `card_agree_le`: the extension is affine in each coordinate (`stackAt_set`), so
  at most one value of a coordinate still unknown makes a stack fit that did not, or two stacks
  agree that did not. Over a finite set of `L` stacks, at most `L` values make a stack fit
  (`card_fitting_le`) and at most `C(L, 2)` make two agree (`card_colliding_le`).
* `oodCoordinate`, `coordinateOf`: the coordinate a Keccak-256 digest gives, and the one an answer
  of the hash oracle gives. A coordinate is the last 24 bytes of the digest, so each value has at
  most `2^64` digests (`card_oodCoordinate_preimage_le`) and at most `2^128` answers
  (`card_coordinateOf_preimage_le`).
* `oodInput`, `partialPoint`: the Keccak-256 input of a coordinate (`oodPointWith_eq`) and the
  point as far as a partial function answers its inputs.
* `unique_fit_of_chain`: **the deterministic core**. Along a sequence of partial points from the
  unknown one to a point `o`, if no step makes two stacks of a set agree that did not and, from
  step `k` on, no step makes a stack of the set fit `v` that did not, then a stack of the set
  whose extension is `v` at `o` is the only one that fits `v` at step `k`.
* `PcsClaim.holds_of_stackClaim`: a stack claim at `eq(point, ·)` is the claim on the stack's
  words.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (stackAt)

variable {μ : ℕ}

/-! ## The extension of a stack -/

/-- **The extension of a stack is the multilinear extension of its words**, at a point of `μ`
coordinates. -/
theorem stackAt_eq_multilinearEval (q : Column μ) {z : List E} (hz : z.length = μ) :
    stackAt q z = multilinearEval ((q.values : Vector K (2 ^ μ)).toList.map ofK) z := by
  rw [Whir.Complete.multilinearEval_eq_sum μ _ z (by simp) hz, stackAt, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Whir.Complete.eqEval_comm, mul_comm]
  congr 1
  simp [Vector.getD, x.isLt]

/-- **A stack claim at `eq(point, ·)` is the claim on the stack's words.** -/
theorem PcsClaim.holds_of_stackClaim {n : ℕ} {claim : PcsClaim n} {q : Column n}
    (h : StackClaim.Holds n (eqEval claim.point.toList, claim.value) q) :
    claim.Holds q.values := by
  rw [PcsClaim.Holds, ← stackAt_eq_multilinearEval q (by simp)]
  exact h

/-- The extension of a stack at a point of the cube is its word there. -/
theorem stackAt_boolPoint (q : Column μ) (x : Fin (2 ^ μ)) :
    stackAt q (boolPoint μ x) = ofK ((q.values : Vector K (2 ^ μ)).getD x 0) := by
  rw [stackAt_eq_multilinearEval q (Whir.Complete.length_boolPoint μ x),
    Complete.multilinearEval_boolPoint_getD μ _ x (by simp) x.isLt]
  simp [Vector.getD, x.isLt]

/-- **The equality kernel is affine in each coordinate.** -/
theorem eqEval_set : ∀ (l r : List E) (b : ℕ) (c : E),
    eqEval (l.set b c) r - eqEval (l.set b 0) r =
      c * (eqEval (l.set b 1) r - eqEval (l.set b 0) r)
  | [], r, b, c => by simp
  | _ :: _, [], b, c => by simp
  | x :: l, z :: r, 0, c => by
    simp only [List.set_cons_zero, Whir.Complete.eqEval_cons]
    ring
  | x :: l, z :: r, b + 1, c => by
    simp only [List.set_cons_succ, Whir.Complete.eqEval_cons]
    linear_combination (1 + x + z) * eqEval_set l r b c

/-- **The extension of a stack is affine in each coordinate.** -/
theorem stackAt_set (q : Column μ) (z : List E) (b : ℕ) (c : E) :
    stackAt q (z.set b c) - stackAt q (z.set b 0) =
      c * (stackAt q (z.set b 1) - stackAt q (z.set b 0)) := by
  simp only [stackAt, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  linear_combination ofK ((q.values : Vector K (2 ^ μ)).getD x 0) *
    eqEval_set z (boolPoint μ x) b c

/-! ## Partial points -/

/-- `z` completes the partial point `p`: it has its length and its known coordinates. -/
def Completes (p : List (Option E)) (z : List E) : Prop :=
  z.length = p.length ∧ ∀ (b : ℕ) (a : E), p[b]? = some (some a) → z[b]? = some a

/-- **The stack `q` fits `v` on the partial point `p`**: its extension is `v` at every completion
of `p`. -/
def FitsOn (q : Column μ) (p : List (Option E)) (v : E) : Prop :=
  ∀ z, Completes p z → stackAt q z = v

/-- **Two stacks agree on the partial point `p`**: their extensions are equal at every completion
of `p`. -/
def AgreeOn (q q' : Column μ) (p : List (Option E)) : Prop :=
  ∀ z, Completes p z → stackAt q z = stackAt q' z

/-- Agreement is symmetric. -/
theorem AgreeOn.symm {q q' : Column μ} {p : List (Option E)} (h : AgreeOn q q' p) :
    AgreeOn q' q p :=
  fun z hz ↦ (h z hz).symm

/-- Two stacks that fit one value agree. -/
theorem FitsOn.agreeOn {q q' : Column μ} {p : List (Option E)} {v : E} (h : FitsOn q p v)
    (h' : FitsOn q' p v) : AgreeOn q q' p :=
  fun z hz ↦ (h z hz).trans (h' z hz).symm

/-- A completion of a full point is the point. -/
theorem completes_map_some {o z : List E} : Completes (o.map some) z ↔ z = o := by
  constructor
  · rintro ⟨hl, hz⟩
    rw [List.length_map] at hl
    refine List.ext_getElem hl fun b h1 h2 ↦ ?_
    have := hz b o[b] (by simp [h2])
    rw [List.getElem?_eq_getElem h1] at this
    exact Option.some.inj this
  · rintro rfl
    exact ⟨by simp, fun b a h ↦ by simpa using h⟩

/-- A completion of the unknown point is any point of its length. -/
theorem completes_replicate_none {n : ℕ} {z : List E} :
    Completes (List.replicate n none) z ↔ z.length = n := by
  constructor
  · rintro ⟨hl, -⟩
    simpa using hl
  · intro hl
    refine ⟨by simpa using hl, fun b a h ↦ ?_⟩
    rw [List.getElem?_replicate] at h
    split at h <;> simp at h

/-- **On a full point, fitting is the value at the point.** -/
theorem fitsOn_map_some {q : Column μ} {o : List E} {v : E} :
    FitsOn q (o.map some) v ↔ stackAt q o = v :=
  ⟨fun h ↦ h o (completes_map_some.mpr rfl), fun h _ hz ↦ completes_map_some.mp hz ▸ h⟩

/-- **Distinct stacks do not agree on the unknown point.** -/
theorem not_agreeOn_replicate {q q' : Column μ} (hne : q ≠ q') :
    ¬ AgreeOn q q' (List.replicate μ none) := by
  intro h
  apply hne
  obtain ⟨v⟩ := q
  obtain ⟨v'⟩ := q'
  congr 1
  refine Vector.ext fun x hx ↦ ?_
  have := h (boolPoint μ x)
    (completes_replicate_none.mpr (Whir.Complete.length_boolPoint μ x))
  rw [stackAt_boolPoint _ ⟨x, hx⟩, stackAt_boolPoint _ ⟨x, hx⟩] at this
  simpa [Vector.getD, hx] using ofK_injective this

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

/-! ## One coordinate -/

/-- `F` is affine in coordinate `b`. -/
def AffineIn (b : ℕ) (F : List E → E) : Prop :=
  ∀ (z : List E) (c : E), F (z.set b c) - F (z.set b 0) = c * (F (z.set b 1) - F (z.set b 0))

open Classical in
/-- **One coordinate zeroes a nonzero affine restriction at most once**: for `F` affine in an
unknown coordinate `b` of a partial point `p`, at most one value `c` of the coordinate makes `F`
vanish on `p` completed by `c` when it did not vanish on `p`. -/
theorem card_zeroing_le {b : ℕ} {F : List E → E} (hF : AffineIn b F) {p : List (Option E)}
    (hb : p[b]? = some none) :
    (Finset.univ.filter fun c : E ↦ ¬ (∀ z, Completes p z → F z = 0) ∧
      ∀ z, Completes (p.set b (some c)) z → F z = 0).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  by_contra hne
  apply hc₁.1
  intro z hz
  have h1 := hc₁.2 _ (completes_set hz hb c₁)
  have h2 := hc₂.2 _ (completes_set hz hb c₂)
  have e1 := hF z c₁
  have e2 := hF z c₂
  have hD : F (z.set b 1) - F (z.set b 0) = 0 := by
    have : (c₁ - c₂) * (F (z.set b 1) - F (z.set b 0)) = 0 := by
      linear_combination e2 - e1 + h1 - h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have h0 : F (z.set b 0) = 0 := by linear_combination h1 - e1 - c₁ * hD
  have hbl : b < z.length := by rw [hz.1]; exact lt_length_of_unknown hb
  have ez := hF z z[b]
  rw [List.set_getElem_self] at ez
  linear_combination ez + h0 + z[b] * hD

open Classical in
/-- **One coordinate makes a stack fit a value at most once**: for a partial point `p` whose
coordinate `b` is unknown, at most one value `c` of the coordinate makes `q` fit `v` on `p`
completed by `c` when it did not fit on `p`. -/
theorem card_fit_le (q : Column μ) {p : List (Option E)} {b : ℕ} (hb : p[b]? = some none)
    (v : E) :
    (Finset.univ.filter fun c : E ↦ ¬ FitsOn q p v ∧ FitsOn q (p.set b (some c)) v).card ≤ 1 := by
  have hF : AffineIn b fun z ↦ stackAt q z - v := fun z c ↦ by
    linear_combination stackAt_set q z b c
  refine le_trans (Finset.card_le_card fun c hc ↦ ?_) (card_zeroing_le hF hb)
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨Finset.mem_univ _, fun h ↦ hc.2.1 fun z hz ↦ sub_eq_zero.mp (h z hz),
    fun z hz ↦ sub_eq_zero.mpr (hc.2.2 z hz)⟩

open Classical in
/-- **One coordinate makes two stacks agree at most once**: for a partial point `p` whose
coordinate `b` is unknown, at most one value `c` of the coordinate makes `q` and `q'` agree on `p`
completed by `c` when they did not agree on `p`. -/
theorem card_agree_le (q q' : Column μ) {p : List (Option E)} {b : ℕ}
    (hb : p[b]? = some none) :
    (Finset.univ.filter fun c : E ↦
      ¬ AgreeOn q q' p ∧ AgreeOn q q' (p.set b (some c))).card ≤ 1 := by
  have hF : AffineIn b fun z ↦ stackAt q z - stackAt q' z := fun z c ↦ by
    linear_combination stackAt_set q z b c - stackAt_set q' z b c
  refine le_trans (Finset.card_le_card fun c hc ↦ ?_) (card_zeroing_le hF hb)
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨Finset.mem_univ _, fun h ↦ hc.2.1 fun z hz ↦ sub_eq_zero.mp (h z hz),
    fun z hz ↦ sub_eq_zero.mpr (hc.2.2 z hz)⟩

open Classical in
/-- **At most `|S|` values of a coordinate make a stack of `S` fit**: for a finite set `S` of
stacks and a partial point `p` whose coordinate `b` is unknown, the values `c` that make some
stack of `S` fit `v` on `p` completed by `c` when it did not fit on `p`. -/
theorem card_fitting_le {S : Set (Column μ)} (hS : S.Finite) {p : List (Option E)} {b : ℕ}
    (hb : p[b]? = some none) (v : E) :
    (Finset.univ.filter fun c : E ↦
      ∃ q ∈ S, ¬ FitsOn q p v ∧ FitsOn q (p.set b (some c)) v).card ≤ S.ncard := by
  rw [Set.ncard_eq_toFinset_card S hS]
  refine (Finset.card_le_card (t := hS.toFinset.biUnion fun q ↦ Finset.univ.filter fun c ↦
    ¬ FitsOn q p v ∧ FitsOn q (p.set b (some c)) v) fun c hc ↦ ?_).trans
    ((Finset.card_biUnion_le_card_mul _ _ 1 fun q _ ↦ card_fit_le q hb v).trans (mul_one _).le)
  obtain ⟨q, hq, h⟩ := (Finset.mem_filter.mp hc).2
  exact Finset.mem_biUnion.mpr
    ⟨q, hS.mem_toFinset.mpr hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

open Classical in
/-- **At most `C(|S|, 2)` values of a coordinate make two stacks of `S` agree**: for a finite set
`S` of stacks and a partial point `p` whose coordinate `b` is unknown, the values `c` that make
two stacks of `S` agree on `p` completed by `c` when they did not agree on `p`. -/
theorem card_colliding_le {S : Set (Column μ)} (hS : S.Finite) {p : List (Option E)} {b : ℕ}
    (hb : p[b]? = some none) :
    (Finset.univ.filter fun c : E ↦ ∃ q ∈ S, ∃ q' ∈ S,
      ¬ AgreeOn q q' p ∧ AgreeOn q q' (p.set b (some c))).card ≤ S.ncard.choose 2 := by
  let bad : Finset (Column μ) → Finset E := fun s ↦ Finset.univ.filter fun c ↦
    ∃ q ∈ s, ∃ q' ∈ s, ¬ AgreeOn q q' p ∧ AgreeOn q q' (p.set b (some c))
  have hbad : ∀ s ∈ hS.toFinset.powersetCard 2, (bad s).card ≤ 1 := by
    intro s hs
    obtain ⟨q₀, q₁, -, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    refine le_trans (Finset.card_le_card fun c hc ↦ ?_) (card_agree_le q₀ q₁ hb)
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨q, hq, q', hq', hn, ha⟩ := hc.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
    rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact absurd (fun _ _ ↦ rfl) hn
    · exact ⟨hn, ha⟩
    · exact ⟨fun h ↦ hn h.symm, ha.symm⟩
    · exact absurd (fun _ _ ↦ rfl) hn
  rw [Set.ncard_eq_toFinset_card S hS, ← Finset.card_powersetCard]
  refine (Finset.card_le_card (t := (hS.toFinset.powersetCard 2).biUnion bad) fun c hc ↦ ?_).trans
    ((Finset.card_biUnion_le_card_mul _ _ 1 hbad).trans (mul_one _).le)
  obtain ⟨q, hq, q', hq', hn, ha⟩ := (Finset.mem_filter.mp hc).2
  have hne : q ≠ q' := fun h ↦ hn (h ▸ fun _ _ ↦ rfl)
  refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, Finset.mem_insert_self _ _, q',
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hn, ha⟩⟩
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact hS.mem_toFinset.mpr hq
  · exact hS.mem_toFinset.mpr hq'

/-! ## The deterministic core -/

/-- **A transition**: a property false at `a` and true at `c ≥ a` turns true between some `t` and
`t + 1`. -/
theorem exists_transition {P : ℕ → Prop} {a : ℕ} (ha : ¬ P a) :
    ∀ c, a ≤ c → P c → ∃ t, a ≤ t ∧ t < c ∧ ¬ P t ∧ P (t + 1)
  | 0, hac, hc => by
    obtain rfl : a = 0 := by omega
    exact absurd hc ha
  | c + 1, hac, hc => by
    rcases Nat.eq_or_lt_of_le hac with rfl | hlt
    · exact absurd hc ha
    by_cases hP : P c
    · obtain ⟨t, h1, h2, h3, h4⟩ := exists_transition ha c (by omega) hP
      exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨c, by omega, by omega, hP, hc⟩

/-- **The deterministic core.** Along partial points `p 0, …, p T` from the unknown point to the
point `o`, if no step makes two stacks of `S` agree that did not and no step from `k` on makes a
stack of `S` fit `v` that did not, then a stack `q` of `S` whose extension is `v` at `o` fits `v`
at step `k`, and it is the only stack of `S` that does. -/
theorem unique_fit_of_chain {S : Set (Column μ)} {p : ℕ → List (Option E)} {k T : ℕ} {o : List E}
    {v : E} (hk : k ≤ T) (h0 : p 0 = List.replicate μ none) (hT : p T = o.map some)
    (hcoll : ∀ t < k, ∀ q ∈ S, ∀ q' ∈ S, ¬ AgreeOn q q' (p t) → ¬ AgreeOn q q' (p (t + 1)))
    (hfit : ∀ t, k ≤ t → t < T → ∀ q ∈ S, ¬ FitsOn q (p t) v → ¬ FitsOn q (p (t + 1)) v)
    {q : Column μ} (hq : q ∈ S) (hv : stackAt q o = v) :
    FitsOn q (p k) v ∧ ∀ q' ∈ S, FitsOn q' (p k) v → q' = q := by
  have hqk : FitsOn q (p k) v := by
    by_contra hnot
    obtain ⟨t, hkt, htT, hnt, ht⟩ := exists_transition (P := fun t ↦ FitsOn q (p t) v) hnot T hk
      (hT ▸ fitsOn_map_some.mpr hv)
    exact hfit t hkt htT q hq hnt ht
  refine ⟨hqk, fun q' hq' hq'k ↦ ?_⟩
  by_contra hne
  obtain ⟨t, -, htk, hnt, ht⟩ := exists_transition (P := fun t ↦ AgreeOn q' q (p t))
    (h0 ▸ not_agreeOn_replicate hne) k (Nat.zero_le _) (hq'k.agreeOn hqk)
  exact hcoll t htk q' hq' q hq hnt ht

/-! ## The coordinates -/

/-- **24 bytes are determined by their element** (`elementOfBytes`). -/
theorem eq_of_elementOfBytes {B B' : Bytes} (hB : B.length = 24) (hB' : B'.length = 24)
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

/-- **The coordinate a Keccak-256 digest gives**: the element of its last 24 bytes
(`oodPointWith`). -/
def oodCoordinate (digest : Digest256) : E :=
  elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24))

/-- A digest's lanes: its first word, then the words of its bytes after the first eight. -/
private theorem toList_digest (d : Digest256) :
    d.toList = Extraction.bytesWord (KeccakHash.digestBytes d) ::
      Extraction.bytesLanes 3 ((KeccakHash.digestBytes d).drop 8) := by
  have h := Extraction.MerkleProofs.bytesDigest_digestBytes_append d []
  rw [List.append_nil] at h
  conv_lhs => rw [← h]
  rw [Extraction.MerkleProofs.toList_bytesDigest]
  rfl

/-- **A digest is determined by its coordinate and its first word.** -/
theorem eq_of_oodCoordinate {d d' : Digest256} (h0 : d[0] = d'[0])
    (h : oodCoordinate d = oodCoordinate d') : d = d' := by
  have hlen : ∀ d : Digest256, ((KeccakHash.digestBytes d).drop (32 - 24)).length = 24 :=
    fun d ↦ by simp [Extraction.MerkleProofs.length_digestBytes]
  have hdrop := eq_of_elementOfBytes (hlen d) (hlen d') h
  have hw : ∀ d : Digest256, Extraction.bytesWord (KeccakHash.digestBytes d) = d[0] := by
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

/-- **The coordinate an answer of the hash oracle gives**, at a Keccak-256 input: the coordinate
of its first 256 bits. -/
def coordinateOf (answer : Digest320) : E := oodCoordinate (truncate256 answer)

/-- An answer of the hash oracle is its first 256 bits and its last word. -/
theorem eq_of_truncate256 {d d' : Digest320} (h : truncate256 d = truncate256 d')
    (h4 : d[4] = d'[4]) : d = d' := by
  obtain ⟨⟨l⟩, hl⟩ := d
  obtain ⟨⟨l'⟩, hl'⟩ := d'
  match l, hl, l', hl' with
  | [a0, a1, a2, a3, a4], _, [b0, b1, b2, b3, b4], _ =>
    simp [truncate256] at h h4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rw [h4]

open Classical in
/-- **A coordinate is uniform in the hash oracle's answer**: at most `|T|·2^128` answers give a
coordinate in `T`. -/
theorem card_coordinateOf_preimage_le (T : Finset E) :
    (Finset.univ.filter fun d : Digest320 ↦ coordinateOf d ∈ T).card ≤ T.card * 2 ^ 128 := by
  calc (Finset.univ.filter fun d : Digest320 ↦ coordinateOf d ∈ T).card
      ≤ ((T ×ˢ (Finset.univ : Finset UInt64)) ×ˢ (Finset.univ : Finset UInt64)).card := by
        refine Finset.card_le_card_of_injOn (fun d ↦ ((coordinateOf d, d[0]), d[4]))
          (fun d hd ↦ Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp hd).2, Finset.mem_univ _⟩, Finset.mem_univ _⟩) ?_
        intro d _ d' _ h
        obtain ⟨h1, h4⟩ := Prod.mk.inj h
        obtain ⟨hc, h0⟩ := Prod.mk.inj h1
        exact eq_of_truncate256 (eq_of_oodCoordinate h0 hc) h4
    _ = T.card * 2 ^ 128 := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Compile.Rom.card_uint64]
        ring

/-! ## The inputs of the coordinates -/

/-- **The Keccak-256 input of coordinate `b` of the out-of-domain point** of a root
(`oodPointWith`): `leanPCS-ood`, the version, `n`, the root and `b`, 54 bytes. The root starts at
byte `13`. -/
def oodInput (n : ℕ) (root : Digest320) (b : ℕ) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, n.toUInt8] ++ digestBytes root ++ [b.toUInt8]

/-- **The out-of-domain point is the coordinates of the digests of its inputs.** -/
theorem oodPointWith_eq {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)
    (shape : Shape) (root : Digest320) :
    oodPointWith π shape root = (List.range shape.n).mapM fun b ↦
      keccak256With π (oodInput shape.n root b) >>= fun digest ↦ pure (oodCoordinate digest) :=
  rfl

/-- **The out-of-domain point of a root as far as the answers know it**: coordinate `b`, for
`b < n`, if its input has an answer. -/
def partialPoint (answers : Bytes → Option Digest256) (n : ℕ) (root : Digest320) :
    List (Option E) :=
  (List.range n).map fun b ↦ (answers (oodInput n root b)).map oodCoordinate

/-- A partial point has `n` coordinates. -/
@[simp] theorem length_partialPoint (answers : Bytes → Option Digest256) (n : ℕ)
    (root : Digest320) : (partialPoint answers n root).length = n := by
  simp [partialPoint]

/-- The point no answer knows. -/
theorem partialPoint_none (n : ℕ) (root : Digest320) :
    partialPoint (fun _ ↦ none) n root = List.replicate n none := by
  refine List.ext_getElem (by simp) fun b h1 h2 ↦ ?_
  simp [partialPoint]

/-- A list mapped in `Option` to a result is mapped to that result's elements. -/
private theorem map_eq_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (o : List β), l.mapM f = some o → l.map f = o.map some
  | [], o, h => by
    obtain rfl : [] = o := by simpa using h
    rfl
  | a :: l, o, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl : b :: bs = o := Option.some.inj h
    rw [List.map_cons, List.map_cons, hb, map_eq_of_mapM f l bs hbs]

/-- **A point whose every coordinate is answered is fully known**: if the answers give the
coordinates `o`, one after the other, the partial point is `o`. -/
theorem partialPoint_of_mapM {answers : Bytes → Option Digest256} {n : ℕ} {root : Digest320}
    {o : List E}
    (h : (List.range n).mapM (fun b ↦ (answers (oodInput n root b)).map oodCoordinate) = some o) :
    partialPoint answers n root = o.map some :=
  map_eq_of_mapM _ _ _ h

/-- An unanswered coordinate is unknown in the partial point. -/
theorem partialPoint_getElem?_fresh {answers : Bytes → Option Digest256} {n : ℕ}
    {root : Digest320} {b : ℕ} (hb : b < n) (hfresh : answers (oodInput n root b) = none) :
    (partialPoint answers n root)[b]? = some none := by
  simp [partialPoint, hb, hfresh]

/-- The header of an out-of-domain input is 13 bytes. -/
theorem length_oodHeader (n : ℕ) :
    ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, n.toUInt8]).length = 13 := by
  have h : "leanPCS-ood".toUTF8.toList.length = 11 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, h]

/-- The bytes of words are as many words. -/
private theorem flatMap_wordBytes_inj : ∀ {a b : List UInt64}, a.length = b.length →
    a.flatMap wordBytes = b.flatMap wordBytes → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, he => by
    rw [List.flatMap_cons, List.flatMap_cons] at he
    obtain ⟨h1, h2⟩ := List.append_inj he rfl
    rw [KeccakHash.wordBytes_injective h1,
      flatMap_wordBytes_inj (by simpa using h) h2]

/-- A SHAKE256-320 digest has 40 bytes. -/
theorem length_digestBytes (d : Digest320) : (digestBytes d).length = 40 := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [_, _, _, _, _], _ => rfl

/-- A SHAKE256-320 digest is read back from its bytes. -/
theorem digestBytes_injective : Function.Injective digestBytes := fun d d' h ↦
  Vector.toList_inj.mp (flatMap_wordBytes_inj (by simp) h)

/-- An out-of-domain input is 54 bytes. -/
theorem length_oodInput (n : ℕ) (root : Digest320) (b : ℕ) : (oodInput n root b).length = 54 := by
  rw [oodInput, List.length_append, List.length_append, length_oodHeader, length_digestBytes]
  rfl

/-- A natural number below `256` is its byte. -/
theorem eq_of_toUInt8_eq {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : a.toUInt8 = b.toUInt8) :
    a = b := by
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at this
  omega

/-- **An out-of-domain input names its `n`, root and coordinate**, all below `256`. -/
theorem oodInput_inj {n n' : ℕ} {root root' : Digest320} {b b' : ℕ} (hn : n < 256)
    (hn' : n' < 256) (hb : b < 256) (hb' : b' < 256)
    (h : oodInput n root b = oodInput n' root' b') : n = n' ∧ root = root' ∧ b = b' := by
  unfold oodInput at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [length_digestBytes])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp)
  simp only [List.cons.injEq, and_true] at h2
  simp only [List.append_cancel_left_eq, List.cons.injEq, true_and, and_true] at h3
  exact ⟨eq_of_toUInt8_eq hn hn' h3, digestBytes_injective h4, eq_of_toUInt8_eq hb hb' h2⟩

/-- **An answer to a coordinate sets that coordinate of the partial point**, for `n < 256`. -/
theorem partialPoint_update {answers : Bytes → Option Digest256} {n : ℕ} {root : Digest320}
    {b : ℕ} (hn : n < 256) (hb : b < n) (d : Digest256) :
    partialPoint (fun x ↦ if x = oodInput n root b then some d else answers x) n root =
      (partialPoint answers n root).set b (some (oodCoordinate d)) := by
  refine List.ext_getElem (by simp) fun b' h1 h2 ↦ ?_
  have hb' : b' < n := by simpa using h1
  rw [List.getElem_set]
  simp only [partialPoint, List.getElem_map, List.getElem_range]
  by_cases hbb : b = b'
  · subst hbb
    simp
  · have hne : oodInput n root b' ≠ oodInput n root b := fun h ↦
      hbb (oodInput_inj hn hn (by omega) (by omega) h).2.2.symm
    simp [hbb, hne]

end LeanPcs

end
