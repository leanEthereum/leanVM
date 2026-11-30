module

public import LeanVM.Guest.Fast.Decode
public import LeanVM.Guest.Fast.Main
public import LeanVM.Guest.DecodeR.CoverFacts
public import LeanVM.Guest.Child.Reads
public import LeanVM.Ram.Lang.Flat.Encode
public import LeanVM.Ram.InputBound
import LeanVM.Facts.Encode
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.ToMathlib.List

/-!
# What the compiled decoder's end theorem takes from `decode`

* `decoderExplains_decode`: `decode`'s decodings explain the public input (`guest_knowledge`);
* **`encode_decode_length_le`**: on a valid execution, the encoding of `decode`'s decoding has at
  most `outBound κ = 2189305 + 697 · 2^κ` numbers;
* `decoderInput_length_le`: the decoder's input, the program and the execution, at most
  `6291459 + 2 · 2^κ` numbers.

The output's length does not grow with the steps: every list the decoder builds is counted by a
word of `main`'s frame that `main`'s checks bound (`MainFacts`, `validCounts_of`), or has a fixed
length. Through `decode_eq_numbered` the decoding is the seed, the statement `decStmt` and the
witness `decWitN`, so its length is a sum of:

* the seed, `4`; the statement, `57 + 3·(x + s)` at most, its `x` leanXMSS and `s` leanSPHINCS
  claims (`3` numbers each) at most `2^κ` each, its deferred claim `24` cells at most;
* the children, at most `16`, each a statement whose claims lie in the two regions of the coverage
  table (`kidSlots`, at most `2^κ` slots together), a claim, and a proof: its stream the cursor's
  words (at most `8192`: the child's proof is accepted, `stream_le_of_verifyDeferred`) and
  `open_stacked`'s, and its openings `open_stacked`'s tables' (`whirTabs`), at most `54791`
  numbers besides the cursor (`proofTableLength_le`, by evaluation over the `44` sizes and rates);
* the raw signatures, at most `2^κ` of each scheme, `154` numbers a leanXMSS one and `489` a
  leanSPHINCS one with their claims;
* the DA matrix, at most `DA_MAX_ROWS = 32` rows of `2^14` words; the hints, `97`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Machine
open LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Guest.Fast LeanVM.Ram.Lang.Flat

/-- **The bound on the decoder's output's length**, on a memory of `2^κ` words:
`2189305 + 697 · 2^κ`. -/
@[expose] public def outBound (κ : ℕ) : ℕ := 2189305 + 697 * 2 ^ κ

/-! ## Lengths of encodings -/

theorem length_encode_list {α : Type} [Encode α] (l : List α) :
    (encode l).length = 1 + (l.map fun a ↦ (encode a).length).sum := by
  show (l.length :: l.flatMap encode).length = _
  rw [List.length_cons, List.length_flatMap]
  omega

theorem length_encode_list_le {α : Type} [Encode α] (l : List α) (c : ℕ)
    (h : ∀ a ∈ l, (encode a).length ≤ c) : (encode l).length ≤ 1 + l.length * c := by
  rw [length_encode_list]
  have := List.sum_le_length_nsmul (l.map fun a ↦ (encode a).length) c (by simpa using h)
  rw [List.length_map, smul_eq_mul] at this
  omega

theorem length_encode_list_eq {α : Type} [Encode α] (l : List α) (c : ℕ)
    (h : ∀ a ∈ l, (encode a).length = c) : (encode l).length = 1 + l.length * c := by
  rw [length_encode_list, List.map_congr_left h, List.map_const', List.sum_replicate_nat]

theorem length_encode_fin {α : Type} [Encode α] {n : ℕ} (f : Fin n → α) (c : ℕ)
    (h : ∀ i, (encode (f i)).length = c) : (encode f).length = n * c := by
  rw [encode_fin, List.length_flatten, List.map_ofFn]
  have : ((fun l : List ℕ ↦ l.length) ∘ fun i ↦ encode (f i)) = fun _ ↦ c := funext h
  rw [this, List.ofFn_const, List.sum_replicate_nat]

theorem length_encode_E (x : E) : (encode x).length = 2 := rfl

theorem length_encode_digest (d : Digest256) : (encode d).length = 4 := by
  rw [← List.append_nil (encode d), ← flatDigest_eq]
  rfl

theorem length_encode_Es (l : List E) : (encode l).length = 1 + l.length * 2 :=
  length_encode_list_eq l 2 fun x _ ↦ length_encode_E x

theorem length_encode_bytecodeClaim (c : BytecodeClaim) :
    (encode c).length = 3 + 2 * c.bytecodePoint.length := by
  show (encode c.bytecodePoint ++ encode c.bytecodeValue).length = _
  rw [List.length_append, length_encode_Es, length_encode_E]
  omega

theorem length_encode_statement (s : NodeStatement) :
    (encode s).length = 9 + 3 * s.claims.xmss.length + 3 * s.claims.sphincs.length +
      2 * s.deferredClaim.bytecodePoint.length := by
  rw [encode_nodeStatement, encode_nodeClaims, List.length_append, List.length_append,
    List.length_append, length_encode_list_eq s.claims.xmss 3 (fun _ _ ↦ rfl),
    length_encode_list_eq s.claims.sphincs 3 (fun _ _ ↦ rfl), length_encode_digest,
    length_encode_bytecodeClaim]
  omega

/-! ### Signatures -/

theorem length_encode_xmssLayer (s : LeanXmss.LayerSignature) : (encode s).length = 75 := by
  show (encode s.randomizer ++ encode s.chainValues ++ encode s.authenticationPath).length = 75
  rw [List.length_append, List.length_append, length_encode_fin _ 1 (fun _ ↦ rfl),
    length_encode_fin _ 1 (fun _ ↦ rfl)]
  rfl

theorem length_encode_xmssSignature (σ : LeanXmss.Signature) : (encode σ).length = 151 := by
  show (encode σ.leafIndex ++ encode σ.layers).length = 151
  rw [List.length_append, length_encode_fin _ 75 (fun _ ↦ length_encode_xmssLayer _)]
  rfl

theorem length_encode_fors (o : Sphincs.ForsTreeOpening) : (encode o).length = 11 := by
  show (encode o.secret ++ encode o.path).length = 11
  rw [List.length_append, length_encode_fin _ 1 (fun _ ↦ rfl)]
  rfl

theorem length_encode_sphincsLayer {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer) :
    (encode s).length = 65 + Sphincs.layerHeight layer := by
  show (encode s.counter ++ encode s.chainValues ++ encode s.authenticationPath).length = _
  rw [List.length_append, List.length_append, length_encode_fin _ 1 (fun _ ↦ rfl),
    length_encode_fin _ 1 (fun _ ↦ rfl)]
  show 1 + 64 * 1 + _ = _
  omega

theorem length_encode_sphincsSignature (σ : Sphincs.Signature) : (encode σ).length = 486 := by
  show (encode σ.randomizer ++ encode σ.forsOpening ++
    (List.ofFn fun layer ↦ encode (σ.layers layer)).flatten).length = 486
  rw [List.length_append, List.length_append, length_encode_fin _ 11 (fun _ ↦ length_encode_fors _),
    List.length_flatten, List.map_ofFn]
  have : ((fun l : List ℕ ↦ l.length) ∘ fun layer ↦ encode (σ.layers layer)) =
      fun layer ↦ 65 + Sphincs.layerHeight layer := funext fun _ ↦ length_encode_sphincsLayer _
  rw [this]
  rfl

theorem length_encode_xmssRaw (p : LeanXmssClaim × LeanXmss.Signature) :
    (encode p).length = 154 := by
  show (encode p.1 ++ encode p.2).length = 154
  rw [List.length_append, length_encode_xmssSignature]
  rfl

theorem length_encode_sphincsRaw (p : LeanSphincsClaim × Sphincs.Signature) :
    (encode p).length = 489 := by
  show (encode p.1 ++ encode p.2).length = 489
  rw [List.length_append, length_encode_sphincsSignature]
  rfl

/-! ## A child's proof -/

/-- A level's row's words: `2^folds` at level `0`, both limbs of each deeper. -/
def rowLength (s : Oq) : ℕ := if s.base = 1 then s.I else 2 * s.I

/-- The openings a level's dispatch `c` reads: the odd first query, then two per iteration at
level `0`, one deeper. -/
def callQueries (c : OsCall) : ℕ :=
  (if c.odd = 1 then 1 else 0) + c.N * (if c.shape.oq.base = 1 then 2 else 1)

/-- One of its openings' encoding's length: the position, the row, the path below and in the
cap. -/
def openingLength (c : OsCall) : ℕ := 3 + rowLength c.shape.oq + 4 * (c.shape.oq.pd + c.cd)

/-- A level's openings' encoding's length. -/
def callLength (c : OsCall) : ℕ := 1 + callQueries c * openingLength c

/-- **A child proof's encoding's length besides the cursor's words**, at the index `j` of its
size and rate: the stream's words `open_stacked` reads and the levels' openings. -/
def proofTableLength (j : ℕ) : ℕ :=
  2 + 2 * osWordsTab.getD j 0 + ((osCallsTab.getD j []).map callLength).sum

theorem length_wordsFrom (rd : Reader) : ∀ (a : K) (n : ℕ), (wordsFrom rd a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by rw [wordsFrom, List.length_cons, length_wordsFrom rd _ n]

/-- A query's row and its path below the cap. -/
def QueryShaped (s : Oq) (w : QW) : Prop := w.2.1.length = rowLength s ∧ w.2.2.length = s.pd

theorem oqQueryA_shaped (s : Oq) (lanes : List ℕ) (cd : ℕ) (rd : Reader) (bp : E) (b : ℕ)
    (emit : Bool) (σ : Val) : QueryShaped s (oqQueryA s lanes cd rd bp b emit σ) := by
  refine ⟨?_, ?_⟩
  · show (oqRow s b σ).length = _
    unfold oqRow rowLength
    split
    · simp
    · simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  · show (oqSibsOf s.pd (oqCh s b emit) σ).length = _
    simp [oqSibsOf]

theorem oqIterA_spec (s : Oq) (lanes : List ℕ) (cd : ℕ) (rd : Reader) (σ : Val) :
    (oqIterA s lanes cd rd σ).length = (if s.base = 1 then 2 else 1) ∧
      ∀ w ∈ oqIterA s lanes cd rd σ, QueryShaped s w := by
  unfold oqIterA
  split
  · refine ⟨rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact oqQueryA_shaped _ _ _ _ _ _ _ _
  · refine ⟨rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact oqQueryA_shaped _ _ _ _ _ _ _ _

theorem oqItersFrom_spec (s : Oq) (lanes : List ℕ) (cd loop : ℕ) (rd : Reader) (Vn : NFrames)
    (la : List E) : ∀ (n : ℕ) (x : E),
    (oqItersFrom s lanes cd loop rd Vn la n x).length = n * (if s.base = 1 then 2 else 1) ∧
      ∀ w ∈ oqItersFrom s lanes cd loop rd Vn la n x, QueryShaped s w
  | 0, _ => ⟨by simp [oqItersFrom], by simp [oqItersFrom]⟩
  | n + 1, x => by
    obtain ⟨h1, h2⟩ := oqIterA_spec s lanes cd rd (Vn loop (x :: la) [])
    obtain ⟨h3, h4⟩ := oqItersFrom_spec s lanes cd loop rd Vn la n (x * gen)
    rw [oqItersFrom, List.length_append, h1, h3]
    refine ⟨by rw [Nat.succ_mul]; omega, fun w hw ↦ ?_⟩
    rcases List.mem_append.1 hw with hw | hw
    · exact h2 w hw
    · exact h4 w hw

theorem oqsOfA_spec (s : Oq) (lanes : List ℕ) (cd odd loop N : ℕ) (rd : Reader) (σ : Val)
    (Vn : NFrames) :
    (oqsOfA s lanes cd odd loop N rd σ Vn).length =
        (if odd = 1 then 1 else 0) + N * (if s.base = 1 then 2 else 1) ∧
      ∀ w ∈ oqsOfA s lanes cd odd loop N rd σ Vn, QueryShaped s w := by
  obtain ⟨h1, h2⟩ := oqItersFrom_spec s lanes cd loop rd Vn (oqLoopArgs s σ) N 1
  unfold oqsOfA
  rw [List.length_append, h1]
  refine ⟨by split <;> rfl, fun w hw ↦ ?_⟩
  rcases List.mem_append.1 hw with hw | hw
  · split at hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      exact oqQueryA_shaped _ _ _ _ _ _ _ _
    · simp at hw
  · exact h2 w hw

theorem length_encode_opening (o : Opening) :
    (encode o).length = 3 + o.leaf.length + 4 * o.path.length := by
  show ([o.leafIndex] ++ encode o.leaf ++ encode o.path).length = _
  rw [List.length_append, List.length_append, length_encode_list_eq o.leaf 1 (fun _ _ ↦ rfl),
    length_encode_list_eq o.path 4 (fun d _ ↦ length_encode_digest d)]
  simp only [List.length_singleton]
  omega

theorem length_encode_levelOsA (lanes : List ℕ) (rd : Reader) (σ : Val) (Vn : NFrames)
    (c : OsCall) : (encode (levelOsA lanes rd σ Vn c)).length = callLength c := by
  unfold levelOsA levelOsF levelOsQ levelOsAt
  generalize oqCallArgs _ _ c.N c.odd = a
  generalize Vn c.lq _ _ = fr
  obtain ⟨h1, h2⟩ := oqsOfA_spec c.shape.oq lanes c.cd c.odd c.loop c.N rd
    (Vn c.fn a [fr (.n 18)]) Vn
  rw [length_encode_list_eq _ (openingLength c), List.length_map, h1]
  · rfl
  · intro o ho
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ho
    obtain ⟨hr, hp⟩ := h2 w hw
    rw [length_encode_opening]
    simp only [Whir.toOpening, List.length_append, Whir.capSibsOf, List.length_map,
      List.length_range, hr, hp]
    unfold openingLength
    omega

/-- **A child proof's length**: twice the cursor's words and the tables' part
(`proofTableLength`). -/
theorem length_encode_vsPiOfN (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    ∃ j, (encode (vsPiOfN rd σ Vn cl)).length =
      2 * cl (σ (.n (val% «verify_sub» "stream")))
        (σ (.n (val% «verify_sub» "sumcheck_target~2"))) +
        proofTableLength j := by
  rw [← vsPiOfA_tabs]
  unfold vsPiOfA vsPiOfS vsPiOfM
  generalize logGTWith _ _ 4 * 11 + _ = j
  refine ⟨j, ?_⟩
  unfold vsPiOfAt
  generalize Vn (openStackedIdx _) _ _ = fr
  show (encode (_ : List E) ++ encode (_ : List (List Opening))).length = _
  rw [List.length_append, length_encode_Es, List.length_append, length_wordsFrom,
    length_wordsFrom, length_encode_list, List.map_map]
  have : ((fun a ↦ (encode a).length) ∘ levelOsA whirTabs.lanes rd fr Vn) = callLength :=
    funext fun c ↦ length_encode_levelOsA _ _ _ _ c
  rw [this]
  simp only [proofTableLength, whirTabs, List.getD_toArray]
  omega

/-- The tables' part of a child proof's length, at most `54791` (`44` sizes and rates). -/
theorem proofTableLength_le (j : ℕ) : proofTableLength j ≤ 54791 := by
  by_cases hj : j < 44
  · have key : ∀ j < 44, proofTableLength j ≤ 54791 := by decide +kernel
    exact key j hj
  · have h1 : osWordsTab.length ≤ j := by
      have : osWordsTab.length = 44 := by decide +kernel
      omega
    have h2 : osCallsTab.length ≤ j := by
      have : osCallsTab.length = 44 := by decide +kernel
      omega
    simp only [proofTableLength, List.getD_eq_default _ _ h1, List.getD_eq_default _ _ h2]
    simp

/-- A child proof's stream begins with its cursor's words. -/
theorem cursor_le_stream (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    cl (σ (.n (val% «verify_sub» "stream"))) (σ (.n (val% «verify_sub» "sumcheck_target~2"))) ≤
      (vsPiOfN rd σ Vn cl).stream.length := by
  simp only [vsPiOfN, List.length_append, VerifySub.wordsAt, List.length_map, List.length_range]
  omega

/-! ## The counts -/

/-- **The counts the decoder reads off `main`'s valuation `σ`**: at most `16` children, at most
`M` declared claims and raw signatures of each scheme and `M` slots of both regions together. -/
structure ValidCounts (σ : Val) (M : ℕ) : Prop where
  kids : nKids σ ≤ 16
  xClaims : gLog (σ (.n (val% «main» "meta[0]"))) ≤ M
  sClaims : gLog (σ (.n (val% «main» "meta[3]"))) ≤ M
  rawX : nRawX σ ≤ M
  rawS : nRawS σ ≤ M
  slots : lxSlots σ + lsSlots σ ≤ M

open LeanVM.Guest.Value in
/-- A word read at offset `0` through a pointer of a memory of `2^κ` words is `g^e`, `e < 2^κ`. -/
theorem load_gpow_lt {κ : ℕ} (hκ : κ ≤ 30) (L : MemoryImage κ) {x w : E}
    (h : LoadHolds L.read x 0 w) : ∃ e < 2 ^ κ, x = gen ^ e := by
  obtain ⟨hx, hr⟩ := h
  rw [Parameters.addressOfIndex, pow_zero, mul_one] at hr
  obtain ⟨i, hi, -⟩ := (read_some_iff (by omega) L _ _).mp hr
  exact ⟨i, i.2, by rw [eq_ofK_limb hx, hi, gen_pow_eq_ofK]⟩

open LeanVM.Guest.Value in
/-- The counts of `main`'s facts on a memory of `2^κ` words: each below `2^κ`. -/
theorem validCounts_of {C : CallRel} {κ : ℕ} (hκ : κ ≤ 30) {L : MemoryImage κ} {σ : Val}
    (MF : MainFacts C L.read σ) : ValidCounts σ (2 ^ κ) := by
  have hpow : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hlt : ∀ v ∈ [0, 1, 2, 3, 4, 5, 24], ∀ e, e < 2 ^ 32 → σ (.n v) = gen ^ e → e < 2 ^ κ := by
    intro v hv e he hve
    obtain ⟨w, hw⟩ := MF.addr v hv
    obtain ⟨e', he', h'⟩ := load_gpow_lt hκ L hw
    have := gen_pow_inj (a := e) (b := e') (by omega) (by omega) (hve.symm.trans h')
    omega
  have hc : ∀ v ∈ [0, 1, 2, 3, 4, 5], gLog (σ (.n v)) ≤ 2 ^ κ := fun v hv ↦ by
    rw [← lg_eq_gLog]
    have := hlt v (by simp only [List.mem_cons] at hv ⊢; tauto) _ (MF.counts v hv).2
      (MF.counts v hv).1
    omega
  have hk : gLog (σ (.n (val% «main» "meta[6]"))) ≤ 16 := by rw [← lg_eq_gLog]; exact MF.kids.2
  have ht := MF.total.2
  have ht' := hlt 24 (by simp) _ ht MF.total.1
  have hx : gLog (σ (.n (val% «main» "lx_slots_g"))) = lg σ 0 + lg σ 1 := by
    rw [MF.lxs, gLog_gen_pow (by
      have := (MF.counts 0 (by simp)).2; have := (MF.counts 1 (by simp)).2; omega)]
  have hs : gLog (σ (.n (val% «main» "lean_sphincs_slots_g"))) = lg σ 3 + lg σ 4 := by
    rw [MF.lss, gLog_gen_pow (by
      have := (MF.counts 3 (by simp)).2; have := (MF.counts 4 (by simp)).2; omega)]
  refine ⟨hk, hc 0 (by simp), hc 3 (by simp), hc 2 (by simp), hc 5 (by simp), ?_⟩
  unfold lxSlots lsSlots
  rw [hx, hs]
  omega

/-! ## The decoding's parts -/

theorem point_le (rd : Reader) (p : E) :
    (deferOfCells (readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [deferOfCells, readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem fixed_point_le (rd : Reader) (p : E) :
    (fixedOfCells (readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [fixedOfCells, readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem length_decStmt_le (σ : Val) (rd : Reader) {M : ℕ} (hc : ValidCounts σ M) :
    (encode (decStmt σ rd)).length ≤ 57 + 6 * M := by
  have hx := hc.xClaims
  have hs := hc.sClaims
  have hp := point_le rd (σ (.n (val% «main» "defer_stmt")))
  simp only [decStmt, length_encode_statement, List.length_map, List.length_range]
  omega

theorem length_kidSlots_le (rd : Reader) (σ : Val) (lo len a b : ℕ) :
    (kidSlots rd σ lo len a b).length ≤ len := by
  unfold kidSlots
  split
  · exact (List.length_filter_le _ _).trans (by simp)
  · rw [List.length_map, List.length_range]
    unfold segCount
    exact (List.length_filter_le _ _).trans (by simp)

theorem length_kidStmt_le (rd : Reader) (σ : Val) (c : ℕ) {M : ℕ} (hc : ValidCounts σ M) :
    (encode (kidStmt rd σ c)).length ≤ 57 + 3 * M := by
  have hsl := hc.slots
  have hp := point_le rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c))
  have h1 := length_kidSlots_le rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1))
  have h2 := length_kidSlots_le rd σ (lxSlots σ) (lsSlots σ)
    (countOf rd σ c + segCount rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1)))
    (countOf rd σ (c + 1))
  simp only [kidStmt, length_encode_statement, List.length_map]
  omega

/-- A child of the decoding: its statement, its proof's claim, its proof. -/
theorem length_decKid_le (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) {M c : ℕ}
    (hc : ValidCounts σ M)
    (hcl : cl (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "stream")))
      (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "sumcheck_target~2")))
      ≤ 8192) :
    (encode (decKid rd σ (fun args ↦ vsPiOfN rd (Vn (fn_idx% verify_sub) args []) Vn cl) c)).length
      ≤ 71283 + 3 * M := by
  have hs := length_kidStmt_le rd σ c hc
  have hf := fixed_point_le rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c))
  obtain ⟨j, hj⟩ := length_encode_vsPiOfN rd (Vn (fn_idx% verify_sub) (subArgs rd σ c) []) Vn cl
  have hpt := proofTableLength_le j
  rw [decKid, encode_child, List.length_append, List.length_append, length_encode_bytecodeClaim]
  dsimp only
  rw [hj]
  omega

/-! ### The witness's fields -/

section Witness

variable (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ)

theorem length_children_le {M : ℕ} (hc : ValidCounts σ M)
    (hcl : ∀ c < nKids σ,
      cl (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "stream")))
        (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "sumcheck_target~2")))
        ≤ 8192) :
    (encode (decWitN σ rd Vn cl).children).length ≤ 1 + 16 * (71283 + 3 * M) := by
  have h := length_encode_list_le (decWitN σ rd Vn cl).children (71283 + 3 * M) fun k hk ↦ by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hk
    exact length_decKid_le rd σ Vn cl hc (hcl c (List.mem_range.1 hc'))
  have hn : (decWitN σ rd Vn cl).children.length ≤ 16 := by
    show ((List.range (nKids σ)).map _).length ≤ 16
    rw [List.length_map, List.length_range]
    exact hc.kids
  have := Nat.mul_le_mul_right (71283 + 3 * M) hn
  omega

theorem length_xmssRaws :
    (encode (decWitN σ rd Vn cl).xmssSignatures).length = 1 + nRawX σ * 154 := by
  rw [length_encode_list_eq _ 154 fun p _ ↦ length_encode_xmssRaw p]
  show 1 + ((List.range (nRawX σ)).map _).length * 154 = _
  rw [List.length_map, List.length_range]

theorem length_sphincsRaws :
    (encode (decWitN σ rd Vn cl).sphincsSignatures).length = 1 + nRawS σ * 489 := by
  rw [length_encode_list_eq _ 489 fun p _ ↦ length_encode_sphincsRaw p]
  show 1 + ((List.range (nRawS σ)).map _).length * 489 = _
  rw [List.length_map, List.length_range]

theorem length_dvWitN_le (σ' : Val) : (encode (dvWitN σ' Vn)).length ≤ 1048609 := by
  have hsyms : ∀ i h, (dvSymsPN σ' Vn i h).length = 128 := by
    intro i h
    unfold dvSymsPN
    split
    · simp [B1.Da.cellSymsOf]
    · simp
  have hrow : ∀ row ∈ (dvWitN σ' Vn).rows, (encode row).length = 32769 := by
    intro row hrow
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
    rw [length_encode_Es, List.length_flatMap]
    simp only [hsyms, List.map_const', List.length_range, List.sum_replicate_nat]
  have hr : (dvWitN σ' Vn).rows.length ≤ guest_const% DA_MAX_ROWS := by
    show ((List.range (B1.Da.dvRows σ')).map _).length ≤ _
    rw [List.length_map, List.length_range]
    exact Nat.min_le_right _ _
  have h32 : guest_const% DA_MAX_ROWS = 32 := rfl
  rw [encode_matrixWitness, length_encode_list_eq _ 32769 hrow]
  omega

theorem length_daMatrix_le : (encode (decWitN σ rd Vn cl).daMatrix).length ≤ 1048616 := by
  show (encode (if nDirect σ = 1 then some (dvClaim σ, dvWitN _ Vn) else none)).length ≤ _
  split
  · have := length_dvWitN_le Vn (Vn (fn_idx% da_verify) [σ (.n (val% «main» "byte_bits"))]
      [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
    rw [encode_some, List.length_cons, encode_prod, List.length_append, encode_daClaim,
      List.length_append, length_encode_digest, length_encode_E]
    omega
  · show 1 ≤ _
    omega

theorem length_hints : (encode (decWitN σ rd Vn cl).batchingHints).length = 97 := by
  show (encode (aggHints rd _)).length = 97
  unfold aggHints
  show (encode (_ : E) ++ encode (aggRounds rd _) ++ encode (_ : E)).length = 97
  rw [List.length_append, List.length_append, length_encode_E, length_encode_E,
    length_encode_list_eq _ 4 (fun _ _ ↦ rfl)]
  simp [aggRounds]

end Witness

/-- **The decoding's length**, its counts bounded by `M` (`ValidCounts`), the decoding explaining
the input (so each child's cursor at most `8192`). -/
theorem length_decoding_le {input : PublicInput} (rd : Reader) (σ : Val) (Vn : NFrames)
    (cl : E → E → ℕ) {M : ℕ} (hc : ValidCounts σ M)
    (hk : ExplainsPublicInput input ⟨decSeed σ, decStmt σ rd, decWitN σ rd Vn cl⟩) :
    (encode (⟨decSeed σ, decStmt σ rd, decWitN σ rd Vn cl⟩ : Decoding)).length ≤
      2189305 + 697 * M := by
  have hcl : ∀ c < nKids σ,
      cl (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "stream")))
        (Vn (fn_idx% verify_sub) (subArgs rd σ c) [] (.n (val% «verify_sub» "sumcheck_target~2")))
        ≤ 8192 := fun c hc' ↦
    (cursor_le_stream rd (Vn (fn_idx% verify_sub) (subArgs rd σ c) []) Vn cl).trans
      (Child.stream_le_of_verifyDeferred
        (hk.2.2.2.1 _ (List.mem_map.2 ⟨c, List.mem_range.2 hc', rfl⟩)))
  have h1 := length_children_le rd σ Vn cl hc hcl
  have h2 := length_xmssRaws rd σ Vn cl
  have h3 := length_sphincsRaws rd σ Vn cl
  have h4 := length_daMatrix_le rd σ Vn cl
  have h5 := length_hints rd σ Vn cl
  have hst := length_decStmt_le σ rd hc
  have hx := hc.rawX
  have hs := hc.rawS
  rw [encode_decoding, encode_nodeWitness]
  dsimp only
  simp only [List.length_append, length_encode_digest]
  omega

/-! ## On a valid execution -/

/-- **The counts are small on a valid execution**: below the memory's size `2^κ`. -/
theorem valid_counts {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    ValidCounts (mainValWith t.memory.read) (2 ^ t.logMemorySize) :=
  validCounts_of hv.1.2.1 (DecodeR.mainFacts_valid hv)

/-- **The decoder's output is short**: on a valid execution of the guest, the decoding's encoding
has at most `outBound κ = 2189305 + 697 · 2^κ` numbers. Each child's cursor is at most `8192`
words: the decoding explains the input (`guest_knowledge`), so the deferring verifier accepts the
child's proof, whose stream has at most `childStreamCap = 8192` scalars and begins with them. -/
public theorem encode_decode_length_le {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    (encode (decode t.memory)).length ≤ outBound t.logMemorySize := by
  have hκ : t.logMemorySize < 64 := by
    have := hv.1.2.1
    unfold maxLogMem at this
    omega
  have hk : ExplainsPublicInput input (decode t.memory) := guest_knowledge input t hv
  have hc := valid_counts hv
  rw [decode_eq_numbered discreteLog_discreteLogSpec] at hk ⊢
  dsimp only at hk ⊢
  rw [Located.readTable_powTable hκ] at hk ⊢
  exact length_decoding_le _ _ _ _ hc hk

/-! ## The decoder's specification -/

/-- **The decoder's decodings explain the public input**: on every valid execution of the guest
on a public input, `decoder`'s decoding explains it (`ExplainsPublicInput`). -/
@[expose] public def DecoderExplains (decoder : Execution guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    ExplainsPublicInput input (decoder t)

/-- `decode`, read off the memory, explains the public input: `guest_knowledge`. -/
public theorem decoderExplains_decode : DecoderExplains fun t ↦ decode t.memory := guest_knowledge

/-- **A decoding of an execution is short**: its encoding has at most `outBound` numbers. A
definition of its own, so that the kernel matches `DecodingShort t ((fun t ↦ …) t)` with
`DecodingShort t (decode t.memory)` by reducing the redex (it would unfold the encoding first). -/
@[expose] public def DecodingShort (t : Execution guestProgram) (decoding : Decoding) : Prop :=
  (Machine.encode decoding).length ≤ outBound t.logMemorySize

/-- `decode`'s decodings are short (`encode_decode_length_le`). -/
public theorem decode_short : ∀ input (t : Execution guestProgram),
    ValidExecution guestProgram input t → DecodingShort t (decode t.memory) :=
  fun _ _ hv ↦ encode_decode_length_le hv

/-- The guest's flat input: its program (`2^19` instructions) and the execution's `2 · 2^κ + 2`
numbers. -/
public theorem decoderInput_length_le (t : Execution guestProgram) :
    (Machine.encodeGuestWitnessDecoderInput guestProgram t).length ≤
      6291459 + 2 * 2 ^ t.logMemorySize := by
  have hp := Ram.encode_program_length_le guestProgram
  rw [guest_logSize] at hp
  have ht : (Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
    change ((t.logMemorySize :: (List.ofFn t.memory).flatMap Machine.encode) ++
      [t.stepCount]).length = _
    simp [List.length_flatMap, Machine.encode, Function.comp_def, List.ofFn_const, Nat.mul_comm]
  change (Machine.encode guestProgram ++ Machine.encode t).length ≤ _
  rw [List.length_append, ht]
  omega

end LeanVM.Guest.End
