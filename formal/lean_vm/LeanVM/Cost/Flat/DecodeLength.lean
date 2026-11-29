module

public import LeanVM.Guest.EndFinal
public import LeanVM.Cost.Flat.Encode
import LeanVM.Cost.Bounds.Guest.Valid
import LeanVM.Cost.Decoder.TopEq
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main»
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.Data.ValNames.«da_verify»
import LeanVM.ToMathlib.List

/-!
# The decoder's output: its encoding's length

**`encode_decode_length_le`**: on a valid execution of the guest, the encoding (`Machine.encode`)
of the decoding `End.decode` reads off the memory has at most
`outBound steps κ = 2189305 + 697 · 2^κ` numbers. It does not grow with the steps: every list the
decoder builds is counted by a word of `main`'s frame that `main`'s checks bound
(`Bounds/Guest/Valid.lean`, `valid_counts`), or has a fixed length.

Through the compiled top (`decTop_eq`) the decoding is the seed, the statement `decStmtD` and the
witness `decWitStaged`'s lists (`decWitStaged_eq_lists`), so its length is a sum of:

* the seed, `4`; the statement, `57 + 3·(x + s)` at most, its `x` leanXMSS and `s` leanSPHINCS
  claims (`3` numbers each) at most `2^κ` each, its deferred claim `24` cells at most;
* the children, at most `16`, each a statement whose claims lie in the two regions of the coverage
  table (`kidSlotsD`, at most `2^κ` slots together), a claim, and a proof: its stream the cursor's
  words (at most `8192`, `valid_cursor`) and `open_stacked`'s, and its openings `open_stacked`'s
  tables' (`whirTabs`), at most `54791` numbers besides the cursor (`proofTableLength_le`, by
  evaluation over the `44` sizes and rates);
* the raw signatures, at most `2^κ` of each scheme, `154` numbers a leanXMSS one and `489` a
  leanSPHINCS one with their claims;
* the DA matrix, at most `DA_MAX_ROWS = 32` rows of `2^14` words; the hints, `97`.
-/

namespace LeanVM.Cost.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Machine
open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Guest.Fast
open LeanVM.Cost.Decoder LeanVM.Cost.Bounds.Guest LeanVM.Extraction.Fast

/-- **The bound on the decoder's output's length**, at `steps` steps and a memory of `2^κ` words:
`2189305 + 697 · 2^κ`. -/
@[expose] public def outBound (_steps κ : ℕ) : ℕ := 2189305 + 697 * 2 ^ κ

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
  show (encode s.claims.xmss ++ encode s.claims.sphincs ++ encode s.claims.daDigest ++
    encode s.deferredClaim).length = _
  rw [List.length_append, List.length_append, List.length_append,
    length_encode_list_eq s.claims.xmss 3 (fun _ _ ↦ rfl),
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

/-- **A child proof's length**, at the tables built: twice the cursor's words and the tables'
part (`proofTableLength`). -/
theorem length_encode_vsPiOfA (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    ∃ j, (encode (vsPiOfA whirTabs rd σ Vn cl)).length =
      2 * cl (σ (.n (val% «verify_sub» "stream")))
        (σ (.n (val% «verify_sub» "sumcheck_target~2"))) +
        proofTableLength j := by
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

/-! ## The decoding's parts -/

theorem length_xmssRun (rd : Reader) (step : K) :
    ∀ (x : K) (n : ℕ), (xmssRun rd step x n).length = n
  | _, 0 => rfl
  | x, n + 1 => by rw [xmssRun, List.length_cons, length_xmssRun rd step _ n]

theorem length_sphincsRun (rd : Reader) (step : K) :
    ∀ (x : K) (n : ℕ), (sphincsRun rd step x n).length = n
  | _, 0 => rfl
  | x, n + 1 => by rw [sphincsRun, List.length_cons, length_sphincsRun rd step _ n]

theorem point_le (rd : Reader) (p : E) :
    (deferOfCells (readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [deferOfCells, readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem fixed_point_le (rd : Reader) (p : E) :
    (fixedOfCells (readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [fixedOfCells, readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem length_decStmtD_le (D : DiscreteLogTables) (σ : Val) (rd : Reader) {M : ℕ}
    (hc : ValidCounts D σ M) : (encode (decStmtD D σ rd)).length ≤ 57 + 6 * M := by
  have hx := hc.xClaims
  have hs := hc.sClaims
  have hp := point_le rd (σ (.n (val% «main» "defer_stmt")))
  unfold decStmtD decStmtAt
  rw [length_encode_statement]
  simp only [length_xmssRun, length_sphincsRun]
  omega

theorem length_kidSlotsD_le (D : DiscreteLogTables) (rd : Reader) (σ : Val) (lo len a b : ℕ) :
    (kidSlotsD D rd σ lo len a b).length ≤ len := by
  unfold kidSlotsD
  split
  · exact (List.length_filter_le _ _).trans (by simp)
  · rw [List.length_map, List.length_range]
    unfold segCountD
    exact (List.length_filter_le _ _).trans (by simp)

theorem length_kidStmtD_le (D : DiscreteLogTables) (rd : Reader) (σ : Val) (c : ℕ) {M : ℕ}
    (hc : ValidCounts D σ M) : (encode (kidStmtD D rd σ c)).length ≤ 57 + 3 * M := by
  have hsl := hc.slots
  have hp := point_le rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c))
  have h1 := length_kidSlotsD_le D rd σ 0 (lxSlotsD D σ) (countOfD D rd σ c)
    (countOfD D rd σ (c + 1))
  have h2 := length_kidSlotsD_le D rd σ (lxSlotsD D σ) (lsSlotsD D σ)
    (countOfD D rd σ c + segCountD D rd σ 0 (lxSlotsD D σ) (countOfD D rd σ c)
      (countOfD D rd σ (c + 1))) (countOfD D rd σ (c + 1))
  unfold kidStmtD
  rw [length_encode_statement]
  simp only [List.length_map]
  omega

theorem subArgs_eq (rd : Reader) (σ : Val) (c : ℕ) : subArgs rd σ c = subArgsK rd σ c := by
  unfold subArgsK subArgs
  rw [mulK_gen_pow]

/-- A child of the decoding: its statement, its proof's claim, its proof. -/
theorem length_decKidD_le (D : DiscreteLogTables) (R : ReaderTabs) (rd : Reader) (σ : Val)
    (Vn : NFrames) (cl : E → E → ℕ) (hR : R.whir = whirTabs) {M c : ℕ} (hc : ValidCounts D σ M)
    (hcl : cl (Vn (fn_idx% verify_sub) (subArgsK rd σ c) [] (.n (val% «verify_sub» "stream")))
      (Vn (fn_idx% verify_sub) (subArgsK rd σ c) [] (.n (val% «verify_sub» "sumcheck_target~2")))
      ≤ 8192) :
    (encode (decKidD D rd σ (proofAtFrame R rd Vn cl) c)).length ≤ 71283 + 3 * M := by
  have hs := length_kidStmtD_le D rd σ c hc
  have hf := fixed_point_le rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c))
  obtain ⟨j, hj⟩ := length_encode_vsPiOfA rd (Vn (fn_idx% verify_sub) (subArgsK rd σ c) []) Vn cl
  have hpt := proofTableLength_le j
  show (encode (kidStmtD D rd σ c) ++ encode (fixedOfCells _) ++
    encode (proofAtFrame R rd Vn cl (subArgs rd σ c))).length ≤ _
  rw [List.length_append, List.length_append, length_encode_bytecodeClaim, subArgs_eq,
    proofAtFrame, hR, hj]
  omega

theorem length_daWitness_le (D : DiscreteLogTables) (σ : Val) (Vn : NFrames) :
    (encode (daWitness D σ (daAtFrame D Vn))).length ≤ 1048616 := by
  unfold daWitness
  split
  · show (1 :: (encode (dvClaim σ).daRoot ++ encode (dvClaim σ).membershipChallenge ++
      encode (daAtFrame D Vn _ _).rows)).length ≤ _
    rw [List.length_cons, List.length_append, List.length_append, length_encode_digest,
      length_encode_E]
    unfold daAtFrame dvWitND dvWitNAt
    generalize Vn (fn_idx% da_verify) _ _ = σ'
    have hr := daRowCount_le (gLogD D (σ' (.n (val% «da_verify» "n_blob_g"))))
    have hrow : ∀ row ∈ (List.range (daRowCount (gLogD D (σ' (.n (val% «da_verify» "n_blob_g"))))))
        |>.map fun i ↦ dvRowAt σ' Vn i, (encode row).length = 32769 := by
      intro row hrow
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
      rw [length_encode_Es]
      unfold dvRowAt dvRowOf
      rw [List.length_flatMap]
      simp only [dvSymsCell, cellSymsAt, Da.cellSymsOf, List.length_map, List.length_range,
        List.map_const', List.sum_replicate_nat]
    rw [length_encode_list_eq _ 32769 hrow, List.length_map, List.length_range]
    have : guest_const% DA_MAX_ROWS = 32 := rfl
    omega
  · show 1 ≤ _
    omega

theorem length_hints (rd : Reader) (Vn : NFrames) (args : List E) :
    (encode (hintsAtFrame rd Vn args)).length = 97 := by
  unfold hintsAtFrame aggHints
  show (encode (_ : E) ++ encode (aggRounds rd _) ++ encode (_ : E)).length = 97
  rw [List.length_append, List.length_append, length_encode_E, length_encode_E,
    length_encode_list_eq _ 4 (fun _ _ ↦ rfl)]
  simp [aggRounds]

theorem length_xmssRawsAt (D : DiscreteLogTables) (rd : Reader) (σ : Val)
    (wX : List E → LeanXmss.Signature) (n : ℕ) :
    (encode (xmssRawsAt D rd σ wX n)).length = 1 + n * 154 := by
  rw [length_encode_list_eq _ 154 (fun p _ ↦ length_encode_xmssRaw p), xmssRawsAt,
    List.length_map, List.length_range]

theorem length_sphincsRawsAt (D : DiscreteLogTables) (rd : Reader) (σ : Val)
    (wS : E → Sphincs.Signature) (n : ℕ) :
    (encode (sphincsRawsAt D rd σ wS n)).length = 1 + n * 489 := by
  rw [length_encode_list_eq _ 489 (fun p _ ↦ length_encode_sphincsRaw p), sphincsRawsAt,
    List.length_map, List.length_range]

/-- **The decoding's length**, its counts bounded by `M` (`ValidCounts`) and each child's cursor
by `8192`. -/
theorem length_decoderOutput_le (D : DiscreteLogTables) (R : ReaderTabs) (σ : Val) (rd : Reader)
    (Vn : NFrames) (wX : List E → LeanXmss.Signature) (wS : E → Sphincs.Signature)
    (cl : E → E → ℕ) (hR : R.whir = whirTabs) {M : ℕ} (hc : ValidCounts D σ M)
    (hcl : ∀ c < nKidsD D σ,
      cl (Vn (fn_idx% verify_sub) (subArgsK rd σ c) [] (.n (val% «verify_sub» "stream")))
        (Vn (fn_idx% verify_sub) (subArgsK rd σ c) [] (.n (val% «verify_sub» "sumcheck_target~2")))
        ≤ 8192) :
    (encode (decoderOutput D σ rd (decWitNStaged D R σ rd Vn wX wS cl))).length ≤
      2189305 + 697 * M := by
  have hw : decWitNStaged D R σ rd Vn wX wS cl = nodeWitnessOf
      (kidsAt D rd σ (proofAtFrame R rd Vn cl) (nKidsD D σ)) (xmssRawsAt D rd σ wX (nRawXD D σ))
      (sphincsRawsAt D rd σ wS (nRawSD D σ)) (daWitness D σ (daAtFrame D Vn))
      (hintsAtFrame rd Vn (aggArgs σ)) :=
    decWitStaged_eq_lists D σ rd wX wS (daAtFrame D Vn) (proofAtFrame R rd Vn cl)
      (hintsAtFrame rd Vn)
  show (encode (decSeed σ) ++ encode (decStmtD D σ rd) ++
    encode (decWitNStaged D R σ rd Vn wX wS cl)).length ≤ _
  rw [hw]
  show (encode (decSeed σ) ++ encode (decStmtD D σ rd) ++
    (encode (kidsAt D rd σ (proofAtFrame R rd Vn cl) (nKidsD D σ)) ++
      encode (xmssRawsAt D rd σ wX (nRawXD D σ)) ++
      encode (sphincsRawsAt D rd σ wS (nRawSD D σ)) ++ encode (daWitness D σ (daAtFrame D Vn)) ++
      encode (hintsAtFrame rd Vn (aggArgs σ)))).length ≤ _
  simp only [List.length_append]
  have hk : (encode (kidsAt D rd σ (proofAtFrame R rd Vn cl) (nKidsD D σ))).length ≤
      1 + nKidsD D σ * (71283 + 3 * M) := by
    have h := length_encode_list_le (kidsAt D rd σ (proofAtFrame R rd Vn cl) (nKidsD D σ))
      (71283 + 3 * M) (fun k hk ↦ by
        obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hk
        exact length_decKidD_le D R rd σ Vn cl hR hc (hcl c (List.mem_range.1 hc')))
    rwa [kidsAt, List.length_map, List.length_range] at h
  have hk' := Nat.mul_le_mul_right (71283 + 3 * M) hc.kids
  have hx := hc.rawX
  have hs := hc.rawS
  rw [length_encode_digest, length_xmssRawsAt, length_sphincsRawsAt, length_hints]
  have := length_decStmtD_le D σ rd hc
  have := length_daWitness_le D σ Vn
  omega

/-- **The decoder's output is short**: on a valid execution of the guest, the decoding's encoding
has at most `outBound steps κ = 2189305 + 697 · 2^κ` numbers. -/
public theorem encode_decode_length_le {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    (encode (LeanVM.Guest.End.decode t.memory)).length ≤
      outBound t.stepCount t.logMemorySize := by
  rw [← decTop_eq]
  exact length_decoderOutput_le _ readerTabs _ _ _ _ _ _ rfl (valid_counts hv)
    (fun c hc ↦ valid_cursor hv c hc)

end LeanVM.Cost.Flat
