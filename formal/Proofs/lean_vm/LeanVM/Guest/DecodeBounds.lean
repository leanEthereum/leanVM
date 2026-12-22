module

import LeanVM.Guest.Fast.Decode
import LeanVM.Guest.Fast.Main
import LeanVM.Guest.DecodeR.CoverFacts
import LeanVM.Guest.DecodeR.Counts
import LeanVM.Guest.DecodeR.ChildBytes
import LeanVM.Guest.DecodeR.Whir
import LeanVM.Ram.Lang.Flat.Encode
import LeanVM.Ram.InputBound
import LeanVM.Facts.Encode
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Data.ValNames.da_verify
import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.BytesLength
public import LeanVM.Guest.Fast.Whir
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.Fast.DiscreteLog
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Bytecode
import LeanVM.Guest.Fast.Pcs
import LeanVM.Guest.Pcs.ReadLength
import LeanVM.Protocol.Pcs.Claim

/-!
# What the compiled decoder's end theorem takes from `decode`

The decoder's obligations holding (`DecoderObligations`, `Guest/EndFinal.lean`):

* `decoderExplains_decode`: `decode`'s decodings explain the public input (`guest_knowledge`);
* **`encode_decode_length_le`**: on a valid execution, the encoding of `decode`'s decoding
  has at most `outBound κ = 40171602 + 11997 · 2^κ` numbers;
* `kid_scalars_le`: on a valid execution, each child's `verify_sub` frame read at most `8192`
  scalars;
* `decoderInput_length_le`: the decoder's input, the program and the execution, at most
  `6815747 + 3 · 2^κ` numbers.

The output's length does not grow with the steps: every list the decoder builds is counted by a
word of `main`'s frame that `main`'s checks bound (`MainFacts`, `validCounts_of`), or has a fixed
length. Through `decode_eq_numbered` the decoding is the IV, the statement `decStmt` and the
witness `decWitN`, so its length is a sum of:

* the IV, `4`; the statement, `83 + 80·(x + s) + 40·p` at most, its `x` leanXMSS and `s`
  leanSPHINCS claims (a key's and a message's `80` bytes each) and its `p` leanPCS statements
  (`40` bytes each) at most `2^κ` each, its deferred claim `24` cells at most;
* the children, at most `32`, each a statement whose claims lie in the three regions of the
  coverage table (`kidSlots`, at most `2^κ` slots together), a claim, and a proof, a number a byte: the
  deferring verifier's typed run accepts what the child's frame read
  (`guest_children_typed`), so the bytes are at most `24` a scalar of at most `8192`
  (`DecodeR.length_childBytes_le`) and the openings' (`DecodeR.phasesBytes`), at most `569136`
  whatever the frames hold (`proofBytesTab_le`, by evaluation over the `44` sizes and rates: one
  opening a sampled query, a level-0 leaf of at most `127` words, a deeper one of `2 I`, a path of
  the level's depth);
* the raw checks, at most `2^κ` of each scheme, each a signature with its claim (`2344` numbers a
  leanXMSS one, `6852` a leanSPHINCS one);
* the raw leanPCS statements, at most `2^κ`, `41` numbers each and `913364` at most for each of
  their claims with its opening, whatever the frames hold (`length_encode_pcsOpening_le`: a claim
  of at most `858` bytes, a proof of at most `24` bytes a scalar of at most `137` and `1848` a
  query of at most `492`); the claims are at most `PCS_MAX_OPENINGS` together
  (`guest_rawPcsCapped`);
* the DA matrix, at most `DA_MAX_ROWS = 32` rows of `2^14` words; the hints, `142`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.CostMachine
open LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Main LeanVM.Guest.Fast LeanVM.Ram.Lang.Flat
open LeanVM.Guest.DecodeR (phaseBytes phasesBytes)

/-- **The bound on the decoder's output's length**, on a memory of `2^κ` words:
`40171602 + 11997 · 2^κ`. -/
@[expose] public def outBound (κ : ℕ) : ℕ := 40171602 + 11997 * 2 ^ κ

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

theorem length_encode_E (x : E) : (encode x).length = 3 := rfl

theorem length_encode_digest (d : Digest256) : (encode d).length = 4 := by
  rw [← List.append_nil (encode d), ← flatDigest_eq]
  rfl

/-- A vector of `n` bytes is encoded as `n` numbers, one a byte. -/
theorem length_encode_bytes {n : ℕ} (v : Vector UInt8 n) : (encode v).length = n := by
  have h : ∀ b : UInt8, (encode b).length = 1 := fun _ ↦ rfl
  rw [encode_vector, List.length_flatMap]
  simp only [h, List.map_const', List.sum_replicate_nat, Vector.length_toList, Nat.mul_one]

theorem length_encode_xmssClaim (c : LeanXmssClaim) : (encode c).length = 80 := by
  show (encode c.1.bytes ++ encode c.2.bytes).length = 80
  rw [List.length_append, length_encode_bytes, length_encode_bytes]

theorem length_encode_sphincsClaim (c : LeanSphincsClaim) : (encode c).length = 80 := by
  show (encode c.1.bytes ++ encode c.2.bytes).length = 80
  rw [List.length_append, length_encode_bytes, length_encode_bytes]

theorem length_encode_Es (l : List E) : (encode l).length = 1 + l.length * 3 :=
  length_encode_list_eq l 3 fun x _ ↦ length_encode_E x

theorem length_encode_bytecodeClaim (c : BytecodeClaim) :
    (encode c).length = 4 + 3 * c.bytecodePoint.length := by
  show (encode c.bytecodePoint ++ encode c.bytecodeValue).length = _
  rw [List.length_append, length_encode_Es, length_encode_E]
  omega

theorem length_encode_statement (s : NodeStatement) :
    (encode s).length = 11 + 80 * s.claims.xmss.length + 80 * s.claims.sphincs.length +
      40 * s.claims.pcs.length + 3 * s.deferredClaim.bytecodePoint.length := by
  rw [encode_nodeStatement, encode_nodeClaims, List.length_append, List.length_append,
    List.length_append, List.length_append,
    length_encode_list_eq s.claims.xmss 80 (fun c _ ↦ length_encode_xmssClaim c),
    length_encode_list_eq s.claims.sphincs 80 (fun c _ ↦ length_encode_sphincsClaim c),
    length_encode_list_eq s.claims.pcs 40 (fun c _ ↦ length_encode_bytes c),
    length_encode_digest,
    length_encode_bytecodeClaim]
  omega

/-! ### Signatures -/

theorem length_encode_xmssRaw (p : LeanXmssClaim × LeanXmss.Signature) :
    (encode p).length = 2344 := by
  show (encode p.1 ++ encode p.2.bytes).length = 2344
  rw [List.length_append, length_encode_xmssClaim, length_encode_bytes]
  rfl

theorem length_encode_sphincsRaw (p : LeanSphincsClaim × Sphincs.Signature) :
    (encode p).length = 6852 := by
  show (encode p.1 ++ encode p.2.bytes).length = 6852
  rw [List.length_append, length_encode_sphincsClaim, length_encode_bytes]
  rfl

/-! ### Raw leanPCS statements -/

/-- A phase of the witness has its level's queries. -/
theorem length_pcsLevelOf (rd : Reader) (V : FrameMap) (n : ℕ) (σo : Val) (tabs : E) (i : ℕ) :
    (Pcs.pcsLevelOf rd V n σo tabs i).length = LeanPcs.levelQueries n i := by
  unfold Pcs.pcsLevelOf
  dsimp only
  split <;> simp [Pcs.pcsPhaseOf]

/-- **A claim of `2^n` words with a proof written from any scalars and `openQueryCount n`
openings, encoded**: at most `913364` numbers. The claim has at most `858` bytes; the proof at most
`24` bytes a scalar of at most `137` and `1848` a query of at most `492`
(`LeanPcs.length_proofOfRead_count_le`). -/
theorem length_encode_claimProof_le {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (commitment : LeanPcs.Commitment) (claim : LeanPcs.PcsClaim n) (root : LeanPcs.Digest320)
    (xs : List E) (os : List (List LeanPcs.Opening))
    (hos : (os.map List.length).sum = LeanPcs.openQueryCount n) :
    (encode (LeanPcs.claimBytes ⟨n, 1⟩ commitment claim,
      LeanPcs.proofOfRead n root xs os)).length ≤ 913364 := by
  have hp := LeanPcs.length_proofOfRead_count_le h16 h32 root xs os
  have hs := LeanPcs.openScalars_le h16 h32
  have hc := LeanPcs.openQueryCount_le h16 h32
  rw [hos] at hp
  rw [encode_prod, List.length_append, length_encode_proof, length_encode_proof,
    LeanPcs.claimBytes_length]
  dsimp only
  omega

/-- **A claim of a raw leanPCS statement with its opening, encoded**, whatever the frames hold: at
most `913364` numbers (`length_encode_claimProof_le`). -/
theorem length_encode_pcsOpening_le (rd : Reader) (V : FrameMap) (hl tabs : E) :
    (encode (Pcs.pcsOpeningOf rd V hl tabs)).length ≤ 913364 := by
  have key : ∀ x : E, 16 ≤ Pcs.pcsMinVars + logGT x Pcs.pcsNSizes ∧
      Pcs.pcsMinVars + logGT x Pcs.pcsNSizes ≤ 32 := fun x ↦ by
    have := Fast.logGT_lt x (b := Pcs.pcsNSizes) (by decide)
    have : Pcs.pcsMinVars = 16 := rfl
    have : Pcs.pcsNSizes = 17 := rfl
    omega
  unfold Pcs.pcsOpeningOf
  dsimp only
  refine length_encode_claimProof_le (key _).1 (key _).2 _ _ _ _ _ ?_
  rw [List.map_map]
  unfold LeanPcs.openQueryCount
  exact congrArg List.sum (List.map_congr_left fun i _ ↦ length_pcsLevelOf rd V _ _ tabs i)

/-- **The raw leanPCS statements, encoded**: `41` numbers a statement, and at most `c` for each of
its claims with its opening. -/
theorem length_encode_pcsStatements_le (c : ℕ) :
    ∀ l : List (LeanPcs.Statement × List (Bytes × Proof)),
      (∀ e ∈ l, ∀ o ∈ e.2, (encode o).length ≤ c) →
      (encode l).length ≤ 1 + 41 * l.length + c * (l.map (·.2.length)).sum := by
  intro l h
  rw [length_encode_list]
  suffices hs : (l.map fun a ↦ (encode a).length).sum ≤
      41 * l.length + c * (l.map (·.2.length)).sum by omega
  induction l with
  | nil => simp
  | cons e l ih =>
    have ih := ih fun e he ↦ h e (List.mem_cons_of_mem _ he)
    have he := length_encode_list_le e.2 c (h e List.mem_cons_self)
    have h40 : (encode e.1).length = 40 := length_encode_bytes e.1
    have hl : (encode e).length = (encode e.1).length + (encode e.2).length := by
      rw [show encode e = encode e.1 ++ encode e.2 from rfl, List.length_append]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hl, h40]
    have : c * (e.2.length + (l.map (·.2.length)).sum) =
        e.2.length * c + c * (l.map (·.2.length)).sum := by ring
    omega

/-! ## A child's proof -/

/-- A level-0 row of fewer than `128` zero lanes has at most `127` words. -/
theorem length_l0Row_le {z : ℕ} (hz : z < 128) (b : ℕ) (σ : Val) : (l0Row z b σ).length ≤ 127 := by
  simp only [l0Row, l0N, List.length_append, List.length_replicate, List.length_map,
    List.length_range]
  omega

/-- An opened position's row: at most `127` words at level 0, two limbs a cell deeper. -/
def rowMax (s : Oq) : ℕ := if s.base = 1 then 127 else 2 * s.ncells

/-- A path's row and siblings: a row of at most `rowMax` words, a path of at most the
level's depth below the cap. -/
def QueryShaped (s : Oq) (w : QW) : Prop := w.2.1.length ≤ rowMax s ∧ w.2.2.length ≤ s.pd

theorem oqIterA_spec (s : Oq) (lanes : List ℕ) (rd : Reader) (Vn : NFrames) (σ : Val) :
    ∀ w ∈ oqIterA s lanes rd Vn σ, QueryShaped s w := by
  intro w hw
  by_cases hb : s.base = 1
  · have hr : rowMax s = 127 := by simp [rowMax, hb]
    have hz := DecodeR.logGTWith_lt lanes (σ (.n oqZeros)) (b := 128) (by omega)
    simp only [oqIterA, hb, ↓reduceIte, oqIter1Z, oqIter1At] at hw
    generalize logGTWith lanes (σ (.n oqZeros)) 128 = z at hz hw
    generalize Vn (level0RowsFns.getD z 1) _ _ = fr at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨by rw [hr]; exact length_l0Row_le hz 3 fr, by simp [oqQuery1W, oqSibsOf]⟩
    · exact ⟨by rw [hr]; exact length_l0Row_le hz (l0B1 z) fr, by simp [oqQuery1W, oqSibsOf]⟩
  · have hr : rowMax s = 2 * s.ncells := by simp [rowMax, hb]
    have hrow : (oqRow s oqB0 σ).length = 2 * s.ncells := by
      unfold oqRow
      simp [List.length_flatMap, Nat.mul_comm]
    simp only [oqIterA, hb, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ⟨by rw [hr]; exact hrow.le, by simp [oqQueryW, oqSibsOf]⟩

theorem oqItersFrom_spec (s : Oq) (lanes : List ℕ) (loop : ℕ) (rd : Reader)
    (Vn : NFrames) (la : List E) : ∀ (n : ℕ) (x : E),
    ∀ w ∈ oqItersFrom s lanes loop rd Vn la n x, QueryShaped s w
  | 0, _ => by simp [oqItersFrom]
  | n + 1, x => by
    intro w hw
    rw [oqItersFrom] at hw
    rcases List.mem_append.1 hw with hw | hw
    · exact oqIterA_spec s lanes rd Vn _ w hw
    · exact oqItersFrom_spec s lanes loop rd Vn la n (x * gen) w hw

/-- `opening_queries`' paths are shaped, a path before the loop at level 0 only. -/
theorem oqsOfA_spec (s : Oq) (lanes : List ℕ) (odd first loop N : ℕ) (ho : odd = 1 → s.base = 1)
    (rd : Reader) (σ : Val) (Vn : NFrames) :
    ∀ w ∈ oqsOfA s lanes odd first loop N rd σ Vn, QueryShaped s w := by
  intro w hw
  unfold oqsOfA at hw
  rcases List.mem_append.1 hw with hw | hw
  · split at hw
    · next h1 =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      have hr : rowMax s = 127 := by simp [rowMax, ho h1]
      unfold Fast.oqFirstA Fast.oqFirstZ
      have hz := DecodeR.logGTWith_lt lanes ((Vn first (oqFirstArgs σ) []) (.n oqFZeros))
        (b := 128) (by omega)
      generalize logGTWith lanes _ 128 = z at hz
      generalize Vn (level0RowFns.getD z 1) _ _ = fr
      exact ⟨by rw [hr]; exact length_l0Row_le hz 2 fr, by simp [oqQuery1W, oqSibsOf]⟩
    · simp at hw
  · exact oqItersFrom_spec s lanes loop rd Vn _ N 1 w hw

/-- A level's openings' bytes, by its dispatch: each query's row and its path into the root. -/
def callBytes (c : OsCall) : ℕ :=
  c.queries * (8 * rowMax c.shape.oq + 32 * (c.shape.oq.pd + c.cd))

theorem sum_map_le_length_mul {α : Type} (f : α → ℕ) (B : ℕ) : ∀ l : List α,
    (∀ a ∈ l, f a ≤ B) → (l.map f).sum ≤ l.length * B
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a List.mem_cons_self
    have ih := sum_map_le_length_mul f B l fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- **A level's openings from its paths**: one a sampled query, at most `callBytes`
bytes, each leaf of at most `128` words, each position below `2^64`. -/
theorem levelOsOf_spec (rd : Reader) (c : OsCall) (cap qs : E) (ws : List QW)
    (hI : c.shape.oq.ncells ≤ 64) (hws : ∀ w ∈ ws, QueryShaped c.shape.oq w) :
    phaseBytes (levelOsOf rd c cap qs ws) ≤ callBytes c ∧
      (levelOsOf rd c cap qs ws).length = c.queries ∧
      ∀ o ∈ levelOsOf rd c cap qs ws, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 := by
  have hrow : rowMax c.shape.oq ≤ 128 := by unfold rowMax; split <;> omega
  have hat : ∀ p, QueryShaped c.shape.oq (Whir.osOpenedAt ws p) ∧ (Whir.osOpenedAt ws p).1 = p :=
    fun p ↦ by
      unfold Whir.osOpenedAt
      generalize hf : List.find? _ ws = r
      rcases r with _ | w
      · exact ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, rfl⟩
      · exact ⟨hws w (List.mem_of_find?_eq_some hf), by simpa using List.find?_some hf⟩
  have hop : ∀ o ∈ levelOsOf rd c cap qs ws,
      8 * o.leaf.length + 32 * o.path.length ≤
        8 * rowMax c.shape.oq + 32 * (c.shape.oq.pd + c.cd) ∧
      o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 := fun o ho ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ho
    obtain ⟨⟨h1, h2⟩, h3⟩ := hat (Whir.osQPos rd qs j)
    have hp : (Whir.toOpening rd cap c.cd c.depth
        (Whir.osOpenedAt ws (Whir.osQPos rd qs j))).path.length =
        (Whir.osOpenedAt ws (Whir.osQPos rd qs j)).2.2.length + c.cd := by
      simp [Whir.toOpening, Whir.capSibsOf]
    refine ⟨?_, le_trans h1 hrow, ?_⟩
    · rw [hp]
      show 8 * (Whir.osOpenedAt ws (Whir.osQPos rd qs j)).2.1.length + _ ≤ _
      omega
    · show (Whir.osOpenedAt ws (Whir.osQPos rd qs j)).1 < 2 ^ 64
      rw [h3]
      exact Value.kToNat_lt _
  refine ⟨?_, by simp [levelOsOf], fun o ho ↦ (hop o ho).2⟩
  have := sum_map_le_length_mul (fun o : Opening ↦ 8 * o.leaf.length + 32 * o.path.length) _ _
    fun o ho ↦ (hop o ho).1
  unfold phaseBytes callBytes
  simpa [levelOsOf] using this

/-- **A level's openings**: its queries', at most `callBytes` bytes, each leaf of at most `128`
words, each position below `2^64`. -/
theorem levelOsA_spec (lanes : List ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) (c : OsCall)
    (hI : c.shape.oq.ncells ≤ 64) (hb : c.base = c.shape.oq.base) :
    phaseBytes (levelOsA lanes rd σ Vn c) ≤ callBytes c ∧
      (levelOsA lanes rd σ Vn c).length = c.queries ∧
      ∀ o ∈ levelOsA lanes rd σ Vn c, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 := by
  have hodd : Whir.lqOdd c.queries c.base = 1 → c.shape.oq.base = 1 := fun h ↦ by
    unfold Whir.lqOdd at h
    split_ifs at h
    omega
  unfold levelOsA levelOsF levelOsQ levelOsAt
  exact levelOsOf_spec rd c _ _ _ hI
    (oqsOfA_spec c.shape.oq lanes _ c.first c.loop _ hodd rd _ Vn)

/-- The openings' bytes of the size and rate of index `j`. -/
def proofBytesTab (j : ℕ) : ℕ := ((osCallsTab.getD j []).map callBytes).sum

/-- The openings' bytes, at most `569136` (`44` sizes and rates). -/
theorem proofBytesTab_le (j : ℕ) : proofBytesTab j ≤ 569136 := by
  by_cases hj : j < 44
  · have key : ∀ j < 44, proofBytesTab j ≤ 569136 := by decide +kernel
    exact key j hj
  · have h2 : osCallsTab.length ≤ j := by
      have : osCallsTab.length = 44 := by decide +kernel
      omega
    simp only [proofBytesTab, List.getD_eq_default _ _ h2]
    simp

/-- A dispatch of entry `j` is one of the table's. -/
theorem osCall_ok {j : ℕ} {c : OsCall} (hc : c ∈ osCallsTab.getD j []) : DecodeR.CallOk c := by
  have hj : j < osCallsTab.length := by
    by_contra hj
    rw [List.getD_eq_default _ _ (by omega)] at hc
    simp at hc
  exact DecodeR.callOk (List.mem_flatten.mpr
    ⟨_, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, hc⟩)

/-- A level's openings of a dispatch of the table (`levelOsA_spec`). -/
theorem levelOsA_tab (lanes : List ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) {j : ℕ} {c : OsCall}
    (hc : c ∈ osCallsTab.getD j []) :
    phaseBytes (levelOsA lanes rd σ Vn c) ≤ callBytes c ∧
      (levelOsA lanes rd σ Vn c).length = c.queries ∧
      ∀ o ∈ levelOsA lanes rd σ Vn c, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64 :=
  levelOsA_spec lanes rd σ Vn c (osCall_ok hc).cells (osCall_ok hc).base

/-- **What a `verify_sub` frame read of the openings**, whatever the frames hold: at most
`569136` bytes, each leaf of at most `128` words. -/
public theorem vsPiOfN_openings (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    phasesBytes (vsPiOfN rd σ Vn cl).openings ≤ 569136 ∧
      ∀ phase ∈ (vsPiOfN rd σ Vn cl).openings, ∀ o ∈ phase, o.leaf.length ≤ 128 := by
  rw [← vsPiOfA_tabs]
  unfold vsPiOfA vsPiOfS vsPiOfM
  generalize logGTWith _ _ 4 * 11 + _ = j
  unfold vsPiOfAt
  generalize Vn (openStackedIdx _) _ _ = fr
  have hcalls : whirTabs.calls.getD j [] = osCallsTab.getD j [] := List.getD_toArray _ _ _
  dsimp only
  rw [hcalls]
  refine ⟨le_trans ?_ (proofBytesTab_le j), fun phase hp o ho ↦ ?_⟩
  · unfold phasesBytes proofBytesTab
    rw [List.map_map]
    refine List.sum_le_sum fun c hc ↦ ?_
    exact (levelOsA_tab _ rd fr Vn hc).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    exact ((levelOsA_tab _ rd fr Vn hc).2.2 o ho).1

/-! ### The openings' count and positions -/

/-- The openings of the size and rate of index `j`: its levels' queries. -/
def queriesTab (j : ℕ) : ℕ := ((osCallsTab.getD j []).map (·.queries)).sum

/-- The openings of a size and rate, at most `369` (`44` sizes and rates). -/
theorem queriesTab_le (j : ℕ) : queriesTab j ≤ 369 := by
  by_cases hj : j < 44
  · have key : ∀ j < 44, queriesTab j ≤ 369 := by decide +kernel
    exact key j hj
  · have h2 : osCallsTab.length ≤ j := by
      have : osCallsTab.length = 44 := by decide +kernel
      omega
    simp only [queriesTab, List.getD_eq_default _ _ h2]
    simp

/-- **What a `verify_sub` frame read of the openings, counted**, whatever the frames hold: at
most `369` openings, each at a position below `2^64`. -/
public theorem vsPiOfN_openings_count (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    (((vsPiOfN rd σ Vn cl).openings.map List.length).sum ≤ 369) ∧
      ∀ phase ∈ (vsPiOfN rd σ Vn cl).openings, ∀ o ∈ phase, o.leafIndex < 2 ^ 64 := by
  rw [← vsPiOfA_tabs]
  unfold vsPiOfA vsPiOfS vsPiOfM
  generalize logGTWith _ _ 4 * 11 + _ = j
  unfold vsPiOfAt
  generalize Vn (openStackedIdx _) _ _ = fr
  have hcalls : whirTabs.calls.getD j [] = osCallsTab.getD j [] := List.getD_toArray _ _ _
  dsimp only
  rw [hcalls]
  refine ⟨le_trans (le_of_eq ?_) (queriesTab_le j), fun phase hp o ho ↦ ?_⟩
  · unfold queriesTab
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun c hc ↦ (levelOsA_tab _ rd fr Vn hc).2.1)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    exact ((levelOsA_tab _ rd fr Vn hc).2.2 o ho).2

/-! ## The counts -/

/-- **The counts the decoder reads off `main`'s valuation `σ`**: at most `32` children, at most
`M` declared claims and raw checks of each scheme and `M` slots of the three regions together. -/
structure ValidCounts (σ : Val) (M : ℕ) : Prop where
  kids : nKids σ ≤ 32
  xClaims : gLog (σ (.n (val% «main» "meta[0]"))) ≤ M
  sClaims : gLog (σ (.n (val% «main» "meta[3]"))) ≤ M
  pClaims : gLog (σ (.n (val% «main» "meta[6]"))) ≤ M
  rawX : nRawX σ ≤ M
  rawS : nRawS σ ≤ M
  rawP : nRawP σ ≤ M
  slots : lxSlots σ + lsSlots σ + pcSlots σ ≤ M

open LeanVM.Guest.Value in
/-- The counts of `main`'s facts on a memory of `2^κ` words: each below `2^κ`. -/
theorem validCounts_of {C : CallRel} {κ : ℕ} (hκ : κ ≤ 30) {L : MemoryImage κ} {σ : Val}
    (MF : MainFacts C L.read σ) : ValidCounts σ (2 ^ κ) := by
  have hpow : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hlt : ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, val% «main» "n_total_g"], ∀ e, e < 2 ^ 32 →
      σ (.n v) = gen ^ e → e < 2 ^ κ := by
    intro v hv e he hve
    obtain ⟨w, hw⟩ := MF.addr v hv
    obtain ⟨e', he', h'⟩ := DecodeR.load_gpow_lt hκ L hw
    have := gen_pow_inj (a := e) (b := e') (by omega) (by omega) (hve.symm.trans h')
    omega
  have hc : ∀ v ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8], gLog (σ (.n v)) ≤ 2 ^ κ := fun v hv ↦ by
    rw [← lg_eq_gLog]
    have := hlt v (by simp only [List.mem_cons] at hv ⊢; tauto) _ (MF.counts v hv).2
      (MF.counts v hv).1
    omega
  have hk : gLog (σ (.n (val% «main» "meta[9]"))) ≤ 32 := by rw [← lg_eq_gLog]; exact MF.kids.2
  have ht := MF.total.2
  have ht' := hlt (val% «main» "n_total_g") (by simp) _ ht MF.total.1
  have hx : gLog (σ (.n (val% «main» "lx_slots_g"))) = lg σ 0 + lg σ 1 := by
    rw [MF.lxs, gLog_gen_pow (by omega)]
  have hs : gLog (σ (.n (val% «main» "lean_sphincs_slots_g"))) = lg σ 3 + lg σ 4 := by
    rw [MF.lss, gLog_gen_pow (by omega)]
  have hp : gLog (σ (.n (val% «main» "pc_slots_g"))) = lg σ 6 + lg σ 7 := by
    rw [MF.pcs, gLog_gen_pow (by omega)]
  refine ⟨hk, hc 0 (by simp), hc 3 (by simp), hc 6 (by simp), hc 2 (by simp), hc 5 (by simp),
    hc 8 (by simp), ?_⟩
  unfold lxSlots lsSlots pcSlots
  rw [hx, hs, hp]
  omega

/-! ## The decoding's parts -/

theorem point_le (rd : Reader) (p : E) :
    (deferOfCells (Main.readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [deferOfCells, Main.readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem fixed_point_le (rd : Reader) (p : E) :
    (fixedOfCells (Main.readCells rd p 24)).bytecodePoint.length ≤ 24 := by
  simp only [fixedOfCells, Main.readCells, List.length_take, List.length_map, List.length_range]
  omega

theorem length_decStmt_le (σ : Val) (rd : Reader) {M : ℕ} (hc : ValidCounts σ M) :
    (encode (decStmt σ rd)).length ≤ 83 + 200 * M := by
  have hx := hc.xClaims
  have hs := hc.sClaims
  have hpc := hc.pClaims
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
    (encode (kidStmt rd σ c)).length ≤ 83 + 80 * M := by
  have hsl := hc.slots
  have hp := point_le rd (σ (.n (val% «main» "child_carried")) * gen ^ (24 * c))
  have h1 := length_kidSlots_le rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1))
  have h2 := length_kidSlots_le rd σ (lxSlots σ) (lsSlots σ)
    (countOf rd σ c + segCount rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1)))
    (countOf rd σ (c + 1))
  have h3 := length_kidSlots_le rd σ (lxSlots σ + lsSlots σ) (pcSlots σ)
    (countOf rd σ c + segCount rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1)) +
      segCount rd σ (lxSlots σ) (lsSlots σ)
        (countOf rd σ c + segCount rd σ 0 (lxSlots σ) (countOf rd σ c) (countOf rd σ (c + 1)))
        (countOf rd σ (c + 1)))
    (countOf rd σ (c + 1))
  simp only [kidStmt, length_encode_statement, List.length_map]
  omega

/-- A child of the decoding: its statement, its proof's claim, its proof of at most `P` bytes. -/
theorem length_decKid_le (rd : Reader) (σ : Val) (wV : List E → Proof) {M c P : ℕ}
    (hc : ValidCounts σ M) (hp : (wV (subArgs rd σ c)).length ≤ P) :
    (encode (decKid rd σ wV c)).length ≤ 160 + P + 80 * M := by
  have hs := length_kidStmt_le rd σ c hc
  have hf := fixed_point_le rd (σ (.n (val% «main» "child_fresh")) * gen ^ (24 * c))
  rw [decKid, encode_child, List.length_append, List.length_append, length_encode_bytecodeClaim]
  dsimp only
  rw [length_encode_list_eq (wV (subArgs rd σ c)) 1 (fun _ _ ↦ rfl)]
  omega

/-! ### The witness's fields -/

section Witness

variable (bytecode : List K) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ)

theorem length_children_le {M P : ℕ} (hc : ValidCounts σ M)
    (hp : ∀ c < nKids σ,
      (kidBytesN bytecode rd (Vn (fn_idx% verify_sub) (subArgs rd σ c) []) Vn cl).length ≤ P) :
    (encode (decWitN bytecode σ rd Vn cl).children).length ≤ 1 + 32 * (160 + P + 80 * M) := by
  have h := length_encode_list_le (decWitN bytecode σ rd Vn cl).children (160 + P + 80 * M)
    fun k hk ↦ by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hk
      exact length_decKid_le rd σ _ hc (hp c (List.mem_range.1 hc'))
  have hn : (decWitN bytecode σ rd Vn cl).children.length ≤ 32 := by
    show ((List.range (nKids σ)).map _).length ≤ 32
    rw [List.length_map, List.length_range]
    exact hc.kids
  have := Nat.mul_le_mul_right (160 + P + 80 * M) hn
  omega

/-- The raw leanXMSS signatures: `2344` numbers a check. -/
theorem length_xmssRaws :
    (encode (decWitN bytecode σ rd Vn cl).xmssSignatures).length = 1 + nRawX σ * 2344 := by
  show (encode ((List.range (nRawX σ)).map _)).length = _
  rw [length_encode_list_eq _ 2344 fun p _ ↦ length_encode_xmssRaw p, List.length_map,
    List.length_range]

/-- The raw leanSPHINCS signatures: `6852` numbers a check. -/
theorem length_sphincsRaws :
    (encode (decWitN bytecode σ rd Vn cl).sphincsSignatures).length = 1 + nRawS σ * 6852 := by
  show (encode ((List.range (nRawS σ)).map _)).length = _
  rw [length_encode_list_eq _ 6852 fun p _ ↦ length_encode_sphincsRaw p, List.length_map,
    List.length_range]

/-- The raw leanPCS statements: `41` numbers a statement and at most `913364` for each of their
claims with its opening, at most `cap` together. -/
theorem length_pcsRaws_le {cap : ℕ}
    (hcap : RawPcsCapped cap (decWitN bytecode σ rd Vn cl)) :
    (encode (decWitN bytecode σ rd Vn cl).pcsStatements).length ≤
      1 + 41 * nRawP σ + 913364 * cap := by
  have h := length_encode_pcsStatements_le 913364 (decWitN bytecode σ rd Vn cl).pcsStatements
    fun e he o ho ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ho
      exact length_encode_pcsOpening_le rd Vn _ _
  have hn : (decWitN bytecode σ rd Vn cl).pcsStatements.length = nRawP σ := by
    show ((List.range (nRawP σ)).map _).length = _
    rw [List.length_map, List.length_range]
  have := Nat.mul_le_mul_left 913364 hcap
  rw [hn] at h
  omega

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
    rw [length_encode_list_eq _ 2 (fun _ _ ↦ rfl), List.length_map, List.length_flatMap]
    simp only [hsyms, List.map_const', List.length_range, List.sum_replicate_nat]
  have hr : (dvWitN σ' Vn).rows.length ≤ guest_const% DA_MAX_ROWS := by
    show ((List.range (B1.Da.dvRows σ')).map _).length ≤ _
    rw [List.length_map, List.length_range]
    exact Nat.min_le_right _ _
  have h32 : guest_const% DA_MAX_ROWS = 32 := rfl
  rw [encode_matrixWitness, length_encode_list_eq _ 32769 hrow]
  omega

theorem length_daMatrix_le :
    (encode (decWitN bytecode σ rd Vn cl).daMatrix).length ≤ 1048617 := by
  show (encode (if nDirect σ = 1 then some (dvClaim σ, dvWitN _ Vn) else none)).length ≤ _
  split
  · have := length_dvWitN_le Vn (Vn (fn_idx% da_verify) [tabsW σ]
      [σ (.n (val% «main» "root_0")), σ (.n (val% «main» "root_1")), σ (.n (val% «main» "z"))])
    rw [encode_some, List.length_cons, encode_prod, List.length_append, encode_daClaim,
      List.length_append, length_encode_digest, length_encode_E]
    omega
  · show 1 ≤ _
    omega

theorem length_hints :
    (encode (decWitN bytecode σ rd Vn cl).batchingHints).length = 142 := by
  show (encode (aggHints rd _)).length = 142
  unfold aggHints
  show (encode (aggRounds rd _) ++ encode (_ : E)).length = 142
  rw [List.length_append, length_encode_E, length_encode_list_eq _ 6 (fun _ _ ↦ rfl)]
  simp [aggRounds]

end Witness

/-- **The decoding's length**, its counts bounded by `M` (`ValidCounts`), each child's proof of
at most `P` bytes, its raw leanPCS statements of at most `cap` claims together. -/
theorem length_decoding_le (bytecode : List K) (rd : Reader) (σ : Val) (Vn : NFrames)
    (cl : E → E → ℕ) {M P cap : ℕ} (hc : ValidCounts σ M)
    (hp : ∀ c < nKids σ,
      (kidBytesN bytecode rd (Vn (fn_idx% verify_sub) (subArgs rd σ c) []) Vn cl).length ≤ P)
    (hcap : RawPcsCapped cap (decWitN bytecode σ rd Vn cl)) :
    (encode (⟨decIv σ, decStmt σ rd, decWitN bytecode σ rd Vn cl⟩ : Decoding)).length ≤
      1048850 + 32 * (160 + P) + 913364 * cap + 11997 * M := by
  have h1 := length_children_le bytecode rd σ Vn cl hc hp
  have h2 := length_xmssRaws bytecode rd σ Vn cl
  have h3 := length_sphincsRaws bytecode rd σ Vn cl
  have h6 := length_pcsRaws_le bytecode rd σ Vn cl hcap
  have hrp := hc.rawP
  have h4 := length_daMatrix_le bytecode rd σ Vn cl
  have h5 := length_hints bytecode rd σ Vn cl
  have hst := length_decStmt_le σ rd hc
  have hx := hc.rawX
  have hs := hc.rawS
  rw [encode_decoding, encode_nodeWitness]
  dsimp only
  simp only [List.length_append, length_encode_digest]
  omega

/-! ## On a valid execution -/

/-- **The counts are small on a valid execution**: below the memory's size `2^κ`. -/
theorem valid_counts (hD : DecoderObligations) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) :
    ValidCounts (mainValWith t.memory.read) (2 ^ t.logMemorySize) :=
  validCounts_of hv.1.2.1 (DecodeR.mainFacts_valid hD hv)

/-- **Each child's read is accepted**, in the form the bounds take: on a valid execution, at
`decode`'s readers (`decode_eq`), the proof of child `c` is at most `24 * 8192 + 569136` bytes,
and its frame read at most `8192` scalars. -/
theorem kid_bounds (hD : DecoderObligations) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < nKids (Check.valG t.memory 1 (certOf 1))) :
    (VerifySub.vsBytesOf bytecode t.memory.read (kidFrame t.memory.read
      (Check.valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
      (Located.replayFrameV t.memory)).length ≤ 24 * 8192 + 569136 ∧
    (VerifySub.vsPiOf t.memory.read (kidFrame t.memory.read
      (Check.valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
      (Located.replayFrameV t.memory)).scalars.length ≤ 8192 := by
  obtain ⟨claim, pi, iv, st', hrun, hst⟩ := guest_children_typed hD hv hc
  have h1 := DecodeR.length_childBytes_le hrun
  have h2 := DecodeR.typed_scalars_le hrun
  have h3 := (vsPiOfN_openings t.memory.read (kidFrame t.memory.read
    (Check.valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
    (fun k ↦ Located.replayFrameV t.memory (canonIndex k)) VerifySub.cursorLen).1
  rw [vsPiOfN_eq] at h3
  rw [hst, List.length_nil] at h2
  have hcap : LeanVM.Guest.Coverage.childStreamCap = 8192 := rfl
  exact ⟨by unfold VerifySub.vsBytesOf; omega, by omega⟩

/-- **On a valid execution, each child's `verify_sub` frame read at most `8192` scalars.** -/
public theorem kid_scalars_le (hD : DecoderObligations) {input : PublicInput} {t : Execution guestProgram}
    (hv : ValidExecution guestProgram input t) {c : ℕ}
    (hc : c < nKids (Check.valG t.memory 1 (certOf 1))) :
    (VerifySub.vsPiOf t.memory.read (kidFrame t.memory.read
      (Check.valG t.memory 1 (certOf 1)) (Located.replayFrameV t.memory) c)
      (Located.replayFrameV t.memory)).scalars.length ≤ 8192 :=
  (kid_bounds hD hv hc).2

/-- **The decoder's output is short**: on a valid execution of the guest, the decoding's encoding
has at most `outBound κ = 40171602 + 11997 · 2^κ` numbers. Each child's proof is at most
`24 * 8192 + 569136` bytes: the deferring verifier's typed run accepts what the child's frame read
(`guest_children_typed`). The raw leanPCS statements have at most `PCS_MAX_OPENINGS` claims
together (`guest_rawPcsCapped`). -/
public theorem encode_decode_length_le (hD : DecoderObligations) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    (encode (decode t.memory)).length ≤ outBound t.logMemorySize := by
  have hκ : t.logMemorySize < 64 := by
    have := hv.1.2.1
    unfold maxLogMem at this
    omega
  have hc := valid_counts hD hv
  -- the numbered decoding's children are the replayed frame map's
  have hV := decode_eq hκ t.memory
  have hN := decode_eq_numbered discreteLog_discreteLogSpec t.memory
  dsimp only at hN
  rw [Located.readTable_powTable hκ] at hN
  generalize frameVFastN _ _ _ = Vn at hN
  generalize cursorLenWith _ = cl at hN
  have hw := congrArg Decoding.witness (hN.symm.trans hV)
  dsimp only at hw
  have hkids := congrArg NodeWitness.children hw
  have hlen := congrArg List.length hkids
  simp only [decWitN, decWitV, decWitVX, decWit, List.length_map, List.length_range] at hlen
  have hp : ∀ c < nKids (mainValWith t.memory.read),
      (kidBytesN bytecode t.memory.read (Vn (fn_idx% verify_sub)
        (subArgs t.memory.read (mainValWith t.memory.read) c) []) Vn cl).length ≤
          24 * 8192 + 569136 := by
    intro c hc'
    have h1 := congrArg (fun l : List Child ↦ l[c]?) hkids
    change ((List.range _).map _)[c]? = ((List.range _).map _)[c]? at h1
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hc',
      List.getElem?_range (hlen ▸ hc')] at h1
    have hcV : c < nKids (Check.valG t.memory 1 (certOf 1)) := by
      rw [← hlen]
      exact hc'
    have hb := (kid_bounds hD hv hcV).1
    unfold kidFrame at hb
    have h2 := congrArg (fun k : Child ↦ k.proof.length) (Option.some.inj h1)
    dsimp only [decKid] at h2
    rw [h2]
    exact hb
  have hcap := guest_rawPcsCapped hD hv
  rw [hN] at hcap ⊢
  have h16 : pcsMaxOpenings = 16 := rfl
  exact (length_decoding_le _ _ _ _ _ hc hp hcap).trans (by unfold outBound; omega)

/-! ## The decoder's specification -/

/-- **The decoder's decodings explain the public input**: on every valid execution of the guest
on a public input, `decoder`'s decoding explains it (`ExplainsPublicInput`). -/
@[expose] public def DecoderExplains (decoder : Execution guestProgram → Decoding) : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    ExplainsPublicInput input (decoder t)

/-- `decode`, read off the memory, explains the public input: `guest_knowledge`. -/
public theorem decoderExplains_decode (hD : DecoderObligations) :
    DecoderExplains fun t ↦ decode t.memory :=
  guest_knowledge hD

/-- **A decoding of an execution is short**: its encoding has at most `outBound` numbers. A
definition of its own, so that the kernel matches `DecodingShort t ((fun t ↦ …) t)` with
`DecodingShort t (decode t.memory)` by reducing the redex (it would unfold the encoding first). -/
@[expose] public def DecodingShort (t : Execution guestProgram) (decoding : Decoding) : Prop :=
  (CostMachine.encode decoding).length ≤ outBound t.logMemorySize

/-- `decode`'s decodings are short (`encode_decode_length_le`). -/
public theorem decode_short (hD : DecoderObligations) : ∀ input (t : Execution guestProgram),
    ValidExecution guestProgram input t → DecodingShort t (decode t.memory) :=
  fun _ _ hv ↦ encode_decode_length_le hD hv

/-- The guest's flat input: its program (`2^19` instructions, at most `12` numbers each) and the
execution's `3 · 2^κ + 2` numbers, a word's three limbs each. -/
public theorem decoderInput_length_le (t : Execution guestProgram) :
    (CostMachine.encodeGuestWitnessDecoderInput guestProgram t).length ≤
      6815747 + 3 * 2 ^ t.logMemorySize := by
  have hp := Ram.encode_program_length_le guestProgram
  rw [guest_logSize] at hp
  have ht : (CostMachine.encode t).length = 3 * 2 ^ t.logMemorySize + 2 := by
    change ((t.logMemorySize :: (List.ofFn t.memory).flatMap CostMachine.encode) ++
      [t.stepCount]).length = _
    simp [List.length_flatMap, CostMachine.encode, Function.comp_def, List.ofFn_const, Nat.mul_comm]
  change (CostMachine.encode guestProgram ++ CostMachine.encode t).length ≤ _
  rw [List.length_append, ht]
  omega

end LeanVM.Guest.End
