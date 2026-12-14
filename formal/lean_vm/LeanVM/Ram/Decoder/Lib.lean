module

public import LeanVM.Ram.Decoder.Bytes
public import LeanVM.Guest.B1.Sig.Bytes
import LeanVM.Ram.Lang.Flat.Read
import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Ram.Lang.Encoding
import LeanVM.Ram.Compiler
import LeanVM.Guest.Fast.GLanesCheck
import LeanVM.Ram.Rules.Flat
import LeanVM.Guest.Fast.Search
import LeanVM.Ram.Lang.Flat.Encode
public import LeanVM.Guest.B1.Main.ClaimParse
public import LeanVM.Guest.ClaimCells

/-!
# The fast decoder's library, for `ram_compile`

The encodings of the fast decoder's types, its tables as literals of the program (`ram_literal`:
the preconditions, `open_stacked`'s tables, the sites' cells, the queries' shapes), the forms the
compiler reads (the entry map's constants and `osMaxCalls` as numbers, a query shape from its
table, a cell's bits as their number), and the measures of the recursions the compiler cannot
find, and signatures as the bytes `Ram/Decoder/Bytes.lean` writes. It extends
the extractor's chain (`Ram/Extractor/CompiledEntry.lean`): the decoder's
functions follow the extractor's, share its compiled library and its rewrites, and their chains'
names (`f.c<k>`) do not collide with its.
-/

namespace LeanVM.Ram.Decoder

open LeanVM.Ram.Lang LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR

@[expose] public section

ram_enc LeanVM.Guest.Exec.Sym
ram_enc LeanVM.Guest.Fast.FnPre
ram_enc LeanVM.Guest.Fast.OsCall
ram_enc LeanVM.Guest.Fast.WhirTabs
ram_enc LeanVM.Guest.B1.Oq
ram_enc LeanVM.Guest.B1.OqShape
ram_enc LeanVM.Guest.DecodeR.CellTabs
ram_enc LeanVM.Guest.B1.Sig.XName
ram_enc LeanVM.Guest.B1.Sig.SphName
ram_enc LeanVM.Guest.B1.Sig.LName
ram_enc LeanVM.Protocol.Compile.Read
ram_enc LeanXmss.PublicKeyFields

/-! ## The tables, literals of the program

Each table is a literal whose encoding the kernel evaluates structurally where it measures the
program: a list's, an array's through its list (`encodeValue_array`; `Array.map` would unfold its
well-founded loop). The sites' cells and `open_stacked`'s tables are records of such lists, built by
the code. -/

/-- An array's encoding, through its list. -/
theorem encodeValue_array {α : Type} [MachineEncoding α] (a : Array α) :
    encodeValue a = .array (a.toList.map encodeValue).toArray := by
  show MachineValue.array (a.map encodeValue) = _
  rw [← Array.toList_map]

theorem preTable_enc :
    encodeValue Fast.preTable = .array (Fast.preTable.toList.map encodeValue).toArray :=
  encodeValue_array _

open Sites in
ram_literal preTable_enc Fast.gLanes Fast.osWordsTab Fast.osCallsTab mainRowCells xmssFrameCells
  sphincsFrameCells layerFrameCells daWordsCells aggWordsCells verifySubWordsCells
  osWord9Cells osCallWordsCells lqWordsCells oqFnOddCells oqFnSibsCells oqFnArgsCells
  oqLoopL0Cells oqLoopHeadsCells oqLoopRowsCells oqLoopSibsCells l0RowCellsCells l0RowsCellsCells

/-! ## The signature checks' sizes -/

/-- A leanSPHINCS signature's bytes, a number. -/
theorem signatureByteCount_eq : Sphincs.signatureByteCount = 6772 := rfl

ram_rewrite signatureByteCount_eq


/-! ## The powers of `g`, off two tables

A frame's cell `c`, below `2^14`, is read at `fp · g^c`: `g^c` is `g^(c % 256) · g^(256·(c / 256))`,
two entries of the literal tables `gLoTab` (`gLanes`) and `gHiTab` (`gHiLanes`) and a product,
where the power by squaring costs about fourteen. -/

/-- The lanes of `g^k`, `k < 256`. -/
def gLoTab : Array ℕ := Fast.gLanes.toArray

/-- The lanes of `g^(256·j)`, `j < 64`. -/
def gHiTab : Array ℕ := Fast.gHiLanes.toArray

/-- **`g^c`**: for `c < 2^14` off the two tables, else by squaring. -/
def cellPow (c : ℕ) : K :=
  if c < 16384 then
    K.ofLane (UInt64.ofNat (gLoTab.getD (c % 256) 0)) *
      K.ofLane (UInt64.ofNat (gHiTab.getD (c / 256) 0))
  else g ^ c

theorem addressOfIndex_eq_cellPow (c : ℕ) : addressOfIndex c = cellPow c := by
  unfold cellPow
  split_ifs with hc
  · have hlo : gLoTab.getD (c % 256) 0 = (gpowK (c % 256)).lane.toNat := by
      rw [gLoTab, List.getD_toArray, Fast.gLanes_eq,
        List.getD_map_range _ (Nat.mod_lt _ (by omega))]
    have hhi : gHiTab.getD (c / 256) 0 = (gpowK (256 * (c / 256))).lane.toNat := by
      rw [gHiTab, List.getD_toArray, Fast.gHiLanes_eq, List.getD_map_range _ (by omega)]
    rw [hlo, hhi, UInt64.ofNat_toNat, UInt64.ofNat_toNat, K.ofLane_lane, K.ofLane_lane,
      gpowK_eq (by unfold u128Bound; omega), gpowK_eq (by unfold u128Bound; omega), addressOfIndex,
      addressOfIndex, addressOfIndex, ← pow_add, Nat.mod_add_div]
  · rfl

theorem gLoTab_enc : encodeValue gLoTab = .array (gLoTab.toList.map encodeValue).toArray :=
  encodeValue_array _

theorem gHiTab_enc : encodeValue gHiTab = .array (gHiTab.toList.map encodeValue).toArray :=
  encodeValue_array _

ram_literal gLoTab_enc gHiTab_enc
ram_rewrite addressOfIndex_eq_cellPow

/-- The entry map's base, a number. -/
theorem keyBase_eq : keyBase = 18446744073709551617 := rfl

/-- The entry map's separator, a number. -/
theorem keySep_eq : keySep = 18446744073709551616 := rfl

ram_rewrite keyBase_eq
ram_rewrite keySep_eq

/-- A match on a `Bool` (a matcher on numbers unfolds to one), as `cond`. -/
theorem boolRec_eq {α : Type} (f t : α) (b : Bool) :
    (Bool.rec f t b : α) = cond b t f := by
  cases b <;> rfl

ram_rewrite boolRec_eq

/-- The most dispatches of an entry, a number. -/
theorem osMaxCalls_eq : Sites.osMaxCalls = 6 := by decide

ram_rewrite osMaxCalls_eq

/-- The shapes of `openingQueriesLoops`, without their names (strings have no encoding). -/
def oqShapeTab : Array B1.OqShape :=
  #[⟨1, 6, 32, 12⟩, ⟨0, 4, 24, 12⟩, ⟨0, 4, 24, 6⟩, ⟨1, 6, 32, 18⟩, ⟨0, 4, 24, 18⟩,
    ⟨1, 6, 32, 24⟩, ⟨0, 4, 24, 24⟩]

/-- A query shape, from the table. -/
theorem oqShapeAt_eq (i : ℕ) : B1.Whir.oqShapeAt i = oqShapeTab.getD i B1.Whir.oqShapeZero := by
  have h : B1.openingQueriesLoops.map (·.2.2.2) = oqShapeTab.toList := rfl
  rw [B1.Whir.oqShapeAt, ← List.getElem?_map, h, Array.getD_eq_getD_getElem?,
    Array.getElem?_toList]

theorem oqShapeTab_enc :
    encodeValue oqShapeTab = .array (oqShapeTab.toList.map encodeValue).toArray :=
  encodeValue_array _

ram_literal oqShapeTab_enc
ram_rewrite oqShapeAt_eq

ram_measure LeanVM.Extraction.Fast.mergeNewer := fun _ _ _ a b ↦ a.length + b.length
ram_measure LeanVM.Guest.Fast.lowerBound := fun _ _ lo hi ↦ hi - lo
ram_measure LeanVM.Extraction.Fast.findLane := fun _ _ lo hi ↦ hi - lo
ram_measure digestsBytesFrom := fun n _ i _ ↦ n - i

/-! ## A cell's bits, as their number -/

/-- A cell's `128` bits, as their number. -/
theorem cellVal_eq (c : E) :
    B1.Sig.cellVal c = BitVec.ofFin ⟨B1.Sig.cellNat c, B1.Sig.cellNat_lt c⟩ :=
  BitVec.eq_of_toNat_eq (by rw [B1.Sig.toNat_cellVal]; rfl)

/-- Two cells' `256` bits, as their number. -/
theorem cellPairVal_eq (lo hi : E) : B1.Sig.cellPairVal lo hi =
    BitVec.ofFin ⟨B1.Sig.cellNat lo + 2 ^ 128 * B1.Sig.cellNat hi, by
      have := B1.Sig.cellNat_lt lo; have := B1.Sig.cellNat_lt hi; omega⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [B1.Sig.cellPairVal, BitVec.toNat_append, B1.Sig.toNat_cellVal, B1.Sig.toNat_cellVal,
    Nat.shiftLeft_eq, mul_comm, Value.two_pow_mul_or (B1.Sig.cellNat_lt lo)]
  simp only [BitVec.toNat_ofFin]; omega

ram_rewrite cellVal_eq
ram_rewrite cellPairVal_eq

/-! ## Signatures as bytes (`Ram/Decoder/Bytes.lean`) -/

/-- Bytes' number, little-endian (`HashSig.ofLittleEndianBytes`'s fold). -/
def leNum : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * leNum bs

theorem foldr_leNum (bs : List UInt8) :
    bs.foldr (fun byte acc ↦ byte.toNat + 256 * acc) 0 = leNum bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons, ih, leNum]

/-- **A digest of its bytes**, as its number below `2^(8n)`. -/
theorem ofLittleEndianBytes_eq (n : ℕ) (bs : List UInt8) :
    HashSig.ofLittleEndianBytes n bs =
      BitVec.ofFin ⟨leNum bs % 2 ^ (8 * n), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [HashSig.ofLittleEndianBytes, BitVec.toNat_ofNat, foldr_leNum, BitVec.toNat_ofFin]

ram_rewrite ofLittleEndianBytes_eq
ram_measure leNum := fun bs ↦ bs.length


/-- A bit vector's little-endian bytes, off its number (`bytesOnto`). -/
theorem littleEndianBytes_eq (k : ℕ) (v : BitVec (8 * k)) :
    HashSig.littleEndianBytes k v = bytesOnto k v.toNat [] := by
  rw [bytesOnto_eq, List.append_nil]

ram_rewrite littleEndianBytes_eq

/-- `k` bytes of `n`, the most significant first, before `tl`. -/
def beOnto : ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | k + 1, n, tl => beOnto k (n >>> 8) (UInt8.ofNat n :: tl)

theorem beOnto_eq : ∀ (k n : ℕ) (tl : List UInt8),
    beOnto k n tl = (B1.Sig.leBytes n k).reverse ++ tl
  | 0, _, _ => by simp [beOnto, B1.Sig.leBytes]
  | k + 1, n, tl => by
    have h1 : B1.Sig.leBytes n 1 = [UInt8.ofNat n] := by simp [B1.Sig.leBytes]
    rw [beOnto, beOnto_eq k, Nat.add_comm k 1, ← B1.Sig.leBytes_append, h1, List.reverse_append,
      Nat.shiftRight_eq_div_pow, pow_one]
    simp

/-- A number's big-endian bytes, off the number (`beOnto`). -/
theorem bigEndian_eq (k x : ℕ) : HashSig.bigEndian k x = beOnto k x [] := by
  rw [beOnto_eq, List.append_nil]
  apply List.ext_getElem (by simp [HashSig.bigEndian])
  intro i h1 h2
  simp only [HashSig.bigEndian, List.length_map, List.length_reverse, List.length_range] at h1
  simp only [HashSig.bigEndian, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, B1.Sig.getElem_leBytes, B1.Sig.length_leBytes]

ram_rewrite bigEndian_eq

/-- A value's bytes at byte `2c` of two cells, off the cells' numbers (`bytesOnto`). -/
theorem placedBytes_eq (c : Fin 8) (a b : E) :
    placedBytes c [a, b] = ((bytesOnto 16 (B1.Sig.cellNat a) (bytesOnto 16 (B1.Sig.cellNat b) [])).drop
      (2 * c.val)).take keccakValueBytes := by
  rw [bytesOnto_cell, bytesOnto_cell, List.append_nil]
  rfl

ram_rewrite placedBytes_eq
ram_rewrite xmssToSignature_eq
ram_rewrite sphincsOfBytes_eq

/-! ## Claims from their cells (`Guest/B1/Main/ClaimParse.lean`), the bytes read once -/

/-- `40` bytes of `bs`: the first `e` from `a`, the rest from `b`. -/
def vec40Of (bs : Array UInt8) (e a b : ℕ) : Vector UInt8 40 :=
  Vector.ofFn fun i ↦ bs.getD (if i.val < e then a + i.val else b + (i.val - e)) 0

theorem getD_cellsBytesRange {cells : List E} {a b i : ℕ} (hi : i < b - a) :
    (Node.cellsBytesRange cells a b).getD i 0 = (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).getD (a + i) 0 := by
  simp only [Node.cellsBytesRange, List.getD_eq_getElem?_getD,
    List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop]

theorem getD_head {cells : List E} {j : ℕ} (hj : j < 80) :
    (Node.cellsBytesRange cells 0 80).getD j 0 = (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).getD j 0 := by
  simpa using getD_cellsBytesRange (cells := cells) (a := 0) (b := 80) (i := j) (by omega)

theorem length_flat_cells (cells : List E) : (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).length = 16 * cells.length := by
  have h : ∀ x : E, (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 := fun _ ↦ rfl
  simp [List.length_flatMap, h, Nat.mul_comm]

/-- **A leanXMSS claim of cells**, their bytes read once (`xmssOfCells_eq`): the key `root ‖ P` their
bytes `0` to `40`, the message `40` to `80`. -/
def xmssOfCells (cells : List E) : Node.LeanXmssClaim :=
  if 5 ≤ cells.length then
    let bs := (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray
    (⟨vec40Of bs 40 0 0⟩, ⟨vec40Of bs 40 40 0⟩)
  else Node.LeanXmssClaim.ofCells cells

/-- **A leanSPHINCS claim of cells**, their bytes read once (`sphincsOfCells_eq`): the key `P ‖ root`
their bytes `20` to `40` then `0` to `20`, the message `40` to `80`. -/
def sphincsOfCells (cells : List E) : Node.LeanSphincsClaim :=
  if 5 ≤ cells.length then
    let bs := (cells.flatMap fun c ↦ K.toBytes (c.limb 0) ++ K.toBytes (c.limb 1)).toArray
    (⟨vec40Of bs 20 20 0⟩, ⟨vec40Of bs 40 40 0⟩)
  else Node.LeanSphincsClaim.ofCells cells


theorem xmssOfCells_eq (cells : List E) : Node.LeanXmssClaim.ofCells cells = xmssOfCells cells := by
  unfold xmssOfCells
  split_ifs with h
  swap
  · rfl
  unfold Node.LeanXmssClaim.ofCells Node.LeanXmssClaim.ofBytes
  refine Prod.ext (congrArg LeanXmss.PublicKey.mk (Vector.ext fun i hi ↦ ?_))
    (congrArg HashSig.Message.mk (Vector.ext fun i hi ↦ ?_))
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte, Nat.zero_add]
    exact getD_head (by omega)
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [← List.getD_eq_getElem?_getD, getD_head (by omega), Nat.add_comm, List.getD_eq_getElem?_getD]

theorem sphincsOfCells_eq (cells : List E) :
    Node.LeanSphincsClaim.ofCells cells = sphincsOfCells cells := by
  unfold sphincsOfCells
  split_ifs with h
  swap
  · rfl
  unfold Node.LeanSphincsClaim.ofCells Node.LeanSphincsClaim.ofBytes
  have hlen : (Node.cellsBytesRange cells 0 80).length = 80 := by
    simp only [Node.cellsBytesRange, List.length_take, List.length_drop, length_flat_cells]
    omega
  refine Prod.ext (congrArg Sphincs.PublicKey.mk (Vector.ext fun i hi ↦ ?_))
    (congrArg HashSig.Message.mk (Vector.ext fun i hi ↦ ?_))
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray]
    have l1 : ((Node.cellsBytesRange cells 0 80).drop 20 |>.take 20).length = 20 := by simp [hlen]
    by_cases h : i < 20
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simp only [List.getElem?_take, h, ↓reduceIte, List.getElem?_drop]
      rw [← List.getD_eq_getElem?_getD, getD_head (by omega), Nat.add_comm]
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l1]
      simp only [List.getElem?_take, show i - 20 < 20 by omega, ↓reduceIte]
      rw [← List.getD_eq_getElem?_getD, getD_head (by omega)]
      simp only [Nat.zero_add]
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [← List.getD_eq_getElem?_getD, getD_head (by omega), Nat.add_comm, List.getD_eq_getElem?_getD]

ram_rewrite xmssOfCells_eq
ram_rewrite sphincsOfCells_eq

/-! ## A statement's claims from their five cells (`Guest/ClaimCells.lean`), the bytes read once -/

/-- A claim's five cells' `80` bytes, as an array. -/
def claimBytesArr (c : Node.Claim) : Array UInt8 := (Node.cellBytes c).toArray

/-- **A leanXMSS claim of five cells**, their bytes read once (`xmssOfClaim_eq`): the key `root ‖ P`
their bytes `0` to `40`, the message `40` to `80`. -/
def xmssOfClaimR (c : Node.Claim) : Node.LeanXmssClaim :=
  let bs := claimBytesArr c
  (⟨vec40Of bs 40 0 0⟩, ⟨vec40Of bs 40 40 0⟩)

/-- **A leanSPHINCS claim of five cells**, their bytes read once (`sphincsOfClaim_eq`): the key
`P ‖ root` their bytes `20` to `40` then `0` to `20`, the message `40` to `80`. -/
def sphincsOfClaimR (c : Node.Claim) : Node.LeanSphincsClaim :=
  let bs := claimBytesArr c
  (⟨vec40Of bs 20 20 0⟩, ⟨vec40Of bs 40 40 0⟩)

theorem xmssOfClaim_eq (c : Node.Claim) : Node.LeanXmssClaim.ofClaim c = xmssOfClaimR c := by
  unfold Node.LeanXmssClaim.ofClaim Node.LeanXmssClaim.ofBytes xmssOfClaimR claimBytesArr
  refine Prod.ext (congrArg LeanXmss.PublicKey.mk (Vector.ext fun i hi ↦ ?_))
    (congrArg HashSig.Message.mk (Vector.ext fun i hi ↦ ?_))
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte,
      Nat.zero_add]
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

theorem sphincsOfClaim_eq (c : Node.Claim) :
    Node.LeanSphincsClaim.ofClaim c = sphincsOfClaimR c := by
  unfold Node.LeanSphincsClaim.ofClaim Node.LeanSphincsClaim.ofBytes sphincsOfClaimR claimBytesArr
  have hlen := Node.length_cellBytes c
  refine Prod.ext (congrArg Sphincs.PublicKey.mk (Vector.ext fun i hi ↦ ?_))
    (congrArg HashSig.Message.mk (Vector.ext fun i hi ↦ ?_))
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray]
    have l1 : (((Node.cellBytes c).drop 20).take 20).length = 20 := by simp [hlen]
    by_cases h : i < 20
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simp only [List.getElem?_take, h, ↓reduceIte, List.getElem?_drop]
      rw [← List.getD_eq_getElem?_getD, Nat.add_comm]
    · simp only [h, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l1]
      simp only [List.getElem?_take, show i - 20 < 20 by omega, ↓reduceIte]
      rw [← List.getD_eq_getElem?_getD]
      simp only [Nat.zero_add]
  · simp only [Node.bytesVector, vec40Of, Vector.getElem_ofFn, List.getD_toArray, hi, ↓reduceIte,
      List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

ram_rewrite xmssOfClaim_eq
ram_rewrite sphincsOfClaim_eq

end

end LeanVM.Ram.Decoder
