module

public import Guest.Cost.Decoder.Bytes
public import Guest.Functions.Sig.Bytes
public import Zkvm.Cost.Rules.Flat
import Zkvm.Cost.Lang.Flat.Read
import Iop.ToMathlib.List
public import Guest.DecodeR.Cells
public import Cost.Lang.Encoding
import Cost.Compiler
import Guest.Fast.GLanesCheck
import Guest.Fast.Search
import Guest.Cost.Lang.Flat.Encode
public import Guest.Functions.Main.ClaimParse
public import Guest.ClaimCells

/-!
# The fast decoder's library, for `ram_compile`

The encodings of the fast decoder's types, its tables as literals of the program (`ram_literal`:
the preconditions, `open_stacked`'s tables, the sites' cells, the queries' shapes), the forms the
compiler reads (the entry map's constants and `osMaxCalls` as numbers, a query shape from its
table, a cell's bits as their number), and the measures of the recursions the compiler cannot
find, and signatures as the bytes `Guest/Cost/Decoder/Bytes.lean` writes. It extends
the extractor's chain (`Zkvm/Cost/Extractor/CompiledEntry.lean`): the decoder's
functions follow the extractor's, share its compiled library and its rewrites, and their chains'
names (`f.c<k>`) do not collide with its.
-/

namespace LeanVM.Ram.Decoder

open Cost.Ram

open LeanVM.Ram.Lang LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.DecodeR Common
  Common.Parameters Cost.Ram.Lang

@[expose] public section

ram_enc LeanVM.Guest.Exec.Sym
ram_enc LeanVM.Guest.Fast.FnPre
ram_enc LeanVM.Guest.Fast.OsCall
ram_enc LeanVM.Guest.Fast.WhirTabs
ram_enc LeanVM.Guest.Functions.Oq
ram_enc LeanVM.Guest.Functions.OqShape
ram_enc LeanVM.Guest.DecodeR.CellTabs
ram_enc LeanVM.Guest.Functions.Sig.XName
ram_enc LeanVM.Guest.Functions.Sig.SphName
ram_enc LeanVM.Guest.Functions.Sig.LName
ram_enc Iop.Read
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
theorem signatureByteCount_eq : Sphincs.signatureByteCount = 5646 := rfl

ram_rewrite signatureByteCount_eq


-- small bodies whose prices the decoder's cite (`Guest/Cost/Price/Decoder`)
ram_outline LeanVM.Guest.Fast.readIs LeanVM.Guest.Functions.Main.deferOfCells
  LeanVM.Guest.Functions.Main.fixedOfCells

-- the guest decoder's tables (`Guest/DecoderTables/GuestTables.lean`), as literals
ram_rule DecoderTables.guestEntries Rule.literalNats
ram_rule DecoderTables.guestArgCounts Rule.literalNats
ram_rule DecoderTables.guestRetCounts Rule.literalNats
ram_rule DecoderTables.guestLocsLit Rule.literalNatArrays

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
def oqShapeTab : Array Functions.OqShape :=
  #[⟨1, 6, 32, 12⟩, ⟨0, 4, 16, 12⟩, ⟨0, 4, 16, 6⟩, ⟨1, 6, 32, 18⟩, ⟨0, 4, 16, 18⟩,
    ⟨1, 6, 32, 24⟩, ⟨0, 4, 16, 24⟩]

/-- A query shape, from the table. -/
theorem oqShapeAt_eq (i : ℕ) : Functions.Whir.oqShapeAt i = oqShapeTab.getD i Functions.Whir.oqShapeZero := by
  have h : Functions.openingQueriesLoops.map (·.2.2.2) = oqShapeTab.toList := rfl
  rw [Functions.Whir.oqShapeAt, ← List.getElem?_map, h, Array.getD_eq_getD_getElem?,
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
    Functions.Sig.cellVal c = BitVec.ofFin ⟨Functions.Sig.cellNat c, Functions.Sig.cellNat_lt c⟩ :=
  BitVec.eq_of_toNat_eq (by rw [Functions.Sig.toNat_cellVal]; rfl)

/-- Two cells' `256` bits, as their number. -/
theorem cellPairVal_eq (lo hi : E) : Functions.Sig.cellPairVal lo hi =
    BitVec.ofFin ⟨Functions.Sig.cellNat lo + 2 ^ 128 * Functions.Sig.cellNat hi, by
      have := Functions.Sig.cellNat_lt lo; have := Functions.Sig.cellNat_lt hi; omega⟩ := by
  apply BitVec.eq_of_toNat_eq
  rw [Functions.Sig.cellPairVal, BitVec.toNat_append, Functions.Sig.toNat_cellVal, Functions.Sig.toNat_cellVal,
    Nat.shiftLeft_eq, mul_comm, Value.two_pow_mul_or (Functions.Sig.cellNat_lt lo)]
  simp only [BitVec.toNat_ofFin]; omega

ram_rewrite cellVal_eq
ram_rewrite cellPairVal_eq

/-! ## Signatures as bytes (`Cost/Decoder/Bytes.lean`) -/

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
    beOnto k n tl = (Functions.Sig.leBytes n k).reverse ++ tl
  | 0, _, _ => by simp [beOnto, Functions.Sig.leBytes]
  | k + 1, n, tl => by
    have h1 : Functions.Sig.leBytes n 1 = [UInt8.ofNat n] := by simp [Functions.Sig.leBytes]
    rw [beOnto, beOnto_eq k, Nat.add_comm k 1, ← Functions.Sig.leBytes_append, h1, List.reverse_append,
      Nat.shiftRight_eq_div_pow, pow_one]
    simp

/-- A number's big-endian bytes, off the number (`beOnto`). -/
theorem bigEndian_eq (k x : ℕ) : HashSig.bigEndian k x = beOnto k x [] := by
  rw [beOnto_eq, List.append_nil]
  apply List.ext_getElem (by simp [HashSig.bigEndian])
  intro i h1 h2
  simp only [HashSig.bigEndian, List.length_map, List.length_reverse, List.length_range] at h1
  simp only [HashSig.bigEndian, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range, Functions.Sig.getElem_leBytes, Functions.Sig.length_leBytes]

ram_rewrite bigEndian_eq

/-- A value's bytes at byte `2c` of two cells, off the cells' numbers (`bytesOnto`). -/
theorem placedBytes_eq (c : Fin 8) (a b : E) :
    placedBytes c a b = ((bytesOnto 16 (Functions.Sig.cellNat a) (bytesOnto 16 (Functions.Sig.cellNat b) [])).drop
      (2 * c.val)).take 18 := by
  rw [bytesOnto_cell, bytesOnto_cell, List.append_nil]
  rfl

ram_rewrite placedBytes_eq
ram_rewrite xmssToSignature_eq
ram_rewrite sphincsOfBytes_eq

/-! ## Claims from their cells (`Guest/Functions/Main/ClaimParse.lean`), the bytes read once -/

/-- `36` bytes of `bs`: the first `18` from `a`, the rest from `b`. -/
def vec36Of (bs : Array UInt8) (a b : ℕ) : Vector UInt8 36 :=
  Vector.ofFn fun i ↦ bs.getD (if i.val < 18 then a + i.val else b + (i.val - 18)) 0

theorem length_flat_cells (cells : List E) : (cells.flatMap E.toBytes).length = 16 * cells.length := by
  have h : ∀ x : E, (E.toBytes x).length = 16 := fun _ ↦ rfl
  simp [List.length_flatMap, h, Nat.mul_comm]

theorem getD_cellsBytesRange {cells : List E} {a b i : ℕ} (hi : i < b - a) :
    (Node.cellsBytesRange cells a b).getD i 0 = (cells.flatMap E.toBytes).getD (a + i) 0 := by
  simp only [Node.cellsBytesRange, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte,
    List.getElem?_drop]

theorem length_cellsBytesRange {cells : List E} {a b : ℕ} (ha : a ≤ b) (hb : b ≤ 16 * cells.length) :
    (Node.cellsBytesRange cells a b).length = b - a := by
  simp only [Node.cellsBytesRange, List.length_take, List.length_drop, length_flat_cells]
  omega

/-- Eight cells' two ranges of `18` bytes, as a vector: off their bytes' array. -/
theorem bytesVector_ranges {cells : List E} (h : 8 ≤ cells.length) {a b : ℕ} (ha : a + 18 ≤ 128) :
    Node.bytesVector 36 (Node.cellsBytesRange cells a (a + 18) ++ Node.cellsBytesRange cells b (b + 18)) =
      vec36Of (cells.flatMap E.toBytes).toArray a b := by
  have hl : (Node.cellsBytesRange cells a (a + 18)).length = 18 := by
    rw [length_cellsBytesRange (by omega) (by omega)]; omega
  apply Vector.ext
  intro i hi
  simp only [Node.bytesVector, vec36Of, Vector.getElem_ofFn, List.getD_toArray]
  split
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD, getD_cellsBytesRange (by omega)]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
      ← List.getD_eq_getElem?_getD, getD_cellsBytesRange (by omega)]

/-- **A leanXMSS claim of cells**, their bytes read once (`xmssOfCells_eq`). -/
def xmssOfCells (cells : List E) : Node.LeanXmssClaim :=
  if 8 ≤ cells.length then
    let bs := (cells.flatMap E.toBytes).toArray
    (⟨vec36Of bs 52 0⟩, ⟨vec36Of bs 82 100⟩)
  else (⟨Node.bytesVector 36 (Node.cellsBytesRange cells 52 70 ++ Node.cellsBytesRange cells 0 18)⟩,
    ⟨Node.bytesVector 36 (Node.cellsBytesRange cells 82 118)⟩)

/-- **A leanSPHINCS claim of cells**, their bytes read once (`sphincsOfCells_eq`). -/
def sphincsOfCells (cells : List E) : Node.LeanSphincsClaim :=
  if 8 ≤ cells.length then
    let bs := (cells.flatMap E.toBytes).toArray
    (⟨vec36Of bs 0 52⟩, ⟨vec36Of bs 80 98⟩)
  else (⟨Node.bytesVector 36 (Node.cellsBytesRange cells 0 18 ++ Node.cellsBytesRange cells 52 70)⟩,
    ⟨Node.bytesVector 36 (Node.cellsBytesRange cells 80 116)⟩)

theorem cellsBytesRange_split (cells : List E) (a : ℕ) :
    Node.cellsBytesRange cells a (a + 36) =
      Node.cellsBytesRange cells a (a + 18) ++ Node.cellsBytesRange cells (a + 18) (a + 18 + 18) := by
  unfold Node.cellsBytesRange
  rw [show a + 36 - a = 18 + 18 by omega, show a + 18 - a = 18 by omega,
    show a + 18 + 18 - (a + 18) = 18 by omega, List.take_add, List.drop_drop]

theorem xmssOfCells_eq (cells : List E) : Node.LeanXmssClaim.ofCells cells = xmssOfCells cells := by
  unfold Node.LeanXmssClaim.ofCells xmssOfCells
  split
  · rename_i h
    rw [show (70 : ℕ) = 52 + 18 from rfl, show Node.cellsBytesRange cells 0 18 = Node.cellsBytesRange cells 0 (0 + 18) from rfl,
      bytesVector_ranges h
      (by norm_num), show (118 : ℕ) = 82 + 36 from rfl, cellsBytesRange_split,
      bytesVector_ranges h (by norm_num)]
  · rfl

theorem sphincsOfCells_eq (cells : List E) :
    Node.LeanSphincsClaim.ofCells cells = sphincsOfCells cells := by
  unfold Node.LeanSphincsClaim.ofCells sphincsOfCells
  split
  · rename_i h
    rw [show (70 : ℕ) = 52 + 18 from rfl, show Node.cellsBytesRange cells 0 18 = Node.cellsBytesRange cells 0 (0 + 18) from rfl,
      bytesVector_ranges h
      (by norm_num), show (116 : ℕ) = 80 + 36 from rfl, cellsBytesRange_split,
      bytesVector_ranges h (by norm_num)]
  · rfl

ram_rewrite xmssOfCells_eq
ram_rewrite sphincsOfCells_eq

/-! ## A statement's claims from their five cells (`Guest/ClaimCells.lean`), the bytes read once -/

/-- `36` bytes of `bs` in four runs: bytes `0` to `e₁` from `a₀`, `e₁` to `e₂` from `a₁`, `e₂` to
`e₃` from `a₂`, the rest from `a₃`. -/
def vec36Runs (bs : Array UInt8) (e₁ e₂ e₃ a₀ a₁ a₂ a₃ : ℕ) : Vector UInt8 36 :=
  Vector.ofFn fun i ↦ bs.getD (if i.val < e₁ then a₀ + i.val else if i.val < e₂ then
    a₁ + (i.val - e₁) else if i.val < e₃ then a₂ + (i.val - e₂) else a₃ + (i.val - e₃)) 0

/-- A claim's five cells' `80` bytes, as an array. -/
def claimBytesArr (c : Node.Claim) : Array UInt8 := (Node.cellBytes c).toArray

/-- `36` bytes of a list at the positions `f`, the runs' (`vec36Runs`): off the list's array. -/
theorem vec36Runs_eq (l : List UInt8) (e₁ e₂ e₃ a₀ a₁ a₂ a₃ : ℕ) (f : Fin 36 → ℕ)
    (h : ∀ k : Fin 36, f k = if k.val < e₁ then a₀ + k.val else if k.val < e₂ then a₁ + (k.val - e₁)
      else if k.val < e₃ then a₂ + (k.val - e₂) else a₃ + (k.val - e₃)) :
    (Vector.ofFn fun k ↦ l.getD (f k) 0) = vec36Runs l.toArray e₁ e₂ e₃ a₀ a₁ a₂ a₃ := by
  ext k hk
  simp only [vec36Runs, Vector.getElem_ofFn, List.getD_toArray, h]

/-- **A leanXMSS claim of five cells**, their bytes read once (`xmssOfClaim_eq`): the key
`root ‖ P` (the root's bytes at `20`, `0` and `68`, `P` at `2`), the message at `34`, `32` and
`64`. -/
def xmssOfClaimR (c : Node.Claim) : Node.LeanXmssClaim :=
  let bs := claimBytesArr c
  (⟨vec36Runs bs 12 14 18 20 0 68 2⟩, ⟨vec36Runs bs 30 32 36 34 32 64 0⟩)

/-- **A leanSPHINCS claim of five cells**, their bytes read once (`sphincsOfClaim_eq`): the key
`P ‖ root` (`P` at `2`, the root's bytes at `20`, `0` and `68`), the message at `32`. -/
def sphincsOfClaimR (c : Node.Claim) : Node.LeanSphincsClaim :=
  let bs := claimBytesArr c
  (⟨vec36Runs bs 18 30 32 2 20 0 68⟩, ⟨vec36Runs bs 36 36 36 32 0 0 0⟩)

theorem xmssOfClaim_eq (c : Node.Claim) : Node.LeanXmssClaim.ofClaim c = xmssOfClaimR c := by
  rw [Node.LeanXmssClaim.ofClaim, Node.LeanXmssClaim.ofBytes,
    vec36Runs_eq _ 12 14 18 20 0 68 2 _ fun k ↦ by
      have := k.isLt; unfold Node.claimRootAt; split_ifs <;> omega,
    vec36Runs_eq _ 30 32 36 34 32 64 0 _ fun k ↦ by
      have := k.isLt; unfold Node.claimMsgAt; split_ifs <;> omega]
  rfl

theorem sphincsOfClaim_eq (c : Node.Claim) :
    Node.LeanSphincsClaim.ofClaim c = sphincsOfClaimR c := by
  rw [Node.LeanSphincsClaim.ofClaim, Node.LeanSphincsClaim.ofBytes,
    vec36Runs_eq _ 18 30 32 2 20 0 68 _ fun k ↦ by
      have := k.isLt; unfold Node.claimRootAt; split_ifs <;> omega,
    vec36Runs_eq _ 36 36 36 32 0 0 0 _ fun k ↦ by
      have := k.isLt; unfold Node.claimMsgAt; split_ifs <;> omega]
  rfl

ram_rewrite xmssOfClaim_eq
ram_rewrite sphincsOfClaim_eq

end

end LeanVM.Ram.Decoder
