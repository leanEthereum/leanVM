module

public import LeanVM.Ram.Extractor.CompiledShared
public import LeanVM.Guest.DecodeR.DecodeSites
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.Fast.DiscreteLog
public import LeanVM.Ram.Rules.Flat
public import LeanVM.Ram.Lang.Flat.Read
public import LeanVM.Ram.Lang.Flat.Encode
import LeanVM.ToMathlib.List

/-!
# The fast decoder's library, for `ram_compile`

The encodings of the fast decoder's types, its tables as literals of the program (`ram_literal`:
the preconditions, `open_stacked`'s tables, the sites' cells, the queries' shapes), the forms the
compiler reads (the entry map's constants and `osMaxCalls` as numbers, a query shape from its
table, a cell's bits as their number), and the measures of the recursions the compiler cannot
find. It extends the chain the extractor shares (`Ram/Extractor/CompiledShared.lean`), not the
extractor's own (EthLib's store, Keccak-f, the sponge), so no module it imports reaches the store
of the sponge graph: the decoder's functions reuse the shared compiled library and rewrites, and
their chains' names (`f.c<k>`) do not collide with the extractor's.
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
ram_enc EthLib.Cryptography.Sphincs.Layer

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
ram_literal preTable_enc Fast.gLanes Fast.osWordsTab Fast.osCallsTab mainRowCells xmssWinsCells
  xmssRhosCells xmssDigitsCells xmssStartsIds xmssStartsCls xmssSibsCells sphincsWordsCells
  forsSecretsCells forsBitsCells forsKidsCells forsKids1Cells pathBitsCells pathKidsCells
  pathKids1Cells wotsSelsCells wotsStartsCells daWordsCells aggWordsCells verifySubWordsCells
  osWord9Cells osCallWordsCells lqWordsCells oqFnHeadsCells oqFnRowsCells oqFnSibsCells
  oqFnArgsCells oqLoopHeadsCells oqLoopRowsCells oqLoopSibsCells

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
  #[⟨1, 6, 32, 12, 0, 0, 0, 0, 0, []⟩, ⟨0, 4, 16, 12, 0, 0, 0, 0, 0, []⟩,
    ⟨0, 4, 16, 6, 0, 0, 0, 0, 0, []⟩, ⟨0, 4, 16, 6, 2, 3, 8, 3, 1, [1, 6]⟩,
    ⟨0, 4, 16, 12, 2, 3, 8, 3, 1, [1, 6]⟩, ⟨0, 4, 16, 6, 3, 6, 12, 4, 1, [1, 6, 360]⟩,
    ⟨0, 4, 16, 12, 3, 6, 12, 4, 1, [1, 6, 360]⟩, ⟨1, 6, 32, 18, 0, 0, 0, 0, 0, []⟩,
    ⟨0, 4, 16, 12, 4, 10, 20, 5, 1, [1, 6, 360, 18245760]⟩, ⟨0, 4, 16, 18, 0, 0, 0, 0, 0, []⟩,
    ⟨0, 4, 16, 12, 5, 15, 36, 6, 1, [1, 6, 360, 18245760, 78274681211224091]⟩,
    ⟨0, 4, 16, 18, 4, 10, 20, 5, 1, [1, 6, 360, 18245760]⟩,
    ⟨0, 4, 16, 18, 5, 15, 36, 6, 1, [1, 6, 360, 18245760, 78274681211224091]⟩,
    ⟨1, 6, 32, 24, 0, 0, 0, 0, 0, []⟩, ⟨0, 4, 16, 18, 2, 3, 8, 3, 1, [1, 6]⟩,
    ⟨0, 4, 16, 24, 0, 0, 0, 0, 0, []⟩, ⟨0, 4, 16, 18, 3, 6, 12, 4, 1, [1, 6, 360]⟩]

/-- A query shape, from the table. -/
theorem oqShapeAt_eq (i : ℕ) : B1.Whir.oqShapeAt i = oqShapeTab.getD i B1.Whir.oqShapeZero := by
  have h : B1.openingQueriesLoops.map (·.2.2) = oqShapeTab.toList := rfl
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
ram_measure LeanVM.Ram.Lang.Flat.flatBytesFrom := fun _ n _ i _ ↦ n - i
ram_measure LeanVM.Ram.Lang.Flat.flatLanesFrom := fun n _ i _ ↦ n - i
ram_measure LeanVM.Ram.Lang.Flat.flatForsFrom := fun n _ i _ ↦ n - i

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

/-- A cell's two lanes, from the number of its `128` bits. -/
theorem xl_eq (c : E) : B1.Sig.xl c = lanes2OfFin ⟨B1.Sig.cellNat c, B1.Sig.cellNat_lt c⟩ := by
  have h0 := Value.kToNat_lt (c.limb 0)
  have h1 := Value.kToNat_lt (c.limb 1)
  have hc : B1.Sig.cellNat c = LeanVM.Protocol.Verifier.kToNat (c.limb 0) +
      2 ^ 64 * LeanVM.Protocol.Verifier.kToNat (c.limb 1) := rfl
  ext
  · apply UInt64.toNat_inj.mp
    show LeanVM.Protocol.Verifier.kToNat (c.limb 0) = (B1.Sig.cellNat c).toUInt64.toNat
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', hc]
    omega
  · apply UInt64.toNat_inj.mp
    show LeanVM.Protocol.Verifier.kToNat (c.limb 1) = ((B1.Sig.cellNat c) / 2 ^ 64).toUInt64.toNat
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', hc]
    omega

ram_rewrite cellVal_eq
ram_rewrite cellPairVal_eq
ram_rewrite xl_eq

/-- A cell's `16` bytes, from the number of its `128` bits. -/
theorem sd_eq (c : E) : B1.Sig.sd c = bytesOfFin (n := 16) ⟨B1.Sig.cellNat c, B1.Sig.cellNat_lt c⟩ := by
  rw [B1.Sig.sd, cellVal_eq]; rfl

ram_rewrite sd_eq

end

end LeanVM.Ram.Decoder
