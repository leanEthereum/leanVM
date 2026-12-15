import NativeVm.Model.Layout
import Spec.Verifier.Keccak
import Spec.Verifier.Lib

/-!
Writes `src/data.rs`: the model's fixed data (`NativeVm.Model`'s `tablesW` with its bus tuples,
`keccakSlotTable`, `keccakVirtualTable`, `globalColumnBasesW`, the Keccak word windows and constants,
and `Whir.queryTable`), evaluated here so the Rust holds their values term for term, in order.

From `formal/Proofs/lean_vm_asm`: `lake env lean --run gen/Data.lean ../../Bridge/rustc_vm/vm/src/data.rs`.
-/

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

/-- Two windows per word, with a zero-length window in each unused entry. -/
def windows (count : Nat) (wordWindows : Nat → List Window) : IO String := do
  let mut rows := #[]
  for i in [:count] do
    let runs := wordWindows i
    if 2 < runs.length then throw (IO.userError s!"more than two windows at word {i}")
    let fields := runs.map fun w ↦ s!"({w.slot}, {w.fromBit}, {w.len}, {w.toBit})"
    let fields := fields ++ List.replicate (2 - fields.length) "(0, 0, 0, 0)"
    rows := rows.push ("[" ++ ", ".intercalate fields ++ "]")
  return ",\n    ".intercalate rows.toList

def hex (w : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "0x" ++ String.ofList (List.replicate (16 - s.length) '0') ++ s

def ew (x : EW) : String := s!"EW::new({hex x.c0}, {hex x.c1}, {hex x.c2})"

def list (xs : List String) : String := ",\n    ".intercalate xs

/-- Every tuple of a table, side `0` (push), `1` (pull), `2` (count), in the model's order. -/
def tuplesOf (t : TableW) : Nat → Array (Array FormW)
  | 0 => t.push
  | 1 => t.pull
  | _ => t.countColumns.map fun l ↦ #[FormW.ofForm (Form.col l)]

/-- The monomials of a tuple, added to those already seen on this table and side. -/
def addMonomials (seen : Array (Array Nat)) (tuple : Array FormW) : Array (Array Nat) :=
  tuple.foldl (fun seen form ↦ form.foldl (fun seen term ↦
    if seen.contains term.cols then seen else seen.push term.cols) seen) seen

/-- Layout indices and bounds used by the native verifier. -/
def layoutConstants : List (String × Nat) :=
  let jump := columnIndexByName jumpColumns
  [("BUS_BITS", busBits), ("OP_JUMP", opJump), ("OP_KECCAK", opKeccak),
    ("GLOBAL_COLUMN_COUNT", globalColumnCount),
    ("MEMORY_0", memory0), ("MEMORY_1", memory1), ("MEMORY_2", memory2),
    ("MEMORY_FINAL_COUNTERS", memoryFinalCounters),
    ("BYTECODE_FINAL_COUNTERS", bytecodeFinalCounters),
    ("QKECCAK", qkeccak), ("QKECCAK_SLOT_BITS", qkeccakSlotBits),
    ("JUMP_CONDITION", jump "v_cond"), ("JUMP_INVERSE", jump "w"), ("JUMP_FLAG", jump "b"),
    ("MIN_STACKED_LOG", Whir.minLogStack), ("MAX_STACKED_LOG", Whir.maxLogStack),
    ("MAX_TABLE_LOG", maxTableLog), ("MAX_LOG_BYTECODE", maxLogBytecode),
    ("MIN_LOG_MEMORY", minLogMem), ("MAX_LOG_MEMORY", maxLogMem),
    ("MIN_LOG_INV_RATE", minLogInvRate), ("MAX_LOG_INV_RATE", maxLogInvRate)]

/-- WHIR parameters used by the native verifier, apart from the query table and its bounds. -/
def whirConstants : List (String × Nat) :=
  [("INITIAL_FOLD", Whir.initialFold), ("SUBSEQUENT_FOLD", Whir.subsequentFold),
    ("INITIAL_REDUCTION", Whir.initialReduction), ("SUBSEQUENT_REDUCTION", Whir.subsequentReduction),
    ("RESIDUAL_MAX_LOG", Whir.residualMaxLog), ("MAX_STACKED_CLAIMS", maxStackedClaims)]

def main (args : List String) : IO Unit := do
  let path := args.headD "data.rs"
  let mut terms : Array String := #[]
  let mut forms : Array String := #[]
  let mut tuples : Array String := #[]
  let mut blocks : Array (Array String) := #[#[], #[], #[]]
  let mut formCap := 0
  for t in tablesW do
    for side in [0, 1, 2] do
      let mut sideMonomials : Array (Array Nat) := #[#[]]
      for tuple in tuplesOf t side do
        if 2 ^ busBits < tuple.size then throw (IO.userError "a tuple wider than the bus")
        sideMonomials := addMonomials sideMonomials tuple
        blocks := blocks.modify side (·.push s!"Block \{ owner: {t.opcode}, tuple: {tuples.size} }")
        let formFirst := forms.size
        for f in tuple do
          let termFirst := terms.size
          for term in f do
            let c0 := term.cols.getD 0 0
            let c1 := term.cols.getD 1 0
            if 2 < term.cols.size then throw (IO.userError "a monomial of degree above 2")
            if t.width ≤ c0 || t.width ≤ c1 || 65535 < c0 || 65535 < c1 then
              throw (IO.userError s!"invalid column index in table {t.opcode}")
            terms := terms.push
              s!"TermW \{ degree: {term.cols.size}, cols: [{c0}, {c1}], coeff: {ew term.coeff} }"
          forms := forms.push s!"Span \{ start: {termFirst}, len: {f.size} }"
        tuples := tuples.push s!"Span \{ start: {formFirst}, len: {tuple.size} }"
      formCap := max formCap sideMonomials.size
  let mut padding : Array String := #[]
  let mut tables : Array String := #[]
  for t in tablesW do
    let pFirst := padding.size
    padding := padding ++ t.padding.map ew
    tables := tables.push (s!"TableW \{ opcode: {t.opcode}, width: {t.width}, " ++
      s!"n_constraints: {t.nConstraints}, padding: Span \{ start: {pFirst}, len: {t.padding.size} } }")
  let slot := keccakSlotTable.toList.map fun o ↦ match o with
    | some s => toString s
    | none => "NO_SLOT"
  let virtual := keccakVirtualTable.toList.map fun b ↦ if b then "true" else "false"
  let stacked := (keccakSlotTable.zip keccakVirtualTable).filter
    fun (slot, virtual) ↦ slot.isNone && !virtual
  let tableClaims := (keccakVirtualTable.extract globalColumnCount columnCount).filter (· == false)
  let outputWindows ← windows keccakOutputWords outputWordWindows
  let inputWindows ← windows keccakInputWords inputWordWindows
  let nRates := maxLogInvRate - minLogInvRate + 1
  let nStackLogs := Whir.maxLogStack - Whir.minLogStack + 1
  unless Whir.queryTable.length == nRates && Whir.queryTable.all (·.length == nStackLogs) do
    throw (IO.userError "the WHIR query table does not cover the admissible rate and stack bounds")
  let levelCap := Whir.queryTable.flatten.foldl (fun n counts ↦ max n counts.length) 0
  let queryCap := Whir.queryTable.flatten.flatten.foldl max 0
  let queries := Whir.queryTable.map fun row ↦
    "[" ++ list (row.map fun counts ↦
      "[" ++ list ((counts ++ List.replicate (levelCap - counts.length) 0).map toString) ++ "]") ++ "]"
  let qlens := Whir.queryTable.map fun row ↦
    "[" ++ list (row.map fun counts ↦ toString counts.length) ++ "]"
  let out := String.intercalate "\n" [
    "//! Generated by `gen/Data.lean` from the model (`NativeVm.Model`): do not edit.",
    "",
    "use crate::field::EW;",
    "use crate::layout::{Block, Span, TableW, TermW, NO_SLOT};",
    "",
    s!"/// The terms of every form of `tablesW`, form by form.",
    s!"pub const TERMS: [TermW; {terms.size}] = [{list terms.toList}];",
    s!"/// Each form's terms in `TERMS`.",
    s!"pub const FORMS: [Span; {forms.size}] = [{list forms.toList}];",
    s!"/// Each bus tuple's forms in `FORMS`: every table's pushes, pulls, then count columns (`busBlocks`).",
    s!"pub const TUPLES: [Span; {tuples.size}] = [{list tuples.toList}];",
    s!"/// The push side's blocks (`busBlocks`), in order.",
    s!"pub const PUSH_BLOCKS: [Block; {(blocks.getD 0 #[]).size}] = [{list (blocks.getD 0 #[]).toList}];",
    s!"/// The pull side's blocks.",
    s!"pub const PULL_BLOCKS: [Block; {(blocks.getD 1 #[]).size}] = [{list (blocks.getD 1 #[]).toList}];",
    s!"/// The count side's blocks.",
    s!"pub const COUNT_BLOCKS: [Block; {(blocks.getD 2 #[]).size}] = [{list (blocks.getD 2 #[]).toList}];",
    s!"/// Every table's padding row, table by table.",
    s!"pub const PADDING: [EW; {padding.size}] = [{list padding.toList}];",
    s!"/// `tablesW`.",
    s!"pub const TABLES: [TableW; {tables.size}] = [{list tables.toList}];",
    s!"/// `keccakSlotTable`.",
    s!"pub const KECCAK_SLOT: [u8; {slot.length}] = [{list slot}];",
    s!"/// `keccakVirtualTable`.",
    s!"pub const KECCAK_VIRTUAL: [bool; {virtual.length}] = [{list virtual}];",
    s!"/// `globalColumnBasesW`.",
    s!"pub const GLOBAL_COLUMN_BASES: [usize; {globalColumnBasesW.size}] = [{list (globalColumnBasesW.toList.map toString)}];",
    s!"pub const TABLE_LOG_FLOORS: [usize; {tableLogFloors.length}] = [{list (tableLogFloors.map toString)}];",
    String.intercalate "\n" (layoutConstants.map fun (name, value) ↦
      s!"pub const {name}: usize = {value};"),
    s!"/// The largest union of monomials on any table and bus side, including the constant.",
    s!"pub const FORM_CAP: usize = {formCap};",
    s!"/// The widest table.",
    s!"pub const WIDTH_CAP: usize = {tablesW.foldl (fun n t ↦ max n t.width) 0};",
    s!"/// Columns stacked as their own blocks, excluding virtual columns and `QKECCAK` slots.",
    s!"pub const STACKED_COLUMN_COUNT: usize = {stacked.size};",
    s!"/// Table columns whose claims go to the stack.",
    s!"pub const TABLE_CLAIM_COUNT: usize = {tableClaims.size};",
    s!"/// `outputWordWindows`, each entry padded to two windows.",
    s!"pub const KECCAK_OUTPUT_WINDOWS: [[(usize, usize, usize, usize); 2]; {keccakOutputWords}] = [{outputWindows}];",
    s!"/// `inputWordWindows`, each entry padded to two windows.",
    s!"pub const KECCAK_INPUT_WINDOWS: [[(usize, usize, usize, usize); 2]; {keccakInputWords}] = [{inputWindows}];",
    s!"pub const KECCAK_OUT: usize = {keccakOut};",
    s!"pub const KECCAK_INW: usize = {keccakInw};",
    s!"pub const KECCAK_WORD_BITS: usize = {keccakWordBits};",
    s!"pub const KECCAK_INPUT_BASE: usize = {keccakInputBase};",
    s!"/// `rmfeEmbed`, as words.",
    s!"pub const RMFE_EMBED: [u64; {rmfeEmbed.length}] = [{list (rmfeEmbed.map (hex ∘ Nat.toUInt64))}];",
    s!"/// `rmfeProject`, as words.",
    s!"pub const RMFE_PROJECT: [u64; {rmfeProject.length}] = [{list (rmfeProject.map (hex ∘ Nat.toUInt64))}];",
    s!"/// `keccakRC`.",
    s!"pub const KECCAK_RC: [u64; {keccakRC.length}] = [{list (keccakRC.map hex)}];",
    s!"/// `keccakRho`.",
    s!"pub const KECCAK_RHO: [u32; {keccakRho.length}] = [{list (keccakRho.map toString)}];",
    String.intercalate "\n" (whirConstants.map fun (name, value) ↦
      s!"pub const {name}: usize = {value};"),
    s!"pub const QUERY_GRINDING_BITS: u32 = {Whir.queryGrindingBits};",
    s!"pub const LEVEL_CAP: usize = {levelCap};",
    s!"pub const QUERY_CAP: usize = {queryCap};",
    s!"/// `Whir.queryTable`, each entry padded with zeros to {levelCap} levels.",
    s!"pub const QUERY_TABLE: [[[u64; {levelCap}]; {nStackLogs}]; {nRates}] = [{list queries}];",
    s!"/// The levels of each entry of `Whir.queryTable`.",
    s!"pub const QUERY_LEVELS: [[usize; {nStackLogs}]; {nRates}] = [{list qlens}];",
    ""]
  IO.FS.writeFile path out
