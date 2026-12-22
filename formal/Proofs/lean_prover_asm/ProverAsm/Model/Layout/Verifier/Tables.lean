module

public import ProverAsm.Model.Layout.Verifier.Form
public import ProverAsm.Model.Layout.Verifier.Words

/-!
# The instruction tables, as the verifier's Rust builds them

`verifier::layout::tables` (`crates/verifier/src/layout.rs`): each table's opcode, columns, padding
row and flushes, the flushes built by `flushes_arith`, `flushes_set`, `flushes_deref`,
`flushes_jump` and `flushes_keccak` with their helpers (`keccak_cell_lanes`, `value_column`,
`keccak_limb_terms`, `keccak_slot_limbs`, `placed_cells`, `keccak_place_limb`, `layout_limb`); and
the constants `TABLE_WIDTHS`, `GLOBAL_COLUMN_BASES`, `N_COLUMNS` and `TABLE_LOG_FLOORS`. A Rust
array is a list of its length, a `match` on ranges a chain of `if`s, a loop a fold.

The permutation `keccak_f` of the padding row is taken as the specification's `keccakF1600` (the
verifier's scalar Keccak-f is not modeled here). `Equiv.lean` proves the model the specification's
`tables`, `globalColumnBases` and `tableLogFloors`.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## Constants -/

def opXorRs : Nat := 0
def opMulRs : Nat := 1
def opSetRs : Nat := 2
def opDerefRs : Nat := 3
def opJumpRs : Nat := 4
def opKeccakRs : Nat := 5
def nTablesRs : Nat := 6

/-- `NUM_GLOBAL_COLUMNS`. -/
def numGlobalColumnsRs : Nat := 6

/-- `KECCAK_MIN_STEPS_LOG`. -/
def keccakMinStepsLogRs : Nat := 9

def arithColumnsRs : List String :=
  ["pc", "fp", "o_a", "o_b", "o_c", "va_0", "va_1", "va_2", "vb_0", "vb_1", "vb_2", "cnt_a",
    "cnt_b", "cnt_c", "cnt_bc"]

def setColumnsRs : List String := ["pc", "fp", "o", "k_0", "k_1", "k_2", "cnt", "cnt_bc"]

def derefColumnsRs : List String :=
  ["pc", "fp", "o1", "o2", "o3", "f_pc", "f_fp", "ptr", "v3_0", "v3_1", "v3_2", "cnt_ptr",
    "cnt_target", "cnt_local", "cnt_bc"]

def jumpColumnsRs : List String :=
  ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "cnt_c", "cnt_d", "cnt_f", "cnt_bc",
    "w", "b"]

/-- `KECCAK_READS`, `KECCAK_CAP_CELLS`, `KECCAK_STATE_CELLS`, `KECCAK_SLOT_CELLS`,
`KECCAK_READ_CELLS`. -/
def keccakReadsRs : Nat := 9
def keccakCapCellsRs : Nat := 4
def keccakStateCellsRs : Nat := keccakReadsRs + keccakCapCellsRs
def keccakSlotCellsRs : Nat := 4
def keccakReadCellsRs : Nat := keccakStateCellsRs + keccakSlotCellsRs

/-- `KECCAK_FLAG_IN_ODD`, `KECCAK_FLAG_OUT_ODD`, `KECCAK_FLAG_VAL`, `KECCAK_FLAG_STATE`,
`KECCAK_FLAG_TWO`, `KECCAK_FLAG_PLACE`. -/
def keccakFlagInOddRs : Nat := 0
def keccakFlagOutOddRs : Nat := 1
def keccakFlagValRs : Nat := 2
def keccakFlagStateRs : Nat := 3
def keccakFlagTwoRs : Nat := 4
def keccakFlagPlaceRs : Nat := 5

/-- `KECCAK_FILL_COL`, `KECCAK_FILL_B_COL`, `KECCAK_FILL_A_COL`, `KECCAK_PART_A_COL`. -/
def keccakFillColRs : Nat := colIndex keccakHeadRs "fill"
def keccakFillBColRs : Nat := colIndex keccakHeadRs "fill_b"
def keccakFillAColRs : Nat := colIndex keccakHeadRs "fill_a"
def keccakPartAColRs : Nat := colIndex keccakHeadRs "part_a"

/-- `KECCAK_IN`, `KECCAK_OUT`, `KECCAK_INW`, `KECCAK_CNT`, `KECCAK_COUNTS`, `KECCAK_CNT_BC`. -/
def keccakInRs : Nat := keccakHeadRs.length
def keccakOutRs : Nat := keccakInRs + stateLanesRs
def keccakInwRs : Nat := keccakOutRs + outputWordsCountRs
def keccakCntRs : Nat := keccakInwRs + inputWordsCountRs
def keccakCountsRs : Nat := keccakReadCellsRs + keccakStateCellsRs
def keccakCntBcRs : Nat := keccakCntRs + keccakCountsRs

/-- `cols`: `col_index` of each name. -/
def cols (columns names : List String) : List Nat := names.map (colIndex columns)

/-! ## The flushes -/

/-- `TOWER_LANES`. -/
def towerLanesRs : List (List (Nat × Nat)) :=
  [[(0, 0), (1, 2), (2, 1)], [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)],
    [(0, 2), (1, 1), (2, 0), (2, 2)]]

def flushesArithRs (opcode : Nat) (multiply : Bool) : FlushesRs :=
  let c := colIndex arithColumnsRs
  let va := cols arithColumnsRs ["va_0", "va_1", "va_2"]
  let vb := cols arithColumnsRs ["vb_0", "vb_1", "vb_2"]
  let f : FlushesRs := {}
  let f := f.stateStep (c "pc") (c "fp")
  let operands := [col (c "o_a") 0, col (c "o_b") 0, col (c "o_c") 0, constant 0, constant 0]
  let f := f.bytecode (c "pc") (c "cnt_bc") opcode operands
  let f := f.memoryCols (prod (c "fp") (c "o_a") 0) (c "cnt_a") va
  let f := f.memoryCols (prod (c "fp") (c "o_b") 0) (c "cnt_b") vb
  let result : Vector FormRs 3 :=
    if multiply then
      Vector.ofFn fun i : Fin 3 ↦ FormRs.sum (((towerLanesRs.getD i.val []).map fun (j, k) ↦
        prod (va.getD j 0) (vb.getD k 0) 0))
    else Vector.ofFn fun i : Fin 3 ↦ (col (va.getD i.val 0) 0).add (col (vb.getD i.val 0) 0)
  f.memory (prod (c "fp") (c "o_c") 0) (c "cnt_c") result

def flushesSetRs : FlushesRs :=
  let c := colIndex setColumnsRs
  let k := cols setColumnsRs ["k_0", "k_1", "k_2"]
  let f : FlushesRs := {}
  let f := f.stateStep (c "pc") (c "fp")
  let operands :=
    [col (c "o") 0, col (k.getD 0 0) 0, col (k.getD 1 0) 0, col (k.getD 2 0) 0, constant 0]
  let f := f.bytecode (c "pc") (c "cnt_bc") opSetRs operands
  f.memoryCols (prod (c "fp") (c "o") 0) (c "cnt") k

def flushesDerefRs : FlushesRs :=
  let c := colIndex derefColumnsRs
  let pc := c "pc"
  let fp := c "fp"
  let fPc := c "f_pc"
  let fFp := c "f_fp"
  let v3 := cols derefColumnsRs ["v3_0", "v3_1", "v3_2"]
  let gated := fun lane ↦ [col lane 0, prod fPc lane 0, prod fFp lane 0]
  let store : Vector FormRs 3 :=
    #v[FormRs.sum (gated (v3.getD 0 0) ++ [prod fPc pc 2, prod fFp fp 0]),
      FormRs.sum (gated (v3.getD 1 0)), FormRs.sum (gated (v3.getD 2 0))]
  let f : FlushesRs := {}
  let f := f.stateStep pc fp
  let operands := [col (c "o1") 0, col (c "o2") 0, col (c "o3") 0, col fPc 0, col fFp 0]
  let f := f.bytecode pc (c "cnt_bc") opDerefRs operands
  let f := f.memoryCols (prod fp (c "o1") 0) (c "cnt_ptr") [c "ptr"]
  let f := f.memory (prod (c "ptr") (c "o2") 0) (c "cnt_target") store
  f.memoryCols (prod fp (c "o3") 0) (c "cnt_local") v3

def flushesJumpRs : FlushesRs :=
  let c := colIndex jumpColumnsRs
  let pc := c "pc"
  let fp := c "fp"
  let cond := c "v_cond"
  let dest := c "v_pc"
  let frame := c "v_fp"
  let b := c "b"
  let f : FlushesRs := {}
  let f := f.stateDerived pc fp
    (((prod b dest 0).add (prod b pc 1)).add (col pc 1))
    (((prod b frame 0).add (prod b fp 0)).add (col fp 0))
  let operands := [col (c "o_c") 0, col (c "o_d") 0, col (c "o_f") 0, constant 0, constant 0]
  let f := f.bytecode pc (c "cnt_bc") opJumpRs operands
  let f := f.memoryCols (prod fp (c "o_c") 0) (c "cnt_c") [cond]
  let f := f.memoryCols (prod fp (c "o_d") 0) (c "cnt_d") [dest]
  let f := f.memoryCols (prod fp (c "o_f") 0) (c "cnt_f") [frame]
  f.constraints [(col b 0).add (prod cond (c "w") 0), (prod cond b 0).add (col cond 0)]

/-- `keccak_cell_lanes`: the `match (odd, cell)` for each of the thirteen cells. -/
def keccakCellLanesRs (odd : Bool) : List (Option Nat × Option Nat) :=
  (List.range keccakStateCellsRs).map fun cell ↦
    if !odd && cell < 8 then (some (2 * cell), some (2 * cell + 1))
    else if !odd && cell = 8 then (some 16, none)
    else if cell = 0 then (none, some 0)
    else (some (2 * cell - 1), some (2 * cell))

def valueColumnRs (fromByte toByte atByte : Nat) : Option Nat :=
  if fromByte ≥ toByte then none
  else if fromByte % 8 = 0 ∧ toByte = fromByte + 8 ∧ atByte = 0 then some (keccakInRs + fromByte / 8)
  else some (keccakInwRs + valueWordRs fromByte toByte atByte)

def keccakLimbTermsRs (cell : Nat) (high : Bool) : Option Nat :=
  let (lo, hi) := (keccakCellLanesRs false).getD cell (none, none)
  match if high then hi else lo with
  | none => none
  | some lane =>
    let start := valueAtRs.getD 0 0
    let stop := valueAtRs.getD 1 0 + valueBytesRs
    let fromByte := if 8 * lane > start then 8 * lane else start
    let toByte := if 8 * lane + 8 < stop then 8 * lane + 8 else stop
    valueColumnRs fromByte toByte (fromByte % 8)

def keccakSlotLimbsRs (k : Nat) : List (Option Nat) :=
  let at_ := valueAtRs.getD (k / 2) 0 + 16 * (k % 2)
  let stop := valueAtRs.getD (k / 2) 0 + valueBytesRs
  (List.range 2).map fun j ↦
    let fromByte := at_ + 8 * j
    valueColumnRs fromByte (if fromByte + 8 < stop then fromByte + 8 else stop) 0

/-- `placed_cells`: `(o + VALUE_BYTES).div_ceil(16)`. -/
def placedCellsRs (o : Nat) : Nat := (o + valueBytesRs + 15) / 16

def keccakPlaceLimbRs (c k : Nat) : List Nat :=
  let o := 2 * c
  let fromByte := 8 * k
  let toByte := 8 * k + 8
  let lo := fun (part bytes : Nat) ↦
    if bytes > 0 then some (keccakInwRs + iwPartLoRs + 3 * part + bytes / 2 - 1) else none
  let terms : List (Option Nat) :=
    if toByte ≤ o then [some keccakFillBColRs, none, none, none]
    else if fromByte ≥ o + valueBytesRs then [some keccakFillAColRs, none, none, none]
    else
      let below := o - fromByte
      let past := toByte - (o + valueBytesRs)
      [some (keccakOutRs + windowWordRs ((fromByte : Int) - (o : Int))), lo 0 below,
        if past > 0 then some keccakPartAColRs else none,
        (lo 1 (8 - past)).filter fun _ ↦ past > 0]
  terms.filterMap id

def layoutLimbRs (even odd : Option Nat) (flag : Nat) (missing : Option Nat) : FormRs :=
  let a := even.or missing
  let b := odd.or missing
  if a = b then
    match a with
    | none => constant 0
    | some a => col a 0
  else
    FormRs.sum ([a.map (col · 0), a.map (prod flag · 0), b.map (prod flag · 0)].filterMap id)

/-- `flushes_keccak`'s closure `limb(e, o, high)` for message cell `cell`: the limb's lanes `e` and `o` (even and odd
layout) as input columns in the layout `inOdd` names, a missing one `fill`, plus `keccak_limb_terms` under `val`. -/
def keccakLimbRs (cell inOdd val fill : Nat) (e o : Option Nat) (high : Bool) : FormRs :=
  let lane := fun l : Option Nat ↦ l.map (keccakInRs + ·)
  let terms := (keccakLimbTermsRs cell high).map (prod val · 0)
  (layoutLimbRs (lane e) (lane o) inOdd (some fill)).add (FormRs.sum terms.toList)

/-- `flushes_keccak`'s closure `placed(base, k)`: under each placed write `place[c]` whose cells reach limb `k`, the
output word `out(k)` and `keccak_place_limb`'s terms added to `base`. -/
def keccakPlacedRs (place : List Nat) (base : FormRs) (k : Nat) : FormRs :=
  ((place.zipIdx.filter fun (_, c) ↦ k < 2 * placedCellsRs (2 * c))).foldl (fun form (fl, c) ↦
    let form := form.add (prod fl (keccakOutRs + k) 0)
    form.add (FormRs.sum ((keccakPlaceLimbRs c k).map (prod fl · 0)))) base

theorem layoutLimbRs_sorted (even odd : Option Nat) (flag : Nat) (missing : Option Nat) :
    (layoutLimbRs even odd flag missing).Sorted := by
  unfold layoutLimbRs
  dsimp only
  split
  · split
    · exact constant_sorted _
    · exact col_sorted _ _
  · exact FormRs.sum_sorted _

theorem keccakLimbRs_sorted (cell inOdd val fill : Nat) (e o : Option Nat) (high : Bool) :
    (keccakLimbRs cell inOdd val fill e o high).Sorted :=
  FormRs.add_sorted (layoutLimbRs_sorted _ _ _ _) _

theorem keccakPlacedRs_sorted (place : List Nat) {base : FormRs} (hb : base.Sorted) (k : Nat) :
    (keccakPlacedRs place base k).Sorted := by
  unfold keccakPlacedRs
  generalize (place.zipIdx.filter fun (_, c) ↦ k < 2 * placedCellsRs (2 * c)) = l
  induction l generalizing base with
  | nil => exact hb
  | cons x rest ih => exact ih (FormRs.add_sorted (FormRs.add_sorted hb _) _)

def flushesKeccakRs : FlushesRs :=
  let c := colIndex keccakHeadRs
  let pc := c "pc"
  let fp := c "fp"
  let flagWord := c "F"
  let fill := c "fill"
  let oM := cols keccakHeadRs ["o_m0", "o_m1", "o_m2", "o_m3"]
  let oTail := c "o_tail"
  let oB8 := c "o_b8"
  let oCap := c "o_cap"
  let oOut := c "o_out"
  let oX := cols keccakHeadRs ["o_x0", "o_x1"]
  let flag := fun k ↦ keccakInwRs + k
  let inOdd := flag keccakFlagInOddRs
  let outOdd := flag keccakFlagOutOddRs
  let val := flag keccakFlagValRs
  let state := flag keccakFlagStateRs
  let place := (List.range 8).map fun c ↦ flag (keccakFlagPlaceRs + c)
  let out := fun w ↦ keccakOutRs + w
  let f : FlushesRs := {}
  let f := f.stateStep pc fp
  let offsets := (oM ++ [oTail, oB8, oCap, oOut] ++ oX).map (col · 0)
  let f := f.bytecode pc keccakCntBcRs opKeccakRs (offsets ++ [col flagWord 0])
  let address := fun cell : Nat ↦
    if cell < 4 then prod fp (oM.getD cell 0) 0
    else if cell < 8 then prod fp oTail (cell - 4)
    else if cell = 8 then prod fp oB8 0
    else prod fp oCap (cell - keccakReadsRs)
  let even := keccakCellLanesRs false
  let odd := keccakCellLanesRs true
  let f := (List.range keccakStateCellsRs).foldl (fun f cell ↦
    let limb := keccakLimbRs cell inOdd val fill
    let (e, o) := (even.getD cell (none, none), odd.getD cell (none, none))
    f.memory (address cell) (keccakCntRs + cell)
      #v[limb e.1 o.1 false, limb e.2 o.2 true, constant 0]) f
  let f := (List.range keccakSlotCellsRs).foldl (fun f k ↦
    let limbs := (keccakSlotLimbsRs k).map fun
      | some c => prod val c 0
      | none => constant 0
    let address := prod fp (oX.getD (k / 2) 0) (k % 2)
    f.memory address (keccakCntRs + keccakStateCellsRs + k)
      #v[limbs.getD 0 default, limbs.getD 1 default, constant 0]) f
  let placed := keccakPlacedRs place
  let three := state ::
    ((List.range 8).filter fun c ↦ placedCellsRs (2 * c) = 3).map fun c ↦ place.getD c 0
  let base := keccakCntRs + keccakReadCellsRs
  (List.range keccakStateCellsRs).foldl (fun f cell ↦
    let lane := fun l : Option Nat ↦ l.map out
    let (e, o) := (even.getD cell (none, none), odd.getD cell (none, none))
    let lo := layoutLimbRs (lane e.1) (lane o.1) outOdd none
    let hi := layoutLimbRs (lane e.2) (lane o.2) outOdd none
    let address := prod fp oOut cell
    let lo := placed lo (2 * cell)
    let hi := placed hi (2 * cell + 1)
    if cell < 2 then f.memory address (base + cell) #v[lo, hi, constant 0]
    else if cell = 2 then f.memoryIfAny three address (base + cell) #v[lo, hi, constant 0]
    else f.memoryIfAny [state] address (base + cell) #v[lo, hi, constant 0]) f

/-! ## The tables -/

/-- `layout::Table`. -/
structure TableRs where
  opcode : Nat
  columns : List String
  padding : List E
  flushes : FlushesRs
  deriving Inhabited, DecidableEq

def TableRs.width (t : TableRs) : Nat := t.columns.length

/-- The decimal digits of `n`, most significant first, `fuel` bounding the recursion (`n + 1`
suffices). -/
def decimalDigits : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    if n < 10 then [Char.ofNat (48 + n)] else decimalDigits fuel (n / 10) ++ [Char.ofNat (48 + n % 10)]

/-- `usize`'s `Display`, which `format!` calls: its decimal digits. -/
def displayUsize (n : Nat) : String := String.ofList (decimalDigits (n + 1) n)

/-- `keccak_columns`: the head, `in_l`, `out_w`, `inw_v`, `cnt_c`, `cnt_bc`. -/
def keccakColumnsRs : List String :=
  let lanes := fun pre : String ↦
    (List.range stateLanesRs).map fun lane ↦ pre ++ "_" ++ displayUsize lane
  keccakHeadRs ++ lanes "in" ++
    (List.range outputWordsCountRs).map (fun w ↦ "out_" ++ displayUsize w) ++
    (List.range inputWordsCountRs).map (fun v ↦ "inw_" ++ displayUsize v) ++
    (List.range keccakCountsRs).map (fun cell ↦ "cnt_" ++ displayUsize cell) ++ ["cnt_bc"]

/-- The padding row of a table with these columns: `vec![E::ZERO; columns.len()]`, then for
`KECCAK` the output words of the zero state permuted written over `padding[KECCAK_OUT..KECCAK_INW]`,
each `E::new(word, 0, 0)`. -/
def keccakPaddingRs : List E :=
  let output := outputWordsRs (keccakF1600 (Vector.replicate 25 0))
  output.zipIdx.foldl (fun padding (word, i) ↦ padding.set (keccakOutRs + i) (eNew word 0 0))
    (List.replicate keccakColumnsRs.length 0)

/-- `layout::tables`. -/
def tablesRs : List TableRs :=
  let table := fun (opcode : Nat) (columns : List String) (flushes : FlushesRs) ↦
    ({ opcode, padding := List.replicate columns.length 0, columns, flushes } : TableRs)
  let keccak := { table opKeccakRs keccakColumnsRs flushesKeccakRs with padding := keccakPaddingRs }
  [table opXorRs arithColumnsRs (flushesArithRs opXorRs false),
    table opMulRs arithColumnsRs (flushesArithRs opMulRs true),
    table opSetRs setColumnsRs flushesSetRs,
    table opDerefRs derefColumnsRs flushesDerefRs,
    table opJumpRs jumpColumnsRs flushesJumpRs,
    keccak]

/-- `TABLE_WIDTHS`. -/
def tableWidthsRs : List Nat :=
  [arithColumnsRs.length, arithColumnsRs.length, setColumnsRs.length, derefColumnsRs.length,
    jumpColumnsRs.length, keccakCntBcRs + 1]

/-- `GLOBAL_COLUMN_BASES`: the loop from `NUM_GLOBAL_COLUMNS`, each base the previous plus its
table's width. -/
def globalColumnBasesRs : List Nat :=
  ((List.range (nTablesRs - 1)).foldl (fun (bases : List Nat) t ↦
    bases ++ [bases.getD t 0 + tableWidthsRs.getD t 0]) [numGlobalColumnsRs])

/-- `N_COLUMNS`. -/
def nColumnsRs : Nat :=
  globalColumnBasesRs.getD (nTablesRs - 1) 0 + tableWidthsRs.getD (nTablesRs - 1) 0

/-- `TABLE_LOG_FLOORS`. -/
def tableLogFloorsRs : List Nat := [0, 0, 0, 0, 0, keccakMinStepsLogRs]

/-- The specification's table as the Rust holds it: its padding row (`Table.padding`), each form's
terms sorted. -/
def TableRs.ofTable (t : Table) : TableRs :=
  ⟨t.opcode, t.columns, t.padding, FlushesRs.ofFlushes t.flushes⟩

end ProverAsm.Model.Layout.Verifier

end
