module

public import X86.Pilot.ColKappa
public import X86.Pilot.MsoDefs
public import X86.Pilot.CoordModel
public import X86.Model.Keccak

/-!
# `cpu::layout::layout_of`: the model

`layout_of(log_bytecode, log_mem, rows)` (`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`) as the Rust computes
it, over machine words (`usize` and `F64` are `BitVec 64`, a `release` build's arithmetic wraps):

- `taus` (`table_logs`): `max(log2_ceil(rows[t]), TABLE_LOG_FLOORS[t])`;
- the bus blocks: `boundary_blocks(false)` then each table's push flushes (`push`), `boundary_blocks(true)` then each
  table's pulled flushes (`pull`), each table's read-count columns (`count`); a table block is `kappa = tau`, `rows`,
  `coords` the flush's `C`s at the table's base, `padding` their `coord_at` on the table's padding row, `owner: t`;
- `col_kappas` over `col_kappa_sources` (`ColKappa.colKappaSources`), then `witness::placements_of`: the committed
  kappas, `placed = Σ 1 << k`, `stack_offsets` (`Mso.stackOffsets`), each column's `Placement`, the `StackShape`.

The static flushes (`tables::XOR`, ..., `KECCAK_FLUSHES`) enter as data (`FlushM`, decoded from memory by the
contract), `g_pow`'s values as a function `g`.
-/

namespace X86.Pilot.LayoutOf

open X86.Pilot.CoordModel X86.Model.Keccak

@[expose] public section

/-- `N_TABLES`. -/
def nTables : Nat := 6
/-- `TABLE_LOG_FLOORS` (`KECCAK_MIN_STEPS_LOG` = 9 for `KECCAK`). -/
def floors : List Nat := [0, 0, 0, 0, 0, 9]
/-- `count_columns()`' ranges, local columns: their starts and ends (the binary's two switch tables). -/
def ccStart : List Nat := [9, 9, 5, 10, 8, 65]
def ccEnd : List Nat := [13, 13, 7, 14, 12, 92]
/-- How many flushes each table declares (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK_FLUSHES`). -/
def flN : List Nat := [5, 5, 3, 5, 5, 28]
/-- `GLOBAL_COLUMN_BASES`, `TABLE_WIDTHS`. -/
def bases : List Nat := ColKappa.globalColumnBases
def widths : List Nat := ColKappa.tableWidths
/-- `N_COLUMNS`. -/
def nCols : Nat := ColKappa.nColumns
/-- `pcs::MIN_STACKED_LOG`, `pcs::LOG_BATCH`. -/
def minStackedLog : Nat := 16
def logBatch : Nat := 6

/-! ## `table_logs` -/

/-- `log2_ceil_usize(n)`: the least `l` with `n ≤ 2 ^ l`. -/
def log2CeilN (n : Nat) : Nat := if n < 2 then 0 else (n - 1).log2 + 1

/-- `taus[t]`. -/
def tau (rows : Nat → Nat) (t : Nat) : Nat := max (log2CeilN (rows t)) (floors.getD t 0)

/-! ## `col_kappas` and `placements_of` -/

/-- `values[source]`: 0, `log_mem`, `taus[source - 2]`. -/
def srcVal (lm : BitVec 64) (taus : Nat → Nat) (s : Nat) : BitVec 64 :=
  if s = 0 then 0 else if s = 1 then lm else BitVec.ofNat 64 (taus (s - 2))

/-- `col_kappas(log_mem, log_bytecode, taus)`: `values[source] + adj` (wrapping) per committed column. -/
def kappas (lb lm : BitVec 64) (taus : Nat → Nat) : List (Option (BitVec 64)) :=
  ColKappa.colKappaSources.map fun e => e.map fun sa => srcVal lm taus sa.1 + ColKappa.adjV lb sa.2

/-- `committed`: the `Some` kappas in column order. -/
def committed (ks : List (Option (BitVec 64))) : List (BitVec 64) := ks.filterMap id

/-- `placed = Σ 1 << k` (the shift mod 64, the sum wrapping). -/
def placed (cs : List (BitVec 64)) : BitVec 64 := cs.foldl (fun a k => a + Mso.pow2 k) 0

/-- `stack_offsets(&committed)`. -/
def offsets (cs : List (BitVec 64)) : Mso.OSt := Mso.stackOffsets (fun j => cs.getD j 0) cs.length

/-- The placements from the `i`-th committed column on: `Some k` is `(n_vars: k, offset: offs i)`, `None` is
`Placement::VIRTUAL` (`n_vars: usize::MAX, offset: 0`). -/
def placeFrom (offs : Nat → BitVec 64) : List (Option (BitVec 64)) → Nat → List (BitVec 64 × BitVec 64)
  | [], _ => []
  | some k :: ks, i => (k, offs i) :: placeFrom offs ks (i + 1)
  | none :: ks, i => (BitVec.allOnes 64, 0) :: placeFrom offs ks i

/-- `placements_of(kappas).0`. -/
def placements (ks : List (Option (BitVec 64))) : List (BitVec 64 × BitVec 64) :=
  placeFrom (offsets (committed ks)).offs ks 0

/-- `mu = max(placed_log, MIN_STACKED_LOG)`, `placed_log = log2_ceil(total)` as `stack_offsets` returns it. -/
def mu (ks : List (Option (BitVec 64))) : Nat :=
  max (Mso.log2Ceil (offsets (committed ks)).tot).toNat minStackedLog

/-- `n_lanes = placed.div_ceil(1 << (mu - LOG_BATCH)).max(1)`. -/
def nLanes (ks : List (Option (BitVec 64))) : Nat :=
  max (((placed (committed ks)).toNat + 2 ^ (mu ks - logBatch) - 1) / 2 ^ (mu ks - logBatch)) 1

/-! ## The bus blocks -/

/-- `leaf::Block`: `owner` `None` for a boundary block. -/
structure BlockM where
  kappa : BitVec 64
  rows : BitVec 64
  coords : List Coord
  padding : List (BitVec 64)
  owner : Option (BitVec 64)

/-- `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE` (`ONE`, `GEN`, `GEN^2`'s low limbs), `MEMORY_0`, `MEMORY_1`,
`MEMORY_FINAL_COUNTERS`, `BYTECODE_FINAL_COUNTERS`, `BUS_BITS`' tuple width. -/
def sepState : BitVec 64 := 1
def sepMem : BitVec 64 := 2
def sepBytecode : BitVec 64 := 4
def busWidth : Nat := 16

/-- `Block::full(kappa, coords)`: every row (`1 << kappa`, the shift mod 64), no padding, no owner. -/
def full (kappa : BitVec 64) (coords : List Coord) : BlockM := ⟨kappa, Mso.pow2 kappa, coords, [], none⟩

/-- `boundary_blocks(pull, log_bytecode, log_mem)`, `fpc` the final pc `g_pow((1 << log_bytecode) - 1)`. -/
def boundary (pull : Bool) (lb lm fpc : BitVec 64) : List BlockM :=
  let state := if pull then Coord.const fpc else .const 1
  let memCount := if pull then Coord.col 2 else .const 1
  let codeCount := if pull then Coord.col 3 else .const 1
  [full 0 [.const sepState, state, .const 1],
    full lm [.const sepMem, .index, memCount, .col 0, .col 1],
    full lb ([.const sepBytecode, .index, codeCount] ++ (List.range (busWidth - 3)).map fun i =>
      Coord.pub (BitVec.ofNat 64 (i + 3)))]

/-- A static flush (`tables::Flush`): `push`'s 16 `C`s, `len`, `pull`'s two `(at, c)`. -/
structure FlushM where
  push : List C
  len : Nat
  pull : List (Nat × C)

/-- `pulled`: `push` with `pulled[at] = c` for each pull entry, in order. -/
def FlushM.pulled (f : FlushM) : List C := f.pull.foldl (fun p ac => p.set ac.1 ac.2) f.push

/-- The table's padding row (`Table::padding`): Keccak-f[1600] of the zero state's lanes from column 40 for
`KECCAK`, else zero. -/
def rowT (t i : Nat) : BitVec 64 :=
  if t = 5 ∧ 40 ≤ i ∧ i < 65 then (lane (keccakF1600 (Vector.ofFn fun _ => UInt64.ofBitVec 0)) (i - 40)).toBitVec
  else 0

/-- The table's base column. -/
def baseT (t : Nat) : BitVec 64 := BitVec.ofNat 64 (bases.getD t 0)

/-- Table `t`'s block of the coordinates `cs` (`table_blocks`' element): `padding` their `coord_at`. -/
def tblock (g : Nat → BitVec 64) (rows : Nat → Nat) (t : Nat) (cs : List Coord) : BlockM :=
  ⟨BitVec.ofNat 64 (tau rows t), BitVec.ofNat 64 (rows t), cs, cs.map (coordAt g (rowT t) (baseT t)),
    some (BitVec.ofNat 64 t)⟩

/-- Table `t`'s push and pull blocks, `fl i` its flush `i`. -/
def pushT (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → FlushM) (t : Nat) : List BlockM :=
  (List.range (flN.getD t 0)).map fun i => tblock g rows t (C.coordL (baseT t) ((fl i).push.take (fl i).len))
def pullT (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → FlushM) (t : Nat) : List BlockM :=
  (List.range (flN.getD t 0)).map fun i => tblock g rows t (C.coordL (baseT t) ((fl i).pulled.take (fl i).len))
/-- Table `t`'s count blocks: one `Col(base + c)` per read-count column `c`. -/
def countT (g : Nat → BitVec 64) (rows : Nat → Nat) (t : Nat) : List BlockM :=
  (List.range (ccEnd.getD t 0 - ccStart.getD t 0)).map fun c =>
    tblock g rows t [.col (baseT t + BitVec.ofNat 64 (ccStart.getD t 0 + c))]

/-- The blocks after the tables below `n`: `Layout`'s `push`, `pull` and `count` at `n = 6`. -/
def pushM (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64) (n : Nat) :
    List BlockM :=
  boundary false lb lm fpc ++ (List.range n).flatMap fun t => pushT g rows (fl t) t
def pullM (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64) (n : Nat) :
    List BlockM :=
  boundary true lb lm fpc ++ (List.range n).flatMap fun t => pullT g rows (fl t) t
def countM (g : Nat → BitVec 64) (rows : Nat → Nat) (n : Nat) : List BlockM :=
  (List.range n).flatMap fun t => countT g rows t

theorem pushM_succ (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64)
    (n : Nat) : pushM g rows fl lb lm fpc (n + 1) = pushM g rows fl lb lm fpc n ++ pushT g rows (fl n) n := by
  simp [pushM, List.range_succ, List.flatMap_append]

theorem pullM_succ (g : Nat → BitVec 64) (rows : Nat → Nat) (fl : Nat → Nat → FlushM) (lb lm fpc : BitVec 64)
    (n : Nat) : pullM g rows fl lb lm fpc (n + 1) = pullM g rows fl lb lm fpc n ++ pullT g rows (fl n) n := by
  simp [pullM, List.range_succ, List.flatMap_append]

theorem countM_succ (g : Nat → BitVec 64) (rows : Nat → Nat) (n : Nat) :
    countM g rows (n + 1) = countM g rows n ++ countT g rows n := by
  simp [countM, List.range_succ, List.flatMap_append]

end

end X86.Pilot.LayoutOf
