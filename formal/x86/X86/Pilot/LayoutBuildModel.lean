module

public import X86.Pilot.ColKappaWalks

/-!
# `cpu::layout::build`: the model

`build(program, exec, l)` (`crates/stable_prover/lean_vm_core/src/cpu/layout.rs`) as the Rust computes it, over
numbers (every quantity below is a `usize` the binary checks or the precondition bounds, so nothing wraps):

- `gpow = g_powers(max(mem_used, prog.len(), trace.counts))` (`g_powers` asserts the count is at most `2^32`);
- `q = vec![0; committed_len]`, `committed_len = n_lanes << (mu - LOG_BATCH)`;
- `split_stack`: the windows of `q`, largest `n_vars` first (from `MAX_STACKED_LOG` down), each size's columns in
  column order, carved from the front (`wpos0`); a column with `n_vars > MAX_STACKED_LOG` (a virtual one) gets an
  empty window;
- `virt = vec![0; 25 steps]`, `steps = 2^taus[KECCAK]`: output lane `l`'s window is `virt[l steps..][..steps]`;
- `q_keccak`'s window keeps its first `SLOTS steps` words (the committed states), each further run of `steps` words
  is the window of the KECCAK column `66 + spare_local(k)`;
- the KECCAK rows' inputs (`nrows = trace.rows[KECCAK].len() / MAX_ROW` of them) and outputs, each table's columns
  by `FillCtx::fill`, the shared columns, the committed states by `keccak::place`;
- `Witness { q, virt, layout: l, keccak_reduction: Reduction { shape: Shape::new(nrows, 12), steps: nrows } }`.

The values each column receives are a parameter here (`Vals`): the memory image's cells, each table's row values
(`FillCtx::row` or the padding row) and the committed states, which the pool tasks' contracts realize.
-/

namespace X86.Pilot.LayoutBuild

@[expose] public section

/-! ## Constants -/

/-- `N_COLUMNS`, `MAX_ROW` (`KECCAK`'s row: `pc`, `fp`, 27 counts), the fill's `CHUNK`, `keccak::SLOTS`,
`STATE_LANES`, `pcs::MAX_STACKED_LOG`, `pcs::LOG_BATCH`, the depth. -/
def nCols : Nat := ColKappa.nColumns
def maxRow : Nat := 29
def chunk : Nat := 4096
def slots : Nat := 50
def lanes : Nat := 25
def maxStackedLog : Nat := 30
def logBatch : Nat := 6
def depth : Nat := 12
/-- `GLOBAL_COLUMN_BASES`, `TABLE_WIDTHS`. -/
def bases : List Nat := ColKappa.globalColumnBases
def widths : List Nat := ColKappa.tableWidths
/-- `KECCAK`'s base and its first output lane's global column (`base + V_OUT`). -/
def kBase : Nat := 66
def outCol : Nat := 106
/-- Words of a row of each table (`row_len`: `pc`, `fp`, the counts), the binary's switch table. -/
def rowLens : List Nat := [6, 6, 4, 6, 6, 29]
/-- The columns `fill` skips (`KECCAK`'s input lanes, `V_IN..V_OUT`). -/
def skipS (t : Nat) : Nat := if t = 5 then 15 else 0
def skipE (t : Nat) : Nat := if t = 5 then 40 else 0

/-- `verifier::layout::spare_local(k)`: the KECCAK columns riding `q_keccak`'s spare slots, `pc` through
`out_all` (local columns `0..15`), then the counts (`65..`). -/
def spareLocal (k : Nat) : Nat := if k < 15 then k else k + 50

/-! ## Sizes -/

/-- `g_powers`' count: `max(max(mem_used, prog.len()), counts)`. -/
def gpN (memUsed progLen counts : Nat) : Nat := max (max memUsed progLen) counts

/-- `committed_len()`: `n_lanes << (mu - 6)`, the shift's count as the binary takes it (mod 64). -/
def clen (mu nLanes : Nat) : Nat := nLanes * 2 ^ ((mu + 58) % 64)

/-- `log2` of the reduction's instances, `Shape::new(n, 12).n_log`: the bit length of `max(n, 512) - 1`. -/
def nLog (n : Nat) : Nat := (max n 512 - 1).log2 + 1

/-- A table's height, `1 << taus[t]`. -/
def height (tau : Nat) : Nat := 2 ^ (tau % 64)

/-- The fill's tasks of a table, `height.div_ceil(CHUNK)`. -/
def nChunks (h : Nat) : Nat := (h + chunk - 1) / chunk

/-- `run_blocks`' blocks: those holding inputs, and the padding block if a block follows them. -/
def held (nrows nl : Nat) : Nat :=
  let w := (nrows + 511) / 512
  if w < 2 ^ nl / 512 then w + 1 else w

/-! ## The windows -/

/-- Column `c'` is carved before `c` by `split_stack`: a larger size, or the same size and an earlier column. -/
def carvedBefore (nv : Nat → Nat) (c c' : Nat) : Bool :=
  decide (nv c' ≤ maxStackedLog) && (decide (nv c < nv c') || (decide (nv c' = nv c) && decide (c' < c)))

/-- `split_stack`'s window of column `c < ncol`: its first word in `q`. -/
def wpos0 (nv : Nat → Nat) (ncol c : Nat) : Nat :=
  ((List.range ncol).map fun c' => if carvedBefore nv c c' then 2 ^ nv c' else 0).sum

/-- `split_stack`'s window length: `2^n_vars`, empty for a column it does not carve. -/
def wlen0 (nv : Nat → Nat) (c : Nat) : Nat := if nv c ≤ maxStackedLog then 2 ^ nv c else 0

/-- The words `split_stack` carves: what `q` must hold (its `split_at_mut`s panic otherwise). -/
def carved (nv : Nat → Nat) (ncol : Nat) : Nat := ((List.range ncol).map fun c => wlen0 nv c).sum

/-- Where a column's final window lies. -/
inductive Win where
  /-- In `q`, from word `pos`, `len` words. -/
  | q (pos len : Nat)
  /-- In `virt`, output lane `l`. -/
  | virt (l : Nat)
  deriving DecidableEq

/-- The spare runs of `q_keccak`'s window past the committed states. -/
def nSpare (nv : Nat → Nat) (steps : Nat) : Nat := (wlen0 nv 4 - slots * steps) / steps

open Classical in
/-- **Column `c`'s final window**: an output lane's in `virt`; a spare-slot column's run of `q_keccak`; `q_keccak`'s
own, its committed states; else `split_stack`'s. -/
noncomputable def win (nv : Nat → Nat) (ncol steps c : Nat) : Win :=
  if outCol ≤ c ∧ c < outCol + lanes then .virt (c - outCol)
  else if h : ∃ k, k < nSpare nv steps ∧ c = kBase + spareLocal k then
    .q (wpos0 nv ncol 4 + slots * steps + Classical.choose h * steps) steps
  else if c = 4 then .q (wpos0 nv ncol 4) (slots * steps)
  else .q (wpos0 nv ncol c) (wlen0 nv c)

/-! ## The values -/

/-- **The values the columns receive**, the tasks' to realize: memory cell `i`'s two limbs and its final count,
KECCAK row `x`'s input lane `l` (`state_of_cells` of the cells its instruction reads), row `r`'s value of table
`t`'s local column `k` (`FillCtx::row` below the table's rows, its padding row past them), and `q_keccak`'s committed
state slot `s` of step `x` (lane `s % 25` of step `x`'s state after `12 (s / 25)` rounds, a zero input past the
rows). -/
structure Vals where
  lo : Nat → BitVec 64
  hi : Nat → BitVec 64
  cnt : Nat → Nat
  inp : Nat → Nat → BitVec 64
  fv : Nat → Nat → Nat → BitVec 64
  sv : Nat → Nat → BitVec 64

/-- The table of a global column from 5 on, and its local column. -/
def tableOf (c : Nat) : Nat :=
  if c < 18 then 0 else if c < 31 then 1 else if c < 38 then 2 else if c < 52 then 3 else if c < 66 then 4 else 5
def localOf (c : Nat) : Nat := c - bases.getD (tableOf c) 0

/-- **Word `i` of column `c`'s window**: the memory columns from the image, `BYTECODE_FINAL_COUNTERS` the `g`-power
of each pc's count, `q_keccak` the committed states, a table column its rows. `gp` is `g_pow`, `bc` the trace's
per-pc counts. -/
def colV (V : Vals) (gp : Nat → BitVec 64) (bc : Nat → Nat) (steps c i : Nat) : BitVec 64 :=
  if c = 0 then V.lo i
  else if c = 1 then V.hi i
  else if c = 2 then gp (V.cnt i)
  else if c = 3 then gp (bc i)
  else if c = 4 then V.sv (i / steps) (i % steps)
  else V.fv (tableOf c) i (localOf c)

end

end X86.Pilot.LayoutBuild
