/-
  LeanVM.Guest.B1.Placement.InterfaceP

  B1 of `certify_placement`: the committed columns' log sizes, their order and offsets in the
  stack, as `check_opening_terminal` reads them (`PCtx`), and the statement of its soundness.
-/

module

public import LeanVM.Guest.B1.Tables.Base
public import LeanVM.Facts.Layout
public import LeanVM.Facts.LayoutNumbers
public import Spec.Guest.Prover
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# `certify_placement`: the interface

`certify_placement(kappa_base, g_squares)` groups the committed columns into the
runs sharing one `kappa_base` source (`COL_GROUP_START`, here `colGroupStart`; a column's `g^κ`
is `kappa_base[COL_KAPPA_SRC]·g^COL_KAPPA_ADJ`, `colKappaSrc`, `colKappaAdj`, over
`kappa_base = [1, g^log_mem, g^τ_0, …, g^τ_5]`), keys each group by `g^(κ·RANK_STRIDE - c₀)`
(from the rank keys `exponent_tables` keeps at `g_squares·g^RANK_KEYS_AT`, `rankKeysList`), reads
the hinted group order `col_group_order`, certifies its keys strictly descending (descending `κ`,
then ascending first column: `stackOffsets`'s order), stores each group's base offset write-once,
and lays every column out from its group's base. It returns `g^(Σ 2^κ)` over the committed columns
and the buffer of their `g^offset`.

The committed columns are `placementsOf`'s: every global column but those with a `q_keccak` slot and
the `KECCAK` virtual columns (`committedCols`), in global order. A committed column's source and
adjustment are `colKappaKey`'s: the memory's columns the memory's, the bytecode's its log size
`BYTECODE_LOG`, `q_keccak` the `KECCAK` table's plus its slot bits, a table's columns their table's.
`columnKappas log_mem BYTECODE_LOG τ` are the sizes of all `nGlobalCols` columns.

* `PCtx rd kappas off`: `off` holds `g^offset` per committed column;
* `certify_placement_Spec`: under its precondition the function's relation gives the table
  logs (each below `SIZE_BITS`, from its own range checks: `kappa_base`'s table entries are hinted
  words when `verify_sub` calls it, before `verify_tables` certifies them), `PCtx` and the total;
* `HypKappa`: once the stack is at most `2^MAX_STACK_LOG`, every committed column's `κ` is below
  `N_COLUMN_LOGS` (the range of `column_selector`'s specializations, which
  `check_opening_terminal` dispatches on).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

-- The number of global columns and the columns' count, under this namespace too.
export LeanVM.Protocol.Verifier (nGlobalCols columnKappas_length)

/-- The tables (`N_TABLES`). -/
abbrev nPlaceTables : ℕ := guest_const% N_TABLES

/-- The committed columns, in global order (`placementsOf`'s `blockCols`): every column
but those with a `q_keccak` slot and the `KECCAK` virtual columns. -/
def committedCols (n : ℕ) : List ℕ :=
  (List.range n).filter fun c ↦ (keccakSlot c).isNone ∧ c ∉ keccakVirtualColumns

/-- The committed columns' sizes, in that order. -/
def committedKappas (kappas : List ℕ) : List ℕ := (committedCols kappas.length).map (kappas.getD · 0)

/-- The stack's size before rounding: `Σ 2^κ` over the committed columns. -/
def stackTotal (kappas : List ℕ) : ℕ := ((committedKappas kappas).map (2 ^ ·)).sum

/-- `BYTECODE_LOG`: the guest's bytecode log size. -/
abbrev guestLogBytecode : ℕ := guest_const% BYTECODE_LOG

/-- `N_COMMITTED_COLS`. -/
abbrev nCommittedCols : ℕ := guest_const% N_COMMITTED_COLS

/-- Committed column `c`'s kappa source and adjustment as one key, `source + 64·adj`: the memory's
columns the memory's (`1`), the bytecode's final counts the constant's (`0`) plus `BYTECODE_LOG`,
`q_keccak` the `KECCAK` table's plus its slot bits, a table's columns their table's (`2 + t`). -/
def colKappaKey (c : ℕ) : ℕ :=
  let c' := (committedCols nGlobalCols).getD c 0
  if c' < 4 then 1 else if c' = 4 then 64 * guestLogBytecode
  else if c' = 5 then 2 + opKeccak + 64 * qkeccakSlotBits
  else 1 + (globalColumnBases.filter (· ≤ c')).length

/-- `COL_KAPPA_SRC[c]`: the `kappa_base` entry of committed column `c` (`0` the constant, `1` the
memory, `2 + t` table `t`). -/
def colKappaSrc (c : ℕ) : ℕ := colKappaKey c % 64

/-- `COL_KAPPA_ADJ[c]`: what committed column `c` adds to its source's log size. -/
def colKappaAdj (c : ℕ) : ℕ := colKappaKey c / 64

/-- `COL_GROUP_START`: each group's first column, a group a maximal run of committed columns of
one source, then `N_COMMITTED_COLS`. -/
def colGroupStart : List ℕ :=
  (List.range nCommittedCols).filter (fun c ↦ c = 0 ∨ colKappaKey c ≠ colKappaKey (c - 1)) ++
    [nCommittedCols]

/-- `RANK_STRIDE = N_BLOCKS + N_COMMITTED_COLS`: above any block or column index. -/
abbrev rankStride : ℕ := guest_const% RANK_STRIDE

/-- `SIZE_BITS`: the bound of every certified log size. -/
abbrev placeSizeBits : ℕ := guest_const% SIZE_BITS

/-- `RANK_KEYS_AT`: where `exponent_tables` keeps the rank keys past `g_squares`. -/
abbrev placeRankKeysAt : ℕ := guest_const% RANK_KEYS_AT

/-- The rank keys `exponent_tables` keeps at `g_squares·g^RANK_KEYS_AT`: `g^(k·RANK_STRIDE)` for
`k < SIZE_BITS`. -/
def rankKeysList : List E := (List.range placeSizeBits).map fun k ↦ gen ^ (k * rankStride)

/-- **What `certify_placement` hands `check_opening_terminal`**: `kappas` are the global
columns' sizes and `off` holds `g^offset` per committed column, the offsets `stackOffsets`'s. -/
def PCtx (rd : K → Option E) (kappas : List ℕ) (off : E) : Prop :=
  kappas.length = nGlobalCols ∧ ReadsAt rd off ((stackOffsets (committedKappas kappas)).1.map (gen ^ ·))

/-- **`certify_placement` is sound**: over the base `[1, g^log_mem, d_0, …, d_5]`, the squares
table and the rank keys, the words `d_t` are `g^τ_t`, `τ_t < SIZE_BITS` (its range checks), and it
returns `g^(Σ 2^κ)` over the committed columns of `columnKappas log_mem BYTECODE_LOG τ` and a
buffer of which `PCtx` holds. -/
def certify_placement_SpecP (P : Program) (rd : Reader) : Prop :=
  ∀ (logMem : ℕ) (ds : List E) (kb sq : E) (rets : List E), logMem ≤ 32 → ds.length = nPlaceTables →
    ReadsAt rd kb (1 :: gen ^ logMem :: ds) →
    ReadsAt rd sq gSquaresList → ReadsAt rd (sq * gen ^ placeRankKeysAt) rankKeysList →
    P.Rel rd fn_idx% «certify_placement» [kb, sq] rets →
      ∃ hs : List ℕ, hs.length = nPlaceTables ∧ ds = hs.map (gen ^ ·) ∧ (∀ h ∈ hs, h < placeSizeBits) ∧
        ∃ off, rets = [gen ^ stackTotal (columnKappas logMem guestLogBytecode hs), off] ∧
          PCtx rd (columnKappas logMem guestLogBytecode hs) off

/-- `N_COLUMN_LOGS`: `column_selector`'s specializations. -/
abbrev nColumnLogs : ℕ := guest_const% N_COLUMN_LOGS

/-- Every committed column's log is below `N_COLUMN_LOGS`. -/
def KappasBelow (kappas : List ℕ) : Prop :=
  ∀ c < nCommittedCols, (committedKappas kappas).getD c 0 < nColumnLogs

/-- `MAX_STACK_LOG`: the stack's largest log size. -/
abbrev placeMaxStackLog : ℕ := guest_const% MAX_STACK_LOG

/-- **The columns' logs are in range** once the stack is at most `2^MAX_STACK_LOG`. -/
def HypKappa : Prop :=
  ∀ kappas : List ℕ, kappas.length = nGlobalCols → log2Ceil (stackTotal kappas) ≤ placeMaxStackLog →
    KappasBelow kappas

end
end LeanVM.Guest.B1.Tables
