/-
  LeanVM.Guest.B1.Tables.InterfaceP

  B1 of `verify_tables` and `padding_weight`: the specification's programs `verify_tables` runs
  (`busRest`, `tablesSeg`), the layout of the announced sizes (`layoutOf`), what it hands
  `check_opening_terminal` (`TCtx`), and the statements of their relations.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Guest.ExpTables
public import LeanVM.Guest.B1.Placement.InterfaceP
public import LeanVM.Guest.B1.Selectors.InterfaceP
public import LeanVM.Guest.B1.Common.Sponge
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Facts.LayoutNumbers

/-!
# `verify_tables`: the interface

`verify_tables(fs0, cursor, pi_0, pi_1, zeta, g_bus_mu, dims_g, table_rows, g_squares, fp_w,
beta, claim_pool, chi, idxc_tab, gkr_leaves, stream)` (`G` the guest
`LeanVM/Guest/Program/` and `V` `Spec/Verifier/Bus.lean`) settles the bus against the
`N_TABLES` tables: it certifies each side's blocks' offsets by a hinted order of its block groups
(`busLayout`), certifies every table's log-height to be `max (log2Ceil rows) floor` (by
`padding_weight`), reads the framework's `N_BUS_CLAIMS` column claims and the bytecode's share of its
leaf, the stacked bytecode's value at the slot point, decomposes the
three GKR leaf values (`accumulateSide`), the public input's block among them, runs the one table
sumcheck after its `ξ` (`tablePhase`) and squeezes `keccak_claims`' challenge. Every claim is sent:
the bus's `N_BUS_CLAIMS` values are pooled (`claim_pool`, the first `nBusClaims` slots); the tables'
`N_COL_EVALS` column evaluations stay where the stream holds them, and the function returns their
address (`col_eval_words`).

What it runs is `tablesSeg`: `verifyBusBalance` after the GKR walk (`busRest`), then `tablePhase`. The bytecode's value at the slot point is read from the stream and
returned: the deferred claim `verify_sub` exports. For every check `ev` of the fixed polynomial
that accepts that value at that point, the run is the specification's.

* `padding_weight_Spec`: `padding_weight__L{τ}(rows, zeta)` holds exactly when
  `rows` is an integer word `n ≤ 2^τ`; it returns `paddingWeight (zeta[..τ]) n` and the two words
  whose `lead = 1 ∧ rest ≠ 0` says `τ = log2Ceil n` (`PadLead`, `PadRest`).
* `verify_tables_Spec`: under `TablesPre` (what `verify_sub` establishes before the call), the
  relation gives `TablesOut`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `padding_weight` -/

/-- `lead` of `padding_weight` at `τ`: `1` at `τ = 0`, else bit `τ` of `n` plus bit `τ - 1`. -/
def PadLead (τ n : ℕ) : E := if τ = 0 then 1 else bitE (n.testBit τ) + bitE (n.testBit (τ - 1))

/-- `rest` of `padding_weight` at `τ`: `1` at `τ = 0`, else bit `τ` of `n` plus the word of its
bits below `τ - 1`. -/
def PadRest (τ n : ℕ) : E := if τ = 0 then 1 else bitE (n.testBit τ) + eOfNat (n % 2 ^ (τ - 1))

/-- `padding_weight__L{τ}(rows, zeta)`: `rows` is the word of `n ≤ 2^τ`, and the function returns
`pad_n` at the first `τ` words at `zeta`, `lead` and `rest`. -/
def PadWeightOut (τ : ℕ) (rd : Reader) : List E → List E → Prop
  | [rows, zeta], [pad, lead, rest] =>
      ∃ (n : ℕ) (zs : List E), n ≤ 2 ^ τ ∧ rows = eOfNat n ∧ zs.length = τ ∧
        ReadsAt rd zeta zs ∧ pad = paddingWeight zs n ∧ lead = PadLead τ n ∧
        rest = PadRest τ n
  | _, _ => False

/-- **`padding_weight`** computes `paddingWeight`: soundness. -/
def padding_weight_SpecP (P : Program) : Prop :=
  ∀ n < 31, ∀ rd args rets,
    P.Rel rd (lName paddingWeightS n) args rets → PadWeightOut n rd args rets

/-- The converse, for completeness: every outcome is a relation's. -/
def padding_weight_complete_SpecP (P : Program) : Prop :=
  ∀ n < 31, ∀ rd args rets,
    PadWeightOut n rd args rets → P.Rel rd (lName paddingWeightS n) args rets

/-! ## The layout -/

/-- The tables' log-heights of the row counts: `max (log2Ceil rows) floor`. -/
def tableHeightsOf (rows : List ℕ) : List ℕ :=
  List.zipWith (fun r f ↦ max (log2Ceil r) f) rows tableLogFloors

/-- `buildLayout`'s layout, its checks left out: the memory's log-size and the tables'
row counts. -/
def layoutOf (bytecode : List K) (logMemory : ℕ) (tableRows : List ℕ) : Layout :=
  let logBytecode := Nat.log2 bytecode.length - busBits
  let tableLogHeights := tableHeightsOf tableRows
  let (push, pull, count) := busBlocks tableLogHeights tableRows
  let (placements, stackLog, stackLanes) :=
    placementsOf (columnKappas logMemory logBytecode tableLogHeights)
  ⟨logMemory, logBytecode, bytecode, push, pull, count, placements, stackLog, stackLanes,
    tableLogHeights⟩

/-! ## The programs -/

/-- `verifyBusBalance` after the GKR walk and its count root's check, from its slot point,
`β`, point and values: the framework's claims, the bytecode's share (the stacked bytecode's value
at the slot point), its check `ev`, and the leaf decomposition, the public input's block holding the
limbs of the line through `publicInput`'s halves. -/
def busRest (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (publicInput : Digest256) (slotPoint : List E) (beta : E) (point treeValues : List E) : VerifierProgram BusResult := do
  let weights := eqKernel slotPoint
  let frameworkLogRows := [0, 1, layout.logMemory, layout.logBytecode]
  let pushLayout := busLayout frameworkLogRows layout.push
  let pullLayout := busLayout frameworkLogRows layout.pull
  let countLayout := busLayout [] layout.count
  let memoryLow := point.take layout.logMemory
  let bytecodeLow := point.take layout.logBytecode
  let memory ← VerifierProgram.readScalars 3
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let claims : List ColumnClaim :=
    (List.zipWith (fun column value ↦ ⟨column, memoryLow, value⟩) [memory0, memory1, memory2]
      memory) ++
    [⟨memoryFinalCounters, memoryLow, memoryFinal⟩, ⟨bytecodeFinalCounters, bytecodeLow,
      bytecodeFinal⟩]
  let value ← VerifierProgram.readScalar
  ev layout.bytecode (bytecodeLow ++ slotPoint) value
  let halves := digestHalves publicInput
  let z := point.headD 0
  let input := ([0, 1, 2] : List (Fin 3)).map fun limb ↦
    (1 + z) * ofK (halves.1.limb limb) + z * ofK (halves.2.limb limb)
  let fp := fingerprints weights input (point.take 1) memory memoryLow bytecodeLow value
  let pcFinal := gpow (2 ^ layout.logBytecode - 1)
  let forms0 : List (List Form) := tables.map fun _ ↦ [{}, {}, {}]
  let (forms1, total0) := accumulateSide forms0 0 layout.push pushLayout (fp (gpow 0) (gpow 1) 1 1)
    weights beta point (treeValues.getD 0 0)
  let (forms2, total1) := accumulateSide forms1 1 layout.pull pullLayout
    (fp pcFinal 1 memoryFinal bytecodeFinal) weights beta point (treeValues.getD 1 0)
  let (forms3, total2) := accumulateSide forms2 2 layout.count countLayout [] [1] 0 point
    (treeValues.getD 2 0)
  return ⟨claims, bytecodeLow ++ slotPoint, value, point, forms3, [total0, total1, total2]⟩

/-- What `verify_tables` runs: the bus after GKR and the table phase, on the claim list
(`verifyExecutionClaims`); the bus result and every column claim, the bus's and the tables'. -/
def tablesSeg (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (publicInput : Digest256) (slotPoint : List E) (beta : E) (point treeValues : List E) :
    VerifierProgram (BusResult × List ColumnClaim) := do
  let bus ← busRest ev layout publicInput slotPoint beta point treeValues
  let claims ← tablePhaseClaims layout bus
  return (bus, claims)

/-! ## The claims -/

/-- `N_CLAIMS`: the column claims the pool holds. -/
abbrev nClaims : ℕ := guest_const% N_CLAIMS

/-- The pooled claims: all `N_CLAIMS`. -/
abbrev nPooled : ℕ := nClaims

/-- The claims' global columns, in `tablesSeg`'s order: the bus's, then each table's columns. -/
def claimColumns : List ℕ :=
  [memory0, memory1, memory2, memoryFinalCounters, bytecodeFinalCounters] ++
    tables.flatMap (fun t ↦ (List.range t.width).map (globalColumnBases.getD t.opcode 0 + ·))

/-- `N_BUS_CLAIMS`: the bus's pooled claims, the pool's first slots. -/
abbrev nBusClaims : ℕ := guest_const% N_BUS_CLAIMS

/-- `N_COL_EVALS`: the tables' column evaluations, read where the stream holds them. -/
abbrev nColEvals : ℕ := nPooled - nBusClaims

/-- `KECCAK_OUT_POOL`: the pool's slot of the first `KECCAK` virtual column's claim. -/
abbrev virtAt : ℕ := guest_const% KECCAK_OUT_POOL

/-- The pool's slot past the `KECCAK` virtual columns' claims. -/
abbrev virtEnd : ℕ := virtAt + lit% nVirtualCols

/-- The first `KECCAK` virtual column's evaluation among the tables': `KECCAK_OUT_POOL - N_BUS_CLAIMS`. -/
abbrev virtEval : ℕ := virtAt - nBusClaims

/-- `N_TABLES`: the tables. -/
abbrev nTables : ℕ := guest_const% N_TABLES

/-- `CLAIM_KAPPA_SRC`: a claim's low dimension as a kappa source, an index into
`kappa_base = [g^0, g^log_mem, g^τ_0, …, g^τ_{N_TABLES - 1}]` … -/
def claimKappaSrc : List ℕ := Data.arr_CLAIM_KAPPA_SRC.map (·.1)

/-- … plus `CLAIM_KAPPA_ADJ` (the bytecode claim's `19`). -/
def claimKappaAdj (j : ℕ) : ℕ := (Data.arr_CLAIM_KAPPA_ADJ.map (·.1)).getD j 0

/-- Claim `j`'s low dimension, `kappa_base[CLAIM_KAPPA_SRC[j]]·g^CLAIM_KAPPA_ADJ[j]` in the exponent,
at the memory's log-size and the tables' log-heights (what `check_opening_terminal` reads). -/
def claimLowDim (logMem : ℕ) (taus : List ℕ) (j : ℕ) : ℕ :=
  (0 :: logMem :: taus).getD (claimKappaSrc.getD j 0) 0 + claimKappaAdj j

/-- **`TCtx`**, what `verify_tables` hands `check_opening_terminal` and `verify_keccak`, over
`[zeta, chi, g_bus_mu, g_zc_n]`, of the claims: they are `claimColumns`'s; the bus's lie
on a prefix of the bus point at `zeta`, the tables' on a prefix of the table sumcheck's point
`chis` at `chi`; and each has the low dimension `claimLowDim` of the layout. -/
def TCtx (rd : Reader) (layout : Layout) (bus : BusResult) (claims : List ColumnClaim) :
    List E → Prop
  | [zeta, chi, gmu, gzcn] =>
      ∃ chis : List E, ReadsAt rd zeta bus.point ∧ gmu = gen ^ bus.point.length ∧
        ReadsAt rd chi chis ∧ gzcn = gen ^ chis.length ∧ chis.length ≤ bus.point.length ∧
        claims.length = nClaims ∧ claims.map (·.column) = claimColumns ∧
        ∀ j (p : List E), (claims.map (·.point))[j]? = some p →
          (j < nPooled → p.length = claimLowDim layout.logMemory layout.tableLogHeights j) ∧
          (j < nBusClaims → p = bus.point.take p.length) ∧
          (nBusClaims ≤ j → j < nPooled → p = chis.take p.length)
  | _ => False

/-! ## `verify_tables` -/

/-- `BLOCK_KAPPA_SRC`: a bus block's log-height is source `s` of
`kappa_base = [g^0, g^log_mem, g^τ_0, …, g^τ_{N_TABLES - 1}]` … -/
def blockKappaSrc : List ℕ := Data.arr_BLOCK_KAPPA_SRC.map (·.1)

/-- … plus `BLOCK_KAPPA_ADJ` (the bytecode blocks' `19`). -/
def blockKappaAdj (b : ℕ) : ℕ := (Data.arr_BLOCK_KAPPA_ADJ.map (·.1)).getD b 0

/-- `SIDE_BLOCK_START`: each side's first bus block, then `N_BLOCKS`. -/
def sideBlockStart : List ℕ := Data.arr_SIDE_BLOCK_START.map (·.1)

/-- A push or pull side's sources: the framework's blocks, then the tables'. -/
def sideKappaSrc : List ℕ := blockKappaSrc.take (sideBlockStart.getD 1 0)

/-- `N_BLOCKS`. -/
abbrev nBlocks : ℕ := guest_const% N_BLOCKS

/-- A push or pull side's blocks: the framework's four, then the tables' flushes. -/
abbrev nSideBlocks : ℕ := sideBlockStart.getD 1 0

/-- A push or pull side's table blocks. -/
abbrev nTableBlocks : ℕ := nSideBlocks - 4

/-- The count side's first block. -/
abbrev countBlock0 : ℕ := sideBlockStart.getD 2 0

/-- The count side's blocks. -/
abbrev nCountBlocks : ℕ := nBlocks - countBlock0

/-- `BLOCK_GROUP_START`: each block group's first block, then `N_BLOCKS` (the groups' count
`nBlockGroups`, each side's first group `sideGroupStart` and the tables' offsets `rankKeysAt`,
`sideTabAt`, `winTabAt` are `Guest/ExpTables`'). -/
def blockGroupStart : List ℕ := Data.arr_BLOCK_GROUP_START.map (·.1)

/-- Block group `gi`'s side (`exponent_tables`), a word. -/
def sideTabList : List E :=
  (List.range nBlockGroups).map fun gi ↦
    eOfNat ((List.range 3).filter (fun s ↦ sideGroupStart.getD s 0 ≤ gi)).length.pred

/-- **What `exponent_tables` leaves at `g_squares` that `verify_tables` reads**: the
squares, the rank keys, the block groups' sides and the window table. -/
def ExpTablesAt (rd : Reader) (sq : E) : Prop :=
  ReadsAt rd sq gSquaresList ∧ ReadsAt rd (sq * gen ^ rankKeysAt) rankKeysList ∧
    ReadsAt rd (sq * gen ^ sideTabAt) sideTabList ∧ WinTabs rd (sq * gen ^ winTabAt)

/-- The index MLE's factors `verify_sub` leaves at `idxc_tab`: `1 + g^(2^t)`, `t < SIZE_BITS`. -/
def idxcList : List E := (List.range sizeBits).map fun t ↦ 1 + gen ^ 2 ^ t

/-- **What `verify_sub` establishes before `verify_tables`**, for the public input `pi`, the
memory's log-size `logMem`, the slot point `slotPoint`, the GKR point and values: the public
input's cells; the point at `zeta`, `g_bus_mu = g^|point|`; `dims_g = [g^log_mem, …]`, the
memory's and the tables' (`nTables`); the exponent tables (`ExpTablesAt`); `fp_w` the slot weights
`eq(slotPoint, ·)`; the index MLE's factors at `idxc_tab`; `gkr_leaves` the three GKR values. -/
def TablesPre (pi : Digest256) (logMem : ℕ) (slotPoint point values : List E) (rd : Reader) :
    List E → Prop
  | [_, _, pi0, pi1, zeta, gmu, dims, _, sq, fpw, _, _, _, idxc, leaves, _] =>
      (pi0, pi1) = digestHalves pi ∧ ReadsAt rd zeta point ∧ gmu = gen ^ point.length ∧
      point.length < 33 ∧ 1 ≤ logMem ∧ logMem ≤ 32 ∧
      (∃ ds : List E, ds.length = nTables ∧ ReadsAt rd dims (gen ^ logMem :: ds)) ∧
      ExpTablesAt rd sq ∧ slotPoint.length = busBits ∧
      ReadsAt rd fpw (eqKernel slotPoint) ∧ ReadsAt rd idxc idxcList ∧ values.length = nTrees ∧
      ReadsAt rd leaves values
  | _ => False

/-- **`verify_tables`' outcome**, from the state `S` the pointer `fs0` names:
the row counts `rows` are integer words in `table_rows`, and their log-heights, below `31`, in
`dims_g`; for the layout they give and every check `ev` that accepts the returned value `bv` at
the bus result's bytecode point, from `S` the words `xs` at the cursor run `tablesSeg` to
the bus result and the column claims, ending at a sponge `s` whose squeeze is the challenge
`rWord` of `keccakClaims` and a sponge `S'` with nothing waiting; of the `N_CLAIMS` claims, the
bus's `N_BUS_CLAIMS` values are in `claim_pool` (its first slots) and the tables' `N_COL_EVALS` at
`col_eval_words`; `TCtx` holds of them; and the function returns a pointer to a run of `S'`, the
cursor past `xs`, `g^n` (the table sumcheck's rounds), `bv`, `rWord` and `col_eval_words`. -/
def TablesOut (bytecode : List K) (pi : Digest256) (logMem : ℕ) (slotPoint point values : List E)
    (rd : Reader) : List E → List E → Prop
  | [fs0, cur, _, _, zeta, gmu, dims, rows, _, _, beta, pool, chi, _, _, _],
      [t', cur', gzcn, bv, rWord, cew] =>
      ∀ S : KeccakState, PtrOf rd fs0 S →
      ∃ (xs : List E) (s : Fs) (S' : KeccakState) (rowsN : List ℕ) (bus : BusResult)
        (claims : List ColumnClaim),
        rowsN.length = nTables ∧ ReadsAt rd rows (rowsN.map eOfNat) ∧
        ReadsAt rd dims (gen ^ logMem :: (tableHeightsOf rowsN).map (gen ^ ·)) ∧
        (∀ h ∈ tableHeightsOf rowsN, h < 31) ∧ ReadsAt rd cur xs ∧
        bus.bytecodePoint = point.take (layoutOf bytecode logMem rowsN).logBytecode ++ slotPoint ∧
        (∀ ev, BytecodeAt ev bytecode bus.bytecodePoint bv →
          RunsTo (tablesSeg ev (layoutOf bytecode logMem rowsN) pi slotPoint beta point values)
            ⟨S, []⟩ xs (bus, claims) s) ∧
        s.squeeze = (rWord, ⟨S', []⟩) ∧
        claims.length = nClaims ∧
        ReadsAt rd pool ((claims.take nBusClaims).map (·.value)) ∧
        ReadsAt rd cew (((claims.drop nBusClaims).take nColEvals).map (·.value)) ∧
        TCtx rd (layoutOf bytecode logMem rowsN) bus claims [zeta, chi, gmu, gzcn] ∧
        StateAt rd t' S' ∧ cur' = cur * gen ^ xs.length
  | _, _ => False

/-- **`verify_tables` is sound**, for the guest's own bytecode words
`bytecode`. -/
def verify_tables_SpecP (P : Program) (bytecode : List K) (rd : Reader) : Prop :=
  ∀ pi logMem slotPoint point values args rets,
    TablesPre pi logMem slotPoint point values rd args →
    P.Rel rd fn_idx% «verify_tables» args rets →
      TablesOut bytecode pi logMem slotPoint point values rd args rets

end
end LeanVM.Guest.B1.Tables
