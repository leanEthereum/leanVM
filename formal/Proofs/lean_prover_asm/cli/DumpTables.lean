import Bridge.ProverAsm.Statement.Keccak.Contracts
import Bridge.ProverAsm.Statement.Commit.X64
import Bridge.ProverAsm.Statement.Whir.X64
import Bridge.ProverAsm.Statement.Bus.Layout
import Bridge.ProverAsm.Statement.Build.X64

/-!
# `dump-tables`

`lake exe dump-tables` prints every read-only table list the statement states, one line per table: the list's name, the
label, `tableAlign` of the label, the byte count and the bytes in hex, tab-separated. `Bridge/rustc_prover/ingest/
rodata-closure.py --tables` compares them with the pinned assembly's data under each Kraken.label! (`rodata.sh`). The lists are
those `rodata-contracts.json` names; one the config names and this file does not fails the check.
-/

open ProverAsm.Statement

def hexByte (b : UInt8) : String :=
  let d := Nat.toDigits 16 b.toNat
  String.ofList (if d.length < 2 then '0' :: d else d)

def dump (name : String) (ts : List (Label × List UInt8)) : IO Unit :=
  for t in ts do
    IO.println s!"{name}\t{t.1}\t{tableAlign t.1}\t{t.2.length}\t{String.join (t.2.map hexByte)}"

def main : IO UInt32 := do
  dump "keccakFTables" Keccak.keccakFTables
  dump "firstNonceTables" Keccak.firstNonceTables
  dump "hashManyTables" Keccak.hashManyTables
  dump "linearTables" Keccak.linearTables
  dump "twiddleTables" Commit.X64.twiddleTables
  dump "standardTables" Commit.X64.standardTables
  dump "runLayersTables" Commit.X64.runLayersTables
  dump "transformTables" Commit.X64.transformTables
  dump "commitTables" Commit.X64.commitTables
  dump "oodTables" Commit.X64.oodTables
  dump "foldRowsTables" Whir.X64.foldRowsTables
  dump "recTables" Whir.X64.recTables
  dump "openTables" Whir.X64.openTables
  dump "calleeTables" Whir.X64.calleeTables
  dump "foldRowsTables" Whir.X64.foldRowsTables
  dump "gkrRodata" Bus.gkrRodata
  dump "eqRodata" Bus.eqRodata
  dump "productsRodata" Bus.productsRodata
  dump "tableRodata" Bus.tableRodata
  dump "balanceRodata" Bus.balanceRodata
  dump "productsIntoRodata" Bus.productsIntoRodata
  dump "buildTables" Build.X64.buildTables
  dump "blockLanesTables" Build.X64.blockLanesTables
  dump "runRodata" Build.X64.runRodata
  dump "unwrittenCellTables" Build.X64.unwrittenCellTables
  dump "tableFillTables" Build.X64.tableFillTables
  dump "keccakPaddingTables" Build.X64.keccakPaddingTables
  dump "keccakWindowsTables" Build.X64.keccakWindowsTables
  dump "clmulRodata" Bus.clmulRodata
  dump "layoutConsts" Bus.layoutConsts
  dump "squareRodata" Bus.squareRodata
  dump "stateDerivedRodata" Bus.stateDerivedRodata
  dump "tablesRodata" Bus.tablesRodata
  dump "flushesRodata" Bus.flushesRodata
  dump "flushesArithRodata" Bus.flushesArithRodata
  return 0
