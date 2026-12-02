module

public import LeanCircuit

@[expose] public section

open LeanCircuit

def usage : String :=
  "usage:\n" ++
  "  clean_circuit export <toy|xmss-chain> <out.lcir> <out.lcwt>\n" ++
  "  clean_circuit export-circuit <xmss-16|sphincs-4|fixed-da> <out.lcir>\n" ++
  "  clean_circuit export-blueprints <out.lctb>\n" ++
  "  clean_circuit export-universal <out.lcir>\n" ++
  "  clean_circuit export-universal-meta <out.lurm>\n" ++
  "  clean_circuit export-all <out-dir>"

def exportTarget (name : String) (circuitRes : Except String Ir.Circuit)
    (witness : Ir.Witness) (lcirPath lcwtPath : System.FilePath) : IO Unit := do
  match circuitRes with
  | .error msg => throw (IO.userError s!"compile {name} failed: {msg}")
  | .ok circuit =>
    let lcir := Ir.encodeCircuit circuit
    let lcwt := Ir.encodeWitness witness
    IO.FS.writeBinFile lcirPath lcir
    IO.FS.writeBinFile lcwtPath lcwt
    IO.println s!"exported {name}: {lcir.size} bytes circuit, {lcwt.size} bytes witness"

def exportCircuitOnly (name : String) (circuitRes : Except String Ir.Circuit)
    (lcirPath : System.FilePath) : IO Unit := do
  match circuitRes with
  | .error msg => throw (IO.userError s!"compile {name} failed: {msg}")
  | .ok circuit =>
    let lcir := Ir.encodeCircuit circuit
    IO.FS.writeBinFile lcirPath lcir
    IO.println s!"exported {name}: {lcir.size} bytes circuit"

def exportBlueprintsOnly (lctbPath : System.FilePath) : IO Unit := do
  match Circuits.RecursionTables.buildRecursionBlueprints with
  | .error msg => throw (IO.userError s!"compile recursion blueprints failed: {msg}")
  | .ok bundle =>
    let bytes := Ir.encodeBlueprints bundle
    IO.FS.writeBinFile lctbPath bytes
    IO.println s!"exported recursion_tables ({bundle.tables.size} blueprints): {bytes.size} bytes"

def hexU64 (v : UInt64) : String :=
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut s := ""
    for i in [:16] do
      let nib := ((v >>> ((15 - i) * 4).toUInt64) &&& 0xF).toNat
      s := s.push digits[nib]!
    return s

def exportUniversalOnly (lcirPath : System.FilePath) : IO Unit := do
  match Circuits.UniversalR.buildUniversalR {} with
  | .error msg => throw (IO.userError s!"compile universal R failed: {msg}")
  | .ok res =>
    let lcir := Ir.encodeCircuit res.circuit
    IO.FS.writeBinFile lcirPath lcir
    IO.println s!"exported universal_r: {lcir.size} bytes (tables={res.circuit.tables.size + 1}, stack_log={res.layout.stackLog}, k_reg={res.regStack.vars}, reg_slots={res.regStack.slots.size}, keccak_rows={res.circuit.keccakRows}, iv={hexU64 res.iv[0]!}{hexU64 res.iv[1]!}{hexU64 res.iv[2]!}{hexU64 res.iv[3]!})"

def exportUniversalMetaOnly (lurmPath : System.FilePath) : IO Unit := do
  match Circuits.UniversalR.buildUniversalR {} with
  | .error msg => throw (IO.userError s!"compile universal R failed: {msg}")
  | .ok res =>
    let metaBytes := Circuits.UniversalR.encodeUniversalMeta res
    IO.FS.writeBinFile lurmPath metaBytes
    IO.println s!"exported universal_r.lurm: {metaBytes.size} bytes (tables={res.circuit.tables.size + 1}, stack_log={res.layout.stackLog}, k_reg={res.regStack.vars}, reg_slots={res.regStack.slots.size}, keccak_rows={res.circuit.keccakRows}, iv={hexU64 res.iv[0]!}{hexU64 res.iv[1]!}{hexU64 res.iv[2]!}{hexU64 res.iv[3]!})"

def main (args : List String) : IO Unit := do
  match args with
  | ["export", "toy", lcirPath, lcwtPath] =>
    exportTarget "toy" Circuits.Toy.buildCircuit Circuits.Toy.buildWitness lcirPath lcwtPath
  | ["export", "xmss-chain", lcirPath, lcwtPath] =>
    exportTarget "xmss-chain" Circuits.XmssChain.buildCircuit Circuits.XmssChain.buildWitness lcirPath lcwtPath
  | ["export-circuit", "xmss-16", lcirPath] =>
    exportCircuitOnly "xmss-16" (Circuits.Xmss.buildXmssCircuit 16) lcirPath
  | ["export-circuit", "sphincs-4", lcirPath] =>
    exportCircuitOnly "sphincs-4" (Circuits.Sphincs.buildSphincsCircuit 4) lcirPath
  | ["export-circuit", "fixed-da", lcirPath] =>
    exportCircuitOnly "fixed-da" Circuits.FixedDa.buildFixedDaCircuit lcirPath
  | ["export-blueprints", lctbPath] =>
    exportBlueprintsOnly lctbPath
  | ["export-universal", lcirPath] =>
    exportUniversalOnly lcirPath
  | ["export-universal-meta", lurmPath] =>
    exportUniversalMetaOnly lurmPath
  | ["export-all", outDir] =>
    let dir : System.FilePath := outDir
    IO.FS.createDirAll dir
    exportCircuitOnly "xmss-16" (Circuits.Xmss.buildXmssCircuit 16) (dir / "xmss_16.lcir")
    exportCircuitOnly "sphincs-4" (Circuits.Sphincs.buildSphincsCircuit 4) (dir / "sphincs_4.lcir")
    exportCircuitOnly "fixed-da" Circuits.FixedDa.buildFixedDaCircuit (dir / "fixed_da.lcir")
    exportBlueprintsOnly (dir / "recursion_tables.lctb")
    exportUniversalMetaOnly (dir / "universal_r.lurm")
  | _ => throw (IO.userError usage)
