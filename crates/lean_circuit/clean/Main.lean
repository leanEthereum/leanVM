module

public import LeanCircuit

@[expose] public section

open LeanCircuit

def usage : String :=
  "usage:\n" ++
  "  clean_circuit export <toy|xmss-chain> <out.lcir> <out.lcwt>\n" ++
  "  clean_circuit export-circuit <xmss-16|sphincs-4|fixed-da> <out.lcir>\n" ++
  "  clean_circuit export-blueprints <out.lctb>\n" ++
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
  | ["export-all", outDir] =>
    let dir : System.FilePath := outDir
    IO.FS.createDirAll dir
    exportCircuitOnly "xmss-16" (Circuits.Xmss.buildXmssCircuit 16) (dir / "xmss_16.lcir")
    exportCircuitOnly "sphincs-4" (Circuits.Sphincs.buildSphincsCircuit 4) (dir / "sphincs_4.lcir")
    exportCircuitOnly "fixed-da" Circuits.FixedDa.buildFixedDaCircuit (dir / "fixed_da.lcir")
    exportBlueprintsOnly (dir / "recursion_tables.lctb")
  | _ => throw (IO.userError usage)
