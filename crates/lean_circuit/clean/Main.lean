module

public import LeanCircuit

@[expose] public section

open LeanCircuit

def usage : String :=
  "usage: clean_circuit export <toy|xmss-chain> <out.lcir> <out.lcwt>"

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

def main (args : List String) : IO Unit := do
  match args with
  | ["export", "toy", lcirPath, lcwtPath] =>
    exportTarget "toy" Circuits.Toy.buildCircuit Circuits.Toy.buildWitness lcirPath lcwtPath
  | ["export", "xmss-chain", lcirPath, lcwtPath] =>
    exportTarget "xmss-chain" Circuits.XmssChain.buildCircuit Circuits.XmssChain.buildWitness lcirPath lcwtPath
  | _ => throw (IO.userError usage)
