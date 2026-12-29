module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Model
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Facts

/-!
# `tables`' phase B: its records at its entry and at its exit

At the entry (`rB0`) KECCAK's columns are a `Vec<String>` at the frame's 1176. At the exit (`rBEnd`) they are split:
their capacity at 384, their pointer at 376, their length in RBX; KECCAK's `Flushes` (`flushesKeccakRs`) is at 88.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- Phase B's records at its entry: KECCAK's columns at the frame's 1176, the `Flushes` to come there too. -/
abbrev rB0 : GRecs :=
  { ts := [], co := 1176, cn := keccakColumnsRs, fo := 1176, cl := clB, named := true, buf := false }

/-- Phase B's records at `bEnd`: the columns split (capacity at 384, pointer at 376), KECCAK's `Flushes` at 88. -/
abbrev rBEnd : GRecs :=
  { ts := [], co := 384, cpo := some 376, cn := keccakColumnsRs, fo := 88, cl := clB, named := true,
    fl := some flushesKeccakRs, buf := false }

end

end ProverAsm.Bus.X64.LayoutTables.Tables
