module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Verifier.MapBTreeMap
public import Bridge.ProverX64V3Clmul.Code.Verifier.PairDriftsortMain
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure0
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure02
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03
public import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure04

/-!
# More functions of the x86-64 prover pin

Written by `rustc_prover/ingest/inventory.py`. `proverFunctionsMore`: 6 ingested functions of the pinned prover that
`proverFunctions` (`Functions.lean`) does not have, each as its entry label and its ingested code. `layout_of`
reaches them: the drop of a `BTreeMap<usize, u64>`, and the stable sort of the map's pairs with what it calls.
They are the standard library's code, compiled for the crate `verifier` (`VERIFIER_LIBRARY` in
`rustc_prover/ingest/gaps.py`).
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64

/-- The ingested functions of the pinned prover that `proverFunctions` does not have. -/
def proverFunctionsMore : List (String × Program) := [
    (ProverX64V3Clmul.Verifier.MapBTreeMap.entryLabel, ProverX64V3Clmul.Verifier.MapBTreeMap.code),
    (ProverX64V3Clmul.Verifier.PairDriftsortMain.entryLabel, ProverX64V3Clmul.Verifier.PairDriftsortMain.code),
    (ProverX64V3Clmul.Verifier.SortByClosure0.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure0.code),
    (ProverX64V3Clmul.Verifier.SortByClosure02.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure02.code),
    (ProverX64V3Clmul.Verifier.SortByClosure03.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure03.code),
    (ProverX64V3Clmul.Verifier.SortByClosure04.entryLabel, ProverX64V3Clmul.Verifier.SortByClosure04.code) ]

end ProverAsm.Statement.X64
