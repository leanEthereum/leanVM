module

public import ProverAsm.Layout.FillJob.Kit

/-!
# The fills' jobs are admissible for the pool's linearizable route

`fillJob_admissible`: for each table's fill (`tableKinds`), under the trampolines' contract (`FillJobSpec`), the job
`fillJob kind y.data vt a.height` meets every premise of `DrainSpecLinearizable` (`Runtime/Pool.lean`) with the
effect `fillEff`, the `Same` `FillSame Arena Free`, the invariant `FillInv`, the bytes `FillJ`, every claim ready, the
heap `TABLES`' buffers (`gPowBlocks`) and the aligned atomic word `TABLES`' `Once` word. A fill's walk applies
`DrainSpecLinearizable` to it.

**Status: the statement only** (`sorry`), against lane A's `FillSame` and `FillInv`, which change with the
co-designed repair (the old shape admits counterexamples to `UpToBlocks.congr`, `InvSame` and `FreeFrame`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind)

@[expose] public section

/-- **The fills' jobs meet `DrainSpecLinearizable`'s premises.** For a table's fill whose trampoline meets its
contract (`FillJobSpec`), on `T` workers with thread blocks `tbs`, the environment `y`, the vtable `vt`, the
arguments `a`, the allocator's memory `Arena` and the workers' scratches `Free`, with the windows of the height
apart from `TABLES`' 56 bytes and the dispatcher's `WORKER_ID` word off them: there are a renaming's blocks `B`
and pointer words `P`, footprints `W` and `R`, a claim's steps on a local state `Loc` from `l0`, and the states
`Pre` they are linearizable from, which every memory meets, with every premise of `DrainSpecLinearizable`. -/
theorem fillJob_admissible [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hspec : FillJobSpec rt S off cell) {v : TableVtable} {kind : TableKind} (hk : (v, kind) ∈ tableKinds)
    (T : Nat) (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs)
    (Arena Free : BitVec 64 → Prop)
    (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)])
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i)) :
    let job := fillJob kind y.data vt a.height
    let Inv := FillInv kind y a Arena Free
    let Same := FillSame Arena Free
    let Ready : Claim → DataMem → Prop := fun _ _ ↦ True
    ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop)
      (L : List (BitVec 64)) (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
      (l0 : Claim → Loc) (Pre : DataMem → Prop),
      UpToBlocks (fillEff kind a) Same B P ∧
        JobSpec rt S T tbs off job cell Inv (FillJ kind y a) Ready (fillEff kind a) Same gPowBlocks ∧
        HeapReads (FillJ kind y a) gPowBlocks ∧ Confined (fillEff kind a) W R cell ∧ InvFrame Inv W ∧
        ReadySteps Ready steps ∧ InvSame Same Inv ∧ ReadySame Same Ready ∧
        FreeFrame (fillEff kind a) Inv Ready Free ∧ (∀ w ∈ L, w.toNat % 8 = 0) ∧
        Linearizable Pre Same steps l0 (fillEff kind a) T ∧ ∀ d, Pre d := by
  sorry

end

end ProverAsm.Contract.Layout
