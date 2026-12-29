module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Join
public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Entry
public import ProverAsm.Bus.X64.LayoutOf.Tail.Drift.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Table
public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Tables
public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Stack
public import ProverAsm.Bus.X64.LayoutOf.Tail.CoordsDrop.Spec
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffMain
public import ProverAsm.Bus.X64.LayoutOf.Fn.BcBlock
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.X64.GrowOneCopies
import ProverAsm.Heavy

/-!
# The callees of `layout_of`

`calL`: the callees' contracts (`CalL`), from the placement of their code and the runtime's contracts. Open:
`tables()` (`TablesImageSpec`). `layoutOf_format'`: the contract of `layout_of` from them.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutOf.Body (GrowTo)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Tail.Extend (ResCapTo)
open ProverAsm.Bus.X64.LayoutOf.Tail.Pairs (stackTo_code)
open ProverAsm.Runtime.X64.Reserve (reserve_cap_relabel)

@[expose] public section

/-- **The code of `layout_of`'s callees** is in the program. -/
structure PlacedL [Host] : Prop where
  grow : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k
  reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  finish : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k
  reserveV : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveVerifier.code k
  finishV : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  bytecode : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutOfClosure2.code k
  offset : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutOffsetCoords.code k
  coordMap : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordMap.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Bus.LeafBlockMap.code k
  count1 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns5.code k
  count2 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns.code k
  count3 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns2.code k
  count4 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns3.code k
  count5 : ∃ k, Placed ProverX64V3Clmul.Witness.TableCountColumns4.code k
  dropPairs : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec22.code k
  dropTable : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable2.code k
  dropForms : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormVec4.code k
  dropMap : ∃ k, Placed ProverX64V3Clmul.Verifier.MapBTreeMap.code k
  driftMain : ∃ k, Placed ProverX64V3Clmul.Verifier.PairDriftsortMain.code k
  drift : ∃ k, Placed ProverX64V3Clmul.Verifier.SortByClosure03.code k
  dropTables : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutTableTable3.code k
  dropFlushes : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFlushesFlushes.code k
  dropForm2 : ∃ k, Placed ProverX64V3Clmul.Verifier.LayoutFormForm2.code k
  fromIter : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordFromIter.code k
  coordVec : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k
  offsets : ∃ k, Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k
  insertion : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code k
  sortMain : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code k
  quick : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code k
  driftSort : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code k
  sort0 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k
  sort2 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k
  sort3 : ∃ k, Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code k

end

public section

variable [Host] {rt : Runtime} {S Sr Sc : Nat}

/-- **The growth by a bound**: its only stop is a failed allocation. -/
theorem resCapTo {n k kf : Nat} (hp : Placed ProverX64V3Clmul.Runtime.ReserveCore.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 128 ≤ S) (hn : 0 < n) : ResCapTo AllocStop rt S n := fun σ h m ⟨h1, h2, h3⟩ ↦
  (reserve_cap_relabel id (by rwa [NativeRustcX64.Sym.map_relabel_id])
    (ProverAsm.Runtime.X64.FinishGrow.fgSpecQ_of_fgSpec (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre
      (S := Sr + 80) (Nat.le_refl _)) (Nat.dvd_refl 8)) rfl (by omega) hn (by decide) σ h m h1 h2 h3).mono
    fun _ hs ↦ hs.imp_right fun ⟨h4, h5⟩ ↦ .inr ⟨h4, h5⟩

/-- **The callees' contracts**: `Sr` bytes of stack for the runtime's functions. -/
theorem calL (P : PlacedL) (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr) (htab : TablesImageSpec rt Sc)
    (h1 : Sr + 22128 ≤ Sc) (h2 : 23408 ≤ Sc) : CalL AtStop rt Sc := by
  obtain ⟨⟨p1, P1⟩, ⟨p2, P2⟩, ⟨p3, P3⟩, ⟨p4, P4⟩, ⟨p5, P5⟩, ⟨p6, P6⟩, ⟨p7, P7⟩, ⟨p8, P8⟩, ⟨p9, P9⟩, ⟨c1, C1⟩, ⟨c2, C2⟩,
    ⟨c3, C3⟩, ⟨c4, C4⟩, ⟨c5, C5⟩, ⟨q1, Q1⟩, ⟨q2, Q2⟩, ⟨q3, Q3⟩, ⟨q4, Q4⟩, ⟨q5, Q5⟩, ⟨q6, Q6⟩, ⟨r1, R1⟩, ⟨r2, R2⟩,
    ⟨r3, R3⟩, ⟨r4, R4⟩, ⟨r5, R5⟩, ⟨r6, R6⟩, ⟨r7, R7⟩, ⟨s1, S1⟩, ⟨s2, S2⟩, ⟨s3, S3⟩,
    ⟨s4, S4⟩, ⟨s5, S5⟩, ⟨s6, S6⟩⟩ := P
  have hst : ∀ {e : Int64} {A : MachineData → Prop} {B : MachineData → MachineData → Prop},
      Body.SpecTo AllocStop e A B → Body.SpecTo AtStop e A B := fun h m hm ↦
    (h m hm).mono fun _ h ↦ h.imp_right AllocStop.atStop
  have hres : ∀ n, 0 < n → ResCapTo AtStop rt (Sr + 128) n := fun n hn σ h ↦
    hst (resCapTo P2 P3 hmal hre (Nat.le_refl _) hn σ h)
  exact
    { ext := Extend.extTo P9 (Off.offTo P7 P8 (h := 2) (S := 592) (by decide)) hfree (hres 40 (by decide)) (by omega)
        (by omega) (by omega)
      cc := CountColumns.countColumns_spec C1 C2 C3 C4 C5
      res := fun σ h ↦ hst (resCapTo P2 P3 hmal hre (by omega) (by decide) σ h)
      mal := hmal.up (by omega)
      cal := hcal.up (by omega)
      offs := Off.offTo P7 P8 (by omega)
      dropP := CoordsDrop.dropPairsTo Q1 (by omega)
      free := hfree.up (by omega)
      grow := fun σ h m hm ↦ ProverAsm.Runtime.X64.GrowOneCopies.block_spec P1
        (ProverAsm.Runtime.X64.FinishGrow.fg_spec P3 hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega) σ h m hm
      bc := Bc.bcTo P6 (fun _ ↦ AllocStop.atStop) (hmal.up (Nat.le_add_right Sr 128)) (fun σ h ↦
        hst (resTo_alloc P2 P3 hmal hre (Nat.le_refl _) (by decide) σ h)) (by omega)
      tab := tabTo htab fun _ h ↦ h
      from_ := fun fss s σ ↦ hst (FromIter.fromTo R4 R5 hmal hre hfree (by omega) fss s σ)
      dropT := TableDrop.dropTableTo Q2 Q3 hfree (by omega)
      dropTs := TablesDrop.dropTablesTo R1 R2 R3 hfree (by omega)
      resV := ProverAsm.Runtime.X64.ReserveVerifier.reserve_verifier_alloc P4 P5 hmal hre (by omega) (by decide)
      stk := stackTo_code (Sc := max Sr 1280) (fun _ ↦ AllocStop.atStop) R6 R7 S1 S2 S3 S4 S5 S6 hmal hcal hfree
        (hcpy.up (Nat.le_max_left _ _)) (Nat.le_max_right _ _) (by omega) (by omega)
      sort := Drift.Main.sortedTo Q5 Q6 (by omega)
      cpy := hcpy.up (by omega)
      mov := hmov.up (by omega)
      dropM := MapDrop.dropMapTo Q4 hfree (by omega) }

/-- **`layout_of` meets `LayoutOfFormatSpec`** for `S` bytes of stack: 912 for its frame, and what its callees take.
Open: `tables()`. -/
theorem layoutOf_format' {k : Nat} (hp : Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) (P : PlacedL)
    (hmal : MallocSpec rt Sr) (hcal : CallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hcpy : MemcpySpec Sr) (hmov : MemmoveSpec Sr) (htab : TablesImageSpec rt Sc)
    (h1 : Sr + 22128 ≤ Sc) (h2 : 23408 ≤ Sc) (hS : Sc + 912 ≤ S) :
    LayoutOfFormatSpec rt S :=
  layoutOf_format hp hS (calL P hmal hcal hre hfree hcpy hmov htab h1 h2)

end

#guard_axioms layoutOf_format'

end ProverAsm.Bus.X64.LayoutOf.Tail.End
