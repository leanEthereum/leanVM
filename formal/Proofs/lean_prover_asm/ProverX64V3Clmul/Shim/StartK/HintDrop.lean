module

public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The contracts of the hints' drop glues

`OptRHintVecDropSpec` and `RHintVecDropSpec` here are those of `Shim/Start/Callees.lean`, which keep their text, with one more premise and one more clause: the value's
bytes and the jump table `.LJTI12_0` are apart, and the hole is left alone at the return (`HoleKept`). `RHintVecDropSpec.start_of_apart` and
`OptRHintVecDropSpec.start_of_apart` give the pre- and postconditions there for a value apart from the table. `RHintDropSpec` is the contract of the drop that both call.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue (GluePre GluePost VecOk)
open ProverX64V3Clmul.Shim.DecodeOp (u32At)
open ProverX64V3Clmul.Shim.Start (rhintFree RHintTagsOk rhintVecFree rhintVecReads optRHintVecFree optRHintVecReads)

@[expose] public section

/-- `drop_glue::<RHint>`'s jump table `.LJTI12_0`, its 16 entries' 64 bytes. -/
abbrev rhintJt [Kraken.Labels] : BitVec 64 × Nat := ((Kraken.label! ".LJTI12_0").toBitVec, 64)

variable [Host]

/-- **The contract of a drop glue at `entry` that reads `.LJTI12_0`**: `GlueSpec`'s, with the jump
table a second caller object apart from the value's `size` bytes, as `ProgramDropPre` makes the
hint map's table one. A `free` between two reads of the table could otherwise take it. The hole is
left alone (`HoleKept`). -/
def JtGlueSpec (entry : Label) (size : Nat) (ok : DataMem → BitVec 64 → Prop)
    (free : DataMem → BitVec 64 → List (BitVec 64)) (reads : DataMem → BitVec 64 → List HeapBlock)
    (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ bl, Spec (Kraken.label! entry)
    (fun m ↦ ok m.dmem (reg m .rdi) ∧ RelJtAt m.dmem ".LJTI12_0" rhintDropJt ∧
      Apart (reg m .rdi) size rhintJt.1 rhintJt.2 ∧
      GluePre rt S σ [(reg m .rdi, size), rhintJt] (free m.dmem (reg m .rdi))
        (reads m.dmem (reg m .rdi)) bl m)
    (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

/-- `drop_glue::<RHint>` (40 bytes, its tag below 16). -/
def RHintDropSpec := JtGlueSpec ProverX64V3Clmul.Isa.IsaRHintRHint.entryLabel 40
  (fun d a ↦ u32At d a 0 < 16) rhintFree fun _ _ ↦ []

/-- `drop_glue::<Option<Vec<RHint>>>`; it calls `drop_glue::<RHint>`. -/
def OptRHintVecDropSpec := JtGlueSpec ProverX64V3Clmul.Isa.IsaRHintOption.entryLabel 24
  (fun d a ↦ fieldOf d a 0 ≠ 2 ^ 64 - 1 → VecOk d a ∧ RHintTagsOk d a)
  optRHintVecFree optRHintVecReads

/-- `drop_glue::<Vec<RHint>>`; it calls `drop_glue::<RHint>`. -/
def RHintVecDropSpec := JtGlueSpec ProverX64V3Clmul.Isa.IsaRHintVec.entryLabel 24
  (fun d a ↦ VecOk d a ∧ RHintTagsOk d a) rhintVecFree rhintVecReads

end

public section

variable [Host] {rt : Runtime} {S : Nat}

/-- The pre- and postcondition of `Shim/Start/Callees.lean`, for a value apart from the jump table. -/
theorem RHintVecDropSpec.start_of_apart (h : RHintVecDropSpec rt S) (σ : RtState) (bl : List HeapBlock) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintVec.entryLabel)
      (fun m ↦ ((VecOk m.dmem (reg m .rdi) ∧ RHintTagsOk m.dmem (reg m .rdi) ∧ RelJtAt m.dmem ".LJTI12_0" rhintDropJt) ∧
        GluePre rt S σ [(reg m .rdi, 24), Start.rhintJtRegion] (rhintVecFree m.dmem (reg m .rdi))
          (rhintVecReads m.dmem (reg m .rdi)) bl m) ∧
        Apart (reg m .rdi) 24 Start.rhintJtRegion.1 Start.rhintJtRegion.2)
      (GluePost rt S σ bl) := fun m ⟨⟨⟨hv, ht, hj⟩, hg⟩, ha⟩ ↦
  (h σ bl m ⟨⟨hv, ht⟩, hj, ha, hg⟩).mono fun _ ⟨hpc, hsp, hx, _⟩ ↦ ⟨hpc, hsp, hx⟩

/-- The pre- and postcondition of `Shim/Start/Callees.lean`, for a value apart from the jump table. -/
theorem OptRHintVecDropSpec.start_of_apart (h : OptRHintVecDropSpec rt S) (σ : RtState) (bl : List HeapBlock) :
    Spec (Kraken.label! ProverX64V3Clmul.Isa.IsaRHintOption.entryLabel)
      (fun m ↦ (((fieldOf m.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 → VecOk m.dmem (reg m .rdi) ∧ RHintTagsOk m.dmem (reg m .rdi)) ∧
          RelJtAt m.dmem ".LJTI12_0" rhintDropJt) ∧
        GluePre rt S σ [(reg m .rdi, 24), Start.rhintJtRegion] (optRHintVecFree m.dmem (reg m .rdi))
          (optRHintVecReads m.dmem (reg m .rdi)) bl m) ∧
        Apart (reg m .rdi) 24 Start.rhintJtRegion.1 Start.rhintJtRegion.2)
      (GluePost rt S σ bl) := fun m ⟨⟨⟨hv, hj⟩, hg⟩, ha⟩ ↦
  (h σ bl m ⟨hv, hj, ha, hg⟩).mono fun _ ⟨hpc, hsp, hx, _⟩ ↦ ⟨hpc, hsp, hx⟩

end

#guard_axioms RHintVecDropSpec.start_of_apart
#guard_axioms OptRHintVecDropSpec.start_of_apart

end ProverX64V3Clmul.Shim.StartK
