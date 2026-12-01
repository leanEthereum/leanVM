module

public import X86.Auto.BytesOp
public import X86.Pilot.ImageFacts

/-!
# `isa::bytes::op` in the program

`Bytes_op_53f63224`: `BytesOp.spec` at its address, and its two tables from the loaded image (`opTables`), which
`BytesOp.Pre` asks for.
-/

namespace X86.Pilot.ImageFacts

open X86 X86.Code X86.Auto.BytesOp

@[expose] public section

variable [XHostV] {m : MachineData}

/-- **`op`'s tables**: the jump table's six labels, the enum bytes `[0, 1, 2]`. -/
theorem opTables (h : ImageLoaded m) :
    (∀ t < 6, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (tgtL t)).toBitVec) ∧
      BytesAt m.dmem anonT [0, 1, 2] := by
  refine ⟨fun t ht => ?_, Loaded.bytesAt h (by decide +kernel)⟩
  have hd := Loaded.dirsAt h (l := jtL)
    (ds := .label jtL :: (List.range 6).map fun t => .word 8 (.label (tgtL t))) (by decide +kernel)
  have := DirsAt.words (ls := (List.range 6).map tgtL) (by rw [List.map_map]; exact hd) t (by simpa using ht)
  simpa [jtT] using this

end

end X86.Pilot.ImageFacts

namespace X86.Pilot

@[expose] public section

/-- `isa::bytes::op`: `Some(opOfW w)` when the model's checks pass, else `None`. -/
theorem bytesOp [XHostV] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Bytes_op_53f63224.offset) X86.Auto.BytesOp.Pre X86.Auto.BytesOp.Post :=
  X86.Auto.BytesOp.spec (X86.Code.F.Bytes_op_53f63224.placed h)

end

end X86.Pilot
