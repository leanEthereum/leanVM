module

public import X86.Pilot.ImageFacts
public import X86.Pilot.ExecScalarsCuts

/-!
# `cpu::execute::execute_scalars`: the jump table from the loaded image

`.LJTI171_0`'s six words are the arms' labels and its 48 bytes data memory, from `ImageLoaded` (`jt_words`,
`jt_map`); `field::mul`'s table is `G_SPILL` (`ImageFacts.fieldMul_table`). `jtOk_of` gives `JtOk` with the facts the
image does not fix (the tables not wrapping, apart from the stack window, the registry and the program's bytes, the
alignment) taken from the caller; `g_pow`'s tables from `ImageFacts.gPow_tables`, `KECCAK`'s (`CELL_LANES`,
`OutCells::cells`, `KECCAK_CELLS`) decided against the image, Keccak-f's round constants from
`ImageFacts.keccakF_tables`.
-/

namespace X86.Pilot.ExecScalarsJt

open X86 X86.Alloc X86.AllocModel X86.Code X86.Pilot.ImageFacts X86.Pilot.ExecScalarsCuts

@[expose] public section

/-- A table of 8-byte label words is data memory. -/
theorem dirsAt_mapped [Labels] {d : DataMem} : ∀ {ls : List Label} {a : Int64},
    DirsAt d a (ls.map fun l => .word 8 (.label l)) → Mapped d a.toBitVec (8 * ls.length)
  | [], _, _ => fun i hi => absurd hi (by simp)
  | l :: ls, a, ⟨h1, h2⟩ => by
    intro i hi
    by_cases hlt : i < 8
    · have := h1 i (by simpa [leBytesOf] using hlt)
      rw [this]
      rfl
    · have := dirsAt_mapped h2 (i - 8) (by simp at hi; omega)
      rw [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rwa [show 8 + (i - 8) = i by omega] at this

variable [XHostV] {m : MachineData}

variable [AllocModel] in
end

end X86.Pilot.ExecScalarsJt
