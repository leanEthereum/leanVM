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

variable [XHost] {m : MachineData}

theorem jt_dirs (h : ImageLoaded m) :
    DirsAt m.dmem (Labels.label jtL) (.label jtL :: (List.range 6).map fun t => .word 8 (.label (armLab t))) :=
  Loaded.dirsAt h (by decide +kernel)

/-- **The jump table's words** are the arms' labels. -/
theorem jt_words (h : ImageLoaded m) :
    ∀ t < 6, word m.dmem (jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (armLab t)).toBitVec := by
  intro t ht
  have := DirsAt.words (ls := (List.range 6).map armLab) (by rw [List.map_map]; exact jt_dirs h) t
    (by simpa using ht)
  simpa [jtT] using this

/-- **The jump table is data memory.** -/
theorem jt_map (h : ImageLoaded m) : Mapped m.dmem jtT 48 := by
  have := dirsAt_mapped (ls := (List.range 6).map armLab) (by rw [List.map_map]; exact jt_dirs h)
  simpa [jtT] using this

variable [AllocModel] in
/-- **`JtOk` from the image**, the tables' placement facts given. -/
theorem jtOk_of (h : ImageLoaded m) (nw : NoWrap jtT 48) (w : Apart jtT 48 (Wn m) nWn) (g : Apart jtT 48 base size)
    (hdr : Apart jtT 48 (progP m) 24) (recs : ∀ pc < (ctx m).nops, Apart jtT 48 (opA m pc) 40)
    (mnw : NoWrap mulT 16) (mal : mulT.toNat % 16 = 0) (mw : Apart mulT 16 (Wn m) nWn) (mg : Apart mulT 16 base size)
    (l32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32) (lw : Apart MemCell.lab 24 (Wn m) nWn) (lg : Apart MemCell.lab 24 base size)
    (gnw : NoWrap F128Inv.G 16) (gal : F128Inv.G.toNat % 16 = 0) (gw : Apart F128Inv.G 16 (Wn m) nWn)
    (gg : Apart F128Inv.G 16 base size) (tnw : NoWrap F64Inv.T 128) (tw : Apart F64Inv.T 128 (Wn m) nWn)
    (tg : Apart F64Inv.T 128 base size) (lnw : NoWrap GPow.loT 524288) (hnw : NoWrap GPow.hiT 524288)
    (pmnw : NoWrap GPow.mT 8) (lW : Apart GPow.loT 524288 (Wn m) nWn) (hW : Apart GPow.hiT 524288 (Wn m) nWn)
    (pmW : Apart GPow.mT 8 (Wn m) nWn) (lG : Apart GPow.loT 524288 base size) (hG : Apart GPow.hiT 524288 base size)
    (pmG : Apart GPow.mT 8 base size) (lh : Apart GPow.loT 524288 GPow.hiT 524288)
    (lcnw : NoWrap LanesOfCells.lab 832) (lcw : Apart LanesOfCells.lab 832 (Wn m) nWn)
    (lcg : Apart LanesOfCells.lab 832 base size) (swnw : NoWrap swT 3) (sww : Apart swT 3 (Wn m) nWn)
    (swg : Apart swT 3 base size) (kcnw : NoWrap kcT 416) (kcw : Apart kcT 416 (Wn m) nWn)
    (kcg : Apart kcT 416 base size) (swkc : Apart swT 3 kcT 416) (rcnw : NoWrap (KeccakF.tbl KeccakF.rcL) 192)
    (rcw : Apart (KeccakF.tbl KeccakF.rcL) 192 (Wn m) nWn) (rcg : Apart (KeccakF.tbl KeccakF.rcL) 192 base size) :
    JtOk m :=
  ⟨jt_words h, jt_map h, nw, w, g, hdr, recs, (fieldMul_table h).1, mnw, mal, mw, mg, (fieldMul_table h).2,
    Loaded.bytesAt h (by decide +kernel), l32, lw, lg, Loaded.bytesAt h (by decide +kernel), gnw, gal, gw, gg,
    Loaded.bytesAt h (by decide +kernel), tnw, tw, tg, (gPow_tables h).1, (gPow_tables h).2,
    Loaded.bytesAt h (by decide +kernel), lnw, hnw, pmnw, lW, hW, pmW, lG, hG, pmG, lh,
    Loaded.bytesAt h (by decide +kernel), lcnw, lcw, lcg, Loaded.bytesAt h (by decide +kernel), swnw, sww, swg,
    Loaded.bytesAt h (by decide +kernel), kcnw, kcw, kcg, swkc, (keccakF_tables h).1, rcnw, rcw, rcg⟩

end

end X86.Pilot.ExecScalarsJt
