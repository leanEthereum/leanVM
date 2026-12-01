module

public import X86.Code.HostExists
public import X86.Pilot.KeccakF
public import X86.Pilot.FieldMul
public import X86.Pilot.AccReduce
public import X86.Pilot.EmbedRunFrame
public import X86.Pilot.PermuteAvx2
public import X86.Pilot.HashManyModel
public import X86.Pilot.ColKappa
public import X86.Pilot.CoordSpec
public import X86.Pilot.LeafCoordSpec
public import X86.Pilot.GPow
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.TransposeBytes
public import X86.Pilot.ExecErrorNewWalks
public import X86.Sym.ByteChain

/-!
# Table facts from the loaded image

The read-only tables the contracts assume, from `X86.Code.ImageLoaded` alone, each decided against the program's data
(`X86.Loaded.bytesAt`): Keccak-f's round constants, ρ's and π's tables (`KeccakF.Pre`'s `rcAt`, `rhoAt`, `piAt`),
`G_SPILL` at `field::mul`'s label (`FieldMul.prod`'s table) and at `Acc8::reduce`'s (`MessageModel.Pre`'s `t0`,
`t1`), `embed_run`'s first table (`EmbedRun.Pre`'s `tAt`), the permutation's masks (`PermuteAvx2.Pre`'s `m0At`,
`m1At`, shared by `HashMany`, `FirstNonce`, `GrindTask`, `KeccakOutputs`), `HashMany`'s end word, `ColKappa`'s four
tables, the jump tables of `Coord` and `LeafCoord` (8-byte label words, `DirsAt.words`), `g_pow`'s two tables
(`GPow.loT`, `GPow.hiT`) and `ExecError::new`'s name. Any other item: `Loaded.bytesOf` (memory at a label holds the
program's data there), e.g. `xmul::CONSTANTS` (`xmul_constants`), whose contracts still read the bytes as memory.
`aligned_together`: every alignment a contract asks of a data label holds in one host, the one with every data item at
its address in the binary.
-/

namespace X86.Pilot.ImageFacts

open X86 X86.Code X86.Pilot.VecLanes

@[expose] public section

/-- `G_SPILL`'s bytes: `G0` then `G1`, little-endian. -/
def gSpill : List UInt8 := KeccakF.leBytes 8 G0 ++ KeccakF.leBytes 8 G1

/-- A word over known bytes: their first eight, little-endian. -/
theorem word_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (hl : 8 ≤ bs.length) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes (bs.take 8)) := by
  rw [word_eq fun i hi => by rw [h i (by omega)]; rfl]
  congr 2
  refine List.ext_getElem (by simp; omega) fun i h1 _ => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take]
  rw [h i (by omega)]
  rfl

/-- `G_SPILL`'s two words over its bytes. -/
theorem gSpill_words {d : DataMem} {a : BitVec 64} (h : BytesAt d a gSpill) :
    word d a = BitVec.ofNat 64 G0 ∧ word d (a + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1 :=
  ⟨(word_of_bytesAt h (by decide)).trans (by decide), (word_of_bytesAt (h.drop 8) (by decide)).trans (by decide)⟩

/-- Eight little-endian bytes of a word are the word. -/
theorem ofBytes_leBytesOf (v : BitVec 64) : Nat.ofBytes (leBytesOf 8 v) = v.toNat := by
  have hv := v.isLt
  have hu : ∀ x, (UInt8.ofNat x).toNat = x % 256 := fun _ => UInt8.toNat_ofNat
  simp only [leBytesOf, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Nat.ofBytes, List.foldr_cons, List.foldr_nil, hu]
  omega

/-- **A table of 8-byte label words**: word `t` is label `t`'s address. -/
theorem DirsAt.words [Labels] {d : DataMem} : ∀ {ls : List Label} {a : Int64},
    DirsAt d a (ls.map fun l => .word 8 (.label l)) → ∀ t (ht : t < ls.length),
      word d (a.toBitVec + BitVec.ofNat 64 (8 * t)) = (Labels.label ls[t]).toBitVec
  | [], _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | l :: ls, a, ⟨h1, h2⟩, t, ht => by
    cases t with
    | zero =>
      have hw := word_of_bytesAt h1 (by simp [leBytesOf])
      rw [List.take_of_length_le (by simp [leBytesOf]), ofBytes_leBytesOf, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at hw
      simpa [ConstExpr.interp] using hw
    | succ t =>
      have := DirsAt.words h2 t (by simpa using ht)
      rw [toBitVec_add_ofNat, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [show 8 * (t + 1) = 8 + 8 * t by omega]
      simpa using this

section

variable [XHostV] {m : MachineData}

/-- **Keccak-f's tables**, `KeccakF.Pre`'s `rcAt`, `rhoAt` and `piAt`. -/
theorem keccakF_tables (h : ImageLoaded m) :
    BytesAt m.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes ∧
      BytesAt m.dmem (KeccakF.tbl KeccakF.rhoL) KeccakF.rhoBytes ∧
      BytesAt m.dmem (KeccakF.tbl KeccakF.piL) KeccakF.piBytes :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel)⟩

/-- **`field::mul`'s table is `G_SPILL`**: mapped, and the product `FieldMul.Post` states is by `G_SPILL`. -/
theorem fieldMul_table (h : ImageLoaded m) :
    Mapped m.dmem FieldMul.tableAddr 16 ∧
      word128 m.dmem FieldMul.tableAddr = BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 := by
  have hb : BytesAt m.dmem FieldMul.tableAddr gSpill := Loaded.bytesAt h (by decide +kernel)
  obtain ⟨h0, h1⟩ := gSpill_words hb
  exact ⟨Mapped.of_bytesAt hb, by rw [word128, h0, h1]⟩

/-- **`Acc8::reduce`'s table is `G_SPILL`**, `MessageModel.Pre`'s `t0` and `t1`. -/
theorem accReduce_table (h : ImageLoaded m) :
    word m.dmem AccReduce.T = BitVec.ofNat 64 G0 ∧
      word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1 :=
  gSpill_words (Loaded.bytesAt h (by decide +kernel))

/-- **`embed_run`'s first table**, `EmbedRun.Pre`'s `tAt`. -/
theorem embedRun_t0 (h : ImageLoaded m) : BytesAt m.dmem EmbedRun.t0A EmbedRunModel.t0B :=
  Loaded.bytesAt h (by decide +kernel)

/-- **The permutation's masks**, `PermuteAvx2.Pre`'s `m0At` and `m1At`. -/
theorem permute_masks (h : ImageLoaded m) :
    BytesAt m.dmem (KeccakF.tbl PermuteAvx2.m0L) (PermuteAvx2.maskBytes 1) ∧
      BytesAt m.dmem (KeccakF.tbl PermuteAvx2.m1L) (PermuteAvx2.maskBytes 7) :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel)⟩

/-- **`HashMany`'s end word**, `HashMany.Pre`'s `eAt`. -/
theorem hashMany_end (h : ImageLoaded m) : BytesAt m.dmem (KeccakF.tbl HashMany.endL) HashMany.endBytes :=
  Loaded.bytesAt h (by decide +kernel)

/-- **`ColKappa`'s tables**, `ColKappa.Pre`'s `bAt`, `wAt`, `pAt` and `qAt`. -/
theorem colKappa_tables (h : ImageLoaded m) :
    BytesAt m.dmem (ColKappa.tb ColKappa.t8L) ColKappa.basesBytes ∧
      BytesAt m.dmem (ColKappa.tb ColKappa.t9L) ColKappa.widthsBytes ∧
      BytesAt m.dmem (ColKappa.tb ColKappa.c2L) ColKappa.c2Bytes ∧
      BytesAt m.dmem (ColKappa.tb ColKappa.c3L) ColKappa.c3Bytes :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel),
    Loaded.bytesAt h (by decide +kernel)⟩

/-- **`coord`'s jump table**, `Coord.Pre`'s `jt`. -/
theorem coord_jt (h : ImageLoaded m) :
    ∀ t < 5, word m.dmem (Coord.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (Coord.jtLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := Coord.jtL)
    (ds := .label Coord.jtL :: (List.range 5).map fun t => .word 8 (.label (Coord.jtLab t))) (by decide +kernel)
  have := DirsAt.words (ls := (List.range 5).map Coord.jtLab) (by rw [List.map_map]; exact hd) t (by simpa using ht)
  simpa [Coord.jtT] using this

/-- **`leaf_coord_at`'s jump table**, `LeafCoord.Pre`'s `jt`. -/
theorem leafCoord_jt (h : ImageLoaded m) :
    ∀ t < 7, word m.dmem (LeafCoord.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (LeafCoord.jtLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := LeafCoord.jtL)
    (ds := .label LeafCoord.jtL :: (List.range 7).map fun t => .word 8 (.label (LeafCoord.jtLab t)))
    (by decide +kernel)
  have := DirsAt.words (ls := (List.range 7).map LeafCoord.jtLab) (by rw [List.map_map]; exact hd) t
    (by simpa using ht)
  simpa [LeafCoord.jtT] using this

/-- **`g_pow`'s tables are `G_LOW` and `G_HIGH`** (`X86.Tables`), which `GPow`, `Leaves` and `LeafCoord` read. -/
theorem gPow_tables (h : ImageLoaded m) :
    BytesAt m.dmem GPow.loT X86.Tables.gLow.data.toList ∧ BytesAt m.dmem GPow.hiT X86.Tables.gHigh.data.toList :=
  ⟨by simpa [GPow.loT] using Loaded.bytesAt h (l := GPow.loL) (bs := X86.Tables.gLow.data.toList ++ []) rfl,
    by simpa [GPow.hiT] using Loaded.bytesAt h (l := GPow.hiL) (bs := X86.Tables.gHigh.data.toList ++ []) rfl⟩

/-- **`xmul::CONSTANTS` are the program's**: all 1536 bytes, which `XmulXAt` and `NC28Model` read as memory. -/
theorem xmul_constants (h : ImageLoaded m) :
    BytesAt m.dmem XmulXAt.T (image.bytesOf XmulXAt.cL) ∧ (image.bytesOf XmulXAt.cL).length = 1536 :=
  ⟨Loaded.bytesOf h _, by decide +kernel⟩

/-- **`ExecError::new`'s name**, `"<unknown fn>"`. -/
theorem execErrorNew_anon (h : ImageLoaded m) :
    BytesAt m.dmem (Labels.label ExecErrorNew.anonL).toBitVec "<unknown fn>".toUTF8.data.toList :=
  Loaded.bytesAt h (by decide +kernel)

end

/-- A host with no external function. -/
@[instance_reducible] def noExt (H : Host) : XHost where
  toHost := H
  ext _ := none
  ext_trap _ _ h := nomatch h

/-- **Every alignment the contracts ask of a data label holds together**, in the host with every data item at its
address in the binary (no host of the program before had `field::mul`'s with `embed_run`'s): `FieldMul.Pre`'s (also
`FieldAxpy`, `InduceBasisTask`), `EmbedRun.Pre`'s three, `PermuteAvx2.Pre`'s two (also `HashMany`, `FirstNonce`,
`GrindTask`, `KeccakOutputs`), `LayerMulAdd`'s and `TransposeBytes`'s. Alignment is the layout's alone: any external
functions give the same. -/
theorem aligned_together : ∃ H : XHost, H.prog = prog ∧
    (letI := H; FieldMul.tableAddr.toNat % 2 ^ 4 = 0 ∧ EmbedRun.t0A.toNat % 2 ^ 5 = 0 ∧
      (EmbedRun.tabA 14).toNat % 2 ^ 5 = 0 ∧ (EmbedRun.tabA 15).toNat % 2 ^ 5 = 0 ∧
      (KeccakF.tbl PermuteAvx2.m0L).toNat % 2 ^ 5 = 0 ∧ (KeccakF.tbl PermuteAvx2.m1L).toNat % 2 ^ 5 = 0 ∧
      LayerMulAdd.T.toNat % 2 ^ 4 = 0 ∧ TransposeBytes.T1.toNat % 2 ^ 5 = 0) := by
  obtain ⟨H, hp, hb⟩ := host_exists
  exact ⟨noExt H, hp, hb.aligned (by decide +kernel), hb.aligned (by decide +kernel), hb.aligned (by decide +kernel),
    hb.aligned (by decide +kernel), hb.aligned (by decide +kernel), hb.aligned (by decide +kernel),
    hb.aligned (by decide +kernel), hb.aligned (by decide +kernel)⟩

end

end X86.Pilot.ImageFacts
