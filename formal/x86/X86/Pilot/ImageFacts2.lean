module

public import X86.Pilot.ImageFacts
public import X86.Pilot.NC3BodyS218Ln
public import X86.Pilot.F128Inv
public import X86.Pilot.Transpose64
public import X86.Pilot.PairValuesModel
public import X86.Pilot.MlFoldDefs
public import X86.Pilot.EqTableSerialModel

/-!
# More table facts from the loaded image

As `ImageFacts`, for the tables the program theorems' preconditions still assumed: `embed_run`'s sixteen tables
(`EmbedRun.tabA`), `transpose_bytes`' two (also `pair_values`' `T1`, `T2`), `transpose_bits`' constants
(`NC3BodyS218Ln.Tab`), `F64::inv`'s steps, `F128::inv`'s `G`, `transpose64`'s masks, `GPow`'s bit masks and
`G_SPILL` at `Acc8::reduce`'s label as `pair_values` reads it. `word_img`: a word of an item of byte arrays;
`wordI`, `wordI0`, `wordsI`, `jtI`: words and jump tables with the label from the goal, for any table by `decide`.

`Aligned`: every alignment of a data label the preconditions ask, together; `Aligned.of_atBinary` in any host with
every data item at its address in the binary, `aligned_exists` such a host; `aligned_from hal` any of them.
-/

namespace X86.Pilot.ImageFacts2

open X86 X86.Code X86.Pilot.ImageFacts

@[expose] public section

section

variable [XHostV] {m : MachineData}

/-- **A word of an item of byte arrays**: its eight bytes from `o`, little-endian. -/
theorem word_img (h : ImageLoaded m) (l : Label) (o : Nat) {v : BitVec 64} (hl : o + 8 ≤ (image.bytesOf l).length)
    (hv : BitVec.ofNat 64 (Nat.ofBytes (((image.bytesOf l).drop o).take 8)) = v) :
    word m.dmem ((Labels.label l).toBitVec + BitVec.ofNat 64 o) = v :=
  (word_of_bytesAt ((Loaded.bytesOf h l).drop o) (by simp only [List.length_drop]; omega)).trans hv

/-- **An item's first word.** -/
theorem word_img0 (h : ImageLoaded m) (l : Label) {v : BitVec 64} (hl : 8 ≤ (image.bytesOf l).length)
    (hv : BitVec.ofNat 64 (Nat.ofBytes ((image.bytesOf l).take 8)) = v) : word m.dmem (Labels.label l).toBitVec = v :=
  (word_of_bytesAt (Loaded.bytesOf h l) hl).trans hv

/-- **A word of an item of byte arrays**, its label and offset from the goal. -/
theorem wordI (h : ImageLoaded m) {l : Label} {o : Nat} {v : BitVec 64} (hl : o + 8 ≤ (image.bytesOf l).length)
    (hv : BitVec.ofNat 64 (Nat.ofBytes (((image.bytesOf l).drop o).take 8)) = v) :
    word m.dmem ((Labels.label l).toBitVec + BitVec.ofNat 64 o) = v :=
  word_img h l o hl hv

/-- **An item's first word**, its label from the goal. -/
theorem wordI0 (h : ImageLoaded m) {l : Label} {v : BitVec 64} (hl : 8 ≤ (image.bytesOf l).length)
    (hv : BitVec.ofNat 64 (Nat.ofBytes ((image.bytesOf l).take 8)) = v) : word m.dmem (Labels.label l).toBitVec = v :=
  word_img0 h l hl hv

/-- **An item's words** `0` to `n - 1`. -/
theorem wordsI (h : ImageLoaded m) {l : Label} {n : Nat} {f : Nat → BitVec 64}
    (hc : ∀ t < n, 8 * t + 8 ≤ (image.bytesOf l).length ∧
      BitVec.ofNat 64 (Nat.ofBytes (((image.bytesOf l).drop (8 * t)).take 8)) = f t) :
    ∀ t < n, word m.dmem ((Labels.label l).toBitVec + BitVec.ofNat 64 (8 * t)) = f t :=
  fun t ht => word_img h l (8 * t) (hc t ht).1 (hc t ht).2

/-- **A jump table**: an item of `n` 8-byte label words, word `t` label `labs t`'s address. -/
theorem jtI (h : ImageLoaded m) {l : Label} {n : Nat} (labs : Nat → Label)
    (hd : (image.find l).map (·.1) = some (.label l :: (List.range n).map fun t => .word 8 (.label (labs t)))) :
    ∀ t < n,
      word m.dmem ((Labels.label l).toBitVec + BitVec.ofNat 64 (8 * t)) = (Labels.label (labs t)).toBitVec := by
  intro t ht
  have hd' := Loaded.dirsAt h hd
  have := DirsAt.words (ls := (List.range n).map labs) (by rw [List.map_map]; exact hd') t (by simpa using ht)
  simpa using this

/-- **A prefix of an item's bytes**, its label from the goal. -/
theorem bytesPrefixI (h : ImageLoaded m) {l : Label} {bs : List UInt8}
    (hp : bs.length ≤ (image.bytesOf l).length ∧ (image.bytesOf l).take bs.length = bs) :
    BytesAt m.dmem (Labels.label l).toBitVec bs := fun i hi => by
  have := Loaded.bytesOf h l i (by omega)
  rw [this, List.getElem_of_eq hp.2.symm hi, List.getElem_take]

/-- **`embed_run`'s sixteen tables**, `EmbedRun.Pre`'s `tabAt` (also `NC3BodyS168Defs.B168`'s, `NC4BodyModel2`'s). -/
theorem embedRun_tabs (h : ImageLoaded m) :
    ∀ i < 16, BytesAt m.dmem (EmbedRun.tabA i) (EmbedRunModel.tabB.getD i []) := by
  have hc : ∀ i < 16, (image.find (EmbedRunModel.tabL.getD i "")).bind (constBytes ·.1) =
      some (EmbedRunModel.tabB.getD i []) := by decide +kernel
  exact fun i hi => Loaded.bytesAt h (hc i hi)

/-- **`transpose_bytes`' tables**, `TransposeBytes.Pre`'s `t1At` and `t2At` (also `MapSums`', `BPS298`'s). -/
theorem transposeBytes_tables (h : ImageLoaded m) :
    BytesAt m.dmem TransposeBytes.T1 TransposeBytes.t1Bytes ∧
      BytesAt m.dmem TransposeBytes.T2 TransposeBytes.t2Bytes :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel)⟩

/-- **`transpose_bits`' constants**, `NC3BodyS218Ln.Tab`. -/
theorem nc3_tab (h : ImageLoaded m) : NC3BodyS218Ln.Tab m where
  a5 := word_img0 h ".LCPI.Product_block_sums_9273493d.5" (by decide +kernel) (by decide +kernel)
  b5 := word_img h ".LCPI.Product_block_sums_9273493d.5" 8 (by decide +kernel) (by decide +kernel)
  a6 := word_img0 h ".LCPI.Product_block_sums_9273493d.6" (by decide +kernel) (by decide +kernel)
  b6 := word_img h ".LCPI.Product_block_sums_9273493d.6" 8 (by decide +kernel) (by decide +kernel)
  a3 := word_img0 h ".LCPI.Product_block_sums_9273493d.3" (by decide +kernel) (by decide +kernel)
  b3 := word_img h ".LCPI.Product_block_sums_9273493d.3" 8 (by decide +kernel) (by decide +kernel)
  c3 := word_img h ".LCPI.Product_block_sums_9273493d.3" 16 (by decide +kernel) (by decide +kernel)
  d3 := word_img h ".LCPI.Product_block_sums_9273493d.3" 24 (by decide +kernel) (by decide +kernel)
  a7 := word_img0 h ".LCPI.Product_block_sums_9273493d.7" (by decide +kernel) (by decide +kernel)

/-- **`F64::inv`'s steps**, `F64Inv.Pre`'s `tAt` (also `Dlog`'s, `LogBelow`'s, `ExecDlogAt`'s, `ExecLogAt`'s,
`F128Inv`'s, `Round`'s, `WhirCommit`'s, `NC10RowTab`'s `inv`). -/
theorem f64Inv_steps (h : ImageLoaded m) : BytesAt m.dmem F64Inv.T F64Inv.stepBytes :=
  Loaded.bytesAt h (by decide +kernel)

/-- **`F128::inv`'s `G`**, `F128Inv.Pre`'s `gAt` (also `Round`'s `ivG`). -/
theorem f128Inv_g (h : ImageLoaded m) : BytesAt m.dmem F128Inv.G F128Inv.gBytes :=
  Loaded.bytesAt h (by decide +kernel)

/-- **`transpose64`'s masks**, `Transpose64.Pre`'s `tAt` (also `NC7Inv1.Pre`'s). -/
theorem transpose64_masks (h : ImageLoaded m) : BytesAt m.dmem Transpose64.tbl Transpose64.maskBytes :=
  Loaded.bytesAt h (by decide +kernel)

/-- **`GPow`'s bit masks**, `GPow.Pre`'s `mAt` (also `TableBlocks`', `Leaves`', `LeafCoord`'s, `LayoutOf`'s, ...). -/
theorem gPow_masks (h : ImageLoaded m) : BytesAt m.dmem GPow.mT GPow.mBytes :=
  Loaded.bytesAt h (by decide +kernel)

/-- **`pair_values`' tables**, `PairValuesModel.Pre`'s `t1At`, `t2At`, `tg0` and `tg1`. -/
theorem pairValues_tables (h : ImageLoaded m) :
    BytesAt m.dmem PairValuesModel.T1
        [8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ∧
      BytesAt m.dmem PairValuesModel.T2 [1, 2, 4, 8, 16, 32, 64, 128] ∧
      word m.dmem PairValuesModel.TG = BitVec.ofNat 64 VecLanes.G0 ∧
      word m.dmem (PairValuesModel.TG + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 :=
  ⟨Loaded.bytesAt h (by decide +kernel), Loaded.bytesAt h (by decide +kernel), accReduce_table h⟩

end

/-! ## Alignment -/

section

variable [XHostV]

/-- **Every alignment of a data label the preconditions ask**, in their forms. -/
structure Aligned : Prop where
  fieldMul : FieldMul.tableAddr.toNat % 16 = 0
  t0 : EmbedRun.t0A.toNat % 32 = 0
  tab14 : (EmbedRun.tabA 14).toNat % 32 = 0
  tab15 : (EmbedRun.tabA 15).toNat % 32 = 0
  m0 : (KeccakF.tbl PermuteAvx2.m0L).toNat % 2 ^ 5 = 0
  m1 : (KeccakF.tbl PermuteAvx2.m1L).toNat % 2 ^ 5 = 0
  layerMulAdd : LayerMulAdd.T.toNat % 16 = 0
  tr1 : TransposeBytes.T1.toNat % 32 = 0
  t3 : NC3BodyCuts.t3.toNat % 32 = 0
  f128 : F128Inv.G.toNat % 16 = 0
  mlFold : MlFold.T.toNat % 16 = 0
  eqTable : EqTableSerial.T.toNat % 16 = 0
  pv1 : PairValuesModel.T1.toNat % 32 = 0
  /-- `NC38.T`'s (`eq_table`'s pool task). -/
  nc38 : (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec.toNat % 16 = 0

/-- **The alignments hold where every data item is at its address in the binary.** -/
theorem Aligned.of_atBinary (hb : image.AtBinary) : Aligned where
  fieldMul := hb.aligned (k := 4) (by decide +kernel)
  t0 := hb.aligned (k := 5) (by decide +kernel)
  tab14 := hb.aligned (k := 5) (by decide +kernel)
  tab15 := hb.aligned (k := 5) (by decide +kernel)
  m0 := hb.aligned (by decide +kernel)
  m1 := hb.aligned (by decide +kernel)
  layerMulAdd := hb.aligned (k := 4) (by decide +kernel)
  tr1 := hb.aligned (k := 5) (by decide +kernel)
  t3 := hb.aligned (k := 5) (by decide +kernel)
  f128 := hb.aligned (k := 4) (by decide +kernel)
  mlFold := hb.aligned (k := 4) (by decide +kernel)
  eqTable := hb.aligned (k := 4) (by decide +kernel)
  pv1 := hb.aligned (k := 5) (by decide +kernel)
  nc38 := hb.aligned (k := 4) (by decide +kernel)

end

/-- An alignment of a data label, from `Aligned` (`h`). -/
macro "aligned_from " h:term:max : tactic => `(tactic| first
  | exact ($h).fieldMul | exact ($h).t0 | exact ($h).tab14 | exact ($h).tab15 | exact ($h).m0 | exact ($h).m1
  | exact ($h).layerMulAdd | exact ($h).tr1 | exact ($h).t3 | exact ($h).f128 | exact ($h).mlFold
  | exact ($h).eqTable | exact ($h).pv1 | exact ($h).nc38)

/-- **A host of the program with every alignment**: the one with every data item at its address in the binary. -/
theorem aligned_exists : ∃ H : XHost, H.prog = prog ∧ (letI := H; Aligned) := by
  obtain ⟨H, hp, hb⟩ := host_exists
  exact ⟨noExt H, hp, @Aligned.of_atBinary (@XHostV.ofTrap (noExt H)) hb⟩

end

end X86.Pilot.ImageFacts2
