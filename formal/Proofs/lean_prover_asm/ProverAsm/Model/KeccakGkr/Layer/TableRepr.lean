module

public import ProverAsm.Model.KeccakGkr.Layer.Table
public import ProverAsm.Model.KeccakGkr.Layer.SkipInit

/-!
# The table's first pass stands for the statement's pack rows

`tablePass` writes a block's two group rows at the bit-level challenges `cs` and pads each
segment with the padding block's first group row. On a witness that holds the statement's masks
(`BlocksHold`), row `z` of the table is `T z`, the statement's pack rows `16z .. 16z + 15` folded
at `eq(cs)` (`tableRows`):

* `tableWrite_eq`: a written row is `T` at its index, by `polyAt_embedAt`;
* `tablePads_eq`: a padding row is `T` at every index past the written rows, by `padding` and
  `padUniform`;
* `tablePass_repr`, `tablePass_values`: the table `tablePass` returns stands for `T`, and its values
  are `pass`'s on the layout, so `passSums_eq` and `pass_table` apply.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The statement's pack rows `16z .. 16z + 15` folded at `eq(cs)`. -/
def tableRows (masks : Array (Array ℕ)) (s : E) (cs : List E) (z j : ℕ) : E :=
  ∑ q ∈ Finset.range 16, (eqTable cs).getD q 0 *
    (packStart masks (keccakInstanceWeights s) []).get (16 * z + q) j

/-- `tablePass`'s rows written: row `r` of `segment` is group `r mod 2` of block `r / 2`. -/
def tableWrite (W : LayerWitness) (step : ℕ) (s : E) (cs : List E) (segment r : ℕ) : Row :=
  groupRow s (eqTable cs) (W.layer ((W.rounds step).getD segment 0) (r / 2)) (r % 2)

/-- `tablePass`'s padding rows. -/
def tablePads (W : LayerWitness) (step : ℕ) (s : E) (cs : List E) (padsIn : Array Row) :
    Array Row :=
  Array.ofFn (n := 2 ^ W.shape.segLog) fun m ↦
    if m.val < (W.rounds step).length then
      if W.written < W.shape.nBlocks then
        groupRow s (eqTable cs) (W.layer ((W.rounds step).getD m.val 0) W.written) 0
      else padsIn.getD m.val #[]
    else Array.replicate keccakBits 0

/-- The layout of the table: `2` rows a block, the written blocks' rows live. -/
def tableLayout (W : LayerWitness) : Rows := ⟨2 * W.shape.nBlocks, 2 * W.written, 2 ^ W.shape.segLog⟩

theorem segLog_two {W : LayerWitness} (h : W.shape.segments = 2) : 2 ^ W.shape.segLog = 2 := by
  rw [Shape.segLog, h]; rfl

theorem length_rounds_two {W : LayerWitness} (h : W.shape.segments = 2) (step : ℕ) :
    (W.rounds step).length = 2 := by
  rw [length_rounds, h]

/-- **`tablePass` is a pass** over its padding rows and written rows, on the table's layout. -/
theorem tablePass_eq {W : LayerWitness} (h2 : W.shape.segments = 2) (step : ℕ) (rd : RoundData)
    (s : E) (cs point : List E) (padsIn : Array Row) :
    tablePass W (W.rounds step) rd s cs point (tableLayout W) padsIn =
      ((pass rd (tableLayout W) (tablePads W step s cs padsIn) point (tableWrite W step s cs)).1,
        tablePads W step s cs padsIn,
        (pass rd (tableLayout W) (tablePads W step s cs padsIn) point (tableWrite W step s cs)).2) := by
  have hto : ({ tableLayout W with segments := (W.rounds step).length } : Rows) = tableLayout W := by
    rw [length_rounds_two h2, tableLayout, segLog_two h2]
  unfold tablePass
  dsimp only
  rw [hto]
  rfl

/-- A group row of a block, at a position: the statement's pack rows of the block's group, folded. -/
theorem groupRow_getD {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (s : E) (cs : List E) {m g half j : ℕ} (hm : m < 2)
    (hg : g < W.shape.nBlocks) (hh : half < 2) (hj : j < 1600) :
    (groupRow s (eqTable cs) (W.layer (W.shape.round m step) g) half).getD j 0 =
      tableRows masks s cs (2 * (W.shape.nBlocks * m + g) + half) j := by
  rw [groupRow, getD_ofFn_lt _ (show j < keccakBits from hj), sumRange_eq, tableRows]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq := Finset.mem_range.1 hq
  rw [show embedBits = 24 from rfl, show groupPacks = 16 from rfl,
    polyAt_embedAt hP h s hm hg hh hq hj, Nat.add_comm q]

/-- **A written row of the table is `T` at its index.** -/
theorem tableWrite_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (s : E) (cs : List E) {seg r j : ℕ} (hseg : seg < 2)
    (hr : r < 2 * W.written) (hj : j < 1600) :
    (tableWrite W step s cs seg r).getD j 0 =
      tableRows masks s cs (r + (tableLayout W).m * seg) j := by
  rw [tableWrite, getD_rounds W step (by rw [h.segments]; exact hseg),
    groupRow_getD hP h s cs hseg (by have := h.written_le; omega) (Nat.mod_lt _ (by decide)) hj,
    tableLayout]
  congr 1
  have := Nat.div_add_mod r 2
  simp only
  ring_nf
  omega

/-- **A padding row of the table is `T` at every index past the written rows.** -/
theorem tablePads_eq {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (s : E) (cs : List E) (padsIn : Array Row) {seg r j : ℕ}
    (hseg : seg < 2) (hr1 : 2 * W.written ≤ r) (hr2 : r < 2 * W.shape.nBlocks) (hj : j < 1600) :
    ((tablePads W step s cs padsIn).getD seg #[]).getD j 0 =
      tableRows masks s cs (r + (tableLayout W).m * seg) j := by
  have hw : W.written < W.shape.nBlocks := by omega
  have hg : r / 2 < W.shape.nBlocks := by omega
  rw [tablePads, getD_ofFn_lt _ (by rw [segLog_two h.segments]; exact hseg)]
  simp only [length_rounds_two h.segments, hseg, ↓reduceIte, hw]
  rw [getD_rounds W step (by rw [h.segments]; exact hseg)]
  rw [groupRow, getD_ofFn_lt _ (show j < keccakBits from hj), sumRange_eq, tableRows]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq := Finset.mem_range.1 hq
  have hidx : 16 * (r + 2 * W.shape.nBlocks * seg) + q =
      q + 16 * (2 * (W.shape.nBlocks * seg + r / 2) + r % 2) := by
    have := Nat.div_add_mod r 2
    ring_nf
    omega
  rw [tableLayout, hidx, ← polyAt_embedAt hP h s hseg hg (Nat.mod_lt _ (by decide)) hq hj,
    h.padding seg hseg (r / 2) (by omega) hg, show embedBits = 24 from rfl,
    show groupPacks = 16 from rfl, Nat.mul_zero, Nat.zero_add, embedAt, embedAt,
    h.padUniform hw seg hseg q (by omega) j hj,
    h.padUniform hw seg hseg (16 * (r % 2) + q) (by omega) j hj]

/-- **The table `tablePass` returns stands for `T`**, the statement's folded pack rows. -/
theorem tablePass_repr {W : LayerWitness} {step P : ℕ} {masks : Array (Array ℕ)} (hP : 5 ≤ P)
    (h : BlocksHold W step P masks) (rd : RoundData) (s : E) (cs point : List E)
    (padsIn : Array Row) :
    TableRepr (tableRows masks s cs) (tableLayout W)
      (tablePass W (W.rounds step) rd s cs point (tableLayout W) padsIn).1
      (tablePass W (W.rounds step) rd s cs point (tableLayout W) padsIn).2.1 := by
  rw [tablePass_eq h.segments]
  refine pass_table rd _ point _ ?_ ?_ ?_
  · show 2 * W.written ≤ 2 * W.shape.nBlocks
    have := h.written_le; omega
  · intro seg hseg r hr j hj
    rw [show (tableLayout W).segments = 2 from segLog_two h.segments] at hseg
    exact tableWrite_eq hP h s cs hseg hr hj
  · intro seg hseg r hr1 hr2 j hj
    rw [show (tableLayout W).segments = 2 from segLog_two h.segments] at hseg
    exact tablePads_eq hP h s cs padsIn hseg hr1 hr2 hj

/-- **The values `tablePass` returns** are `pass`'s on the table's layout, its padding rows and its
written rows, which stand for `T` (`tableWrite_eq`, `tablePads_eq`). -/
theorem tablePass_values {W : LayerWitness} (h2 : W.shape.segments = 2) (step : ℕ)
    (rd : RoundData) (s : E) (cs point : List E) (padsIn : Array Row) :
    (tablePass W (W.rounds step) rd s cs point (tableLayout W) padsIn).2.2 =
      (pass rd (tableLayout W) (tablePads W step s cs padsIn) point (tableWrite W step s cs)).2 := by
  rw [tablePass_eq h2]

end

end ProverAsm.Model.KeccakGkr.Layer
