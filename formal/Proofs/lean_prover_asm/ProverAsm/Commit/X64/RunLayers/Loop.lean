module

public import ProverAsm.Commit.X64.RunLayers.Memcpy
public import ProverAsm.Commit.X64.RunLayers.Rows

/-!
# `run_layers`' fused closures: the loop's regions

From the loop over the groups on, a fused closure's block (`Blocks`: its `Shape`, the source) is
outer memory and the heap (`OutBlk`, `HBlk`). A loop cut's regions are the setup's `R` (a
`RegOk` list: the pushes' frame `0`, the frame `4`, regions off the stack), then chunks of the
block's rows, born and writable, or of the source's block, read-only.

- `blk_same`, `At2.toB`: a cut of the setup as a cut of the loop, the block as at the entry.
- `fresh_lp`, `fresh_chunks`: a loop cut's new regions.
- `rows_of_scr`, `src_same`: the block and the source's block across a leaf.
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- **A fused closure's block and source**: its shape `shape` at `blk`, `be` words; the source
`src`, where the closure reads the block when there is one: not null, not wrapping, its block data
memory off the stack apart from the block. -/
class Blocks {α : Type} (pre : Nat → α → MachineData → Prop) (blk : outParam (α → BitVec 64))
    (be : outParam (α → Nat))
    (shape : outParam (α → Shape)) (src : outParam (α → Option (BitVec 64 × Nat))) : Prop where
  blk_eq : ∀ a, (shape a).blk = blk a
  be_eq : ∀ a, (shape a).be = be a
  in_none : ∀ a, src a = none → (shape a).inPtr + BitVec.ofNat 64 (8 * (shape a).start) = blk a
  in_some : ∀ a {p len}, src a = some (p, len) → (shape a).inPtr = p
  src_ok : ∀ {S a m p len}, pre S a m → src a = some (p, len) →
    p ≠ 0 ∧ NoWrap p (8 * len) ∧ (shape a).start + be a ≤ len ∧
      Mapped m.dmem ((shape a).srcBlk p) (8 * be a) ∧ OffStack m S ((shape a).srcBlk p) (8 * be a) ∧
      Apart ((shape a).srcBlk p) (8 * be a) (blk a) (8 * be a)

/-- The ghosts from `m` on, kept by an edge that sets only ghosts below `m`. -/
theorem gOf_above [Kraken.Labels] {E : Env} {m j : Nat} (hj : m ≤ j) :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, q.1 < m) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_above (E := E) hj (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (by omega)]
    exact ih

/-- A ghost an edge does not set: kept. -/
theorem gOf_not_mem [Kraken.Labels] {E : Env} {j : Nat} :
    ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, q.1 ≠ j) → gOf σ E j = E.vars j
  | [], _ => rfl
  | q :: σ, hσ => by
    have h1 := hσ q List.mem_cons_self
    have ih := gOf_not_mem (E := E) (σ := σ) fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq')
    unfold gOf sv at ih ⊢
    simp only [List.lookup, show (j == q.1) = false from beq_false_of_ne (Ne.symm h1)]
    exact ih

/-- A word below a literal, from the code's test. -/
theorem ult_ofNat {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {y : Nat}
    (hy : y < 2 ^ 64) (b : Bool) (hb : CmpOp.apply .ult .W64 x (BitVec.ofNat 64 y) = b) :
    n < y ↔ b = true := by
  rw [ult64, hx, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hy] at hb
  subst hb
  simp

/-- A word tested for zero, as the code tests a row's pointer. -/
theorem and_zero {x : BitVec 64} (b : Bool)
    (hb : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = b) :
    x = 0 ↔ b = true := by
  rw [eq64, and64, BitVec.and_self] at hb
  subst hb
  simp

/-- **A loop's measure**: group `i` of `q` weighs `q - i` times a width `W` above every position,
less its position `p`. -/
def grpMeasure (q W i p : Nat) : Nat := (q - i) * W + (W - 1 - p)

/-- **On in a group.** -/
theorem grpMeasure_same {q W i p p' : Nat} (hp : p < p') (hW : p + 1 < W) :
    grpMeasure q W i p' < grpMeasure q W i p := by
  unfold grpMeasure
  omega

/-- **The next group.** -/
theorem grpMeasure_next {q W i : Nat} (hi : i < q) (hW : 0 < W) (p p' : Nat) :
    grpMeasure q W (i + 1) p' < grpMeasure q W i p := by
  unfold grpMeasure
  rw [show q - i = q - (i + 1) + 1 by omega, Nat.add_one_mul]
  omega

/-- A loop cut's region below the setup's count: the setup's. -/
theorem R_get {B : Cut} {g : Nat → BitVec 64} {R L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R ++ L) {r : Nat} (hr : r < R.length) : (B.regions g)[r]? = R[r]? := by
  rw [hR, List.getElem?_append_left hr]

/-- A loop cut's regions from the setup's on: its own. -/
theorem regions_hi {B : Cut} {rs X : List (Nat × Nat)} (hB : B.rs = rs ++ X) {m : Nat}
    (hm : rs.length = m) (g : Nat → BitVec 64) (j : Nat) :
    (B.regions g)[m + j]? = X[j]?.map fun p => (g p.1, p.2) := by
  subst hm
  rw [Cut.regions_get, hB, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- A word of the frame (region `4`, `fsz` bytes), loaded. -/
theorem frame_load [Kraken.Labels] {fsz : Nat} {m0 : MachineData} {E : Env}
    (hR4 : E.regions[4]? = some (fBase fsz m0, fsz)) {o : Nat} {v : BitVec 64}
    (hw : wordOf E.mem0 (fBase fsz m0 + BitVec.ofNat 64 o) 8 = v.toNat) :
    (Sym.load 4 o 8).eval E = v := by
  show E.load 4 o 8 = v
  rw [load_eq, Env.base_eq hR4]
  exact ofNat_word hw

section
variable [Host] {α : Type} {pre : Nat → α → MachineData → Prop} {tab : Label}
  {envP self blk : α → BitVec 64} {N be bP : α → Nat} {cells : α → List (BitVec 64 × BitVec 64)}
  {cellRegions offs : α → List (BitVec 64 × Nat)}
  [hL : Layout pre tab envP self blk N be bP cells cellRegions offs]
  {shape : α → Shape} {src : α → Option (BitVec 64 × Nat)} [hB : Blocks pre blk be shape src]
  {smin fsz : Nat} [hF : Frame smin fsz] {k S : Nat} {a : α} {m0 : MachineData}
  {R : List (BitVec 64 × Nat)}
include hL hB

/-- **The source's block, in numbers**: not wrapping, off the stack, apart from the block. -/
theorem src_facts (h : pre S a m0) {p : BitVec 64} {len : Nat} (hs : src a = some (p, len)) :
    ((shape a).srcBlk p).toNat + 8 * be a ≤ 2 ^ 64 ∧
      (((shape a).srcBlk p).toNat + 8 * be a ≤ (rspOf m0).toNat - S ∨
        (rspOf m0).toNat + 8 ≤ ((shape a).srcBlk p).toNat) ∧
      Apart ((shape a).srcBlk p) (8 * be a) (blk a) (8 * be a) ∧
      Mapped m0.dmem ((shape a).srcBlk p) (8 * be a) := by
  obtain ⟨-, -, -, hm, ho, hap⟩ := hB.src_ok h hs
  rw [offStack_iff (stack_facts h).1] at ho
  exact ⟨ho.1, ho.2, hap, hm⟩

omit [Host] hL in
/-- **A source row is not null**, its rows not empty. -/
theorem srow_ne (h : pre S a m0) {p : BitVec 64} {len : Nat} (hs : src a = some (p, len))
    {i j : Nat} (hi : i < (shape a).q) (hj : j < (shape a).k) (hn : 0 < (shape a).n) :
    (shape a).srow p j i ≠ 0 := by
  obtain ⟨hp0, hnw, hbl, -⟩ := hB.src_ok h hs
  have hr := Shape.slab_row_lt hj hi
  have hm : (j * (shape a).q + i) * (shape a).n + (shape a).n ≤ be a := by
    have := Nat.mul_le_mul_right (shape a).n (show j * (shape a).q + i + 1 ≤ (shape a).k * (shape a).q by omega)
    rw [Nat.succ_mul] at this
    rw [← hB.be_eq, Shape.be]
    exact this
  unfold NoWrap at hnw
  have hp : 0 < p.toNat := Nat.pos_of_ne_zero fun h0 => hp0 (BitVec.eq_of_toNat_eq (by simpa using h0))
  intro h0
  have h1 := congrArg BitVec.toNat h0
  rw [Shape.srow, toNat_add_ofNat _ _ (by omega)] at h1
  simp at h1
  omega

omit hB in
/-- **The setup's regions and a range of the block** are apart. -/
theorem R_apart (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : R[r]? = some (b, n)) {x : BitVec 64} {w : Nat}
    (h1 : (blk a).toNat ≤ x.toNat) (h2 : x.toNat + w ≤ (blk a).toNat + 8 * be a) :
    Apart x w b n ∧ Apart b n x w := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  unfold Apart
  rcases hRok.cases hr with hx | hx | hx
  · obtain ⟨-, -, -, hap⟩ := offs_ok h _ hx
    unfold Apart at hap
    dsimp only at hap
    omega
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [h48]
    omega
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    omega

/-- **The setup's writable regions and a range of the source's block** are apart: the frames, on
the stack. -/
theorem R_apart_src (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : R[r]? = some (b, n)) (hr4 : r = 0 ∨ r = 4) {p : BitVec 64}
    {len : Nat} (hs : src a = some (p, len)) {x : BitVec 64} {w : Nat}
    (h1 : ((shape a).srcBlk p).toNat ≤ x.toNat)
    (h2 : x.toNat + w ≤ ((shape a).srcBlk p).toNat + 8 * be a) : Apart x w b n ∧ Apart b n x w := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, hso, -, -⟩ := src_facts h hs
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Apart
  rcases hRok r _ hr with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨h0, h4, -⟩
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    rw [h48]
    omega
  · simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    omega
  · omega

/-- **A loop cut's new regions** (from the setup's count on): ranges of the block, born and
writable, or ranges of the source's block, read-only and not born, the setup's regions read-only
but the frames; two writable ones apart. -/
theorem fresh_lp (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R) {B : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem) {L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R ++ L) {nR : Nat} (hnR : R.length = nR)
    (hro : ∀ r < nR, r ≠ 0 → r ≠ 4 → r ∈ B.ro)
    (hcls : ∀ r b n, nR ≤ r → (B.regions g)[r]? = some (b, n) →
      (r ∈ B.born ∧ r ∉ B.ro ∧ (blk a).toNat ≤ b.toNat ∧ b.toNat + n ≤ (blk a).toNat + 8 * be a) ∨
      (r ∉ B.born ∧ r ∈ B.ro ∧ ∃ p len, src a = some (p, len) ∧
        ((shape a).srcBlk p).toNat ≤ b.toNat ∧ b.toNat + n ≤ ((shape a).srcBlk p).toNat + 8 * be a))
    (hnn : ∀ r r2 b n b2 n2, nR ≤ r → nR ≤ r2 → r2 ≠ r → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → r ∉ B.ro → r2 ∉ B.ro → Apart b n b2 n2) :
    Fresh2 m0 d (OutBlk fsz S (blk a) (8 * be a) m0) B g nR := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, -⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  intro r hr b n hb
  rcases hcls r b n hr hb with ⟨hbr, hro', h1, h2⟩ | ⟨hbr, hro', p, len, hs, h1, h2⟩
  · have hx : ∀ i < n, b + BitVec.ofNat 64 i =
        blk a + BitVec.ofNat 64 (b.toNat - (blk a).toNat + i) := fun i hi =>
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
    refine ⟨fun i hi => by rw [hx i hi]; exact hk _ (hbm _ (by omega)), by unfold NoWrap; omega,
      fun r2 b2 n2 hne hb2 _ => ?_, fun hn => absurd hbr hn, fun _ i hi => .inl (.inr ?_)⟩
    · by_cases hr2 : r2 < nR
      · rw [R_get hR (hnR ▸ hr2)] at hb2
        exact (R_apart h hS hRok hb2 h1 h2).1
      · rcases hcls r2 b2 n2 (by omega) hb2 with ⟨-, hro2, -⟩ | ⟨-, -, p, len, hs, h3, h4⟩
        · exact hnn r r2 b n b2 n2 hr (by omega) hne hb hb2 hro' hro2
        · obtain ⟨-, -, hap, -⟩ := src_facts h hs
          unfold Apart at hap ⊢
          omega
    · rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
      omega
  · obtain ⟨hsnw, hso, hap, hsm⟩ := src_facts h hs
    have hx : ∀ i < n, b + BitVec.ofNat 64 i =
        (shape a).srcBlk p + BitVec.ofNat 64 (b.toNat - ((shape a).srcBlk p).toNat + i) := fun i hi =>
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega)
    refine ⟨fun i hi => by rw [hx i hi]; exact hk _ (hsm _ (by omega)), by unfold NoWrap; omega,
      fun r2 b2 n2 hne hb2 hor => ?_, fun _ i hi hout => ?_, fun hn => absurd hn hbr⟩
    · have hr2 : r2 ∉ B.ro := hor.resolve_left (not_not.mpr hro')
      by_cases hrl : r2 < nR
      · rw [R_get hR (hnR ▸ hrl)] at hb2
        have h04 : r2 = 0 ∨ r2 = 4 := by
          by_contra hc
          exact hr2 (hro r2 hrl (by omega) (by omega))
        exact (R_apart_src h hS hRok hb2 h04 hs h1 h2).1
      · rcases hcls r2 b2 n2 (by omega) hb2 with ⟨-, -, h3, h4⟩ | ⟨-, hro2, -⟩
        · unfold Apart at hap ⊢
          omega
        · exact absurd hro2 hr2
    · have he : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hout with ho | ho
      · rw [out_iff hS0 hS, he] at ho
        omega
      · rw [inRange_iff hnw, he] at ho
        unfold Apart at hap
        omega

/-- **The rows' chunks of `w` words at lane `c` as a loop cut's new regions**: the block's rows',
born and writable, from region `m`; the source's, read-only, from region `m + k`. -/
theorem fresh_chunks (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R) {B : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem) {L : List (BitVec 64 × Nat)}
    (hR : B.regions g = R ++ L) {nR : Nat} (hnR : R.length = nR) (hro : ∀ r < nR, r ≠ 0 → r ≠ 4 → r ∈ B.ro) {i c w : Nat}
    (hi : i < (shape a).q) (hc : c + w ≤ (shape a).n) (hw : 0 < w)
    (hrg : ∀ r b n, nR ≤ r → (B.regions g)[r]? = some (b, n) → n = 8 * w ∧
      ((∃ j < (shape a).k, r = nR + j ∧ r ∈ B.born ∧ r ∉ B.ro ∧
          b = (shape a).row j i + BitVec.ofNat 64 (8 * c)) ∨
        (∃ j < (shape a).k, r = nR + (shape a).k + j ∧ r ∉ B.born ∧ r ∈ B.ro ∧
          ∃ p len, src a = some (p, len) ∧ b = (shape a).srow p j i + BitVec.ofNat 64 (8 * c)))) :
    Fresh2 m0 d (OutBlk fsz S (blk a) (8 * be a) m0) B g nR := by
  have hnw := blk_nw h
  have hin : ∀ j < (shape a).k, 8 * ((j * (shape a).q + i) * (shape a).n + c) + 8 * w ≤ 8 * be a :=
    fun j hj => by rw [← hB.be_eq]; exact Shape.chunk_in hi hj hc hw
  have hbe : ∀ j < (shape a).k, ((shape a).row j i + BitVec.ofNat 64 (8 * c)).toNat =
      (blk a).toNat + 8 * ((j * (shape a).q + i) * (shape a).n + c) := fun j hj => by
    have := hin j hj
    rw [Shape.row_chunk, hB.blk_eq, toNat_add_ofNat _ _ (by omega)]
  refine fresh_lp h hS hRok hk hR hnR hro (fun r b n hr hb => ?_)
    fun r r2 b n b2 n2 hr hr2 hne hb hb2 hro1 hro2 => ?_
  · obtain ⟨rfl, ⟨j, hj, rfl, hbr, hro', rfl⟩ | ⟨j, hj, rfl, hbr, hro', p, len, hs, rfl⟩⟩ :=
      hrg r b n hr hb
    · have := hin j hj
      exact .inl ⟨hbr, hro', by rw [hbe j hj]; omega, by rw [hbe j hj]; omega⟩
    · obtain ⟨hsnw, -⟩ := src_facts h hs
      have := hin j hj
      have he : ((shape a).srow p j i + BitVec.ofNat 64 (8 * c)).toNat =
          ((shape a).srcBlk p).toNat + 8 * ((j * (shape a).q + i) * (shape a).n + c) := by
        rw [Shape.srow_chunk, toNat_add_ofNat _ _ (by omega)]
      exact .inr ⟨hbr, hro', p, len, hs, by rw [he]; omega, by rw [he]; omega⟩
  · obtain ⟨rfl, ⟨j, hj, rfl, -, -, rfl⟩ | ⟨j, hj, rfl, -, hro', -⟩⟩ := hrg r b n hr hb
    · obtain ⟨rfl, ⟨j2, hj2, rfl, -, -, rfl⟩ | ⟨j2, hj2, rfl, -, hro2', -⟩⟩ := hrg r2 b2 n2 hr2 hb2
      · unfold Apart
        rw [hbe j hj, hbe j2 hj2]
        have := Shape.chunk_apart (s := shape a) (i := i) hi hc (show j ≠ j2 by omega)
        omega
      · exact absurd hro2' hro2
    · exact absurd hro' hro1

omit hB in
/-- **The block as at the entry**, at a cut whose regions are the setup's and whose writable bytes
are the pushes' frame and the frame: they are on the stack, apart from the block. -/
theorem blk_same (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R)
    (hR5 : 4 < R.length) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out fsz S m0) NoH A P g st) (hR : A.regions g = R)
    (hd : A.dirty = [(0, 0, 48), (4, 0, fsz)]) :
    ∀ i < 8 * be a, st.data.dmem.get? (blk a + BitVec.ofNat 64 i) =
      m0.dmem.get? (blk a + BitVec.ofNat 64 i) := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, hbm, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  rw [offStack_iff hS0] at hbo
  have hR0 : R[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    have hx := List.getElem?_eq_getElem (l := R) (i := 0) (by omega)
    rcases hRok 0 _ hx with ⟨-, he⟩ | ⟨h4, -⟩ | ⟨h0, -⟩
    exacts [hx.trans (congrArg some he), absurd h4 (by decide), absurd rfl h0]
  have hR4 : R[4]? = some (fBase fsz m0, fsz) := by
    have hx := List.getElem?_eq_getElem (l := R) (i := 4) hR5
    rcases hRok 4 _ hx with ⟨h0, -⟩ | ⟨-, he⟩ | ⟨-, h4, -⟩
    exacts [absurd h0 (by decide), hx.trans (congrArg some he), absurd rfl h4]
  intro i hi
  have hx : (blk a + BitVec.ofNat 64 i).toNat = (blk a).toNat + i := toNat_add_ofNat _ _ (by omega)
  have hns : ¬scratch m0 S (blk a + BitVec.ofNat 64 i) := by
    rw [scratch_iff hS0, hx]; omega
  refine hA.frame _ fun hc => ?_
  rcases hc with hc | hc | hc | hc
  · rw [hd] at hc
    exact hns (scr_of_inLim h hS (env := A.envAt k g st.data)
      (by show (A.regions g)[0]? = _; rw [hR, hR0]) (.inl (by show (A.regions g)[4]? = _; rw [hR, hR4]))
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          exacts [.inl ⟨rfl, by decide⟩, .inr ⟨rfl, Nat.le_refl _⟩]) hc)
  · exact hc
  · rw [out_iff hS0 hS, hx] at hc; omega
  · have hm := hbm i hi
    unfold Unm at hc
    rw [Option.isNone_iff_eq_none.mp hc] at hm
    cases hm

omit hB in
/-- **No byte of the setup's regions is outer memory** from the loop on. -/
theorem R_outB (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : R[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬OutBlk fsz S (blk a) (8 * be a) m0 (b + BitVec.ofNat 64 i) := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [offStack_iff hS0] at hbo
  rintro (ho | hb)
  · rw [out_iff hS0 hS] at ho
    exact above h hS (hRok.cases hr) hi rfl ho.1 ho.2
  · rw [inRange_iff hnw] at hb
    rcases hRok.cases hr with hx | hx | hx
    · obtain ⟨hnw', -, -, hap⟩ := offs_ok h _ hx
      dsimp only at hnw' hap
      unfold Apart at hap
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rw [toNat_add_ofNat _ _ (by rw [h48]; omega), h48] at hb
      omega
    · simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      rw [toNat_add_ofNat _ _ (by omega)] at hb
      omega

/-- **A cut of the setup, as a cut of the loop**: the setup's regions, the frames its only writable
bytes; the block as at the entry. -/
theorem At2.toB (h : pre S a m0) (hS : smin ≤ S) (hRok : RegOk fsz m0 (offs a) R)
    (hR5 : 4 < R.length) {A : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out fsz S m0) NoH A P g st) (hR : A.regions g = R)
    (hd : A.dirty = [(0, 0, 48), (4, 0, fsz)])
    (hP : P g st.data → (shape a).Rows m0.dmem st.data.dmem 0 0 → P' g st.data) :
    At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P' g st :=
  At2.widen hA (fun x hx => .inl hx) (fun x hx => hx.elim)
    (hP hA.p (Shape.Rows.init (by
      rw [hB.be_eq, hB.blk_eq]
      exact blk_same h hS hRok hR5 hA hR hd)))
    fun r b n hr _ i hi => R_outB h hS hRok (by rw [← hR]; exact hr) hi

omit hB in
/-- **The frames are scratch**: a range of region `0` or `4` of a cut whose first regions are the
setup's. -/
theorem frames_scr (h : pre S a m0) (hS : smin ≤ S) (hR0 : R[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (hR4 : R[4]? = some (fBase fsz m0, fsz)) {E : Env} {L : List (BitVec 64 × Nat)}
    (hR : E.regions = R ++ L) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ fsz)) :
    ∀ x, InLim E lim x → scratch m0 S x := fun _ hx =>
  scr_of_inLim h hS (by rw [hR, List.getElem?_append_left (by
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hR0; omega), hR0])
    (.inl (by rw [hR, List.getElem?_append_left (by
      obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp hR4; omega), hR4])) hl hx

/-- **The block where a leaf writes only scratch.** -/
theorem rows_of_scr (h : pre S a m0) {E : Env} (hwf : E.WFRo) {Sy : SState}
    {d' : MachineData} (hm : Match E Sy d') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : ∀ x, InLim E lim x → scratch m0 S x) {d0 : DataMem}
    {j c : Nat} (hq : (shape a).Rows d0 E.mem0 j c) : (shape a).Rows d0 d'.dmem j c := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo⟩ := pre_parts h
  have hnw := blk_nw h
  rw [offStack_iff hS0] at hbo
  refine hq.frame fun i hi => ?_
  rw [hB.be_eq] at hi
  rw [hB.blk_eq]
  refine hm.sameOutside_within hwf hw _ fun hx => ?_
  have hs := hl _ hx
  rw [scratch_iff hS0, toNat_add_ofNat _ _ (by omega)] at hs
  omega

/-- **The source's block as at the entry**, at a loop cut whose writable bytes are in the block or
scratch. -/
theorem src_same (h : pre S a m0) (hS : smin ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutBlk fsz S (blk a) (8 * be a) m0) (HBlk (blk a) (8 * be a)) A P g st)
    (hd : ∀ x, InLim (A.envAt k g st.data) A.dirty x → InRange (blk a) (8 * be a) x ∨ scratch m0 S x)
    {p : BitVec 64} {len : Nat} (hs : src a = some (p, len)) :
    ∀ i < 8 * be a, st.data.dmem.get? ((shape a).srcBlk p + BitVec.ofNat 64 i) =
      m0.dmem.get? ((shape a).srcBlk p + BitVec.ofNat 64 i) := by
  have := hF.ok
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hsnw, hso, hap, hsm⟩ := src_facts h hs
  have hnw := blk_nw h
  have hg := frame_geom fsz (m0 := m0) (by omega)
  unfold Apart at hap
  intro i hi
  have hx : ((shape a).srcBlk p + BitVec.ofNat 64 i).toNat = ((shape a).srcBlk p).toNat + i :=
    toNat_add_ofNat _ _ (by omega)
  have hnb : ¬InRange (blk a) (8 * be a) ((shape a).srcBlk p + BitVec.ofNat 64 i) := by
    rw [inRange_iff hnw, hx]; omega
  have hns : ¬scratch m0 S ((shape a).srcBlk p + BitVec.ofNat 64 i) := by
    rw [scratch_iff hS0, hx]; omega
  refine hA.frame _ fun hc => ?_
  rcases hc with hc | hc | hc | hc
  · exact (hd _ hc).elim hnb hns
  · exact hnb hc
  · rcases hc with hc | hc
    · rw [out_iff hS0 hS, hx] at hc; omega
    · exact hnb hc
  · have hm := hsm i hi
    unfold Unm at hc
    rw [Option.isNone_iff_eq_none.mp hc] at hm
    cases hm

end

end

end ProverAsm.Commit.X64.RunLayers
