module

public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Runtime.Sites.Commit.MerkleInterleave.Linearize
public import ProverAsm.Runtime.Bytes

/-!
# The fills' jobs: the shared kit

The five `FillCtx::runs` trampolines (`tableFillVtables`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`,
`KECCAK`) publish one job each (`fillJob`): task `t` fills rows `[32 t, min (32 (t + 1)) height)` of every window of
the height (`fillEff`, a chunked word fill, `wordsEff` of `RUN = 32` words a chunk). This module states what the
five share, apart from the machine:

- the effect as a chunked word fill (`fillEff_eq`) over the windows' addresses (`fillAddrs`) and the model's words
  (`fillVal`), each claim's footprint its rows (`fillW`) inside the windows (`fillW_windows`), the claims confined
  to it (`fill_confined`), the effect reading nothing (`fillEff_get?_congr`);
- `TABLES`' buffers (`gPowBlocks`, the job's heap) read only `TABLES`' 56 bytes (`gPowBlocks_congr`), so the heap
  reads only the job's bytes (`fill_heapReads`);
- a job whose claims are each one step is linearizable up to any reflexive `Same`, from every state
  (`linearizable_whole`), on any number of workers.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **A job whose claims are each one step is linearizable**, from every state, up to any reflexive `Same`, on any
number of workers: an interleaving of whole claims is the run of the claims in its order, a permutation of the
tiling. -/
theorem linearizable_whole {σ L : Type} {Same : σ → σ → Prop} (hrefl : ∀ d, Same d d)
    (eff : Claim → σ → σ) (l0 : Claim → L) (T : Nat) :
    Linearizable (fun _ ↦ True) Same (fun c ↦ [fun s ↦ (eff c s.1, s.2)]) l0 eff T := by
  refine ⟨fun _ _ ↦ rfl, fun c n cs ht ι hι d _ ↦ ?_⟩
  let g : Claim → σ × (Claim → L) → σ × (Claim → L) := fun c ↦ liftStep c fun s ↦ (eff c s.1, s.2)
  have hw : workerSteps (fun c ↦ [fun s ↦ (eff c s.1, s.2)]) T cs =
      ((List.range T).map fun w ↦ cs.filter (·.worker == w)).map (List.map g) := by
    simp only [workerSteps, List.map_map]
    refine List.map_congr_left fun w _ ↦ ?_
    simp only [Function.comp, List.map_cons, List.map_nil]
    exact (List.map_eq_flatMap ..).symm
  rw [hw] at hι
  obtain ⟨π, hπ, rfl⟩ := Interleaving.of_map g hι
  have hall : cs.filter (fun c ↦ decide (c.worker < T)) = cs :=
    List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (ht.worker_lt k hk)
  have hp : π.Perm cs := by
    have h1 := hπ.perm
    rw [← List.flatMap_def] at h1
    have := h1.trans (workers_perm cs T)
    rwa [hall] at this
  refine ⟨π, hp, ?_⟩
  have e : π.map g = π.flatMap fun c ↦ [fun s ↦ (eff c s.1, s.2)].map (liftStep c) := by
    simp only [List.map_cons, List.map_nil]
    exact List.map_eq_flatMap ..
  rw [e, runSteps_flatMap (fun _ _ ↦ rfl) π d l0 (hp.nodup_iff.mpr ht.nodup) fun _ _ ↦ rfl]
  exact hrefl _

end

end ProverAsm.Runtime

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- The addresses of the windows of the height, the ones a fill writes. -/
def fillAddrs (kind : TableKind) (a : FillArgs) : List (BitVec 64) := (fillCols kind a).map (·.1)

/-- The words a fill writes: word `j` of window `c` of the height, the model's column's row `j`. -/
def fillVal (kind : TableKind) (a : FillArgs) : Nat → Nat → BitVec 64 := fun c j ↦ kWord (((fillCols kind a).getD c default).2.getD j 0)

/-- **A fill's effect is a chunked word fill** of `RUN` words a chunk. -/
theorem fillEff_eq (kind : TableKind) (a : FillArgs) : fillEff kind a = wordsEff (fillAddrs kind a) runRows a.height (fillVal kind a) := rfl

/-- A claim's footprint: its rows of every window of the height. -/
def fillW (kind : TableKind) (a : FillArgs) : Claim → BitVec 64 → Prop := wordsW (fillAddrs kind a) runRows a.height

/-- The windows of the height's bytes. -/
def fillWindows (kind : TableKind) (a : FillArgs) : List (BitVec 64 × Nat) := (fillCols kind a).map fun x ↦ (x.1, 8 * a.height)

/-- The windows of the height's layout, as `FillInv`'s `ColumnsOut` states it: none wraps around, pairwise
apart. -/
structure FillLayout (kind : TableKind) (a : FillArgs) : Prop where
  noWrap : ∀ c ∈ fillAddrs kind a, NoWrap c (8 * a.height)
  apart : ((fillAddrs kind a).map fun c ↦ (c, 8 * a.height)).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)

variable {kind : TableKind} {a : FillArgs}

theorem FillLayout.of_columnsOut {d : DataMem}
    (h : ColumnsOut d (fillAddrs kind a) a.height []) : FillLayout kind a :=
  ⟨fun c hc ↦ (h.1 c hc).2, h.2.1⟩

theorem fillWindows_eq : fillWindows kind a = (fillAddrs kind a).map fun c ↦ (c, 8 * a.height) := by
  simp [fillWindows, fillAddrs]

/-- **A claim's footprint is in the windows of the height.** -/
theorem fillW_windows {c : Claim} {p : BitVec 64} (h : fillW kind a c p) : InRegions (fillWindows kind a) p := by
  obtain ⟨k, hk⟩ := h
  refine ⟨((fillAddrs kind a).getD k 0, 8 * a.height), ?_, hk.inRange (Nat.min_le_right _ _)⟩
  rw [fillWindows_eq]
  exact List.mem_map.mpr ⟨_, getD_mem hk.1, rfl⟩

/-- **The claims are confined to their rows**, read nothing, and leave `WORKER_ID`'s word, off the windows. -/
theorem fill_confined (hl : FillLayout kind a) {cell : BitVec 64}
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i)) :
    Confined (fillEff kind a) (fillW kind a) (fun _ _ ↦ False) cell :=
  words_confined hl.noWrap hl.apart fun c hc i hi h ↦
    hcell i hi ⟨(c, 8 * a.height), by rw [fillWindows_eq]; exact List.mem_map.mpr ⟨c, hc, rfl⟩, h⟩

/-- **A claim leaves the bytes off its rows.** -/
theorem fillEff_get?_not (hl : FillLayout kind a) (c : Claim) (d : DataMem) {p : BitVec 64}
    (h : ¬ fillW kind a c p) : (fillEff kind a c d).get? p = d.get? p :=
  get?_wordsEff_not hl.noWrap c d fun k hk ↦ h ⟨k, hk⟩

/-- **The effect reads nothing**: on the claim's rows it writes the same bytes from any memory, elsewhere it keeps
the memory's. -/
theorem fillEff_get?_congr (hl : FillLayout kind a) (c : Claim) {d d' : DataMem} {p : BitVec 64}
    (h : fillW kind a c p ∨ d.get? p = d'.get? p) :
    (fillEff kind a c d).get? p = (fillEff kind a c d').get? p := by
  by_cases hw : fillW kind a c p
  · obtain ⟨k, hk⟩ := hw
    rw [fillEff_eq kind a, get?_wordsEff_of hl.noWrap hl.apart c d hk, get?_wordsEff_of hl.noWrap hl.apart c d' hk]
  · rw [fillEff_get?_not hl c d hw, fillEff_get?_not hl c d' hw]
    exact h.resolve_left hw

end

/-! ## `TABLES`' buffers -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- Byte `i < n` from `a` is in the `n` bytes from `a`. -/
theorem inRange_off (a : BitVec 64) {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  simp only [InRange]
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- **`TABLES`' buffers read only `TABLES`' 56 bytes.** -/
theorem gPowBlocks_congr {d d' : DataMem}
    (h : ∀ p, InRange (addrOf gPowTablesLabel) 56 p → d.get? p = d'.get? p) : gPowBlocks d = gPowBlocks d' := by
  have hw : ∀ o n, o + n ≤ 56 → wordOf d (off (addrOf gPowTablesLabel) o) n =
      wordOf d' (off (addrOf gPowTablesLabel) o) n := fun o n hon ↦
    wordOf_congr fun i hi ↦ h _ (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ (by omega))
  have h48 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = wordOf d' (addrOf gPowTablesLabel + 48#64) 4 :=
    hw 48 4 (by decide)
  have hblk : ((List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d (off (addrOf gPowTablesLabel) (24 * k)) 8)) =
      (List.range 2).map fun k ↦ (BitVec.ofNat 64 (wordOf d' (off (addrOf gPowTablesLabel) (24 * k + 8)) 8),
        8 * wordOf d' (off (addrOf gPowTablesLabel) (24 * k)) 8) :=
    List.map_congr_left fun k hk ↦ by
      have hk2 : k < 2 := List.mem_range.mp hk
      rw [hw (24 * k + 8) 8 (by omega), hw (24 * k) 8 (by omega)]
  unfold gPowBlocks
  simp only [h48, hblk]

/-- **The job's heap reads only the job's bytes**: `TABLES`' 56 bytes are among what the claims read. -/
theorem fill_heapReads (kind : TableKind) (y : FillEnv) (a : FillArgs) :
    HeapReads (FillJ kind y a) gPowBlocks :=
  fun _ _ h ↦ gPowBlocks_congr fun p hp ↦ h p (.inl (.inr (.inr (.inr hp))))

end

end ProverAsm.Contract.Layout
