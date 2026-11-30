module

public import X86.Pilot.ExecScalarsGKeep2

/-!
# `cpu::execute::execute_scalars`: an in-place change to one of the trace's vectors

The trace's seven `Vec<u32>`s at frame offset `736 + 24 t` (`t < 6` the rows, `t = 6` the bytecode counts at 880).
`VX m d t`: the bytes a change to vector `t` in place may write besides the scratch: its length word and its block.
`keep_vec`: `Body` and the decoded structures through such a change (the registry and data memory kept, the new
length within the capacity, the counts' length kept), the trace decoded afresh. The other blocks are apart from the
target's (`tgt_apart`, by their places in `blocks`).
-/

namespace X86.Pilot.ExecScalarsVecKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemAt
open X86.Pilot.ExecScalarsGKeep

@[expose] public section

/-- Trace vector `t` at frame `F`. -/
def tv (F : BitVec 64) (t : Nat) : BitVec 64 := at' F (736 + 24 * t)

variable [AllocModel]

/-- The bytes an in-place change to vector `t` writes besides the scratch: its length word, its block. -/
def VX (m : MachineData) (d : DataMem) (t : Nat) (q : BitVec 64) : Prop :=
  Scr m q ∨ InRange (at' (Fr m) (736 + 24 * t + 16)) 8 q ∨
    InRange (vblk d (tv (Fr m) t) 4).1 (vblk d (tv (Fr m) t) 4).2 q

/-! ## The target apart from the other blocks -/

section
variable {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat)

omit [AllocModel] in
theorem blocks_cons : blocks GR d F n = memBlocks d (at' F 272) ++ (vblk d (at' F 912) 8 :: vblk d (at' F 880) 4 ::
    (word d F, 16 * n) :: ((List.range 6).map (fun t => vblk d (at' F (736 + 24 * t)) 4) ++ GR.blk d (at' F 640))) := by
  unfold blocks othBlocks
  simp only [List.cons_append, List.nil_append]

/-- The target: a row or the counts. -/
def tgt (t : Nat) : BitVec 64 × Nat := vblk d (tv F t) 4

omit [AllocModel] in
theorem tgt_mem {t : Nat} (ht : t < 7) : tgt d F t ∈ nonG d F n := by
  rcases Nat.lt_or_ge t 6 with h | h
  · exact ng_row d F n h
  · obtain rfl : t = 6 := by omega
    exact ng_O d F n (by simp [tgt, tv])

end

/-- Every other block is apart from the target, by its place. -/
inductive Other {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n t : Nat) : BitVec 64 × Nat → Prop where
  | mem {b} : b ∈ memBlocks d (at' F 272) → Other GR d F n t b
  | g {b} : b ∈ GR.blk d (at' F 640) → Other GR d F n t b
  | next : Other GR d F n t (vblk d (at' F 912) 8)
  | hints : Other GR d F n t (word d F, 16 * n)
  | bc : t < 6 → Other GR d F n t (vblk d (at' F 880) 4)
  | row {u} : u < 6 → u ≠ t → Other GR d F n t (vblk d (at' F (736 + 24 * u)) 4)

omit [AllocModel] in
theorem rows_apart {f : Nat → BitVec 64 × Nat} (h : apartL ((List.range 6).map f)) {u t : Nat} (hu : u < 6)
    (ht : t < 6) (hne : u ≠ t) (h0 : (f u).2 ≠ 0) (h1 : (f t).2 ≠ 0) : Apart (f u).1 (f u).2 (f t).1 (f t).2 := by
  have hp := List.pairwise_iff_getElem.mp (List.pairwise_map.mp h)
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := hp u t (by simp; omega) (by simp; omega) hl
    simp only [List.getElem_range] at this
    exact this h0 h1
  · have := hp t u (by simp; omega) (by simp; omega) hl
    simp only [List.getElem_range] at this
    exact apart_symm (this h1 h0)

omit [AllocModel] in
theorem tgt_apart {S : Sem} {GR : GRep S} {d : DataMem} {F : BitVec 64} {n t : Nat} (ht : t < 7)
    (hap : apartL (blocks GR d F n)) {b : BitVec 64 × Nat} (hb : Other GR d F n t b) (h0 : b.2 ≠ 0)
    (h1 : (tgt d F t).2 ≠ 0) : Apart b.1 b.2 (tgt d F t).1 (tgt d F t).2 := by
  have hap' := hap
  rw [blocks_split] at hap'
  have hG := (List.pairwise_append.mp hap').2.2 _ (tgt_mem d F n ht)
  have hap2 := hap
  rw [blocks_cons] at hap2
  obtain ⟨-, hoth, hcross⟩ := List.pairwise_append.mp hap2
  obtain ⟨hnext, hoth2⟩ := List.pairwise_cons.mp hoth
  obtain ⟨hbc, hoth3⟩ := List.pairwise_cons.mp hoth2
  obtain ⟨hhint, hoth4⟩ := List.pairwise_cons.mp hoth3
  have hrows := (List.pairwise_append.mp hoth4).1
  rcases Nat.lt_or_ge t 6 with h6 | h6
  · have hR : tgt d F t ∈ (List.range 6).map (fun t => vblk d (at' F (736 + 24 * t)) 4) ++ GR.blk d (at' F 640) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr h6, rfl⟩)
    cases hb with
    | mem hm => exact hcross b hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR))) h0 h1
    | g hm => exact apart_symm (hG b hm h1 h0)
    | next => exact hnext _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hR)) h0 h1
    | hints => exact hhint _ hR h0 h1
    | bc _ => exact hbc _ (List.mem_cons_of_mem _ hR) h0 h1
    | row hu hne => exact rows_apart hrows hu h6 hne h0 h1
  · obtain rfl : t = 6 := by omega
    have e : tgt d F 6 = vblk d (at' F 880) 4 := rfl
    rw [e] at h1 ⊢
    cases hb with
    | mem hm => exact hcross b hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) h0 h1
    | g hm => exact apart_symm (hG b hm h1 h0)
    | next => exact hnext _ (List.mem_cons_self ..) h0 h1
    | hints => exact apart_symm (hbc _ (List.mem_cons_self ..) h1 h0)
    | bc h => omega
    | row hu _ => exact apart_symm (hbc _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr hu, rfl⟩))) h1 h0)

end

end X86.Pilot.ExecScalarsVecKeep
