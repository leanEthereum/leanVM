module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Free

/-!
# `dying_next`: the path's links at a cut

- `pathIdx_step`: the path's `j`th node's place on the path is `j` (the nodes are at different
  addresses).
- `parent_load`: at a cut whose node region is the path's `j`th node, not freed, the load of its
  `parent` word is the next node's address, or `0` at the root; never `0` below the root.
- `fresh_std`: a node region new at a cut after a call.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (rsp_sub Node)

/-- The place of a list's `j`th element when none before it is equal to it. -/
theorem idxOf_getElem {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} {j : Nat} (hj : j < l.length), (∀ i (hi : i < j), l[i] ≠ l[j]) → l.idxOf l[j] = j
  | [], _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | a :: t, 0, _, _ => by simp
  | a :: t, j + 1, hj, h => by
    have ha : (a == (a :: t)[j + 1]) = false := beq_eq_false_iff_ne.mpr (h 0 (by omega))
    rw [List.idxOf_cons, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_right_cancel_iff]
    simp only [List.getElem_cons_succ]
    exact (idxOf_getElem (by simpa using hj) fun i hi => by simpa using h (i + 1) (by omega))

/-- A path's node is at least 544 bytes. -/
theorem path_size : ∀ (n : Node) (k : Nat), ∀ x ∈ path n k, 544 ≤ x.size
  | .mk a keys edges, k, x, hx => by
    rw [path_mk] at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact path_size _ _ x hx
      · rw [List.mem_singleton] at hx; subst hx; exact size_ge edges
    · rw [List.mem_singleton] at hx; subst hx; exact size_ge edges
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem _)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}

/-- **The path's `j`th node is at place `j`.** -/
theorem pathIdx_step (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h k : Nat} (hs : Sit fr n h k)
    {j : Nat} (hj : j < (path n k).length) : pathIdx fr (stepAt n k j).addr = j := by
  unfold pathIdx
  rw [treeOf_sit hs]
  have hj' : j < ((path n k).map Step.addr).length := by simpa using hj
  have he : (stepAt n k j).addr = ((path n k).map Step.addr)[j] := by
    rw [List.getElem_map, stepAt_eq hj]
  rw [he, idxOf_getElem hj' fun i hi he' => ?_]
  simp only [List.getElem_map] at he'
  have := path_inj hpre hs (i := i) (j := j) (by omega) hj
    (by rw [stepAt_eq (by omega), stepAt_eq hj]; exact he')
  omega

variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The `parent` word** of the path's `j`th node, region 4 at the cut, not freed: the next node's
address, nonzero, below the root; `0` at the root. -/
theorem parent_load (hpre : DyingNextPre rt S σ0 fr m0) {n : Node} {h kk : Nat} (hs : Sit fr n h kk)
    {j : Nat} (hj : j < (path n kk).length) {F : List (BitVec 64 × Nat)}
    (hM : Mem rt σ0 m0 fr.blocks F st.data) (hjF : (stepAt n kk j).blk ∉ F)
    (h4 : (A.regions g)[4]? = some ((stepAt n kk j).addr, 544)) :
    (j + 1 < (path n kk).length → (A.envAt k g st.data).load 4 0 8 = (stepAt n kk (j + 1)).addr ∧
        (stepAt n kk (j + 1)).addr ≠ 0) ∧
      (¬j + 1 < (path n kk).length → (A.envAt k g st.data).load 4 0 8 = 0) := by
  obtain ⟨hhead, -, -⟩ := step_head hpre hs hj
  obtain ⟨-, hblk, -⟩ := freed_facts hpre hs hj
  have hsz : 8 ≤ (stepAt n kk j).blk.2 := by
    have := path_size n kk (stepAt n kk j) (by rw [stepAt_eq hj]; exact List.getElem_mem hj)
    simp only [Step.blk]; omega
  have hL : Live fr.blocks F (stepAt n kk j).blk := ⟨hblk, hjF⟩
  have h4' : (A.regions g)[4]? = some ((stepAt n kk j).blk.1, 544) := h4
  have hoff : ∀ v, UsizeAt m0.dmem (stepAt n kk j).addr v →
      UsizeAt m0.dmem (off (stepAt n kk j).blk.1 0) v := fun v hv => by
    simpa [off, Step.blk] using hv
  refine ⟨fun hj1 => ?_, fun hj1 => ?_⟩
  · simp only [hj1, ↓reduceIte] at hhead
    refine ⟨(load_live (A := A) (k := k) hM hL h4' (o := 0) hsz (hoff _ hhead.2.2.1)).trans (by simp),
      ?_⟩
    obtain ⟨-, hb1, -⟩ := freed_facts hpre hs hj1
    exact (blk_facts hpre hb1).2.2.2.2.2.1
  · simp only [hj1, ↓reduceIte] at hhead
    exact (load_live (A := A) (k := k) hM hL h4' (o := 0) hsz (hoff _ hhead.2.2)).trans (by simp)

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext

end
