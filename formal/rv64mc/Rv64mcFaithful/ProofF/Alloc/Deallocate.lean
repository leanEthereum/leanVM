/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate

  **`linked_list_allocator`'s `HoleList::deallocate` is total** on any program holding its template, with its 80
  bytes of frame (`DeallocSpecTC`, `DeallocateDefs.lean`): it returns `HoleList.deallocate`'s holes in memory and the
  aligned layout, and never stops. The entry (`align_layout`, label 0) rounds the size and checks the layout (both
  checks pass for an alignment dividing 8 and a block inside the heap, so `unwrap_failed` is unreachable), writes the
  block's header and reads `first.next`: with no hole, `emptyT`; else `holesT` (in front of the first hole, or the
  walk and its loop, then the merge loop). Every `assert!` of the walk holds, since the block is apart from every
  hole, so `DeallocStop` is never reached: the model returns `none` only where an `assert!` fails.

  ## Main results

  * `check_small`, `pow2_of_dvd`, `le_alignSize`, `size_le`, `ctxD_of`: the entry's facts
  * `total`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Holes
import Rv64mcFaithful.ProofF.Alloc.Deallocate.Empty

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {l : HoleList}
  {regs : Reg → Word} {m : MachineState} {top Sw : Word}

/-- `Layout`'s validity check passes: the aligned size is far below `2^63 - align`. -/
theorem check_small {a S : Word} (ha : a.toNat ≤ 8) (hS : S.toNat < 2 ^ 62) : ¬ (9223372036854775808#64 - a < S) := by
  have h : (9223372036854775808#64 : Word).toNat = 2 ^ 63 := rfl
  rw [BitVec.lt_def, BitVec.toNat_sub, h]; omega

/-- `align_layout`'s power-of-two check passes for an alignment dividing 8. -/
theorem pow2_of_dvd {a : Word} (ha : a.toNat ∣ 8) : (a &&& a + 18446744073709551615#64) = 0#64 := by
  rcases dvd8w ha with rfl | rfl | rfl | rfl <;> decide

/-- `align_layout` never shrinks the size. -/
theorem le_alignSize (x : Nat) : x ≤ alignSize x := by
  simp only [alignSize, alignUp, minSize]; omega

/-- The size argument is at most the heap's end: the aligned size fits between the block and it. -/
theorem size_le (hpre : DeallocPreC env l regs m) : (regs .x13).toNat ≤ l.top := by
  have := le_alignSize (regs .x13).toNat
  have := hpre.1.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [freed, Hole.stop] at this
  omega

/-- The entry's facts as `CtxD`, the heap's end the word at `self + 24`. -/
theorem ctxD_of (hpre : DeallocPreC env l regs m) (hw : WindowsH env top m) (hs : env.Static m)
    (hst : env.stackLimit.toNat + 80 ≤ top.toNat) (hS : Sw.toNat = alignSize (regs .x13).toNat) :
    CtxD env l regs m top Sw (m.getMem (regs .x10 + 0x0000000000000018#64)) := by
  refine ⟨hpre, hw, hs, hst, hS, ?_⟩
  have := hpre.1.2.2.1
  have h7 := hpre.1.2.2.2.2.2.2.2.1
  have := hw.alloc_ge
  have := env.stat_le_stack
  rw [← memNat_word, show (regs .x10 + 0x0000000000000018#64).toNat = (regs .x10).toNat + 24 by
    rw [BitVec.toNat_add]; simp; omega]
  exact hpre.1.2.2.1

set_option rv_sym.heap true in
/-- **`HoleList::deallocate` is total**, with at least 80 bytes of stack and no stop. -/
theorem total (hp : p[i]? = some (tmpl L)) (hn : 80 ≤ need) : DeallocSpecTC env p i need := by
  intro l
  rv_autoT hp stop [36, 68, 284]
  all_goals have hpre : DeallocPreC env l regs m :=
    ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8, hpre_9, ⟨hpre_10, hpre_11⟩, hpre_12, hpre_13, hpre_14, hpre_15, hpre_16,
      hpre_17, hpre_18, hpre_19⟩, hpre_20⟩
  all_goals have hsl := size_le hpre
  all_goals first
    | (have hS : (16#64 : Word).toNat = alignSize (regs .x13).toNat := by
        rw [alignS_16 _ (by rw [BitVec.le_def] at hc_1; simpa using hc_1)]; rfl
       have hC := ctxD_of hpre hpre_22 hpre_4 (by omega) hS)
    | (have hS : (regs .x13 + 7#64 &&& 18446744073709551608#64).toNat = alignSize (regs .x13).toNat :=
        toNat_alignS _ (by rw [BitVec.lt_def] at hc_1; simpa using hc_1)
          (by have := hpre_9; have := hpre_22.heapEnd_le; omega)
       have hC := ctxD_of hpre hpre_22 hpre_4 (by omega) hS)
  all_goals obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  all_goals obtain ⟨p1, p2, p3, -, -, -, p7, p8, -⟩ := hC.ptr
  all_goals try first
    | exact absurd (pow2_of_dvd hpre_19) hc
    | exact inWindow_iff.2 (by aff_omega)
    | exact noCodeH hpre_22 (by simp only [MachineState.code_setMem]) (inWindow_iff.2 (by aff_omega))
    | (have hz : m.getMem (regs .x10 + 8#64) = 0#64 := hc
       have hnil : l.holes = [] := by
        have h := holesAt_head hpre_5
        rw [← toNat_add_ofNat (a := regs .x10) (k := 8) (by omega), memNat_word, hz] at h
        cases hh : l.holes with
        | nil => rfl
        | cons g r => rw [hh] at h hpre_10; have := hpre_10 g (by simp); simp at h; omega
       exact emptyT hp hC hk hnil ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩)
    | (have hz : ¬ m.getMem (regs .x10 + 8#64) = 0#64 := hc
       obtain ⟨f, after, hcons⟩ : ∃ f after, l.holes = f :: after := by
        cases hh : l.holes with
        | nil =>
          have h := holesAt_head hpre_5
          rw [hh, ← toNat_add_ofNat (a := regs .x10) (k := 8) (by omega), memNat_word] at h
          exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hz
        | cons g r => exact ⟨g, r, rfl⟩
       exact holesT hp hC hpre_2 (by omega) hk hcons
         ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  -- the layout check: the aligned size is far below `2^63 - align`
  all_goals exact absurd hc (check_small (by omega) (by omega))

end Rv64mc.ProofF.Alloc.Deallocate

/-- info: 'Rv64mc.ProofF.Alloc.Deallocate.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.Deallocate.total
