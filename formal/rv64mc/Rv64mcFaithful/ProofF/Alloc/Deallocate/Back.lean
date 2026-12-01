/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.Back

  `deallocate` with the freed block in front of the first hole (`Cursor::try_insert_back`, label 18, program counter
  36): the merge loop's ghost state once the block is linked in front of the first hole, from which `mergeT` runs
  one iteration. Under `DeallocPreC` the block stays where it is: at `bottom` the code rewrites the same header there.

  ## Main results

  * `CtxD.back_ghost`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit

variable {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {top Sw : Word}

/-- **The merge loop's ghost state after `try_insert_back`**: the freed block in front of the first hole, from
the memory's `next` and `size` words. -/
theorem CtxD.back_ghost {tw : Word} (hC : CtxD env l regs m top Sw tw) {f : Hole} {after : List Hole}
    (hcons : l.holes = f :: after) (hlt : (regs .x11).toNat + Sw.toNat ≤ f.addr) {M : MachineState}
    (h1 : memNat M ((regs .x10).toNat + 8) = (regs .x11).toNat) (h2 : memNat M (regs .x11).toNat = Sw.toNat)
    (h3 : memNat M ((regs .x11).toNat + 8) = f.addr)
    (hkeep : ∀ x, x < 2 ^ 64 → (x < (regs .x11).toNat ∨ (regs .x11).toNat + Sw.toNat ≤ x) →
      x ≠ (regs .x10).toNat + 8 → memNat M x = memNat m x)
    (hfr : FrameW (DeallocW env l regs m) m M) (hst : env.Static M) (hcode : M.code = m.code) :
    MGhost env l regs m M 1 (regs .x11).toNat := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, p4, p5, -, p7, p8, p9⟩ := hC.ptr
  have hh := hC.pre.1.1
  have hok := hC.pre.1.2.2.2.2.2.1
  rw [hcons] at hh hok p9
  have hin : ∀ g ∈ f :: after, g.addr % 8 = 0 ∧ 16 ≤ g.size ∧ l.bottom ≤ g.addr ∧ g.stop ≤ l.top := fun g hg => by
    have := hok.1 g hg; exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨[], ⟨(regs .x11).toNat, Sw.toNat⟩, f :: after, (regs .x10).toNat + 8, rfl, rfl,
    ⟨h1, by simpa using h2, holesAt_frame' (fun g hg => (hin g hg).2.1) hh ?_ ?_⟩, ⟨?_, ?_⟩, ?_, ?_, hfr, hst,
    hcode⟩
  · rw [h3]; exact hh.1.symm
  · rintro x ⟨g, hg, hm⟩
    have := p9 g hg; have := hin g hg
    simp only [Disj, Hole.Mem, Hole.stop] at *
    exact hkeep x (by omega) (by omega) (by omega)
  · intro g hg
    rw [List.nil_append] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨p1, p8, p2, p3⟩
    · exact hin g hg
  · exact List.pairwise_cons.2 ⟨fun g hg => (p9 g hg).symm, hok.2⟩
  · have hf := (hin f (by simp)).2.1
    simp only [HoleList.deallocate, hcons, List.nil_append, ← hC.size, Hole.stop,
      checkMergeBottom_eq (h := ⟨(regs .x11).toNat, Sw.toNat⟩) p4, show (regs .x11).toNat < f.addr by omega, hlt,
      ↓reduceIte]
  · intro g hg a ha
    rcases List.mem_cons.1 hg with rfl | hg
    · exact .inr (.inr (.inr (.inl ⟨ha.1, by simp only [freed, Hole.stop, Hole.Mem] at ha ⊢; rw [← hC.size]; omega⟩)))
    · exact .inr (.inr (.inl ⟨g, by rw [hcons]; exact hg, ha⟩))

end Rv64mc.ProofF.Alloc.Deallocate
