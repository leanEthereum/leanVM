/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.Holes

  `deallocate` with a first hole `f` (label 18, program counter 36). In front of `f` (`Cursor::try_insert_back`):
  the `assert!` that the block ends at or before `f` (else `panic`, excluded: the block is apart from every hole),
  the block linked in front of `f`, and the merge loop with one iteration from the block (`mergeT`); under
  `DeallocPreC` the block stays where it is, and at `bottom` the code rewrites the same header there. At or above
  `f`: the walk (`walkT`).

  The run stops at the `panic` call (program counter 304) and proves it unreachable, so the proof needs no contract
  for `panic` and no link facts. Its windows' arithmetic stays clear of `simp` on the frame's offset `-80`, whose
  literal near `2^64` makes a proof the kernel rejects (`toNat_add_neg'`).

  ## Main results

  * `holesT`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Back
import Rv64mcFaithful.ProofF.Alloc.Deallocate.Walk

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (Link tmpl)

variable {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {top Sw : Word}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **With a first hole `f`**: the block in front of `f` (`try_insert_back`), linked there and merged with it where
they touch; or at or above it, the walk. -/
theorem holesT (hp : p[i]? = some (tmpl L))
    (hC : CtxD env l regs m top Sw (m.getMem (regs .x10 + 0x0000000000000018#64))) (hsp : regs .x2 = top)
    (htop : top.toNat % 8 = 0)
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {f : Hole} {after : List Hole} (hcons : l.holes = f :: after)
    {R : Reg → Word}
    (hR : AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x11 = Sw ∧
      R .x12 = regs .x12 ∧ R .x14 = regs .x11 ∧ R .x15 = m.getMem (regs .x10 + 0x0000000000000008#64)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest,
      R, (m.setMem (regs .x11) Sw).setMem (regs .x11 + 0x0000000000000008#64) 0x0000000000000000#64⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, p4, p5, -, p7, p8, p9⟩ := hC.ptr
  have hh := hC.pre.1.1
  rw [hcons] at hh
  have hok := hC.pre.1.2.2.2.2.2.1
  rw [hcons] at hok
  have hf := hok.1 f (by simp)
  have wf : (m.getMem (regs .x10 + 0x0000000000000008#64)).toNat = f.addr := by
    rw [← memNat_word, show (regs .x10 + 0x0000000000000008#64).toNat = (regs .x10).toNat + 8 by
      rw [BitVec.toNat_add]; simp; omega]
    exact hh.1
  have wb : (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat = l.bottom := by
    rw [← memNat_word, show (regs .x10 + 0x0000000000000010#64).toNat = (regs .x10).toNat + 16 by
      rw [BitVec.toNat_add]; simp; omega, p5]
  have w1 : 0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 32 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 := by
    omega
  have w2 : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 ≤ 0x78000000 ∧ (regs .x11).toNat % 8 = 0 := by
    omega
  have w3 : 0x10000000 ≤ (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat ∧
      (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat + 16 ≤ 0x78000000 := by
    rw [wb]; omega
  have w4 : (m.getMem (regs .x10 + 0x0000000000000018#64)).toNat ≤ 0x78000000 := by omega
  have w5 : (m.getMem (regs .x10 + 0x0000000000000008#64)).toNat ≤ 0x78000000 := by
    rw [wf]; simp only [Hole.stop] at hf; omega
  rv_introT hR
  rv_symT hp stop [90, 156, 304]
  all_goals try exact noCodeH hC.win (by simp only [MachineState.code_setMem]) (inWindow_iff.2 (by aff_omega))
  -- at or above the first hole: the walk
  · rw [BitVec.le_def, wf] at hc
    refine walkT hp hC hsp htop hk ⟨by rw [hcons]; rfl, hc, ?_⟩ hC.wmem_init
      ⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩ wf
    simp only [HoleList.deallocate, hcons, ← hC.size, show ¬ (regs .x11).toNat < f.addr by omega, ↓reduceIte,
      List.nil_append]
  all_goals have hlt : (regs .x11).toNat < f.addr := by rw [BitVec.lt_def, wf] at hc_1; exact hc_1
  -- overlapping the first hole: excluded, the block is apart from every hole
  · exfalso
    rw [BitVec.lt_def, wf, BitVec.toNat_add] at hc
    have := p9 f (by rw [hcons]; simp)
    simp only [Disj, Hole.stop] at this
    omega
  -- linked in front: the merge loop, once
  · rw [BitVec.le_def, wf, BitVec.toNat_add] at hc_2
    refine mergeT hp hC hk 1 _ _ ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega,
      ?_⟩
    refine hC.back_ghost hcons (by omega) ?_ ?_ ?_ (fun x hb hx hs => ?_) ?_ ?_
      (by simp only [MachineState.code_setMem])
    · mem_rd; rfl
    · mem_rd; rfl
    · mem_rd; exact wf
    · mem_rd; rfl
    · show FrameW _ m _
      rv_frameW
      all_goals first | exact .inr (.inl rfl) | (refine .inr (.inr (.inr (.inl ⟨?_, ?_⟩))) <;>
        simp only [freed, Hole.stop, ← hC.size] <;> aff_omega)
    · rv_staticH
      all_goals first | exact hC.stat | aff_omega
  -- at `bottom`: the same header rewritten there, then linked in front
  · rw [BitVec.le_def, wf, BitVec.toNat_add] at hc_2
    have hpb : (regs .x11).toNat = l.bottom := by
      rw [BitVec.lt_def, BitVec.toNat_add, wb] at hc; simp only [BitVec.toNat_ofNat] at hc; omega
    refine mergeT hp hC hk 1 _ _ ⟨⟨by unfold AbiRegs; and_intros <;> rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, by omega,
      ?_⟩
    refine hC.back_ghost hcons (by omega) ?_ ?_ ?_ (fun x hb hx hs => ?_) ?_ ?_
      (by simp only [MachineState.code_setMem])
    · mem_rd; omega
    · mem_rd; simp only [BitVec.toNat_sub, BitVec.toNat_add, wb]; omega
    · mem_rd; exact wf
    · mem_rd; rfl
    · show FrameW _ m _
      rv_frameW
      all_goals first | exact .inr (.inl rfl) | (refine .inr (.inr (.inr (.inl ⟨?_, ?_⟩))) <;>
        simp only [freed, Hole.stop, ← hC.size] <;> aff_omega)
    · rv_staticH
      all_goals first | exact hC.stat | aff_omega

end Rv64mc.ProofF.Alloc.Deallocate
