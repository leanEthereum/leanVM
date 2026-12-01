/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Exact

  `allocate_first_fit` where the current hole is exactly the aligned size (label 58, program counter 116): the hole
  is unlinked (the previous `next` word takes its `next`), and the result is `Ok` with its address.

  ## Main results

  * `exactT`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Common
import Rv64mc.Tactic.SymT

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {hs : List Hole} {regs : Reg → Word}
  {m : MachineState} {top Sw ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **An exact fit**: the hole unlinked, the result its address. -/
theorem exactT (hp : p[i]? = some (tmpl L)) (hC : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {pre after : List Hole} {c : Hole} {cw pw : Word} (heq : hs = pre ++ c :: after)
    (hseg : Seg (memNat m) ((regs .x11).toNat + 8) pre (pw.toNat + 8))
    (hcur : HolesAt (memNat m) 0 8 (pw.toNat + 8) (c :: after)) (hcw : cw.toNat = c.addr)
    (hff : firstFit pre Sw.toNat (regs .x12).toNat = none) (hsz : c.size = Sw.toNat) {R : Reg → Word}
    (hR : AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x11 = cw ∧ R .x12 = pw ∧ R .x13 = Sw ∧
      R .x15 = regs .x12 ∧ R .x16 = cw ∧ R .x7 = cw) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 116, ret, top⟩ :: rest, R, m⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20⟩ := hC.nums
  obtain ⟨hpv, hp8, hpw, hpd⟩ := hC.prev heq hseg
  have hc0 := hC.hole (g := c) (by rw [heq]; simp)
  have hpc := hpd c (by simp)
  have w1 : 0xa0000000 ≤ (regs .x10).toNat := by omega
  have w2 : (0x10000000 ≤ pw.toNat ∧ pw.toNat + 16 ≤ 0x78000000) ∨
      (0xa0000000 ≤ pw.toNat ∧ pw.toNat + 16 ≤ 0xc0000000) := by omega
  have w3 : 0x10000000 ≤ cw.toNat ∧ cw.toNat + 16 ≤ 0x78000000 ∧ cw.toNat % 8 = 0 := by omega
  have w4 : pw.toNat + 16 ≤ cw.toNat ∨ cw.toNat + 16 ≤ pw.toNat := by omega
  have ap : (pw + 8#64).toNat = pw.toNat + 8 := toNat_add_ofNat (by omega)
  have ac : (cw + 8#64).toNat = cw.toNat + 8 := toNat_add_ofNat (by omega)
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rv_introT hR
  rv_symT hp
  all_goals try first
    | contradiction
    | exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
    | exact noCodeH hC.win (by simp only [MachineState.code_setMem]) (inWindow_iff.2 (by omega))
  · show FrameW (AffW hs regs m) m _
    rv_frameW
    · exact hC.affW_prev heq hseg
    · exact affW_hole (g := c) (by rw [heq]; simp) (by aff_omega) (by aff_omega)
    · exact hC.affW_prev heq hseg
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · have hsp : splitHole c Sw.toNat (regs .x12).toNat = some (c.addr, []) := by
      rw [splitHole_aligned (hC.aligned (by rw [heq]; simp)) hc0.1 n18]; simp [hsz]
    rw [← hC.size, firstFit_at heq hff hsp, List.nil_append]
    have hin : ∀ g ∈ pre ++ after, g ∈ hs := fun g hg => by
      rw [heq]
      rcases List.mem_append.1 hg with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have hok : ∀ g ∈ pre ++ after, 16 ≤ g.size := fun g hg => (hC.hole (hin g hg)).2.1
    have hout : ∀ (a : Word), (regs .x10).toNat ≤ a.toNat → ∀ x,
        (x = (regs .x11).toNat + 8 ∨ ∃ g ∈ pre ++ after, g.Mem x) → x < a.toNat := fun a ha x hx => by
      have := hC.below (x := x) (by rcases hx with h | ⟨g, hg, h⟩; exacts [.inl h, .inr ⟨g, hin g hg, h⟩]); omega
    have hM : ∀ x, x < 2 ^ 64 → x ≠ pw.toNat + 8 → (x < c.addr ∨ c.addr + c.size ≤ x) →
        memNat (((m.setMem (pw + 8#64) 0#64).setMem (cw + 8#64) 0#64).setMem (pw + 8#64) (m.getMem (cw + 8#64))) x =
          memNat m x := fun x h1 h2 h3 => by
      rw [memNat_setMem_ne h1 (by aff_omega), memNat_setMem_ne h1 (by aff_omega), memNat_setMem_ne h1 (by aff_omega)]
    have hf : memNat (((m.setMem (pw + 8#64) 0#64).setMem (cw + 8#64) 0#64).setMem (pw + 8#64)
        (m.getMem (cw + 8#64))) (pw.toNat + 8) = memNat m (c.addr + 8) := by
      rw [memNat_setMem_eq (by aff_omega), ← memNat_word, ac, hcw]
    refine ⟨?_, ?_, ?_, holesAt_setMem_above hok (holesAt_setMem_above hok (holesAt_setMem_above hok
      (holesAt_append (hC.seg_keep heq hseg hM) (hC.after_keep heq hseg hcur hf hM)) (hout _ le_rfl))
      (hout _ (by aff_omega))) (hout _ (by aff_omega))⟩
    · rw [memNat_setMem_ne (by aff_omega) (by aff_omega), memNat_setMem_ne (by aff_omega) (by aff_omega),
        memNat_setMem_eq rfl, hcw]
    · rw [memNat_setMem_ne (by aff_omega) (by aff_omega), memNat_setMem_eq (by aff_omega)]
    · rw [memNat_setMem_eq (by aff_omega), hC.size]
  · simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Alloc.AllocateFirstFit
