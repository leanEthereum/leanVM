/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.TabKeep

  **What a table pass's step and its free keep.** Both change only words of `PW`: the stack below the frame, the
  allocator's static, and heap words in no block of the entry's live set. `Pass.keep'` keeps every part of `Pass`
  but the buffer's elements under such a change. A step writes `Rg`, the stack below the frame and the buffer's
  elements, which lies in `PW` (`rg_pw`, the buffer being a block in use off the entry's), and misses the frame's
  slots, the table's block and the allocator (`Tl.keep`). A step's buffer is one `elist_set` per element written.

  ## Main definitions

  * `PW`, `Rg`

  ## Main results

  * `elist_set`, `Pass.keep'`, `rg_pw`, `Tl.keep`
  * `step_limbs`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Table
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Multilinear.EqKernel.TabK

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerAtH scaledNewList scaledNewList_limbs)
open Rv64mc.ProofF.Heap (allocAt_keep' hole_free)

/-- **The words a step or a free may change**: the stack below the frame, the allocator's static, heap words in no
block of the entry's live set. -/
def PW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (X.env.alloc.heap ≤ a.toNat ∧ a.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∨
    (X.env.alloc.bottom ≤ a.toNat ∧ a.toNat < X.env.alloc.top ∧ ∀ c ∈ X.live, ¬ c.Mem a.toNat)

/-- **The words a step writes**: the stack below the frame (`Scaled::mul`'s) and the buffer's elements. -/
def Rg (X : Ctx) (bO : Hole) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.N)

/-- **One element written**: its two limbs stored at `p + 16 idx` and `p + 16 idx + 8`. -/
theorem elist_set {M : MachineState} {p a0 a1 : Word} {xs : List (Word × Word)} {idx : Nat} (e : Word × Word)
    (h : EListAtH M p xs) (hi : idx < xs.length) (h0 : a0.toNat = p.toNat + 16 * idx)
    (h1 : a1.toNat = p.toNat + 16 * idx + 8) :
    EListAtH ((M.setMem a0 e.1).setMem a1 e.2) p (xs.set idx e) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨hb, hel⟩ := h
  simp only [GenF.Layouts.E.byteSize, h64] at hb
  refine ⟨by rw [List.length_set]; simpa only [GenF.Layouts.E.byteSize, h64] using hb, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have q0 : (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c0).toNat =
      p.toNat + 16 * k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, h64]; omega
  have q1 : (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat =
      p.toNat + 16 * k + 8 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, h64]; omega
  obtain ⟨e0, e1⟩ := hel k hk
  unfold EAtH
  by_cases hki : k = idx
  · subst hki
    rw [List.getElem_set_self, BitVec.eq_of_toNat_eq (q0.trans h0.symm), BitVec.eq_of_toNat_eq (q1.trans h1.symm),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩
  · rw [List.getElem_set_ne (Ne.symm hki), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q0, h1]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q0, h0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q1, h1]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q1, h0]; omega))]
    exact ⟨e0, e1⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat} {X : Ctx} {ret : Word}

/-- The geometry the keeps need: the frame below the top and above the stack limit, the allocator's static below
the stack limit, the heap below its static. -/
theorem tgeo (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) :
    X.sp.toNat = X.top.toNat - 0x220 ∧ X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat ∧ X.top.toNat ≤ 0xc0000000 ∧
      X.env.alloc.heap + X.env.alloc.statSize ≤ X.env.stackLimit.toNat ∧ 0xa0000000 ≤ X.env.alloc.heap ∧
      0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 ∧
      X.env.alloc.top ≤ X.env.staticLo.toNat := by
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hroom := F.roomD
  rw [← he] at hroom
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  exact ⟨sp_toNat (by omega), by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A frame slot is outside `PW`. -/
theorem not_pw_at (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {o : Nat} (ho : o < 0x220) :
    ¬ PW X (X.at_ o) := by
  obtain ⟨hs, hl, ht, hst, hh, -, hat, -⟩ := tgeo he F
  unfold PW Ctx.at_
  rw [fr_toNat (by omega) ho, hs]
  omega

/-- A frame slot is outside `Rg`. -/
theorem not_rg_at (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bO : Hole}
    (hb : bO.addr + 16 * X.N ≤ X.env.alloc.top) {o : Nat} (ho : o < 0x220) : ¬ Rg X bO (X.at_ o) := by
  obtain ⟨hs, hl, ht, hst, hh, -, hat, -⟩ := tgeo he F
  unfold Rg Ctx.at_
  rw [fr_toNat (by omega) ho, hs]
  omega

/-- **`Pass` but the buffer's elements is kept** under a change in `PW`, with `sp` and the masks in the new
registers and the new elements given. -/
theorem Pass.keep' (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bO : Hole}
    {k : Nat} {xs ys : List E} {r r' : Reg → Word} {M M' : MachineState} (hP : Pass X bO k xs r M)
    (hF : FrameW (PW X) M M') (hc : M'.code = M.code) (hst : X.env.Static M') (h2 : r' .x2 = X.sp)
    (hm : Masks r') (hel : EListAtH M' (pw bO) (ys.map Model.limbs)) : Pass X bO k ys r' M' := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, -, hcode⟩, hIn, hFix, hOb, -, hk, h40, h48,
    -⟩ := hP
  obtain ⟨hs, hl, ht, hst', hh, hbot, hat, -⟩ := tgeo he F
  have hx2 := hE.x2
  have kA : ∀ o, o < 0x220 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hF _ (not_pw_at he F ho)
  obtain ⟨-, hslot, -, hkept, -, -⟩ := hE.pre
  obtain ⟨g, hg, -⟩ := hE.1.2.2.2.1.2
  have kS : ∀ c, c < 24 → M'.getMem (X.regs .x10 + BitVec.ofNat 64 c) = M.getMem (X.regs .x10 + BitVec.ofNat 64 c) := by
    intro c hc
    obtain ⟨-, hw, hloc⟩ := hslot
    have hw' := inWindow_iff.1 hw
    simp only [GenF.Layouts.Vec.byteSize] at hw' hloc
    refine hF _ fun hp => ?_
    unfold PW at hp
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64] at hp
    rcases hloc with ⟨h1, h1'⟩ | ⟨b, hb, -, h1, h2⟩
    · rw [hx2] at h1; omega
    · have := allocAt_block hg hb
      simp only [Hole.stop] at h2
      rcases hp with hp | hp | ⟨-, -, hp⟩
      · omega
      · omega
      · exact hp b hb ⟨by omega, by simp only [Hole.stop]; omega⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ := hOb
  refine ⟨⟨h2, (kA _ (by omega)).trans f1, (kA _ (by omega)).trans f2, (kA _ (by omega)).trans f3,
    (kA _ (by omega)).trans f4, (kA _ (by omega)).trans f5, (kA _ (by omega)).trans f6, (kA _ (by omega)).trans f7,
    (kA _ (by omega)).trans f8, (kA _ (by omega)).trans f9, (kA _ (by omega)).trans f10,
    (kA _ (by omega)).trans f11, (kA _ (by omega)).trans f12, (kA _ (by omega)).trans f13,
    FrameW.trans hFW hF fun a ha => ?_, hst, hc.trans hcode⟩, ?_, ?_, ⟨o1, o2, o3, o4, o5, o6,
    (kS _ (by decide)).trans c1, (kS _ (by decide)).trans c2, (kS _ (by decide)).trans c3⟩, hm, hk,
    (kA _ (by omega)).trans h40, (kA _ (by omega)).trans h48, hel⟩
  · -- the change is in the entry's write set
    unfold Ctx.Wr HeapW MayWriteH
    rw [hx2]
    rcases ha with ha | ha | ⟨h1, h2, h3⟩
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b hb hm⟩))
  · -- the point, kept by the entry's contract
    obtain ⟨hlen, hpt, hne⟩ := hIn
    refine ⟨hlen, elistAtH_keep hpt fun a h1 h2' => hF a fun hp => hkept a h1 ?_ ?_, hne⟩
    · simpa only [List.length_map, GenF.Layouts.E.byteSize] using h2'
    · unfold MayWriteH
      unfold PW at hp
      rw [hx2]
      rcases hp with hp | hp | ⟨h1, h2, h3⟩
      · exact .inl ⟨hp.1, by omega⟩
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b hb hm⟩))
  · obtain ⟨f0, f8', f10', f18, f20, f28, f30, f38, f170, f178, f180, f188, f190, f198⟩ := hFix
    exact ⟨(kA _ (by omega)).trans f0, (kA _ (by omega)).trans f8', (kA _ (by omega)).trans f10',
      (kA _ (by omega)).trans f18, (kA _ (by omega)).trans f20, (kA _ (by omega)).trans f28,
      (kA _ (by omega)).trans f30, (kA _ (by omega)).trans f38, (kA _ (by omega)).trans f170,
      (kA _ (by omega)).trans f178, (kA _ (by omega)).trans f180, (kA _ (by omega)).trans f188,
      (kA _ (by omega)).trans f190, (kA _ (by omega)).trans f198⟩

/-- The buffer's size covers its elements. -/
theorem ob_size {bO : Hole} {M : MachineState} (hOb : Ob X bO M) : 16 * X.N ≤ bO.size := by
  rw [hOb.1]
  exact le_alignSize _

/-- **A step's writes are in `PW`**: the buffer is a block in use, so in no block of the entry's. -/
theorem rg_pw {bO : Hole} {M : MachineState} (hOb : Ob X bO M) {h : LHeap} {bT : Hole}
    (hA : AllocAt X.env.alloc M h (bT :: bO :: X.live)) :
    ∀ a, Rg X bO a → PW X a := by
  rintro a (ha | ⟨h1, h2⟩)
  · exact .inl ha
  · have hsz := ob_size hOb
    obtain ⟨-, o2, -, -, o5, o6, -⟩ := hOb
    simp only [GenF.Layouts.E.byteSize] at o6
    refine .inr (.inr ⟨by omega, by omega, fun c hc hm => o2 ?_⟩)
    have := Canon.eq_of_mem hA.1.2.2.1 (List.mem_append_right _ (by simp [hc]))
      (List.mem_append_right _ (by simp)) hm (x := a.toNat) (e := bO) ⟨h1, by simp only [Hole.stop]; omega⟩
    exact this ▸ hc

/-- **The table, its tag's copy, its spills and the allocator are kept** by a step's writes. -/
theorem Tl.keep (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {bO bT : Hole} {k : Nat} {M M' : MachineState}
    {h : LHeap} (hOb : Ob X bO M) (hbT : bT ∉ bO :: X.live) (hA : AllocAt X.env.alloc M h (bT :: bO :: X.live))
    (hSc : ScalerAtH M (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT])
    (hF : FrameW (Rg X bO) M M') :
    ScalerAtH M' (X.at_ 0x1a0) (.table (Model.scaledNewE (X.pt.getD k 0))) [bT] ∧
      (∀ o, o < 0x220 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      AllocAt X.env.alloc M' h (bT :: bO :: X.live) := by
  have hsz := ob_size hOb
  obtain ⟨hs, hl, ht, hst', hh, hbot, hat, -⟩ := tgeo he F
  obtain ⟨-, o2, -, -, o5, o6, -⟩ := hOb
  simp only [GenF.Layouts.E.byteSize] at o6
  have hc := hA.1.2.2.1
  have hmO : bO ∈ h.list.holes ++ bT :: bO :: X.live := List.mem_append_right _ (by simp)
  refine ⟨?_, fun o ho => hF _ (not_rg_at he F o6 ho), allocAt_keep' hA hF fun a ha => ?_⟩
  · unfold ScalerAtH at hSc ⊢
    refine EVecAtH.keep hSc hF ?_ fun b hb x h1 h2 hr => ?_
    · have hdr : ∀ c, X.at_ 0x1a0 + BitVec.ofNat 64 GenF.Layouts.Scaler.Table.f0 + BitVec.ofNat 64 c =
          X.at_ (0x1a0 + c) := fun c => by
        simp only [Ctx.at_, BitVec.add_assoc, BitVec.ofNat_add_ofNat, GenF.Layouts.Scaler.Table.f0]
      refine ⟨?_, ?_, ?_⟩ <;> (rw [hdr]; exact not_rg_at he F o6 (by norm_num))
    · rw [List.mem_singleton] at hb
      subst hb
      have hbk := allocAt_block hA (List.mem_cons_self ..)
      rcases hr with hr | ⟨r1, r2⟩
      · omega
      · have := Canon.eq_of_mem hc (List.mem_append_right _ (List.mem_cons_self ..)) hmO (x := x.toNat)
          ⟨h1, by simp only [Hole.stop]; omega⟩ ⟨r1, by simp only [Hole.stop]; omega⟩
        exact hbT (this ▸ List.mem_cons_self ..)
  · refine ⟨?_, fun g hg hm => ?_⟩
    · rcases ha with ha | ha <;> omega
    · obtain ⟨hb1, hb2, hb3⟩ := hole_free hA.1 hg hm
      rcases ha with ha | ⟨r1, r2⟩
      · omega
      · exact hb3 bO (by simp) ⟨r1, by simp only [Hole.stop]; omega⟩

/-! ## The Model's steps -/

/-- **A table step on limbs**: the high element the table's product of the low one, the low one their sum. -/
theorem step_limbs (r : E) {k : Nat} (hk : 8 ≤ k) (out : List E) {j : Nat} (hj : j < out.length) :
    (Model.eqKernelStep (Model.Scaler.new r (2 ^ k)) (2 ^ k) out j).map Model.limbs =
      (((out.map Model.limbs).set (j + 2 ^ k)
          (Model.scaledMul ((scaledNewList r).map Model.limbs) (Model.limbs out[j]))).set j
        (Model.eAdd (Model.limbs out[j])
          (Model.scaledMul ((scaledNewList r).map Model.limbs) (Model.limbs out[j])))) := by
  have h256 : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
  have hm : (Model.Scaler.new r (2 ^ k)).mul out[j] =
      Model.ofLimbsW (Model.scaledMul ((scaledNewList r).map Model.limbs) (Model.limbs out[j])) := by
    simp only [Model.Scaler.new, h256, ↓reduceIte, scaledNewList_limbs]; rfl
  unfold Model.eqKernelStep
  simp only [List.getD_eq_getElem _ _ hj, List.map_set, hm, ← Model.eAdd_eq, Model.limbs_ofLimbsW]

end Rv64mc.ProofF.Multilinear.EqKernel.TabK
