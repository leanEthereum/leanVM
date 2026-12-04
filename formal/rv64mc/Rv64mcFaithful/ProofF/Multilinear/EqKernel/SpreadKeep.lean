/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.SpreadKeep

  **What a plain pass's cuts keep across stores into the frame's scratch** `[sp + 0x50, sp + 0x170)` (`Scr`): the
  frame, the point, the prologue's words, the buffer's header and elements, the pass's spills (`Pass.keep`), and the
  allocator (`Hp.keep`). The scratch holds the spread's pieces and masks and the plain loop's own words; every slot a
  cut names outside them, and the point, the slot and the buffer lie outside the stack frame.

  ## Main definitions

  * `Scr`

  ## Main results

  * `Pass.keep`, `Hp.keep`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Heap (allocAt_keep)

/-- **The plain pass's scratch**: the frame's words from `sp + 0x50` to `sp + 0x170`. -/
def Scr (X : Ctx) (a : Word) : Prop := X.sp.toNat + 0x50 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x170

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat} {X : Ctx} {ret : Word}

/-- The geometry the keeps need: the frame below the top, above the stack limit, the heap below both. -/
theorem geo (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) :
    X.sp.toNat = X.top.toNat - 0x220 ∧ X.env.stackLimit.toNat + 0x220 ≤ X.top.toNat ∧
      X.env.alloc.top < X.env.stackLimit.toNat ∧ X.top.toNat ≤ 0xc0000000 := by
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hroom := F.roomD
  rw [← he] at hroom
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hsl := hwin.stackLimit_ge
  exact ⟨sp_toNat (by omega), by omega, by omega, by omega⟩

theorem not_scr_at (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {o : Nat}
    (ho : o < 0x50 ∨ (0x170 ≤ o ∧ o < 0x220)) : ¬ Scr X (X.at_ o) := by
  obtain ⟨hs, hl, -, -⟩ := geo he F
  unfold Scr Ctx.at_
  rw [fr_toNat (by omega) (by omega), hs]
  omega

theorem not_scr_out (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {a : Word}
    (ha : a.toNat < X.env.stackLimit.toNat ∨ X.top.toNat ≤ a.toNat) : ¬ Scr X a := by
  obtain ⟨hs, hl, -, -⟩ := geo he F
  unfold Scr
  omega

/-- **The allocator is kept** by stores into the scratch. -/
theorem Hp.keep (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) {M M' : MachineState} {lv : List Hole}
    {δ : Nat} (hH : Hp X M lv δ) (hF : FrameW (Scr X) M M') : Hp X M' lv δ := by
  obtain ⟨h, hA, hhi⟩ := hH
  obtain ⟨hs, hl, ht, -⟩ := geo he F
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  refine ⟨h, allocAt_keep hA hF fun a ha => ⟨?_, ?_⟩, hhi⟩ <;> unfold Scr at ha <;> omega

/-- **`Pass` is kept** by stores into the scratch, with `sp` and the masks in the new registers. -/
theorem Pass.keep (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret) {bO : Hole}
    {k : Nat} {xs : List E} {r r' : Reg → Word} {M M' : MachineState} (hP : Pass X bO k xs r M)
    (hF : FrameW (Scr X) M M') (hc : M'.code = M.code) (hst : X.env.Static M') (h2 : r' .x2 = X.sp)
    (hm : Masks r') (hxs : xs.length = X.N) : Pass X bO k xs r' M' := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, -, hcode⟩, hIn, hFix, hOb, -, hk, h40, h48,
    hel⟩ := hP
  obtain ⟨hs, hl, ht, htop⟩ := geo he F
  have hx2 := hE.x2
  have kA : ∀ o, (o < 0x50 ∨ (0x170 ≤ o ∧ o < 0x220)) → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho => hF _ (not_scr_at he F ho)
  have kO : ∀ a : Word, (a.toNat < X.env.stackLimit.toNat ∨ X.top.toNat ≤ a.toNat) → M'.getMem a = M.getMem a :=
    fun a ha => hF _ (not_scr_out he F ha)
  -- the header slot: in the caller's stack or a block in use, both off the frame
  obtain ⟨-, hslot, -, -, -, -⟩ := hE.pre
  obtain ⟨g, hg, -⟩ := hE.1.2.2.2.1.2
  have hW0 := hE.2.winFacts
  unfold WinFacts at hW0
  have kS : ∀ c, c < 24 → M'.getMem (X.regs .x10 + BitVec.ofNat 64 c) = M.getMem (X.regs .x10 + BitVec.ofNat 64 c) := by
    intro c hc
    obtain ⟨-, hw, hloc⟩ := hslot
    have hw' := inWindow_iff.1 hw
    simp only [GenF.Layouts.Vec.byteSize] at hw' hloc
    refine kO _ ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]
    rcases hloc with ⟨h1, h1'⟩ | ⟨b, hb, -, h1, h2⟩
    · rw [hx2] at h1; right; omega
    · have := allocAt_block hg hb
      simp only [Hole.stop] at h2
      left; omega
  obtain ⟨o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ := hOb
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨h2, (kA _ (by omega)).trans f1, (kA _ (by omega)).trans f2, (kA _ (by omega)).trans f3,
    (kA _ (by omega)).trans f4, (kA _ (by omega)).trans f5, (kA _ (by omega)).trans f6, (kA _ (by omega)).trans f7,
    (kA _ (by omega)).trans f8, (kA _ (by omega)).trans f9, (kA _ (by omega)).trans f10,
    (kA _ (by omega)).trans f11, (kA _ (by omega)).trans f12, (kA _ (by omega)).trans f13,
    FrameW.trans hFW hF fun a ha => HeapW.stack (by unfold Scr at ha; omega) (by rw [hx2]; unfold Scr at ha; omega),
    hst, hc.trans hcode⟩, ?_, ?_, ⟨o1, o2, o3, o4, o5, o6, (kS _ (by decide)).trans c1, (kS _ (by decide)).trans c2,
    (kS _ (by decide)).trans c3⟩, hm, hk, (kA _ (by omega)).trans h40, (kA _ (by omega)).trans h48,
    elistAtH_keep hel fun a h1 h2 => kO a (.inl ?_)⟩
  · -- the point, off the frame
    obtain ⟨hlen, hpt, hne⟩ := hIn
    refine ⟨hlen, elistAtH_keep hpt fun a h1 h2' => kO a ?_, hne⟩
    rcases hne with h0 | ⟨-, -, h3⟩
    · rw [h0] at h2'; simp at h2'; omega
    · simp only [List.length_map, GenF.Layouts.E.byteSize] at h2' h3
      rw [hx2] at h3
      omega
  · obtain ⟨f0, f8', f10', f18, f20, f28, f30, f38, f170, f178, f180, f188, f190, f198⟩ := hFix
    exact ⟨(kA _ (by omega)).trans f0, (kA _ (by omega)).trans f8', (kA _ (by omega)).trans f10',
      (kA _ (by omega)).trans f18, (kA _ (by omega)).trans f20, (kA _ (by omega)).trans f28,
      (kA _ (by omega)).trans f30, (kA _ (by omega)).trans f38, (kA _ (by omega)).trans f170,
      (kA _ (by omega)).trans f178, (kA _ (by omega)).trans f180, (kA _ (by omega)).trans f188,
      (kA _ (by omega)).trans f190, (kA _ (by omega)).trans f198⟩
  · -- the buffer, in the heap
    rw [hpw, List.length_map, hxs] at h2
    simp only [GenF.Layouts.E.byteSize] at o6
    omega

end Rv64mc.ProofF.Multilinear.EqKernel
