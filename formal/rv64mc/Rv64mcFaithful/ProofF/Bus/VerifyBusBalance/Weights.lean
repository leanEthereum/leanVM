/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Weights

  **Part B2 of `verify_bus_balance`** (wave B2), labels 71 to 97: from `Grd`, the two logs saved, the weights'
  buffer of sixteen `E`s allocated (the inlined `allocate_first_fit`, `halt` on `Err`, ruled out where there is
  `Room`), `used` raised, and the first sample taken from the squeeze cache when one waits: to `Smp 0` (label 269)
  or `Smp 1` (label 284).

  ## Main definitions

  * `FrW`: the frame words labels 71 to 79 write

  ## Main results

  * `smp_of`, `smp_alloc`: `Smp k` after the weights' buffer, from the executor's memory
  * `new_step`: a new block's bytes are a step's writes
  * `grd_alloc`: part B2
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The words labels 71 to 79 write in the frame: the two logs and `ALLOC + 8` (`0x128` to `0x158`), the allocation's
result (`0x3c0` to `0x3d8`). -/
def FrW (R0 : Reg → Word) (x : Word) : Prop :=
  ((spOf R0).toNat + 0x128 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x158) ∨
    ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)

/-- **`Smp k` after the weights' buffer**: from `Grd`, a memory `MA` reached by the call's step and the frame words
(`FrW`), the new block `q` of 256 bytes in use, then the squeeze cache's tag and the block written (`M`). -/
theorem smp_of (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    {tg : Model.TState} (h : Grd env l t bs live0 R0 m0 τ0 live regs m bL tg) {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ q : Nat} (hA : AllocAt env.alloc m g live) (hτ : τ ≤ τ0 + layoutsP l) {W : Word → Prop}
    {MA M : MachineState} (hfA : FrameW W m MA) (hW : ∀ x, W x → StepW env live (spOf R0) x ∨ FrW R0 x)
    (w130 : MA.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory)
    (w128 : MA.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode)
    (w150 : MA.getMem (spOf R0 + 0x150#64) = allocW env + 8#64)
    (hN : AllocNew env g live τ 256 8 q g' MA)
    (hMW : FrameW (fun x => x = R0 .x12 ∨ (q ≤ x.toNat ∧ x.toNat < q + 256)) MA M)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = R0 .x12) (r25 : regs' .x25 = R0 .x10)
    (r27 : regs' .x27 = R0 .x11) (r26 : regs' .x26 = allocW env) (r23 : regs' .x23 = 1#64)
    (r8 : (regs' .x8).toNat = q) (rw : LayoutRegs l R0 m0 regs')
    {k : Nat} {ws : List E} {tk : Model.TState} (htr : TranscriptAtH env M (R0 .x12) tk bs)
    (hempty : M.getMem (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.OptionE.None.tag)
    (hws : EsAt M (regs' .x8) ws ∧ ws.length = k) (hmod : (do grdRun l; Model.TM.samples k).run t = some (ws, tk)) :
    Smp env l t bs live0 R0 m0 τ0 (⟨q, alignSize 256⟩ :: live) regs' M bL k ws tk := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hAq := hN.mem
  have hc := hAq.1.2.2.1
  have hql : (⟨q, alignSize 256⟩ : Hole) ∈ ⟨q, alignSize 256⟩ :: live := List.mem_cons_self ..
  have hal256 : alignSize 256 = 256 := by decide
  have hqhi : q + 256 ≤ env.alloc.top := by have := hN.hi; rwa [hal256] at this
  have hqlo := hN.lo
  -- a byte of the new block is in no block of `live`
  have hqfree : ∀ x : Word, q ≤ x.toNat → x.toNat < q + 256 → ∀ b ∈ live, ¬ b.Mem x.toNat := fun x h1 h2 b hb hm => by
    have he := hc.eq_of_mem (List.mem_append_right _ hql) (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
      (x := x.toNat) (by simp only [Hole.Mem, Hole.stop]; omega) hm
    exact hN.fresh (he ▸ hb)
  have hqstep : ∀ x : Word, q ≤ x.toNat → x.toNat < q + 256 → StepW env live (spOf R0) x := fun x h1 h2 =>
    .inr (.inr (.inr ⟨by have := hN.lo; omega, by have := hN.hi; omega, fun ⟨b, hb, _, hm⟩ => hqfree x h1 h2 b hb hm⟩))
  -- the whole run's write set
  have hW' : ∀ x, W x → StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧
      x.toNat < (spOf R0).toNat + 0x568) ∨ x = R0 .x12 := fun x hx => by
    rcases hW x hx with h1 | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl h1
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
  have hMW' : ∀ x, (x = R0 .x12 ∨ (q ≤ x.toNat ∧ x.toNat < q + 256)) → StepW env live (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) ∨ x = R0 .x12 := fun x hx => by
    rcases hx with rfl | ⟨h1, h2⟩
    · exact .inr (.inr rfl)
    · exact .inl (hqstep x h1 h2)
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  -- a frame word other than `FrW`'s is kept
  have hkf : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < top.toNat → ¬ FrW R0 x → M.getMem x = m.getMem x :=
    fun x h1 h2 h3 => by
      rw [hMW x fun hx => ?_, hfA x fun hx => ?_]
      · rcases hW x hx with h4 | h4
        · exact notStep_frame (by omega) (Nat.le_refl _) h1 h4
        · exact h3 h4
      · rcases hx with rfl | ⟨h4, h5⟩
        · omega
        · omega
  have e : ∀ c : Nat, c < 0x5d0 → (spOf R0 + BitVec.ofNat 64 c).toNat = (spOf R0).toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  have hkw : ∀ c : Nat, c < 0x5d0 → (spOf R0 + BitVec.ofNat 64 c).toNat < (spOf R0).toNat + 0x568 ∨ True →
      M.getMem (spOf R0 + BitVec.ofNat 64 c) = MA.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc _ =>
    hMW _ fun hx => by
      rcases hx with he | ⟨h4, h5⟩
      · rw [← he] at t0; rw [e c hc] at t0; omega
      · have := e c hc; omega
  have hAM : AllocAt env.alloc M g' (⟨q, alignSize 256⟩ :: live) := by
    refine allocAt_frameW hAq hMW (sp := spOf R0) fun x hx => ?_
    rcases hx with rfl | ⟨h1, h2⟩
    · exact V.notStep_ta (fun b hb => List.mem_cons_of_mem _ (hl b hb)) (by omega) (Nat.le_refl _)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
    · exact notStep_block hAq hql (by simp; omega) (by simp only [hal256]; omega)
  refine ⟨V.fr_keep (V.fr_keep h.fr hfA hW' hl (Nat.le_refl _) h.fr.sp) hMW hMW' hl (Nat.le_refl _) r2, r9, r25, r27,
    (hkw 0x130 (by decide) (.inr trivial)).trans w130, (hkw 0x128 (by decide) (.inr trivial)).trans w128,
    ⟨r26, (hkw 0x150 (by decide) (.inr trivial)).trans w150⟩, rw, ?_, .inr r23, by rw [r8]; exact hN.al8, hws, ?_, ?_,
    htr, hempty, hmod⟩
  · rw [hkf _ (by rw [e _ (by decide)]; omega) (by rw [e _ (by decide)]; omega) (by
      unfold FrW; rw [e _ (by decide)]; omega)]
    exact h.depth
  · refine LayoutsAt.keep h.layouts (by omega) fun x hx => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · exact hkf x (by omega) (by omega) (by unfold FrW; omega)
    · have hbl : b ∈ live := h.heap.perm.symm.subset (List.mem_append_left _ hb)
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
      rw [hMW x fun hx => ?_, hfA x fun hx => ?_]
      · rcases hW x hx with h4 | h4
        · exact notStep_block hA hbl h1 h2 h4
        · unfold FrW at h4; omega
      · rcases hx with rfl | ⟨h4, h5⟩
        · exact off_own h.heap.perm hA V.pre.2.1.2.2.1 (Nat.le_refl _)
            (by simp only [GenF.Layouts.Transcript.byteSize]; omega) b hb ⟨h1, h2⟩
        · exact hqfree x h4 h5 b hbl (by simp only [Hole.Mem, Hole.stop]; omega)
  · obtain ⟨τ', ⟨-, -, -, -⟩, -⟩ := h.heap.budget
    refine ⟨?_, ⟨τ + alignSize 256, g', ?_, by simp, hN.top⟩, ⟨τ + alignSize 256, ⟨g', ?_, by simp, hN.top⟩, ?_⟩⟩
    · have e8 : eBuf (regs' .x8) 16 = [⟨q, alignSize 256⟩] := by simp [eBuf, vBuf, r8]
      rw [e8, List.append_assoc, List.singleton_append]
      exact (h.heap.perm.cons _).trans List.perm_middle.symm
    · exact hAM
    · exact hAM
    · rw [show 16 * GenF.Layouts.E.byteSize = 256 from rfl]
      omega

/-- **A byte of a new block of 256 bytes is a step's write**: it was free before the allocation. -/
theorem new_step {g g' : Rv64mc.Heap.Llff.LHeap} {τ q : Nat} {M : MachineState} {sp : Word}
    (hN : AllocNew env g live τ 256 8 q g' M) (x : Word) (hx : q ≤ x.toNat ∧ x.toNat < q + 256) :
    StepW env live sp x := by
  have hc := hN.mem.1.2.2.1
  have hal256 : alignSize 256 = 256 := by decide
  have hlo := hN.lo
  have hhi := hN.hi
  rw [hal256] at hhi
  refine StepW.free (by omega) (by omega) fun b hb hm => hN.fresh ?_
  have he := hc.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (x := x.toNat)
    (by simp only [Hole.Mem, Hole.stop, hal256]; omega) hm
  exact he ▸ hb

/-- **`Smp k` from the executor's memory**: `smp_of` at the memory after the frame's three stores (the logs and
`ALLOC + 8`), the call (`hf14`, its step and its result slot) and the `used` update at `ALLOC` (any value `v`). -/
theorem smp_alloc (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {bL : List Hole}
    {tg : Model.TState} (h : Grd env l t bs live0 R0 m0 τ0 live regs m bL tg) {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ q : Nat} (hA : AllocAt env.alloc m g live) (hτ : τ ≤ τ0 + layoutsP l) {m1 M : MachineState} {v : Word}
    (hf14 : FrameW (fun a => StepW env live (top + 18446744073709550128#64) a ∨ a = top + 18446744073709551088#64 ∨
        a = top + 18446744073709551088#64 + 8 ∨ a = top + 18446744073709551088#64 + 16)
      (((m.setMem (top + 18446744073709550432#64) (regs .x23)).setMem (top + 18446744073709550424#64)
        (regs .x8)).setMem (top + 18446744073709550464#64) 2684362768#64) m1)
    (hN : AllocNew env g live τ 256 8 q g' (m1.setMem 2684362760#64 v))
    (hMW : FrameW (fun x => q ≤ x.toNat ∧ x.toNat < q + 256) ((m1.setMem 2684362760#64 v).setMem (R0 .x12) 0#64) M)
    (hM0 : M.getMem (R0 .x12) = 0#64)
    {regs' : Reg → Word} (r2 : regs' .x2 = spOf R0) (r9 : regs' .x9 = R0 .x12) (r25 : regs' .x25 = R0 .x10)
    (r27 : regs' .x27 = R0 .x11) (r26 : regs' .x26 = allocW env) (r23 : regs' .x23 = 1#64)
    (r8 : (regs' .x8).toNat = q) (rw : LayoutRegs l R0 m0 regs')
    {k : Nat} {ws : List E} {tk : Model.TState} (htk : TranscriptAtH env (m.setMem (R0 .x12) 0#64) (R0 .x12) tk bs)
    (hws : EsAt M (regs' .x8) ws ∧ ws.length = k) (hmod : (do grdRun l; Model.TM.samples k).run t = some (ws, tk)) :
    Smp env l t bs live0 R0 m0 τ0 (⟨q, alignSize 256⟩ :: live) regs' M bL k ws tk := by
  have hs := V.sp_toNat
  have hlim := V.lim
  obtain ⟨i1, -⟩ := imgFacts V.hae
  have hst := env.stat_le_stack
  have hS : env.alloc.statSize = 48 := by rw [V.hae]; rfl
  have hsp : spOf R0 = top + 18446744073709550128#64 := V.sp_eq
  have e1 : (top + 18446744073709550432#64).toNat = (spOf R0).toNat + 0x130 := by
    rw [toNat_neg (k := 1184) rfl (by omega)]; omega
  have e2 : (top + 18446744073709550424#64).toNat = (spOf R0).toNat + 0x128 := by
    rw [toNat_neg (k := 1192) rfl (by omega)]; omega
  have e3 : (top + 18446744073709550464#64).toNat = (spOf R0).toNat + 0x150 := by
    rw [toNat_neg (k := 1152) rfl (by omega)]; omega
  have e4 : (top + 18446744073709551088#64).toNat = (spOf R0).toNat + 0x3c0 := by
    rw [toNat_neg (k := 528) rfl (by omega)]; omega
  have e5 : (top + 18446744073709551088#64 + 8).toNat = (spOf R0).toNat + 0x3c8 := by
    exact (toNat_add_ofNat (k := 8) (by omega)).trans (by rw [e4])
  have e6 : (top + 18446744073709551088#64 + 16).toNat = (spOf R0).toNat + 0x3d0 := by
    exact (toNat_add_ofNat (k := 16) (by omega)).trans (by rw [e4])
  have ea : (2684362760#64).toNat = env.alloc.heap := by rw [i1]; rfl
  have nt : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h he => h (he ▸ rfl)
  -- a frame word below the slot is kept by the call
  have hk : ∀ a : Word, (spOf R0).toNat ≤ a.toNat → a.toNat < (spOf R0).toNat + 0x3c0 →
      (m1.setMem 2684362760#64 v).getMem a = (((m.setMem (top + 18446744073709550432#64) (regs .x23)).setMem
        (top + 18446744073709550424#64) (regs .x8)).setMem (top + 18446744073709550464#64) 2684362768#64).getMem a :=
    fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (nt _ _ (by rw [ea]; omega))]
      refine hf14 a ?_
      rintro (hx | he | he | he)
      · rw [← hsp] at hx; exact notStep_frame (by omega) (Nat.le_refl _) h1 hx
      · rw [he, e4] at h2; omega
      · rw [he, e5] at h2; omega
      · rw [he, e6] at h2; omega
  have hfA : FrameW (fun a => a = top + 18446744073709550432#64 ∨ a = top + 18446744073709550424#64 ∨
      a = top + 18446744073709550464#64 ∨ (StepW env live (top + 18446744073709550128#64) a ∨
        a = top + 18446744073709551088#64 ∨ a = top + 18446744073709551088#64 + 8 ∨
        a = top + 18446744073709551088#64 + 16) ∨ a = 2684362760#64) m (m1.setMem 2684362760#64 v) := by
    refine (((((FrameW.refl _ m).setMem ?_).setMem ?_).setMem ?_).trans hf14 fun _ ha => ?_).setMem ?_
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl ha)))
    · exact .inr (.inr (.inr (.inr rfl)))
  have hWf : ∀ x, (x = top + 18446744073709550432#64 ∨ x = top + 18446744073709550424#64 ∨
      x = top + 18446744073709550464#64 ∨ (StepW env live (top + 18446744073709550128#64) x ∨
        x = top + 18446744073709551088#64 ∨ x = top + 18446744073709551088#64 + 8 ∨
        x = top + 18446744073709551088#64 + 16) ∨ x = 2684362760#64) → StepW env live (spOf R0) x ∨ FrW R0 x := by
    rintro x (rfl | rfl | rfl | (hx | rfl | rfl | rfl) | rfl)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inl (hsp ▸ hx)
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inr (.inr ⟨by omega, by omega⟩)
    · exact .inl (StepW.static (by rw [ea]) (by rw [ea, hS]; omega))
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hqstep := fun x => new_step (sp := spOf R0) hN x
  have hn := h.transcript.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have hF : FrameW (fun x => (x = top + 18446744073709550432#64 ∨ x = top + 18446744073709550424#64 ∨
      x = top + 18446744073709550464#64 ∨ (StepW env live (top + 18446744073709550128#64) x ∨
        x = top + 18446744073709551088#64 ∨ x = top + 18446744073709551088#64 + 8 ∨
        x = top + 18446744073709551088#64 + 16) ∨ x = 2684362760#64) ∨ (q ≤ x.toNat ∧ x.toNat < q + 256))
      (m.setMem (R0 .x12) 0#64) M :=
    (frameW_both (hfA.mono fun _ h => Or.inl h) _ _).trans hMW fun _ h => Or.inr h
  have htr : TranscriptAtH env M (R0 .x12) tk bs := by
    refine V.tr_keep htk ?_ (allocAt_store (sp := spOf R0) hA (V.notStep_ta hl (by omega) (Nat.le_refl _)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega))) hF (fun x hx => ?_) hl (Nat.le_refl _)
    · unfold proofAddr
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)]
        simp only [GenF.Layouts.Transcript.proof]; omega))]
      exact h.fr.proof
    · rcases hx with hx | hx
      · rcases hWf x hx with h1 | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact .inl h1
        · exact .inr ⟨by omega, by omega⟩
        · exact .inr ⟨by omega, by omega⟩
      · exact .inl (hqstep x hx)
  have hMW2 : FrameW (fun x => x = R0 .x12 ∨ (q ≤ x.toNat ∧ x.toNat < q + 256)) (m1.setMem 2684362760#64 v) M :=
    ((FrameW.refl _ _).setMem (.inl rfl)).trans hMW fun _ h => .inr h
  refine smp_of V h hA hτ hfA hWf ?_ ?_ ?_ hN hMW2 r2 r9 r25 r27 r26 r23 r8 rw htr ?_ hws hmod
  · rw [hsp, add_fold (e := 18446744073709550432#64) (by decide), hk _ (by omega) (by omega),
      MachineState.getMem_setMem_ne (nt _ _ (by omega)),
      MachineState.getMem_setMem_ne (nt _ _ (by omega)), MachineState.getMem_setMem_eq, h.lm]
  · rw [hsp, add_fold (e := 18446744073709550424#64) (by decide), hk _ (by omega) (by omega),
      MachineState.getMem_setMem_ne (nt _ _ (by omega)), MachineState.getMem_setMem_eq, h.lb]
  · rw [hsp, add_fold (e := 18446744073709550464#64) (by decide), hk _ (by omega) (by omega),
      MachineState.getMem_setMem_eq,
      allocW, i1]
    rfl
  · rw [show R0 .x12 + BitVec.ofNat 64 GenF.Layouts.OptionE.tagOffset = R0 .x12 from BitVec.add_zero _]
    exact hM0

set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **Part B2** (labels 71 to 97). -/
theorem grd_alloc (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {bL : List Hole} {tg : Model.TState}
    (h : Grd env l t bs live0 R0 m0 τ0 live regs m bL tg)
    (hk0 : ∀ live' regs' m' tk, Smp env l t bs live0 R0 m0 τ0 live' regs' m' bL 0 [] tk →
      Run p i Q ret top rest m0 538 regs' m')
    (hk1 : ∀ live' regs' m' e tk, Smp env l t bs live0 R0 m0 τ0 live' regs' m' bL 1 [e] tk →
      Run p i Q ret top rest m0 568 regs' m') :
    Run p i Q ret top rest m0 142 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hae := V.hae
  obtain ⟨i1, -⟩ := imgFacts hae
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hst := V.static h.fr.frame
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := h.heap.budget
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans V.hD
  have ha := hF.site hae (g := g) (lv := live) hτg (A := 0xa0002008#64) (by rw [i1]; rfl)
  have hA' := AllocAtS.intro hA
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x26 = 0xa0002008#64 :=
    ⟨h.fr.sp.trans V.sp_eq, h.alloc.trans hAW⟩
  rv_introT hR
  have hta := h.transcript
  have tn := hta.nowrap
  have tal := hta.aligned
  simp only [GenF.Layouts.Transcript.byteSize] at tn
  have t8 : (R0 .x12 + 8#64).toNat = (R0 .x12).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (R0 .x12 + 16#64).toNat = (R0 .x12).toNat + 16 := toNat_add_ofNat (by omega)
  have w0 := V.ta_win (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w8 := V.ta_win (x := R0 .x12 + 8#64) (by omega) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w16 := V.ta_win (x := R0 .x12 + 16#64) (by omega) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have w0' : inWindow (R0 .x12 + 0#64) 8 = true := by rw [BitVec.add_zero]; exact w0
  have e88 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := toNat_neg rfl (by omega)
  have e96 : (top + 18446744073709551096#64).toNat = (top + 18446744073709551088#64).toNat + 8 := by
    rw [toNat_neg (k := 520) rfl (by omega), e88]; omega
  have e104 : (top + 18446744073709551104#64).toNat = (top + 18446744073709551088#64).toNat + 16 := by
    rw [toNat_neg (k := 512) rfl (by omega), e88]; omega
  have hal256 : alignSize 256 = 256 := by decide
  have hl : ∀ b ∈ live0, b ∈ live := fun b hb => h.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hs := V.sp_toNat
  -- the call and the frame's stores keep the transcript
  have hkt : ∀ x : Word, (R0 .x12).toNat ≤ x.toNat → x.toNat < (R0 .x12).toNat + 360 → ∀ m1 : MachineState,
      FrameW (fun a => StepW env live (top + 18446744073709550128#64) a ∨ a = top + 18446744073709551088#64 ∨
        a = top + 18446744073709551088#64 + 8 ∨ a = top + 18446744073709551088#64 + 16)
        (((m.setMem (top + 18446744073709550432#64) (regs .x23)).setMem (top + 18446744073709550424#64)
          (regs .x8)).setMem (top + 18446744073709550464#64) 2684362768#64) m1 → m1.getMem x = m.getMem x :=
    fun x h1 h2 m1 hf => by
      have h2' : x.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize := h2
      have ho := V.ta_off h1 h2'
      have e8 : (top + 18446744073709551088#64 + 8).toNat = top.toNat - 520 :=
        (toNat_add_ofNat (k := 8) (by omega)).trans (by rw [e88]; omega)
      have e16 : (top + 18446744073709551088#64 + 16).toNat = top.toNat - 512 :=
        (toNat_add_ofNat (k := 16) (by omega)).trans (by rw [e88]; omega)
      rw [hf x ?_, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
      · rw [toNat_neg (k := 1184) rfl (by omega)]; omega
      · rw [toNat_neg (k := 1192) rfl (by omega)]; omega
      · rw [toNat_neg (k := 1152) rfl (by omega)]; omega
      · rintro (hx | he | he | he)
        · rw [← V.sp_eq] at hx
          exact V.notStep_ta hl (by omega) h1 h2' hx
        · rw [he, e88] at ho; omega
        · rw [he, e8] at ho; omega
        · rw [he, e16] at ho; omega
  have hbs := V.bs_apart hA hl
  rv_symTH hp stop [166] with [hL] using [ha, hH]
  · obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := top + 18446744073709551096#64) e96 hc
    have hq := hN.ptr (top + 18446744073709551088#64) rfl
    have hN2 : AllocNew env g live τ 256 8 q g' _ := hN.done (top + 18446744073709551104#64) e104
    have hbot : env.alloc.bottom = 0x20000000 := by rw [hae]; rfl
    have htop' : env.alloc.top = 0x78000000 := by rw [hae]; rfl
    have hqlo := hN2.lo
    have hqhi := hN2.hi
    have hq8 := hN2.al8
    rw [hal256] at hqhi
    have eq8 : (m1.getMem (top + 18446744073709551088#64) + 8#64).toNat = q + 8 := by
      rw [toNat_add_ofNat (by omega), hq]
    have wq : inWindow (m1.getMem (top + 18446744073709551088#64)) 8 = true :=
      inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    have wq8 : inWindow (m1.getMem (top + 18446744073709551088#64) + 8#64) 8 = true :=
      inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    have aq : (m1.getMem (top + 18446744073709551088#64)).toNat % 8 = 0 := by omega
    have aq8 : (m1.getMem (top + 18446744073709551088#64) + 8#64).toNat % 8 = 0 := by omega
    have hcm : m1.code = m.code := by rw [hret1_17]; simp only [MachineState.code_setMem]
    rw [h.ta]
    generalize hta' : R0 .x12 = ta at w0 w8 w16 w0' tal t8 t16 ⊢
    have hf14 : FrameW (fun a => StepW env live (top + 18446744073709550128#64) a ∨
        a = top + 18446744073709551088#64 ∨ a = top + 18446744073709551088#64 + 8 ∨
        a = top + 18446744073709551088#64 + 16) _ m1 := hret1_14
    have hkt' := fun x h1 h2 => hkt x h1 h2 m1 hf14
    have hta0 := hkt' (R0 .x12) (Nat.le_refl _) (by omega)
    have hne : ∀ x : Word, (m1.getMem (top + 18446744073709551088#64)).toNat ≤ x.toNat →
        x.toNat < (m1.getMem (top + 18446744073709551088#64)).toNat + 256 → R0 .x12 ≠ x := fun x h1 h2 he => by
      subst he
      exact V.notStep_ta hl (sp' := spOf R0) (by omega) (Nat.le_refl _)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega) (new_step hN2 _ ⟨by omega, by omega⟩)
    clear hret1_14 hret1_16
    generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
    rv_symTH hp stop [538, 568] with [hL]
    all_goals try first
      | exact w0 | exact w8 | exact w16
      | exact (hw.after (by simp only [MachineState.code_setMem, hcm])).noCodeAt w0 (by decide)
    all_goals subst hP hta'
    · -- no challenge waits: `Smp 0`
      rcases h.transcript.ground_cases with ⟨hg, -⟩ | ⟨e, -, h1, -⟩
      · refine hk0 (⟨q, alignSize 256⟩ :: live) _ _ tg (smp_alloc V h hA hτ hf14 hN2 (k := 0) (ws := [])
          (FrameW.refl _ _)
          MachineState.getMem_setMem_eq ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..)
          ((Tactic.rf_get_x25 ..).trans h.res) ((Tactic.rf_get_x27 ..).trans h.la)
          ((Tactic.rf_get_x26 ..).trans hAW.symm) (Tactic.rf_get_x23 ..)
          ((congrArg BitVec.toNat (Tactic.rf_get_x8 ..)).trans hq) ?_ (h.transcript.take_none hbs hg)
          ⟨fun k hk => absurd hk (by simp), rfl⟩ (by rw [StateT.run_bind, h.model]; rfl)) ?_
        · exact ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr,
          (Tactic.rf_get_x19 ..).trans h.words.pushLen,
          (Tactic.rf_get_x20 ..).trans h.words.pullPtr,
          (Tactic.rf_get_x18 ..).trans h.words.pullLen,
          (Tactic.rf_get_x24 ..).trans h.words.countPtr,
          (Tactic.rf_get_x22 ..).trans h.words.countLen⟩
        · simp only [MachineState.code_setMem]
          exact hcm.trans hcd
      · exact absurd h1 hc
    · -- the cached challenge taken: `Smp 1`
      rcases h.transcript.ground_cases with ⟨-, h0⟩ | ⟨e, hg, -, -, -⟩
      · rw [h0] at hc; exact absurd hc (by decide)
      obtain ⟨-, h8, h16, htk⟩ := h.transcript.sample_take hbs hg
      have n0 := hne _ (Nat.le_refl _) (by omega)
      have n8 := hne (m1.getMem (top + 18446744073709551088#64) + 8#64) (by omega) (by omega)
      refine hk1 (⟨q, alignSize 256⟩ :: live) _ _ tg.sponge.sample.1 _ (smp_alloc V h hA hτ hf14 hN2 (k := 1)
          (ws := [tg.sponge.sample.1])
          (frameW_same (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩)
            MachineState.getMem_setMem_eq)
          MachineState.getMem_setMem_eq ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x9 ..)
          ((Tactic.rf_get_x25 ..).trans h.res) ((Tactic.rf_get_x27 ..).trans h.la)
          ((Tactic.rf_get_x26 ..).trans hAW.symm) (Tactic.rf_get_x23 ..)
          ((congrArg BitVec.toNat (Tactic.rf_get_x8 ..)).trans hq) ?_ htk ⟨fun k hk => ?_, rfl⟩
          (by rw [StateT.run_bind, h.model]; rfl)) ?_
      · exact ⟨(Tactic.rf_get_x21 ..).trans h.words.pushPtr,
        (Tactic.rf_get_x19 ..).trans h.words.pushLen,
        (Tactic.rf_get_x20 ..).trans h.words.pullPtr,
        (Tactic.rf_get_x18 ..).trans h.words.pullLen,
        (Tactic.rf_get_x24 ..).trans h.words.countPtr,
        (Tactic.rf_get_x22 ..).trans h.words.countLen⟩
      · obtain rfl : k = 0 := by simp at hk; omega
        have nq : m1.getMem (top + 18446744073709551088#64) ≠ m1.getMem (top + 18446744073709551088#64) + 8#64 :=
          Tactic.ne_of_toNat (by omega)
        rw [Tactic.rf_get_x8, List.getElem_cons_zero]
        refine ⟨?_, ?_⟩
        · rw [show m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 (16 * 0) +
              BitVec.ofNat 64 GenF.Layouts.E.c0 = m1.getMem (top + 18446744073709551088#64) from by
              simp only [Nat.mul_zero, GenF.Layouts.E.c0, BitVec.add_zero],
            MachineState.getMem_setMem_ne n0.symm, MachineState.getMem_setMem_ne nq, MachineState.getMem_setMem_eq, h8]
        · rw [show m1.getMem (top + 18446744073709551088#64) + BitVec.ofNat 64 (16 * 0) +
              BitVec.ofNat 64 GenF.Layouts.E.c1 = m1.getMem (top + 18446744073709551088#64) + 8#64 from by
              simp only [Nat.mul_zero, GenF.Layouts.E.c1, BitVec.add_zero],
            MachineState.getMem_setMem_ne n8.symm, MachineState.getMem_setMem_eq, h16]
      · simp only [MachineState.code_setMem]
        exact hcm.trans hcd
  · intro fr st r' m' h2 hacc
    have hnr := galloc_none_not_room hA.1 hτg ⟨1, rfl⟩
      (AffErr.of_eq hret1_16 (w := top + 18446744073709551096#64) e96
        ‹MachineState.getMem m1 (top + 18446744073709551096#64) = 0#64›)
    refine V.hstop fr st r' m' ⟨h2, .inl fun hr => hnr ?_⟩ hacc
    have := vbbPSplit l bc
    have h256 : alignSize (16 * GenF.Layouts.E.byteSize) = 256 := by decide
    dsimp only [gkrTop] at this
    unfold Room at hr ⊢
    have hms : minSize = 16 := rfl
    show _ + alignSize 256 ≤ _
    omega

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.grd_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.grd_alloc
