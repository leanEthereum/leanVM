/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.LeafW

  **A nonempty leaf's write set** (part 2, labels 100 to 136): `StepW` of the entry's blocks below `sp` (the
  allocator's calls, the leaf's buffer, `used`) and the scratch words (the allocation's slot, the digest); the cuts'
  facts kept through it.

  ## Main definitions

  * `LW`

  ## Main results

  * `lw_facts`, `Loop.lw`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.LeafE

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)

variable {X : Ctx} {need : Nat}

/-- **The leaf's write set**: `StepW` of the entry's blocks below `sp`, and the scratch words. -/
def LW (X : Ctx) (y : Word) : Prop := StepW X.env X.live X.sp y ∨ Scr X y

/-- **What `LW` misses**: as `cw_facts`, and the frame's words from `0x0` to `0x30` but the path at `0x20`, and the
root. -/
theorem lw_facts (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) {y : Word} (h : LW X y) :
    X.Wr y ∧ ¬ (X.top.toNat - 0x68 ≤ y.toNat ∧ y.toNat < X.top.toNat) ∧
      (y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat) ∧
      ¬ ((X.regs .x11).toNat ≤ y.toNat ∧ y.toNat < (X.regs .x11).toNat + 360) ∧
      ¬ ((X.m.getMem (X.regs .x11 + 328#64)).toNat ≤ y.toNat ∧
        y.toNat < (X.m.getMem (X.regs .x11 + 328#64)).toNat + 48) ∧
      (∀ b ∈ X.bs, ¬ (b.addr ≤ y.toNat ∧ y.toNat < b.addr + b.size)) ∧
      (y.toNat < X.sp.toNat ∨ X.sp.toNat + 0x20 ≤ y.toNat) ∧
      (y.toNat < X.sp.toNat + 0x28 ∨ X.sp.toNat + 0x30 ≤ y.toNat) := by
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hsp := O.sp_toNat
  have hroom := O.room'
  rcases h with h | h
  · have hc := cw_facts O C F (.inl h)
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, ?_⟩
    have hss := X.env.stat_le_stack
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · have := Scr.stack O h
    refine ⟨HeapW.stack this.1 (by rw [F.2.1]; omega), by omega, by omega, fun h' => ?_, fun h' => ?_,
      fun b hb h' => ?_, by unfold Scr at h; omega, by unfold Scr at h; omega⟩
    · have := C.ast; omega
    · have := C.qs; omega
    · have := F.1.2.1.2.1.1.proof.heap b hb; unfold InHeapB at this; omega

/-- **The root through `LW`**: its doublewords lie below the stack limit or at and above the stack top, and off the
free heap (`InputOk`). -/
theorem root_lw (O : X.Ok need) {r : Reg → Word} {M M' : MachineState} (F : Fr X r M) (H : Hp X M)
    (hR : DigestAtH M (X.regs .x12) X.root) (hk : FrameW (LW X) M M') : DigestAtH M' (X.regs .x12) X.root := by
  obtain ⟨hl, hb⟩ := hR
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := F.2.1 ▸ F.1.2.2.2.1.1
  have hOF : OffFree X.env X.live (X.regs .x12) 32 := F.1.2.2.2.1.2.1
  obtain ⟨g, hA, -⟩ := H
  have hc := hA.1.2.2.1
  have hgb := hA.1.1
  have hgt := hA.1.2.1
  have hal := hc.align
  obtain ⟨hh8, hs8, -⟩ := X.env.alloc_fields
  obtain ⟨f1, f2, f3, f4⟩ := Auto.allocFacts X.env O.win
  have hsp := O.sp_toNat
  have hroom := O.room'
  have hb1 := hb.1
  rw [hl] at hb1
  change _ + 32 < _ at hb1
  refine ⟨hl, hb.keep fun j hj => getByte_congr (hk _ fun h => ?_)⟩
  rw [hl] at hj
  change j < 32 at hj
  have ey : (alignToDword (X.regs .x12 + BitVec.ofNat 64 j)).toNat = ((X.regs .x12).toNat + j) / 8 * 8 := by
    rw [toNat_alignToDword, toNat_add_ofNat (by omega)]; omega
  rcases h with (⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, hp⟩) | h
  · rw [ey] at h1 h2
    rcases hRd with h0 | ⟨-, h0 | h0⟩ <;> omega
  · exact h.elim
  · rw [ey] at h1 h2
    rcases hOF with h0 | ⟨-, h0 | h0⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · omega
    · have := hc.block b hb
      simp only [Hole.stop] at this
      omega
  · rw [ey] at h1 h2
    rcases hOF with h0 | ⟨h0 | h0, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · omega
    · have := hc.block b hb
      exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; rw [ey]; omega⟩
  · have := Scr.stack O h
    rw [ey] at this
    rcases hRd with h0 | ⟨-, h0 | h0⟩ <;> omega

/-- **The frame through `LW`.** -/
theorem Fr.lw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r r' : Reg → Word}
    {M M' : MachineState} (F : Fr X r M) (hk : FrameW (LW X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' := by
  have F' := F
  have hroom := O.room'
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 =>
    hk _ fun h => (lw_facts O C F' h).2.1 (by rw [O.at_toNat (by omega)]; omega)
  refine ⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy (lw_facts O C F' h).1).trans (hFr y hy),
    X.env.static_frameW hSt hk fun a ha => (lw_facts O C F' ha).2.2.1, hcode.trans hcd⟩

/-- **The transcript through `LW`.** -/
theorem Tr.lw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word}
    {M M' : MachineState} (F : Fr X r M) (T : Tr X M) (hk : FrameW (LW X) M M') : Tr X M' := by
  obtain ⟨hT, hq⟩ := T
  have hq' : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := hq
  have hQ8 := C.q8
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hk _ fun h => by
    have := (lw_facts O C F h).2.2.2.1
    simp only [GenF.Layouts.Transcript.proof] at this
    have hAn := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hAn
    rw [toNat_add_ofNat (by omega)] at this
    omega
  refine ⟨hT.keep hk (fun x h1 h2 h => ?_) (fun x h1 h2 h => ?_) fun b hb x h1 h2 h => ?_, hpa.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h2
    exact (lw_facts O C F h).2.2.2.1 ⟨h1, h2⟩
  · rw [hq'] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    exact (lw_facts O C F h).2.2.2.2.1 ⟨by omega, h2⟩
  · obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    exact (lw_facts O C F h).2.2.2.2.2.1 b hb ⟨by omega, h2⟩

/-- **The fixed words through `LW`.** -/
theorem Fx.lw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M M' : MachineState}
    (F : Fr X r M) (h : Fx X M) (hk : FrameW (LW X) M M') : Fx X M' := by
  have hs : ∀ o, o = 0 ∨ o = 8 ∨ o = 0x10 ∨ o = 0x18 ∨ o = 0x28 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho => hk _ fun h => by
      have := (lw_facts O C F h).2.2.2.2.2.2
      rw [O.at_toNat (by omega), ← O.sp_toNat] at this
      omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨(hs 0 (by omega)).trans h0, (hs 8 (by omega)).trans h1, (hs 0x10 (by omega)).trans h2,
    (hs 0x18 (by omega)).trans h3, (hs 0x28 (by omega)).trans h4⟩

/-- **The loop's cuts through `LW`**, the heap given at the new memory. -/
theorem Loop.lw (O : X.Ok need) {k : Nat} {r r' : Reg → Word} {M M' : MachineState} (h : Loop X k r M)
    (hk : FrameW (LW X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) (H' : Hp X M') : Loop X k r' M' := by
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := h
  have C := Ctx.cx O F H
  exact ⟨F.lw O C hk hcode h2, H', T.lw O C F hk, hPh, hFx.lw O C F hk, hCk, root_lw O F H hR hk⟩

end Rv64mc.ProofF.Transcript.Merkle
