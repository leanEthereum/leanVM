/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Keep

  **What every part of `merkle` keeps.** The entry's facts as numbers (`Ctx.cx`, `next_scalars`' `Cx` from
  `TranscSlotPre`; `Ctx.Ok.sp_toNat`, `Ctx.Ok.at_toNat`); the frame's scratch words (`Scr`: the callees' stacks
  below `sp`, the current path at `0x20`, the node and the Keccak state at `0x30 .. 0x118`), through whose change the
  frame (`Fr.scr`), the heap (`Hp.scr`), the transcript (`Tr.scr`), the fixed words (`Fx.scr`), the root
  (`root_scr`) and so the loop's cuts (`Loop.scr`) stay.

  ## Main definitions

  * `Scr`: the scratch words

  ## Main results

  * `Ctx.cx`, `Ctx.Ok.sp_toNat`, `Ctx.Ok.at_toNat`, `Fr.scr`, `Hp.scr`, `Tr.scr`, `Fx.scr`, `root_scr`, `Loop.scr`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Exit
import Rv64mcFaithful.ProofF.Transcript.NextScalars

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx cx_of)

variable {X : Ctx} {need : Nat}

/-- The frame's room: `0x180` bytes below the stack top, above the stack limit. -/
theorem Ctx.Ok.room' (O : X.Ok need) : X.env.stackLimit.toNat + 0x180 ≤ X.top.toNat := by
  have := O.room; have := O.need_ge; simp only [GenF.Needs.Verifier.Transcript.Transcript.Merkle] at *; omega

theorem Ctx.Ok.sp_toNat (O : X.Ok need) : X.sp.toNat = X.top.toNat - 0x180 := by
  have := O.room'
  unfold Ctx.sp; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem Ctx.Ok.at_toNat (O : X.Ok need) {o : Nat} (ho : o < 0x180) : (X.at_ o).toNat = X.top.toNat - 0x180 + o := by
  have := O.room'
  have := O.win.top_le
  unfold Ctx.at_; rw [BitVec.toNat_add, O.sp_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The entry's facts as numbers** at any cut: the frame's `Pre` and the allocator's ghost. -/
theorem Ctx.cx (O : X.Ok need) {r : Reg → Word} {M : MachineState} (F : Fr X r M) (H : Hp X M) :
    Cx X.env X.live X.bs X.top X.regs X.m := by
  obtain ⟨h, hA, -⟩ := H
  exact cx_of O.win (by have := O.room'; omega) O.align F.2.1 hA.1 F.1.2.1

/-- **The scratch words**: the callees' stacks below `sp`, the current path at `0x20`, the node and the Keccak state
at `0x30 .. 0x118`. -/
def Scr (X : Ctx) (y : Word) : Prop :=
  X.env.stackLimit.toNat ≤ y.toNat ∧ (y.toNat < X.sp.toNat ∨
    (X.sp.toNat + 0x20 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0x28) ∨
    (X.sp.toNat + 0x30 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0x118))

/-- A scratch word is in the stack below the stack top. -/
theorem Scr.stack (O : X.Ok need) {y : Word} (h : Scr X y) :
    X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < X.top.toNat - 0x68 := by
  have := O.sp_toNat; have := O.room'; unfold Scr at h; omega

/-- **The frame through a change of scratch words.** -/
theorem Fr.scr (O : X.Ok need) {r r' : Reg → Word} {M M' : MachineState} (F : Fr X r M)
    (hk : FrameW (Scr X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hP, hx2, -, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hs : ∀ o, 0x118 ≤ o → o < 0x180 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => by
    refine hk _ fun h => ?_
    have := Scr.stack O h
    rw [O.at_toNat (by omega)] at this
    omega
  refine ⟨hP, hx2, h2, (hs _ (by omega) (by omega)).trans s1, (hs _ (by omega) (by omega)).trans s2,
    (hs _ (by omega) (by omega)).trans s3, (hs _ (by omega) (by omega)).trans s4,
    (hs _ (by omega) (by omega)).trans s5, (hs _ (by omega) (by omega)).trans s6,
    (hs _ (by omega) (by omega)).trans s7, (hs _ (by omega) (by omega)).trans s8,
    (hs _ (by omega) (by omega)).trans s9, (hs _ (by omega) (by omega)).trans s10,
    (hs _ (by omega) (by omega)).trans s11, (hs _ (by omega) (by omega)).trans s12,
    (hs _ (by omega) (by omega)).trans s13, fun y hy => (hk y fun h => hy ?_).trans (hFr y hy),
    X.env.static_frameW hSt hk fun a ha => ?_, hcode.trans hcd⟩
  · have := Scr.stack O h
    exact HeapW.stack this.1 (by rw [hx2]; omega)
  · have := Scr.stack O ha
    omega

/-- **The heap through a change of scratch words.** -/
theorem Hp.scr (O : X.Ok need) {M M' : MachineState} (H : Hp X M) (hk : FrameW (Scr X) M M') : Hp X M' := by
  obtain ⟨h, hA, hhi⟩ := H
  have hw := O.win.winFacts
  unfold WinFacts at hw
  exact ⟨h, Auto.allocAt_frame hA hk fun a ha => Auto.keepA_out hA.1 (by have := Scr.stack O ha; omega), hhi⟩

/-- **The transcript through a change of scratch words.** -/
theorem Tr.scr (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {M M' : MachineState} (T : Tr X M)
    (hk : FrameW (Scr X) M M') : Tr X M' := by
  obtain ⟨hT, hq⟩ := T
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hAw := C.aw
  have hAs := C.ast
  have hQw := C.qw
  have hQs := C.qs
  have hQ8 := C.q8
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hq' : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := hq
  have hpa : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := hk _ fun h => by
    have := Scr.stack O h
    simp only [GenF.Layouts.Transcript.proof] at this
    rw [toNat_add_ofNat (by omega)] at this
    omega
  refine ⟨hT.keep hk (fun x h1 h2 h => ?_) (fun x h1 h2 h => ?_) fun b hb x h1 h2 h => ?_, hpa.trans hq⟩
  · have := Scr.stack O h; simp only [GenF.Layouts.Transcript.byteSize] at h2; omega
  · have := Scr.stack O h
    rw [hq'] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    omega
  · have := Scr.stack O h
    obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
    omega

/-- **The fixed words through a change of scratch words.** -/
theorem Fx.scr (O : X.Ok need) {M M' : MachineState} (h : Fx X M) (hk : FrameW (Scr X) M M') : Fx X M' := by
  have hs : ∀ o, o = 0 ∨ o = 8 ∨ o = 0x10 ∨ o = 0x18 ∨ o = 0x28 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho => hk _ fun h => by
      unfold Scr at h
      rw [O.at_toNat (by omega), ← O.sp_toNat] at h
      omega
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨(hs 0 (by omega)).trans h0, (hs 8 (by omega)).trans h1, (hs 0x10 (by omega)).trans h2,
    (hs 0x18 (by omega)).trans h3, (hs 0x28 (by omega)).trans h4⟩

/-- **The root through a change of scratch words**: its doublewords lie below the stack limit or at and above the
stack top (`InputOk`'s `ReadOk`). -/
theorem root_scr (O : X.Ok need) {r : Reg → Word} {M M' : MachineState} (F : Fr X r M)
    (hR : DigestAtH M (X.regs .x12) X.root) (hk : FrameW (Scr X) M M') : DigestAtH M' (X.regs .x12) X.root := by
  obtain ⟨hl, hb⟩ := hR
  have hRd : ReadOk X.env X.top (X.regs .x12) 32 := F.2.1 ▸ F.1.2.2.2.1.1
  have hb1 := hb.1
  rw [hl] at hb1
  change _ + 32 < _ at hb1
  refine ⟨hl, hb.keep fun j hj => getByte_congr (hk _ fun h => ?_)⟩
  have := Scr.stack O h
  rw [hl] at hj
  change j < 32 at hj
  rw [toNat_alignToDword, toNat_add_ofNat (by omega)] at this
  rcases hRd with h0 | ⟨-, h0 | h0⟩
  · omega
  · omega
  · omega

/-- **The loop's cuts through a change of scratch words.** -/
theorem Loop.scr (O : X.Ok need) {k : Nat} {r r' : Reg → Word} {M M' : MachineState} (h : Loop X k r M)
    (hk : FrameW (Scr X) M M') (hcode : M'.code = M.code) (h2 : r' .x2 = X.sp) : Loop X k r' M' := by
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := h
  exact ⟨F.scr O hk hcode h2, H.scr O hk, T.scr O (Ctx.cx O F H) hk, hPh, hFx.scr O hk, hCk, root_scr O F hR hk⟩

end Rv64mc.ProofF.Transcript.Merkle
