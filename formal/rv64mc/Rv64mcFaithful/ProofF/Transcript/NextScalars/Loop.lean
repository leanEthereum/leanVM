/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Loop

  **What a read in `next_scalars`' loop keeps.** A read (labels 77 to 107: the cursor's store, `duplex`, `absorb`'s
  stores) writes only the callee's stack below `sp` and the transcript outside its `Proof` reference (word `328`);
  through such a change, the saves, the header's capacity and pointer slots, the reference, the buffer (`Buf`) and the
  frame stay (`loop_keep`).

  ## Main definitions

  * `RdW`: a read's write set

  ## Main results

  * `loop_keep`, `heap_keep`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Alloc

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw apart_of_unw heapW_of_blk)

/-- **A read's write set**: the callee's stack below `sp = top - 160`, and the transcript at `a` but its `Proof`
reference (bytes `328` to `335`). -/
def RdW (env : EnvH) (top a : Word) (y : Word) : Prop :=
  (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 160) ∨ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 328) ∨
    (a.toNat + 336 ≤ y.toNat ∧ y.toNat < a.toNat + 360)

/-- **What a read keeps**: through a change inside `RdW`, the saves, the header's capacity and pointer slots, the
transcript's `Proof` reference, the buffer and the frame. -/
theorem loop_keep {env : EnvH} {live bs : List Hole} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) (h2 : regs .x2 = top) {τ j : Nat} {g' : LHeap} {Q ret : Word} {xs : List E}
    {M M' : MachineState} (hj : j < 2 ^ 64) (hk : FrameW (RdW env top (regs .x11)) M M') (hcode : M'.code = M.code)
    (hS : Saves ret top regs M)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hB : Buf env live τ j g' Q xs M)
    (hF : Frame env live top regs m M) :
    Saves ret top regs M' ∧
      M'.getMem (top + 18446744073709551464#64) = M.getMem (top + 18446744073709551464#64) ∧
      M'.getMem (top + 18446744073709551472#64) = M.getMem (top + 18446744073709551472#64) ∧
      M'.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧ Buf env live τ j g' Q xs M' ∧
      Frame env live top regs m M' := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hroom := C.room
  have hAw := C.aw
  have hAs := C.ast
  obtain ⟨hA, hhi, hfr, hQ8, hQb, hQt, hlen, hel⟩ := hB
  obtain ⟨hFr, hSt, hWi, hcd⟩ := hF
  have hal := le_alignSize (16 * collectCap j)
  have hbk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Hole.stop] at hbk
  have hap := apart_of_unw C.uT (by decide) (by omega) (q := Q.toNat) (n := alignSize (16 * collectCap j))
    fun y h1 h2 => heapW_of_blk hA.1 h1 h2
  have hst : ∀ c : Word, 2 ^ 64 - 160 < c.toNat → M'.getMem (top + c) = M.getMem (top + c) := fun c hc => by
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    refine hk _ ?_
    unfold RdW
    rw [e]
    omega
  refine ⟨saves_keep hS fun c hc => hst c (by omega), hst _ (by decide), hst _ (by decide),
    (hk _ ?_).trans h328, ⟨Auto.allocAt_frame hA hk fun y hy => ?_, hhi, hfr, hQ8, hQb, hQt, hlen,
    fun k hk' => ?_⟩, ⟨fun y hy => (hk y fun hw => hy ?_).trans (hFr y hy), ?_, hWi.after hcode,
    hcode.trans hcd⟩⟩
  · unfold RdW
    rw [toNat_add_ofNat (by omega)]
    omega
  · unfold RdW at hy
    rcases hy with hy | hy | hy
    · exact Auto.keepA_out hA.1 (by omega)
    · exact keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (C.uT y hy.1 (by omega))
    · exact keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (C.uT y (by omega) hy.2)
  · obtain ⟨h0, h1⟩ := hel k hk'
    have hc := le_collectCap (j := j) (by omega) hj
    have hq' : (Q + BitVec.ofNat 64 (16 * k)).toNat = Q.toNat + 16 * k := toNat_add_lt (by omega)
    have hq8 : (Q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = Q.toNat + 16 * k + 8 := by
      rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
    refine ⟨?_, ?_⟩
    · rw [hk _ (by unfold RdW; simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [hq']; omega)]; exact h0
    · rw [hk _ (by unfold RdW; rw [hq8]; omega)]; exact h1
  · unfold RdW at hw
    rcases hw with hw | hw | hw
    · exact HeapW.stack hw.1 (by rw [h2]; omega)
    · exact HeapW.out (.inr ⟨hw.1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact HeapW.out (.inr ⟨by omega, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
  · exact env.static_frameW hSt hk fun a ha => by unfold RdW at ha; omega

/-- **What a change inside the entry's write set keeps**: through a change whose words are all in the entry's
`HeapW` (with no output region), the transcript, its `Proof` reference and the frame. -/
theorem heap_keep {env : EnvH} {live bs : List Hole} {top : Word} {regs : Reg → Word} {m : MachineState}
    (C : Cx env live bs top regs m) {W : Word → Prop}
    (hW : ∀ y, W y → HeapW env live [] (fun _ _ _ => False) regs m y) {M M' : MachineState} (hk : FrameW W M M')
    (hcode : M'.code = M.code) {tj : Model.TState} (hT : TranscriptAtH env M (regs .x11) tj bs)
    (h328 : M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64)) (hF : Frame env live top regs m M) :
    TranscriptAtH env M' (regs .x11) tj bs ∧ M'.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
      Frame env live top regs m M' := by
  have hwf := C.win.winFacts
  unfold WinFacts at hwf
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hFW : FrameW (HeapW env live [] (fun _ _ _ => False) regs m) M M' := fun y hy => hk y fun h => hy (hW y h)
  refine ⟨?_, (hFW _ (C.uT _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega))).trans h328, fun y hy => (hFW y fun h => hy ?_).trans (hF.1 y hy),
    env.static_frameW hF.2.1 hFW fun a ha => ?_, hF.2.2.1.after hcode, hcode.trans hF.2.2.2⟩
  · refine hT.keep hFW (fun x h1 h2 => C.uT x h1 (by simpa using h2)) (fun x h1 h2 => ?_) fun b hb x h1 h2 hx => ?_
    · have := C.q8
      simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Proof.byteSize] at h1 h2
      rw [show (BitVec.ofNat 64 328 : Word) = 328#64 from rfl, h328] at h1 h2
      exact C.uQ x (by omega) h2
    · obtain ⟨hb1, hb2, hb3⟩ := hT.proof.heap b hb
      rcases hx with h | h | h | ⟨h1', h2', hp⟩
      · have := C.win.top_le
        have := C.room
        omega
      · exact h
      · omega
      · exact hp ⟨b, C.bl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · rcases h with h | h | h | h
    · exact Or.inl h
    · exact h.elim
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases ha with h | h | h | h
    · omega
    · exact h.elim
    · omega
    · omega

end Rv64mc.ProofF.Transcript.NextScalars
