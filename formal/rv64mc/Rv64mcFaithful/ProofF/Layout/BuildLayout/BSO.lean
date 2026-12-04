/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BSO

  **SO of `build_layout`** (`GSO`): the call of `stack_offsets` from a frame (`StackOffsetsC` through
  `ContractTH.call` and `Frame.base_call`, owning nothing, its result's blocks fresh).

  ## Main results

  * `so_call`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMem
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FCH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Multilinear.MultilinearEvalK

/-- **A call of `stack_offsets`** on the sizes `ns` at `(a1, a2)`, its result into the frame's slots `[o, o + 32)`:
the continuation gets the base with the offsets' blocks added at `D + stackOffsetsP`, the offsets and their log at
the slot, the sizes kept, the ABI registers, and every other slot and block kept. -/
theorem so_call {Λ : Frame.Lay} {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg}
    (hC : Frame.Ctx Λ V need fd) {f nC : Nat} (hCC : StackOffsetsC V.env V.p f nC) (hn : Λ.fs + nC ≤ need)
    {ns : List Nat} {D : Nat} (hS : Frame.Stops V (D + stackOffsetsP ns.length)) {B : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {pc : Nat} {rv : Word}
    {tgt : Target Reg} (hi : fd.body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho1 : Λ.lo ≤ o) (ho2 : o + 32 ≤ Λ.hi) (ho8 : o % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (hns : UsizeSliceH V.env V.sp (r .x11) (r .x12) ns M) (hkept : KeptH V.env lv [] V.sp (r .x11) (8 * ns.length))
    (hdj : ns = [] ∨ V.sp.toNat + o + 32 ≤ (r .x11).toNat ∨ (r .x11).toNat + 8 * ns.length ≤ V.sp.toNat + o)
    (hk : ∀ r' M' g' lv' bS, Frame.BaseG Λ V.env V.sp V.R0 V.m0 V.live V.τ (D + stackOffsetsP ns.length) (B ++ bS)
      r' M' g' lv' → U64VecAtH M' (sl V.sp o) (stackOffsetsRust ns).1 bS →
      M'.getMem (sl V.sp o + BitVec.ofNat 64 GenF.Layouts.Vec.byteSize) = BitVec.ofNat 64 (stackOffsetsRust ns).2 →
      UsizeSliceH V.env V.sp (r .x11) (r .x12) ns M' → AbiRegs V.sp r r' → KpO Λ V lv o 32 M M' →
      Frame.At V (pc + 1) r' M') :
    Frame.At V pc r M := by
  have hfr := hC.fr
  have hal := hC.al
  have h16 := hC.fs16
  have hh := hC.hifs
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = r .x11 := Concat.upd_ne (by decide)
  have u12 : updReg r .x1 rv .x12 = r .x12 := Concat.upd_ne (by decide)
  have e10 := Frame.sl_toNat hC (o := o) (by omega)
  have hOut : ∀ a, SlotOut (GenF.Layouts.Vec.byteSize + usizeBytes) (updReg r .x1 rv) M a →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 32 := fun a ha => by
    unfold SlotOut at ha; rw [u10, e10] at ha
    simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr] at ha; omega
  unfold Frame.At
  refine ContractTH.call (hCC ns) (live := lv) (own := []) (τ := V.τ + D) hC.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact hC.winSp hB.code) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · rw [u2, u10]
    have e32 : GenF.Layouts.Vec.byteSize + usizeBytes = 32 := rfl
    rw [e32]
    exact ⟨by rw [e10]; omega, Frame.sl_win hC (by omega), .inl ⟨by rw [e10]; omega, by rw [e10]; omega⟩⟩
  · rw [u2, u11, u12]; exact hns
  · rw [u2, u11]; exact hkept
  · rw [u10, u11, e10]
    simp only [GenF.Layouts.Vec.byteSize, usizeBytes, GenF.Layouts.RawVecInner.ptr]; omega
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, ⟨hperm, hfresh⟩, hF, hlog, hns'⟩ habi hfr' hst' hcode'
    rw [u10] at hF hlog
    rw [u2, u11, u12] at hns'
    rw [h2] at habi
    have habi' := Concat.abiRegs_upd habi
    obtain ⟨hB', hK⟩ := Frame.base_call hC hB u2 hOut ho1 ho2 hA' hrel (by simpa using hperm)
      (fun b hb => by simpa using hfresh b hb) hfr' hst' hcode' habi.1 (hC.kr r r' habi' hB.kr)
    exact hk r' m' g' live' bufs hB' hF hlog hns' habi' hK

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.so_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.so_call
