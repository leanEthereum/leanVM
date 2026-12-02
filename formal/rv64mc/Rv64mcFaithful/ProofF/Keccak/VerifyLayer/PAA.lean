/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAA

  **Part V-AA's bridges** (wave K2, phase 2, group V-d): what a callee that returns a `Vec<E>` (`EqKernelC`,
  `SumcheckC`, `NextScalarsC`: an `EVecAtH` of its result) gives the callees that read it as a slice (`ESliceH`, the
  K1 contracts `SumLocalC`, `LaneWeightsC`; `DotC`) and the cuts' `EBuf`.

  The goal `GAA` itself is not proved here: as stated it is not provable (the wave's report, D2 and D5).

  ## Main results

  * `EAtH_iff_EAt`: the faithful and the legacy `E` at an address are the same words
  * `evec_eslice`: a `Vec<E>` whose buffer lies in the heap is a slice `(ptr, len)` of its elements
  * `evec_ebuf`: a `Vec<E>`'s buffer is the cuts' `EBuf`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Parts
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Inner

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts

/-- **The faithful `E` at an address is the legacy one**: the same two words. -/
theorem EAtH_iff_EAt {M : MachineState} {a : Word} {e : Word × Word} : EAtH M a e ↔ EAt M a e := Iff.rfl

/-- The elements of a `Vec<E>` of plain elements, read at its pointer. -/
theorem evec_elems {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs) :
    ∃ (cap : Nat) (ptr : Word) (buf : List Hole),
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 es.length ∧
      es.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧
      BufH ptr (GenF.Layouts.E.byteSize * cap) buf ∧ bs = buf ∧
      ∀ k (hk : k < es.length), EAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) es[k] := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hpl, hb, hn, hel, rfl⟩ := h
  have hf : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (hel k (by omega) hk).2
  exact ⟨cap, ptr, buf, hc, hp, hl, hle, hlt, hpl, hb, by rw [hf, List.append_nil],
    fun k hk => (hel k hk (by omega)).1⟩

/-- **A `Vec<E>` in the heap is a slice of its elements**: its pointer and length words, for any callee's stack
pointer, where its buffer's block is 8-aligned inside the heap (a block of the allocator). -/
theorem evec_eslice {env : EnvH} {M : MachineState} {a sp : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs)
    (hb : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hw : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    ESliceH env sp (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) xs M := by
  obtain ⟨cap, ptr, buf, -, hp, hl, hle, -, hpl, hbuf, rfl, hel⟩ := evec_elems h
  have hlay := env.layout
  simp only [List.length_map] at hl hle hel
  have hpl' : ptr.toNat + GenF.Layouts.E.byteSize * xs.length < 2 ^ 64 := by
    simp only [GenF.Layouts.E.byteSize] at hpl ⊢; omega
  refine ⟨by rw [hl], ⟨by rw [hp, List.length_map]; exact hpl', fun k hk => by
    rw [hp]; simpa using hel k (by simpa using hk)⟩, ?_⟩
  by_cases hx : xs = []
  · exact .inl hx
  · right
    have hx0 : 0 < xs.length := List.length_pos_iff.2 hx
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    · obtain ⟨hb1, hb2, hb3⟩ := hb b (List.mem_singleton_self b)
      have hal := Rv64mc.ProofF.Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
      rw [hp]
      simp only [GenF.Layouts.E.byteSize] at hba hbs hal ⊢
      refine ⟨by omega, ?_, .inl (by omega)⟩
      rw [inWindow_iff]; left; omega

/-- **A `Vec<E>`'s buffer is the cuts' `EBuf`**, at its capacity and pointer words. -/
theorem evec_ebuf {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) :
    ∃ cap ptr, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 xs.length ∧ cap < 2 ^ 64 ∧
      EBuf M ptr cap xs bs := by
  obtain ⟨cap, ptr, buf, hc, hp, hl, hle, hlt, hpl, hbuf, rfl, hel⟩ := evec_elems h
  simp only [List.length_map] at hl hle hel
  have hpl' : ptr.toNat + GenF.Layouts.E.byteSize * xs.length < 2 ^ 64 := by
    simp only [GenF.Layouts.E.byteSize] at hpl ⊢; omega
  refine ⟨cap, ptr, hc, hp, hl, hlt, hbuf, hle, hpl, ⟨by simpa using hpl', fun k hk => ?_⟩⟩
  simpa using (EAtH_iff_EAt).1 (by simpa using hel k (by simpa using hk))

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.evec_eslice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.evec_eslice

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.evec_ebuf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.evec_ebuf
