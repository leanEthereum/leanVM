/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

  **An `&[E]` argument under a stack-only callee** (`ESliceH`, `Shared/Contracts/Multilinear.lean`): element `j`'s
  limbs, at `ptr + 16 j` and `ptr + 16 j + 8`, are in a window, 8-aligned, and read back through any frame that
  writes only the callee's stack (`FrameW (StackW env top …)`), since the slice lies outside it. And the bridge every
  caller needs: a `Vec<E>` (`EVecAtH`) whose buffer is a heap block gives `ESliceH` of its pointer and length.

  ## Main results

  * `ESliceH.toNat_elem`, `ESliceH.win`, `ESliceH.al`, `ESliceH.load`
  * `ESliceH.of_eVecAtH`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear

namespace Rv64mc.ProofF.Shared.Contracts.ESliceH

open RiscvZkvm.Rv64 Lprog LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.Heap.Llff

variable {env : EnvH} {top ptr len : Word} {xs : List E} {m M : MachineState} {j : Nat}

theorem bound (h : ESliceH env top ptr len xs m) : ptr.toNat + 16 * xs.length < 2 ^ 64 := by
  simpa using h.2.1.1

theorem toNat_elem (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o ≤ 8) :
    (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat = ptr.toNat + 16 * j + o := by
  have hb := h.bound
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]

/-- A nonempty slice's facts: aligned, in a window, outside the callee's stack. -/
theorem ne (h : ESliceH env top ptr len xs m) (hj : j < xs.length) :
    ptr.toNat % 8 = 0 ∧ inWindow ptr (16 * xs.length) = true ∧
      (ptr.toNat + 16 * xs.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ ptr.toNat) := by
  rcases h.2.2 with h0 | h1
  · subst h0; simp at hj
  · simpa using h1

theorem win (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o ≤ 8) :
    inWindow (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) 8 = true := by
  obtain ⟨-, hw, -⟩ := h.ne hj
  rw [inWindow_iff, h.toNat_elem hj o ho]
  have := inWindow_iff.1 hw
  omega

theorem al (h : ESliceH env top ptr len xs m) (hj : j < xs.length) (o : Nat) (ho : o = 0 ∨ o = 8) :
    (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o).toNat % 8 = 0 := by
  rw [h.toNat_elem hj o (by omega)]
  have := (h.ne hj).1
  omega

/-- **Element `j`'s limbs, read through a stack-only frame.** -/
theorem load (h : ESliceH env top ptr len xs m) (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M)
    (hj : j < xs.length) :
    M.getMem (ptr + BitVec.ofNat 64 (16 * j)) = (Model.limbs xs[j]).1 ∧
      M.getMem (ptr + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs xs[j]).2 := by
  have hout : ∀ o, o ≤ 8 →
      ¬ StackW env top (fun _ => False) (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 o) := by
    intro o ho hw
    obtain ⟨-, -, hs⟩ := h.ne hj
    rcases hw with ⟨h1, h2⟩ | hf
    · rw [h.toNat_elem hj o ho] at h1 h2
      omega
    · exact hf
  have hk := h.2.1.2 j (by simpa using hj)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map] at hk
  have e0 := hF _ (by simpa using hout 0 (by omega))
  have e8 := hF _ (hout 8 le_rfl)
  simp only [BitVec.add_zero] at hk e0
  exact ⟨e0.trans hk.1, e8.trans hk.2⟩

/-- **A `Vec<E>` in the heap is a slice** for any callee: its pointer and length words, with its elements, form
`ESliceH`, given that its buffer's block lies 8-aligned inside the heap (as every block in use does) and the heap
inside the input and heap window, below the stack (`WinFacts`). -/
theorem of_eVecAtH {a : Word} {es : List E} {bs : List Hole} (hv : EVecAtH M a (es.map Model.limbs) bs)
    (hheap : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    ESliceH env top (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) es M := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, -, hend, hbuf, hebs, hel, hbs⟩ := hv
  have hlay := env.layout
  rw [hptr, hlen]
  simp only [List.length_map] at hle hlen hend ⊢
  refine ⟨rfl, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize] at hend ⊢; omega, fun k hk => ?_⟩, ?_⟩
  · exact (hel k hk (by rw [hebs]; exact hk)).1
  · rcases Nat.eq_zero_or_pos es.length with h0 | hpos
    · exact .inl (List.length_eq_zero_iff.1 h0)
    refine .inr ?_
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    obtain ⟨hb1, hb2, hb3⟩ := hheap b (by rw [hbs]; simp)
    have hsz : 16 * cap ≤ b.size := by
      rw [hbs']; unfold alignSize
      exact (le_max_left _ _).trans (le_alignUp _ 8 (by norm_num))
    simp only [GenF.Layouts.E.byteSize] at hsz ⊢
    refine ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- info: 'Rv64mc.ProofF.Shared.Contracts.ESliceH.load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESliceH.load

/--
info: 'Rv64mc.ProofF.Shared.Contracts.ESliceH.of_eVecAtH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESliceH.of_eVecAtH
