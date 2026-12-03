/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Slice

  **An `&[E]` argument under a stack-only callee** (`ESliceH`, `Shared/Contracts/Multilinear.lean`): element `j`'s
  limbs, at `ptr + 16 j` and `ptr + 16 j + 8`, are in a window, 8-aligned, and read back through any frame that
  writes only the callee's stack (`FrameW (StackW env top …)`), since the slice lies outside it. And the bridge every
  caller needs: a `Vec<E>` (`EVecAtH`) whose buffer is a heap block gives `ESliceH` of its pointer and length.

  ## Main results

  * `ESliceH.toNat_elem`, `ESliceH.win`, `ESliceH.al`, `ESliceH.load`
  * `ESliceH.of_eVecAtH`, `ESliceH.of_eVecAtH_allocAt`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Shared.Contracts.ESliceH

open RiscvZkvm.Rv64 Lprog LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.Heap Rv64mc.Heap.Llff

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
`ESliceH`, given that its buffer's block lies 8-aligned inside the heap (as every block in use does:
`allocAt_block`) and the heap inside the input and heap window, below the stack. -/
theorem of_eVecAtH {a : Word} {es : List E} {bs : List Hole} (hv : EVecAtH M a (es.map Model.limbs) bs)
    (hheap : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    ESliceH env top (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) es M := by
  have hv' := hv
  unfold EVecAtH PVecAtH at hv'
  obtain ⟨cap, -, hc, hle, hlt, hend, -, -⟩ := hv'.header
  obtain ⟨buf, hbuf, rfl⟩ := PVecAtH.blocks hv
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
  have hlay := env.layout
  -- `Repr/Vec.lean`'s offsets are the legacy `Rv64mc.Layouts`', equal to `GenF.Layouts`'
  have hel := fun k (hk : k < (es.map Model.limbs).length) => PVecAtH.elem hv hk
  have hl := hv'.len_eq
  simp only [Rv64mc.Layouts.Vec.ptr, Rv64mc.Layouts.Vec.len, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    List.length_map, GenF.Layouts.E.byteSize] at hle hend hbuf hel hl ⊢
  refine ⟨hl, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega,
    fun k hk => hel k (by simpa using hk)⟩, ?_⟩
  rcases Nat.eq_zero_or_pos es.length with h0 | hpos
  · exact .inl (List.length_eq_zero_iff.1 h0)
  refine .inr ?_
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := hheap b (List.mem_singleton_self b)
  have hsz := le_alignSize (16 * cap)
  rw [← hbs'] at hsz
  simp only [GenF.Layouts.E.byteSize]
  exact ⟨by rw [← hba]; exact hb3, inWindow_iff.2 (.inl ⟨by omega, by omega⟩), .inl (by omega)⟩

/-- **`of_eVecAtH` for a `Vec` whose blocks are in use** (`AllocAt`, at any memory). -/
theorem of_eVecAtH_allocAt {a : Word} {es : List E} {bs : List Hole} {M' : MachineState} {h : LHeap}
    {lv : List Hole} (hv : EVecAtH M a (es.map Model.limbs) bs) (hat : AllocAt env.alloc M' h lv)
    (hsub : ∀ b ∈ bs, b ∈ lv) (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    ESliceH env top (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len)) es M :=
  of_eVecAtH hv (fun b hb => allocAt_block hat (hsub b hb)) hwin

/-- info: 'Rv64mc.ProofF.Shared.Contracts.ESliceH.load' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESliceH.load

/-- info: 'Rv64mc.ProofF.Shared.Contracts.ESliceH.of_eVecAtH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Contracts.ESliceH.of_eVecAtH
