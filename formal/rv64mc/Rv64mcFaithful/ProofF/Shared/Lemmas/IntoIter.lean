/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.IntoIter

  **A `Vec<E>`'s `into_iter`, as `E::sum<Chain>` reads it** (`OptIntoIterEAtH`, `Shared/Contracts/Field.lean`): a
  header `(buf, ptr, cap, end)` copied from a `Vec<E>` (`EVecAtH`), `buf = ptr` the `Vec`'s pointer, `cap` its
  capacity, `end = ptr + 16 len`, is the `IntoIter` of the `Vec`'s elements owning its blocks. A null pointer reads
  as `None` (the `Vec` then holds nothing and owns nothing, since a block in use is never at `0`); a capacity-0 `Vec`
  with a dangling pointer is an empty `Some`. The `Vec`'s buffer must lie 8-aligned in the heap, as every block in use
  does (`allocAt_block`).

  ## Main results

  * `OptIntoIterEAtH.of_eVecAtH`, `OptIntoIterEAtH.of_eVecAtH_allocAt`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.GenF (Layouts.Vec.cap Layouts.Vec.ptr)

/-- **The `IntoIter` of a `Vec<E>`**: from the `Vec` at `v` holding `es` and owning `bs` (its buffer in the heap,
8-aligned), and the header at `a` its `into_iter` writes, an `Option<IntoIter<E>>` whose elements left are `es`,
owning `bs`. -/
theorem OptIntoIterEAtH.of_eVecAtH {env : EnvH} {M : MachineState} {v a : Word} {es : List (Word × Word)}
    {bs : List Hole} (hv : EVecAtH M v es bs)
    (hheap : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (h0 : M.getMem a = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr))
    (h8 : M.getMem (a + 8#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr))
    (h16 : M.getMem (a + 16#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.cap))
    (h24 : M.getMem (a + 24#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr) + BitVec.ofNat 64 (16 * es.length)) :
    ∃ xs, OptIntoIterEAtH M a xs bs ∧ xs.getD [] = es := by
  have hv' := hv
  unfold EVecAtH PVecAtH at hv'
  obtain ⟨cap, -, hc, hle, hlt, hend, -, -⟩ := hv'.header
  obtain ⟨buf, hbuf, rfl⟩ := PVecAtH.blocks hv
  have hel := fun k (hk : k < es.length) => PVecAtH.elem hv hk
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
  obtain ⟨P, hPe⟩ : ∃ P, M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr) = P := ⟨_, rfl⟩
  rw [hPe] at h0 h8 h24 hend hbuf hel
  clear hv hv'
  have hpos := env.bottom_pos
  -- a nonempty buffer is the block at `P`, in the heap
  have hblk : 0 < cap → P.toNat ≠ 0 ∧ P.toNat % 8 = 0 := fun hc0 => by
    rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, -⟩
    · simp only [GenF.Layouts.E.byteSize] at h0'; omega
    · obtain ⟨h1, -, h3⟩ := hheap b (List.mem_singleton_self b)
      exact ⟨by omega, hba ▸ h3⟩
  by_cases hP : P = 0#64
  · subst hP
    have hc0 : cap = 0 := by
      by_contra hc0
      exact (hblk (Nat.pos_of_ne_zero hc0)).1 rfl
    subst hc0
    have hes : es = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hes
    refine ⟨none, ⟨h0, BufH.zero (by simpa using hbuf)⟩, rfl⟩
  · refine ⟨some es, ⟨P.toNat, cap, P, by rw [h0, BitVec.ofNat_toNat, BitVec.setWidth_eq], h8, by rw [h16, hc],
      h24, by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq], le_refl _, ?_, ?_, ?_, fun k hk => ?_⟩, rfl⟩
    · omega
    · simpa only [GenF.Layouts.E.byteSize] using hend
    · by_cases h : es = []
      · exact .inl h
      · refine .inr ⟨fun h' => hP (BitVec.eq_of_toNat_eq h'), (hblk ?_).2⟩
        have := List.length_pos_of_ne_nil h
        omega
    · simpa only [GenF.Layouts.E.byteSize] using hel k hk

/-- **`OptIntoIterEAtH.of_eVecAtH` for a `Vec` whose blocks are in use** (`AllocAt`, at any memory). -/
theorem OptIntoIterEAtH.of_eVecAtH_allocAt {env : EnvH} {M M' : MachineState} {h : LHeap} {lv : List Hole}
    {v a : Word} {es : List (Word × Word)} {bs : List Hole} (hv : EVecAtH M v es bs)
    (hat : AllocAt env.alloc M' h lv) (hsub : ∀ b ∈ bs, b ∈ lv)
    (h0 : M.getMem a = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr))
    (h8 : M.getMem (a + 8#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr))
    (h16 : M.getMem (a + 16#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.cap))
    (h24 : M.getMem (a + 24#64) = M.getMem (v + BitVec.ofNat 64 Layouts.Vec.ptr) + BitVec.ofNat 64 (16 * es.length)) :
    ∃ xs, OptIntoIterEAtH M a xs bs ∧ xs.getD [] = es :=
  of_eVecAtH (env := env) hv (fun b hb => allocAt_block hat (hsub b hb)) h0 h8 h16 h24

end Rv64mc.ProofF.Shared.Contracts

/-- info: 'Rv64mc.ProofF.Shared.Contracts.OptIntoIterEAtH.of_eVecAtH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.Contracts.OptIntoIterEAtH.of_eVecAtH
