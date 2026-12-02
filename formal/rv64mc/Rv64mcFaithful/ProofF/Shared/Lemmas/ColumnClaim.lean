/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.ColumnClaim

  **A `ColumnClaim` moved** (wave B1): its six words at `a'` in `M'` those at `a` in `M`, and the words of the blocks
  it owns kept, it is the same claim at `a'` (`Vec<ColumnClaim>::from`'s `memcpy`, a `Vec`'s push of a claim).

  ## Main results

  * `ColumnClaimAtH.move`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier

/-- **A `ColumnClaim` moved.** -/
theorem ColumnClaimAtH.move {M M' : MachineState} {a a' : Word} {c : ColumnClaim} {bs : List Hole}
    (h : ColumnClaimAtH M a c bs) (ha : a.toNat + 48 ≤ 2 ^ 64) (ha' : a'.toNat + 48 ≤ 2 ^ 64)
    (hw : ∀ j, j < 6 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    ColumnClaimAtH M' a' c bs := by
  have e : ∀ (x : Word) (j k : Nat), x.toNat + 48 ≤ 2 ^ 64 → j + k < 48 →
      x + BitVec.ofNat 64 j + BitVec.ofNat 64 k = x + BitVec.ofNat 64 (j + k) := fun x j k hx hjk => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega), toNat_add_lt (by omega)]
    omega
  obtain ⟨hv, hc, hcol, h0, h1⟩ := h
  refine ⟨EVecAtH.move hv (fun o ho => ?_) hb, hc, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    simp only [GenF.Layouts.ColumnClaim.point]
    rcases ho with rfl | rfl | rfl
    · rw [e a' 0 _ ha' (by decide), e a 0 _ ha (by decide)]; exact hw 0 (by decide)
    · rw [e a' 0 _ ha' (by decide), e a 0 _ ha (by decide)]; exact hw 1 (by decide)
    · rw [e a' 0 _ ha' (by decide), e a 0 _ ha (by decide)]; exact hw 2 (by decide)
  · rw [← hcol]; exact hw 3 (by decide)
  · rw [← h0]; simp only [GenF.Layouts.ColumnClaim.value, GenF.Layouts.E.c0]
    rw [e a' 32 0 ha' (by decide), e a 32 0 ha (by decide)]; exact hw 4 (by decide)
  · rw [← h1]; simp only [GenF.Layouts.ColumnClaim.value, GenF.Layouts.E.c1]
    rw [e a' 32 8 ha' (by decide), e a 32 8 ha (by decide)]; exact hw 5 (by decide)

end Rv64mc.ProofF.Shared
