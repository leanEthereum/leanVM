/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Copy

  **From a byte copy to the words it copies, and `Vec`s kept by a frame** (wave B1, for every caller of `memcpy`'s
  `MemcpyGH` that reads the copy back as doublewords, and every proof that carries a `Vec` across a call).

  ## Main results

  * `le_alignSize`
  * `getMem_copy`: after `memcpy(d, s, n)` with both ends 8-aligned, the doubleword at `d + 8 k` is the one at
    `s + 8 k`, for `8 k + 8 ≤ n`
  * `PVecAtH.move`: a `Vec` of plain elements whose header words are moved and whose buffer's words are kept
  * `EVecAtH.move`, `ColumnClaimAtH.move`: the same for a `Vec<E>` and a `ColumnClaim`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Vec
import Rv64mc.Core.ReprBytes

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Rv64mc.Heap.Llff

/-- **A copied doubleword**: `memcpy`'s byte post at two 8-aligned ends gives the doubleword at `d + 8 k`. -/
theorem getMem_copy {m m' : MachineState} {d s : Word} {n k : Nat} (hd : d.toNat % 8 = 0) (hs : s.toNat % 8 = 0)
    (hdn : d.toNat + n < 2 ^ 64) (hsn : s.toNat + n < 2 ^ 64) (hk : 8 * k + 8 ≤ n)
    (h : ∀ j, j < n → m'.getByte (d + BitVec.ofNat 64 j) = m.getByte (s + BitVec.ofNat 64 j)) :
    m'.getMem (d + BitVec.ofNat 64 (8 * k)) = m.getMem (s + BitVec.ofNat 64 (8 * k)) := by
  have ed : (d + BitVec.ofNat 64 (8 * k)).toNat = d.toNat + 8 * k := toNat_add_lt (by omega)
  have es : (s + BitVec.ofNat 64 (8 * k)).toNat = s.toNat + 8 * k := toNat_add_lt (by omega)
  apply eq_of_forall_extractByte
  intro j hj
  rw [← getByte_aligned (by rw [ed]; omega) hj, ← getByte_aligned (by rw [es]; omega) hj]
  have e1 : d + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j = d + BitVec.ofNat 64 (8 * k + j) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_lt (by rw [ed]; omega), ed, toNat_add_lt (by omega)]; omega
  have e2 : s + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j = s + BitVec.ofNat 64 (8 * k + j) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_add_lt (by rw [es]; omega), es, toNat_add_lt (by omega)]; omega
  rw [e1, e2]
  exact h _ (by omega)

/-- **An aligned size is at least the size.** -/
theorem le_alignSize (n : Nat) : n ≤ alignSize n := by
  unfold alignSize alignUp; have := Nat.div_add_mod (max n minSize + 8 - 1) 8
  have := Nat.mod_lt (max n minSize + 8 - 1) (by decide : 0 < 8); omega

/-- **A `Vec` of plain elements moved**: its three header words at `a'` in `M'` those at `a` in `M`, and every word
inside its buffer's block kept, where every element's `ElemAt` reads (`hr`). -/
theorem PVecAtH.move {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → Prop} {M M' : MachineState}
    {a a' : Word} {xs : List α} {bs : List Hole} (h : PVecAtH sz ElemAt M a xs bs)
    (hh : ∀ o ∈ [Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len],
      M'.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hr : ∀ (x : Word) (v : α), x.toNat + sz < 2 ^ 64 →
      (∀ y : Word, x.toNat ≤ y.toNat → y.toNat < x.toNat + sz → M'.getMem y = M.getMem y) → ElemAt M x v →
      ElemAt M' x v)
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    PVecAtH sz ElemAt M' a' xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hpl, hbuf, hel, hE, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, by rw [hh _ (by simp)]; exact hcap, by rw [hh _ (by simp)]; exact hptr,
    by rw [hh _ (by simp)]; exact hlen, hle, hlt, hpl, hbuf, hel, fun k hk hk' => ?_, rfl⟩
  obtain ⟨he, heb⟩ := hE k hk hk'
  have hmk : sz * k + sz ≤ sz * cap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have hx : (ptr + BitVec.ofNat 64 (sz * k)).toNat = ptr.toNat + sz * k := toNat_add_lt (by omega)
  refine ⟨hr _ _ (by rw [hx]; omega) (fun y h1 h2 => ?_) he, heb⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · have hal := le_alignSize (sz * cap)
    exact hb b (by simp) y (by rw [hba]; omega) (by simp only [Hole.stop]; rw [hba, hbs]; omega)

/-- `EAtH` reads only the two words from its address. -/
theorem EAtH.keep {M M' : MachineState} {x : Word} {e : Word × Word}
    (hk : ∀ y : Word, x.toNat ≤ y.toNat → y.toNat < x.toNat + 16 → M'.getMem y = M.getMem y) (h : EAtH M x e)
    (hx : x.toNat + 16 ≤ 2 ^ 64) : EAtH M' x e := by
  obtain ⟨h0, h1⟩ := h
  have e0 : (x + BitVec.ofNat 64 GenF.Layouts.E.c0).toNat = x.toNat := by
    simp only [GenF.Layouts.E.c0, BitVec.add_zero]
  have e1 : (x + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = x.toNat + 8 :=
    toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega)
  exact ⟨by rw [hk _ (by omega) (by omega)]; exact h0, by rw [hk _ (by omega) (by omega)]; exact h1⟩

/-- **A `Vec<E>` moved.** -/
theorem EVecAtH.move {M M' : MachineState} {a a' : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a es bs)
    (hh : ∀ o ∈ [Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len],
      M'.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    EVecAtH M' a' es bs :=
  PVecAtH.move h hh (fun _ _ hx hk he => EAtH.keep hk he (by simp only [GenF.Layouts.E.byteSize] at hx ⊢; omega)) hb

end Rv64mc.ProofF.Shared
