/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Move

  **From a byte copy to the words it copies, and `Vec`s moved** (`le_alignSize` is `Repr/Vec.lean`'s) (wave B1, for every caller of `memcpy`'s
  `MemcpyGH` that reads the copy back as doublewords, and every proof that carries a `Vec` across a call).

  ## Main results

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

/-- **A `Vec` of plain elements moved**: its three header words at `a'` in `M'` those at `a` in `M`, and every word
inside its buffer's block kept, where every element's `ElemAt` reads (`hr`). -/
theorem PVecAtH.move {α : Type} {sz : Nat} {ElemAt : MachineState → Word → α → Prop} {M M' : MachineState}
    {a a' : Word} {xs : List α} {bs : List Hole} (h : PVecAtH sz ElemAt M a xs bs)
    (hh : ∀ o ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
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
    (hh : ∀ o ∈ [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len],
      M'.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → M'.getMem y = M.getMem y) :
    EVecAtH M' a' es bs :=
  PVecAtH.move h hh (fun _ _ hx hk he => EAtH.keep hk he (by simp only [GenF.Layouts.E.byteSize] at hx ⊢; omega)) hb

/-- The three header words of an element of `sz ≥ 24` bytes, kept with its bytes. -/
theorem hdr3 {M M' : MachineState} {p : Word} {sz : Nat} (h24 : 24 ≤ sz) (hp : p.toNat + sz < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + sz → M'.getMem y = M.getMem y) (o : Nat)
    (ho : o + 8 ≤ 24) : M'.getMem (p + BitVec.ofNat 64 o) = M.getMem (p + BitVec.ofNat 64 o) := by
  have e : (p + BitVec.ofNat 64 o).toNat = p.toNat + o := toNat_add_ofNat (by omega)
  exact hk _ (by omega) (by omega)

/-- `set`s folded over a list keep its length. -/
theorem foldl_set_length {α : Type} (xs : List Nat) (i : Nat → Nat) (v : Nat → α) (l : List α) :
    (xs.foldl (fun pad lane => pad.set (i lane) (v lane)) l).length = l.length := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, List.length_set]

end Rv64mc.ProofF.Shared
