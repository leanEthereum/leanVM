module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Commit.X64.Finish.Kit
public import NativeRustc.Bytes

/-!
# The nodes `finish` returns, in the builder's buffer

`nodes_at`: when the model's `finish` gives the tree `t`, the builder's nodes' buffer (`BuilderAt`)
holds the nodes `CutTreeModelAt` lists, level by level from the cut, and their count is the
buffer's length, `(2N >> cut) - 1`: the flat layout (`flatStart`) of a level is the levels below it
end to end.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

theorem length_digestBytes (v : Digest256) : (digestBytes v).length = 32 := by
  have : ∀ l : List UInt64, (l.flatMap wordBytes).length = 8 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons y l ih => rw [List.flatMap_cons, List.length_append, ih, NativeRustc.length_wordBytes,
        List.length_cons]; omega
  rw [digestBytes, this, Vector.length_toList]

theorem length_flatMap_digest : ∀ xs : List Digest256, (xs.flatMap digestBytes).length = 32 * xs.length
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, length_flatMap_digest xs, List.length_cons,
      length_digestBytes]; omega

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h1 : BytesAt d a xs)
    (h2 : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact h1 i h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (i - xs.length) (by simp only [List.length_append] at hi; omega)
    rwa [NativeRustcX64.Sym.addr_add, show xs.length + (i - xs.length) = i by omega] at this

/-- Digests from `a`, each at its offset. -/
theorem bytesAt_digests {d : DataMem} : ∀ {a : BitVec 64} (xs : List Digest256),
    (∀ i (hi : i < xs.length), BytesAt d (a + BitVec.ofNat 64 (32 * i)) (digestBytes xs[i])) →
    BytesAt d a (xs.flatMap digestBytes)
  | _, [], _ => fun i hi => absurd hi (by simp)
  | a, x :: xs, h => by
    rw [List.flatMap_cons]
    have h0 := h 0 (by simp)
    rw [List.getElem_cons_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    refine bytesAt_append h0 ?_
    rw [length_digestBytes]
    refine bytesAt_digests xs fun i hi => ?_
    have := h (i + 1) (by simp; omega)
    rw [List.getElem_cons_succ] at this
    rwa [NativeRustcX64.Sym.addr_add, show 32 + 32 * i = 32 * (i + 1) by omega]

/-- The nodes of `t` of the first `L` levels from the cut. -/
def levelsOf (t : CutTree) (L : Nat) : List Digest256 :=
  (List.range L).flatMap fun l ↦ (List.range (t.numLeaves >>> (t.cut + l))).map fun i ↦ t.node (t.cut + l) i

theorem shift_pow {k j : Nat} (h : j ≤ k) : 2 ^ k >>> j = 2 ^ (k - j) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_div h (by decide)]

theorem length_levelsOf (t : CutTree) {k : Nat} (hN : t.numLeaves = 2 ^ k) :
    ∀ L, t.cut + L ≤ k + 1 → (levelsOf t L).length = 2 ^ (k + 1 - t.cut) - 2 ^ (k + 1 - t.cut - L)
  | 0, _ => by simp [levelsOf]
  | L + 1, h => by
    have ih := length_levelsOf t hN L (by omega)
    simp only [levelsOf, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih, List.flatMap_singleton, List.length_map, List.length_range, hN, shift_pow (by omega)]
    have e : k + 1 - t.cut - L = (k - (t.cut + L)) + 1 := by omega
    have e' : k + 1 - t.cut - (L + 1) = k - (t.cut + L) := by omega
    rw [e, e', Nat.pow_succ]
    have : 2 ^ (k - (t.cut + L)) * 2 ≤ 2 ^ (k + 1 - t.cut) := by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem flatStart_sub {k c j : Nat} (hc : c ≤ j) (hj : j ≤ k + 1) :
    flatStart (2 ^ k) j - flatStart (2 ^ k) c = 2 ^ (k + 1 - c) - 2 ^ (k + 1 - j) := by
  unfold flatStart
  rw [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, shift_pow hj, shift_pow (by omega)]
  have h1 : 2 ^ (k + 1 - j) ≤ 2 ^ (k + 1 - c) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (k + 1 - c) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The tree `finish` gives: the builder's leaf count and cut, its written nodes. -/
theorem finish_parts {st : Builder} {t : CutTree} (hf : st.finish = some t) :
    t.numLeaves = st.numLeaves ∧ t.cut = st.cut ∧
      ∀ j i, st.cut ≤ j → j ≤ Nat.log2 st.numLeaves → i < st.width j →
        st.nodes j i = some (t.node j i) := by
  unfold Builder.finish at hf
  split at hf
  · rename_i hall
    simp only [Option.some.injEq] at hf
    subst hf
    refine ⟨rfl, rfl, fun j i hj hj' hi => ?_⟩
    simp only [List.all_eq_true, List.mem_range] at hall
    have hs := hall (j - st.cut) (by omega) i (by rwa [Nat.add_sub_cancel' hj])
    rw [Nat.add_sub_cancel' hj] at hs
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    simp [hv]
  · simp at hf

/-- **The nodes `finish` returns are in the builder's buffer**, as many as its length. -/
theorem nodes_at {d : DataMem} {p : BitVec 64} {lanes : Nat} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    (hB : BuilderAt d p lanes st np up ups fp) {t : CutTree} (hf : st.finish = some t) :
    let nodes := levelsOf t (Nat.log2 t.numLeaves + 1 - t.cut)
    nodes.length = (2 * st.numLeaves) >>> st.cut - 1 ∧ BytesAt d np (nodes.flatMap digestBytes) := by
  obtain ⟨-, ⟨k, hN, hk⟩, hc, -, -, -, -, -, -, -, -, -, hnodes, -⟩ := hB
  obtain ⟨htN, htc, hw⟩ := finish_parts hf
  have hlog : Nat.log2 st.numLeaves = k := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hc
  have h2N : (2 * st.numLeaves) >>> st.cut = 2 ^ (k + 1 - st.cut) := by
    rw [hN, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega, shift_pow (by omega)]
  intro nodes
  have hL : Nat.log2 t.numLeaves + 1 - t.cut = k + 1 - st.cut := by rw [htN, hlog, htc]
  refine ⟨?_, ?_⟩
  · show (levelsOf t _).length = _
    rw [hL, length_levelsOf t (htN.trans hN) _ (by omega), h2N, htc,
      show k + 1 - st.cut - (k + 1 - st.cut) = 0 by omega, Nat.pow_zero]
  · show BytesAt d np ((levelsOf t _).flatMap digestBytes)
    rw [hL]
    suffices ∀ L, st.cut + L ≤ k + 1 → BytesAt d np ((levelsOf t L).flatMap digestBytes) from
      this _ (by omega)
    intro L
    induction L with
    | zero => intro _; simp [levelsOf]; intro i hi; simp at hi
    | succ L ih =>
      intro hL1
      have hlen := length_levelsOf t (htN.trans hN) L (by omega)
      simp only [levelsOf] at hlen
      rw [htc] at hlen
      simp only [levelsOf, List.range_succ, List.flatMap_append, List.flatMap_singleton] at ih ⊢
      refine bytesAt_append (ih (by omega)) ?_
      rw [length_flatMap_digest]
      refine bytesAt_digests _ fun i hi => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      rw [htc] at hi ⊢
      rw [hlen]
      rw [htN] at hi
      have hj : st.cut + L ≤ Nat.log2 st.numLeaves := by rw [hlog]; omega
      have hv := hw (st.cut + L) i (by omega) hj hi
      have := hnodes (st.cut + L) i _ (by omega) hj hi hv
      rw [hN, flatStart_sub (by omega) (by omega)] at this
      rwa [NativeRustcX64.Sym.addr_add, show 32 * (2 ^ (k + 1 - st.cut) - 2 ^ (k + 1 - st.cut - L)) + 32 * i =
        32 * (2 ^ (k + 1 - st.cut) - 2 ^ (k + 1 - (st.cut + L)) + i) by
          rw [show k + 1 - (st.cut + L) = k + 1 - st.cut - L by omega, Nat.mul_add]]

end

end ProverAsm.Commit.X64.Finish
