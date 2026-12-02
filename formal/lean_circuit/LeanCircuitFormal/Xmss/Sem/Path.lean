module

public import LeanCircuitFormal.Xmss.Links
public import LeanCircuitFormal.Xmss.Sem.Path.Unroll

/-!
# Layer `g`'s path: the key's bits and the Merkle fold
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss

/-- The parameter every row of layer `g`'s path carries is the signature's. -/
theorem path_pp {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    ∀ l < 16, C 3 (16 * (2 * j + θ) + l) 8 = C 2 j 2 ∧ C 3 (16 * (2 * j + θ) + l) 9 = C 2 j 3 := by
  intro l hl
  induction l with
  | zero => exact (L.pathStart j hj θ hθ).2
  | succ l ih =>
    obtain ⟨-, -, -, h8, h9⟩ := L.pathUp (16 * (2 * j + θ) + (l + 1)) (by omega) (by omega)
    obtain ⟨e8, e9⟩ := ih (by omega)
    rw [show 16 * (2 * j + θ) + (l + 1) - 1 = 16 * (2 * j + θ) + l by omega] at h8 h9
    exact ⟨h8.trans e8, h9.trans e9⟩

/-- Layer `g = 2j + θ`'s path above a top index `T < 2^16`: the key is the integer of the path's
bits over `T`, and the nodes are the node hashes. -/
theorem path_aux {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ T : Nat} (hj : j < 16) (hθ : θ < 2) (hT : T < 2 ^ 16)
    (htop : C 3 (16 * (2 * j + θ) + 15) 1 = word T.toUInt64) :
    sigKey C j θ < 2 ^ 16 * (T + 1) ∧ sigKey C j θ / 2 ^ 16 = T ∧
      ∀ l < 16, pathNodeAt C (2 * j + θ) (l + 1) = Hash.h16 ([(sigPP C j).1, (sigPP C j).2,
        (sigKey C j θ / 2 ^ (l + 1)).toUInt64 ^^^ address 3 0 ((l + 1).toUInt64 ||| layerHi θ) 0, 0] ++
        if (sigKey C j θ).testBit l then
          [(pathSib C (2 * j + θ) l).1, (pathSib C (2 * j + θ) l).2,
            (pathNodeAt C (2 * j + θ) l).1, (pathNodeAt C (2 * j + θ) l).2]
        else
          [(pathNodeAt C (2 * j + θ) l).1, (pathNodeAt C (2 * j + θ) l).2,
            (pathSib C (2 * j + θ) l).1, (pathSib C (2 * j + θ) l).2]) := by
  obtain ⟨m, hm, hmT, h0, hall⟩ := unroll
    (nx := fun l ↦ if l = 0 then C 2 j (8 + θ) else C 3 (16 * (2 * j + θ) + (l - 1)) 1)
    (b := fun l ↦ C 3 (16 * (2 * j + θ) + l) 0) (T := T) (by omega)
    (fun l hl ↦ (L.pathRow _ (by omega)).bit)
    (fun l hl ↦ by
      cases l with
      | zero => simpa [pathIndex] using (L.pathStart j hj θ hθ).1.symm
      | succ l =>
        have h := (L.pathUp (16 * (2 * j + θ) + (l + 1)) (by omega) (by omega)).1
        rw [show 16 * (2 * j + θ) + (l + 1) - 1 = 16 * (2 * j + θ) + l by omega] at h
        simpa [pathIndex] using h.symm)
    (by simpa using htop)
  have hkey : sigKey C j θ = m := by
    simp only [↓reduceIte] at h0
    rw [sigKey, h0, unw_word, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ⟨hkey ▸ hm, hkey ▸ hmT, fun l hl ↦ ?_⟩
  obtain ⟨hnext, hbit⟩ := hall l hl
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hnext hbit
  obtain ⟨h8, h9⟩ := path_pp L hj hθ l hl
  have hz16 : (16 * (2 * j + θ) + l) % 16 = l := by omega
  have hz32 : (16 * (2 * j + θ) + l) % 32 / 16 = θ := by omega
  have hout : pathNodeAt C (2 * j + θ) (l + 1) =
      (unw (C 3 (16 * (2 * j + θ) + l) 6), unw (C 3 (16 * (2 * j + θ) + l) 7)) := by
    by_cases hl1 : l + 1 < 16
    · obtain ⟨-, h2, h3, -, -⟩ := L.pathUp (16 * (2 * j + θ) + (l + 1)) (by omega) (by omega)
      rw [show 16 * (2 * j + θ) + (l + 1) - 1 = 16 * (2 * j + θ) + l by omega] at h2 h3
      simp only [pathNodeAt, hl1, ↓reduceIte]
      rw [h2, h3]
    · obtain rfl : l = 15 := by omega
      rfl
  rw [hout, hkey]
  refine kcall_h16 (O := fun i ↦ C 3 (16 * (2 * j + θ) + l) (6 + i)) (by split <;> simp) ?_
  have hmsg := L.pathNode (16 * (2 * j + θ) + l) (by omega)
  rw [pathMsg, hz16, hz32, h8, h9, hnext] at hmsg
  convert hmsg using 2
  by_cases hb : m.testBit l
  · simp only [hb, ↓reduceIte] at hbit ⊢
    simp only [hbit, sigPP, pathSib, pathNodeAt, hl, ↓reduceIte, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, word_unw, word_xor, word_zero, one_mul, add_add_cancel_left,
      add_add_cancel_right]
    rfl
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbit ⊢
    simp only [hbit, sigPP, pathSib, pathNodeAt, hl, ↓reduceIte, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, word_unw, word_xor, word_zero, zero_mul, add_zero]
    rfl

/-- **The path of layer `g = 2j + θ`**: the key index is a 32-bit (top layer: 16-bit) number, the
top key is the bottom key's upper half, the path's nodes are the node hashes of the key's bits, and
the last is the bottom root (bottom layer) or the public key's root (top layer). -/
theorem path_layer {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    sigKey C j θ < 2 ^ 32 ∧ (θ = 1 → sigKey C j 1 < 2 ^ 16) ∧
      (θ = 0 → sigKey C j 0 / 2 ^ 16 = sigKey C j 1) ∧
      pathNodeAt C (2 * j + θ) 16 =
        (if θ = 0 then (unw (C 2 j 18), unw (C 2 j 19)) else (unw (C 2 j 0), unw (C 2 j 1))) ∧
      ∀ l < 16, pathNodeAt C (2 * j + θ) (l + 1) = Hash.h16 ([(sigPP C j).1, (sigPP C j).2,
        (sigKey C j θ / 2 ^ (l + 1)).toUInt64 ^^^ address 3 0 ((l + 1).toUInt64 ||| layerHi θ) 0, 0] ++
        if (sigKey C j θ).testBit l then
          [(pathSib C (2 * j + θ) l).1, (pathSib C (2 * j + θ) l).2,
            (pathNodeAt C (2 * j + θ) l).1, (pathNodeAt C (2 * j + θ) l).2]
        else
          [(pathNodeAt C (2 * j + θ) l).1, (pathNodeAt C (2 * j + θ) l).2,
            (pathSib C (2 * j + θ) l).1, (pathSib C (2 * j + θ) l).2]) := by
  have top := L.sigPathEnd j hj 1 (by omega)
  obtain ⟨hk1, -, -⟩ := path_aux L (θ := 1) (T := 0) hj (by omega) (by omega) (by rw [top.1]; rfl)
  have hroot : pathNodeAt C (2 * j + θ) 16 =
      (if θ = 0 then (unw (C 2 j 18), unw (C 2 j 19)) else (unw (C 2 j 0), unw (C 2 j 1))) := by
    obtain ⟨-, h6, h7, -, -⟩ := L.sigPathEnd j hj θ hθ
    simp only [pathNodeAt, lt_irrefl, ↓reduceIte, h6, h7]
    split <;> rfl
  obtain rfl | rfl : θ = 0 ∨ θ = 1 := by omega
  · obtain ⟨h9, -⟩ := L.sigPathEnd j hj 0 (by omega)
    have htop : C 3 (16 * (2 * j + 0) + 15) 1 = word (sigKey C j 1).toUInt64 := by
      rw [h9, sigKey]
      simp [UInt64.ofNat_toNat, word_unw]
    obtain ⟨hk, hdiv, hnodes⟩ := path_aux L hj hθ (by simpa using hk1) htop
    refine ⟨by omega, by omega, fun _ ↦ hdiv, hroot, hnodes⟩
  · obtain ⟨hk, -, hnodes⟩ := path_aux L (θ := 1) (T := 0) hj hθ (by omega) (by rw [top.1]; rfl)
    refine ⟨by omega, fun _ ↦ by simpa using hk, by omega, hroot, hnodes⟩

end LeanCircuitFormal.Xmss

end
