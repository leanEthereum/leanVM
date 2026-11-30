module

public import X86.Pilot.TransformCacheModel

/-!
# `AdditiveNttF64::layers`, the model

`layers(runs, layer, index)` (`crates/stable_prover/pcs/src/ntt.rs`), `runs` `2^g` equal runs of words: the pairs
`(j, half, twiddle)` of layers `layer + i`, `i < g` (`pairs`: `half = 2^(g - 1 - i)`, every `j < 2^g` with `half`'s
bit clear, the twiddle at block `index << i | j >> (g - i)`), then on every word position `forward` on runs `j` and
`j + half` for each pair in order (`colF`), [`RUN`] positions at a time.
-/

namespace X86.Pilot.Lay

open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

abbrev Pair := Nat × Nat × BitVec 64

/-- Layer `i`'s half. -/
def hf (g i : Nat) : Nat := 2 ^ (g - 1 - i)

/-- Layer `i`'s pair at `j`. -/
def pr (tw : Nat → BitVec 64 → BitVec 64) (g lay : Nat) (idx : BitVec 64) (i j : Nat) : Pair :=
  (j, hf g i, tw (lay + i) (BitVec.ofNat 64 j >>> (g - i) ||| idx <<< i))

/-- Layer `i`'s pairs among `j' < j`. -/
def pairsI (tw : Nat → BitVec 64 → BitVec 64) (g lay : Nat) (idx : BitVec 64) (i : Nat) : Nat → List Pair
  | 0 => []
  | j + 1 => pairsI tw g lay idx i j ++ if j &&& hf g i = 0 then [pr tw g lay idx i j] else []

/-- The pairs of the layers below `i`. -/
def preP (tw : Nat → BitVec 64 → BitVec 64) (g lay : Nat) (idx : BitVec 64) : Nat → List Pair
  | 0 => []
  | i + 1 => preP tw g lay idx i ++ pairsI tw g lay idx i (2 ^ g)

/-- `forward` on a word position's column under one pair. -/
def stepC (c : Nat → BitVec 64) (p : Pair) : Nat → BitVec 64 := fun k =>
  if k = p.1 then fwdU (c p.1) (c (p.1 + p.2.1)) p.2.2
  else if k = p.1 + p.2.1 then fwdV (c p.1) (c (p.1 + p.2.1)) p.2.2 else c k

/-- The pairs `ps` in order on a column. -/
def colF (ps : List Pair) (c : Nat → BitVec 64) : Nat → BitVec 64 := ps.foldl stepC c

/-- Run `k`'s word `w` after the chunks below `c` and the first `p` pairs of chunk `c`, from the words `v`. -/
def val (P : List Pair) (v : Nat → Nat → BitVec 64) (L c p k w : Nat) : BitVec 64 :=
  if w < 128 * c then colF P (fun k' => v k' w) k
  else if w < min (128 * c + 128) L then colF (P.take p) (fun k' => v k' w) k else v k w

/-! ## Lengths -/

theorem pairsI_len (tw : Nat → BitVec 64 → BitVec 64) (g lay : Nat) (idx : BitVec 64) (i : Nat) :
    ∀ j, (pairsI tw g lay idx i j).length ≤ j
  | 0 => Nat.le_refl _
  | j + 1 => by
    have := pairsI_len tw g lay idx i j
    simp only [pairsI, List.length_append]
    split <;> simp <;> omega

theorem preP_len (tw : Nat → BitVec 64 → BitVec 64) (g lay : Nat) (idx : BitVec 64) :
    ∀ i, (preP tw g lay idx i).length ≤ i * 2 ^ g
  | 0 => by simp [preP]
  | i + 1 => by
    have := preP_len tw g lay idx i
    have := pairsI_len tw g lay idx i (2 ^ g)
    simp only [preP, List.length_append, Nat.succ_mul]
    omega

/-- A push stays below the capacity `g 2^g`. -/
theorem push_lt (tw : Nat → BitVec 64 → BitVec 64) {g lay : Nat} {idx : BitVec 64} {i j : Nat} (hi : i < g)
    (hj : j < 2 ^ g) : (preP tw g lay idx i ++ pairsI tw g lay idx i j).length < g * 2 ^ g := by
  have h1 := preP_len tw g lay idx i
  have h2 := pairsI_len tw g lay idx i j
  have h3 : i * 2 ^ g + 2 ^ g ≤ g * 2 ^ g := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  simp only [List.length_append]
  omega

/-! ## A pair's runs -/

theorem and_two_pow_zero {j s : Nat} (h : j &&& 2 ^ s = 0) : j.testBit s = false := by
  have := congrArg (fun x => x.testBit s) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.and_true, Nat.zero_testBit] at this
  exact this

/-- Bit `s` of `j < 2^g` clear: `j + 2^s < 2^g`. -/
theorem add_half_lt {j s g : Nat} (h : j &&& 2 ^ s = 0) (hs : s < g) (hj : j < 2 ^ g) : j + 2 ^ s < 2 ^ g := by
  have hb := and_two_pow_zero h
  have hr : j % 2 ^ (s + 1) < 2 ^ s := Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · simp [hb]
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inl (by omega)
  have hA : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
  have hG : 2 ^ g = 2 ^ (s + 1) * 2 ^ (g - (s + 1)) := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.div_add_mod j (2 ^ (s + 1))
  have hq : j / 2 ^ (s + 1) < 2 ^ (g - (s + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← hG]; exact hj
  have hm : 2 ^ (s + 1) * (j / 2 ^ (s + 1) + 1) ≤ 2 ^ g := hG ▸ Nat.mul_le_mul_left _ hq
  rw [Nat.mul_succ] at hm
  omega

theorem pairsI_mem {tw : Nat → BitVec 64 → BitVec 64} {g lay : Nat} {idx : BitVec 64} {i : Nat} (hi : i < g) :
    ∀ j, j ≤ 2 ^ g → ∀ x ∈ pairsI tw g lay idx i j, 1 ≤ x.2.1 ∧ x.1 + x.2.1 < 2 ^ g
  | 0, _, x, hx => by simp [pairsI] at hx
  | j + 1, hj, x, hx => by
    simp only [pairsI, List.mem_append] at hx
    rcases hx with hx | hx
    · exact pairsI_mem hi j (by omega) x hx
    · split at hx
      · next hb =>
        simp only [List.mem_singleton] at hx
        subst hx
        exact ⟨Nat.one_le_two_pow, add_half_lt hb (show g - 1 - i < g by omega) (show j < 2 ^ g by omega)⟩
      · simp at hx

/-- Every pair's runs: `half ≥ 1`, `j + half < 2^g`. -/
theorem preP_mem {tw : Nat → BitVec 64 → BitVec 64} {g lay : Nat} {idx : BitVec 64} :
    ∀ i, i ≤ g → ∀ x ∈ preP tw g lay idx i, 1 ≤ x.2.1 ∧ x.1 + x.2.1 < 2 ^ g
  | 0, _, x, hx => by simp [preP] at hx
  | i + 1, hi, x, hx => by
    simp only [preP, List.mem_append] at hx
    rcases hx with hx | hx
    · exact preP_mem i (by omega) x hx
    · exact pairsI_mem (by omega) _ (Nat.le_refl _) x hx

/-! ## The columns -/

theorem colF_take_succ (P : List Pair) (c : Nat → BitVec 64) {p : Nat} (hp : p < P.length) :
    colF (P.take (p + 1)) c = stepC (colF (P.take p) c) P[p] := by
  unfold colF
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some, List.foldl_append]
  rfl

theorem colF_take_len (P : List Pair) (c : Nat → BitVec 64) : colF (P.take P.length) c = colF P c := by
  rw [List.take_length]

/-- A column's entries past the pairs' runs are not read. -/
theorem colF_congr (ps : List Pair) (c c' : Nat → BitVec 64) (n : Nat)
    (hps : ∀ x ∈ ps, x.1 + x.2.1 < n) (h : ∀ k < n, c k = c' k) : ∀ k < n, colF ps c k = colF ps c' k := by
  induction ps generalizing c c' with
  | nil => exact h
  | cons x ps ih =>
    refine ih _ _ (fun y hy => hps y (List.mem_cons_of_mem _ hy)) fun k hk => ?_
    have hx := hps x (List.mem_cons_self ..)
    simp only [stepC]
    rw [h x.1 (by omega), h (x.1 + x.2.1) hx, h k hk]

end

end X86.Pilot.Lay
