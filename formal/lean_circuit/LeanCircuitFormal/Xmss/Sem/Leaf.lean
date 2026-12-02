module

public import LeanCircuitFormal.Xmss.Links
import LeanCircuitFormal.Field

/-!
# Layer `g`'s leaf: the sponge over the chain ends

Layer `g`'s four leaf rows `4g + b` hold the 120-word stream `leafWords` padded to 136 lanes, 34 per
row (`leaf_msg`); row `b`'s state and middle are the sponge after blocks `2b` and `2b + 1`
(`leaf_sponge`), and the path's first node is the last block's output.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Semantics.Keccak (lane)

theorem unw_add (x y : K) : unw (x + y) = unw x ^^^ unw y := by
  rw [← unw_word (unw x ^^^ unw y), word_xor, word_unw, word_unw]

theorem lane_eq_getElem (s : KeccakState) {i : Nat} (hi : i < 25) : lane s i = s[i] := by
  simp [LeanVM.Semantics.Keccak.lane, Array.getD, hi]

/-- A call on a state with a block XORed into its rate outputs the absorbed state. -/
theorem kcall_absorb {st : KeccakState} {blk : Nat → UInt64} {I O : Nat → K} {n : Nat}
    (hI : ∀ l < 25, I l = word (if l < 17 then lane st l ^^^ blk l else lane st l))
    (h : KCall I O n) : ∀ l < n, O l = word (lane (Hash.absorbLanes st blk) l) := by
  obtain ⟨s, hs, hO⟩ := h
  have : s = Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then lane st i ^^^ blk i else lane st i := by
    ext i hi
    rw [Vector.getElem_ofFn, ← lane_eq_getElem s hi]
    exact word_injective ((hs i hi).symm.trans (hI i hi))
  subst this
  exact hO

theorem padWords_getD {ws : List UInt64} (hlen : ws.length = 120) {n : Nat} (hn : n < 136) :
    (Hash.padWords ws).getD n 0 = ws.getD n 0 ^^^ (if n = 120 then 1 else 0) ^^^
      (if n = 135 then 0x8000000000000000 else 0) := by
  simp only [Hash.padWords, hlen, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hn]
  rfl

theorem pairs_getD : ∀ {m : Nat} (f : Fin m → UInt64 × UInt64) {k : Nat} (hk : k < 2 * m),
    (List.ofFn fun i ↦ [(f i).1, (f i).2]).flatten.getD k 0 =
      if k % 2 = 0 then (f ⟨k / 2, by omega⟩).1 else (f ⟨k / 2, by omega⟩).2
  | 0, _, _, hk => by omega
  | m + 1, f, k, hk => by
    rw [List.ofFn_succ, List.flatten_cons]
    rcases k with _ | _ | k
    · rfl
    · rfl
    · simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
      rw [pairs_getD (fun i ↦ f i.succ) (by omega)]
      have h1 : (k + 1 + 1) % 2 = k % 2 := by omega
      have h2 : (⟨(k + 1 + 1) / 2, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨k / 2, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [h1, h2]

/-- The leaf's word stream on layer `2j + θ`. -/
def leafWords (C : Nat → Nat → Nat → K) (j θ : Nat) : List UInt64 :=
  [(sigPP C j).1, (sigPP C j).2, (sigKey C j θ).toUInt64 ^^^ address 2 0 (layerHi θ) 0, 0] ++
    (List.ofFn fun i : Fin 58 ↦
      [(layerValues C (2 * j + θ) i 3).1, (layerValues C (2 * j + θ) i 3).2]).flatten

theorem leafWords_length (C : Nat → Nat → Nat → K) (j θ : Nat) : (leafWords C j θ).length = 120 := by
  simp [leafWords]

theorem leafWords_item (C : Nat → Nat → Nat → K) (j θ : Nat) {n : Nat} (h4 : 4 ≤ n)
    (hn : n < 120) : (leafWords C j θ).getD n 0 =
      if n % 2 = 0 then (layerValues C (2 * j + θ) ⟨(n - 4) / 2, by omega⟩ 3).1
      else (layerValues C (2 * j + θ) ⟨(n - 4) / 2, by omega⟩ 3).2 := by
  rw [leafWords, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using h4),
    ← List.getD_eq_getElem?_getD]
  rw [pairs_getD (fun i : Fin 58 ↦ layerValues C (2 * j + θ) i 3) (by simp; omega)]
  simp only [List.length_cons, List.length_nil]
  have : (n - 4) % 2 = n % 2 := by omega
  rw [this]

/-- Row `b` of layer `2j + θ`'s leaf rows holds lanes `34b..34b + 34` of the padded stream. -/
theorem leaf_msg {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) : ∀ b < 4, ∀ l < 34,
      C 1 (4 * (2 * j + θ) + b) l = word ((Hash.padWords (leafWords C j θ)).getD (34 * b + l) 0) := by
  intro b hb l hl
  have hz : 4 * (2 * j + θ) + b < 128 := by omega
  rw [padWords_getD (leafWords_length C j θ) (by omega)]
  by_cases hn4 : 34 * b + l < 4
  · have hb0 : b = 0 := by omega
    subst hb0
    obtain ⟨h0, h1, h2⟩ := L.leafHeader j hj θ hθ
    have h3 := (L.leafRow _ hz).header_zero (by omega)
    have hl4 : l < 4 := by omega
    simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add, ite_eq_right (show l ≠ 120 by omega),
      ite_eq_right (show l ≠ 135 by omega), UInt64.xor_zero] at h3 ⊢
    clear hn4 hl
    interval_cases l
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]
      show _ = word ((unw (C 2 j (8 + θ))).toNat.toUInt64 ^^^ address 2 0 (layerHi θ) 0)
      rw [show ∀ x : UInt64, x.toNat.toUInt64 = x from fun _ ↦ UInt64.ofNat_toNat, word_xor]
      rfl
    · rw [h3]; rfl
  by_cases hn : 34 * b + l < 120
  · have hk : l / 2 < 17 := by omega
    have hzb : (4 * (2 * j + θ) + b) % 4 = b := by omega
    have hzg : (4 * (2 * j + θ) + b) / 4 = 2 * j + θ := by omega
    have hit : leafItem ((4 * (2 * j + θ) + b) % 4) (l / 2) = some ((34 * b + l - 4) / 2) := by
      rw [hzb, leafItem, ite_eq_left (by omega)]
      congr 1
      omega
    obtain ⟨hA, hB⟩ := L.leafItems _ hz _ hk _ hit
    rw [hzg] at hA hB
    rw [leafWords_item C j θ (by omega) hn, ite_eq_right (show 34 * b + l ≠ 120 by omega),
      ite_eq_right (show 34 * b + l ≠ 135 by omega), UInt64.xor_zero, UInt64.xor_zero]
    rcases Nat.mod_two_eq_zero_or_one l with hl2 | hl2
    · rw [ite_eq_left (show (34 * b + l) % 2 = 0 by omega)]
      conv_lhs => rw [show l = 2 * (l / 2) by omega]
      rw [hA]
      rfl
    · rw [ite_eq_right (show ¬(34 * b + l) % 2 = 0 by omega)]
      conv_lhs => rw [show l = 2 * (l / 2) + 1 by omega]
      rw [hB]
      rfl
  · have hb3 : b = 3 := by omega
    subst hb3
    have hp := (L.leafRow _ hz).padding (by omega) l (by omega) hl
    have hd : (leafWords C j θ).getD (34 * 3 + l) 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [leafWords_length]; omega)]
      rfl
    rw [hp, hd]
    rcases (show l = 18 ∨ l = 33 ∨ (l ≠ 18 ∧ l ≠ 33) by omega) with h | h | ⟨h18, h33⟩
    · subst h; rfl
    · subst h; rfl
    · rw [ite_eq_right h18, ite_eq_right h33, ite_eq_right (show 34 * 3 + l ≠ 120 by omega),
        ite_eq_right (show 34 * 3 + l ≠ 135 by omega)]
      rfl

/-- Row `b`'s state and middle are the sponge after blocks `2b` and `2b + 1`. -/
theorem leaf_sponge {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {ws : List UInt64} {g : Nat} (hg : g < 32)
    (hmsg : ∀ b < 4, ∀ l < 34, C 1 (4 * g + b) l = word ((Hash.padWords ws).getD (34 * b + l) 0)) :
    ∀ b < 4, (∀ l < 25, C 1 (4 * g + b) (34 + l) = word (lane (Hash.spongeState ws (2 * b)) l)) ∧
      ∀ l < 25, C 1 (4 * g + b) (59 + l) = word (lane (Hash.spongeState ws (2 * b + 1)) l) := by
  have mid : ∀ b < 4,
      (∀ l < 25, C 1 (4 * g + b) (34 + l) = word (lane (Hash.spongeState ws (2 * b)) l)) →
      ∀ l < 25, C 1 (4 * g + b) (59 + l) = word (lane (Hash.spongeState ws (2 * b + 1)) l) := by
    intro b hb hs
    refine kcall_absorb (blk := fun l ↦ (Hash.padWords ws).getD (17 * (2 * b) + l) 0) ?_
      (L.leafA _ (by omega))
    intro l hl
    unfold leafInA
    split_ifs with h
    · rw [hs l hl, hmsg b hb l (by omega), ← word_xor, show 17 * (2 * b) + l = 34 * b + l by ring]
    · exact hs l hl
  intro b hb
  induction b with
  | zero =>
    have hs : ∀ l < 25, C 1 (4 * g + 0) (34 + l) = word (lane (Hash.spongeState ws (2 * 0)) l) := by
      intro l hl
      rw [(L.leafRow _ (by omega)).first_state (by omega) l hl, lane_eq_getElem _ hl]
      simp [Hash.spongeState, ← word_zero]
    exact ⟨hs, mid 0 hb hs⟩
  | succ b ih =>
    have hs : ∀ l < 25,
        C 1 (4 * g + (b + 1)) (34 + l) = word (lane (Hash.spongeState ws (2 * (b + 1))) l) := by
      have hB := L.leafB (4 * g + (b + 1)) (by omega) (by omega)
      rw [show 4 * g + (b + 1) - 1 = 4 * g + b by omega] at hB
      rw [show 2 * (b + 1) = 2 * b + 1 + 1 by ring]
      refine kcall_absorb (blk := fun l ↦ (Hash.padWords ws).getD (17 * (2 * b + 1) + l) 0) ?_ hB
      intro l hl
      unfold leafInB
      split_ifs with h
      · rw [(ih (by omega)).2 l hl, hmsg b (by omega) (17 + l) (by omega), ← word_xor,
          show 17 * (2 * b + 1) + l = 34 * b + (17 + l) by ring]
      · exact (ih (by omega)).2 l hl
    exact ⟨hs, mid (b + 1) hb hs⟩

/-- **The leaf of layer `g = 2j + θ`**: the path's first node is the leaf hash of the chain ends. -/
theorem leaf_layer {C : Nat → Nat → Nat → K} {pi : LeanVM.Protocol.Digest256} (L : Links C pi)
    {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    pathNodeAt C (2 * j + θ) 0 = Hash.h16 ([(sigPP C j).1, (sigPP C j).2,
      (sigKey C j θ).toUInt64 ^^^ address 2 0 (layerHi θ) 0, 0] ++
      (List.ofFn fun i : Fin 58 ↦
        [(layerValues C (2 * j + θ) i 3).1, (layerValues C (2 * j + θ) i 3).2]).flatten) := by
  have hg : 2 * j + θ < 32 := by omega
  have hmid := (leaf_sponge L hg (leaf_msg L hj hθ) 3 (by omega)).2
  have hP : ∀ l < 2, C 3 (16 * (2 * j + θ)) (2 + l) =
      word (lane (Hash.spongeState (leafWords C j θ) 8) l) := by
    refine kcall_absorb
      (blk := fun l ↦ (Hash.padWords (leafWords C j θ)).getD (17 * 7 + l) 0) ?_ (L.pathLeaf _ hg)
    intro l hl
    unfold leafInB
    split_ifs with h
    · rw [hmid l hl, leaf_msg L hj hθ 3 (by omega) (17 + l) (by omega), ← word_xor,
        show 34 * 3 + (17 + l) = 17 * 7 + l by omega]
    · exact hmid l hl
  show _ = Hash.h16 (leafWords C j θ)
  rw [Hash.h16, leafWords_length, pathNodeAt, ite_eq_left (show 0 < 16 by omega), Nat.add_zero]
  simp only [Nat.reduceDiv, Nat.reduceAdd]
  rw [hP 0 (by omega), hP 1 (by omega), unw_word, unw_word]

end LeanCircuitFormal.Xmss

end
