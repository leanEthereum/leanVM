/-
  LeanVM.Guest.B1.Sig.SphincsGlueRange

  What the prologue's `inK` assertions and `range_row`s give about the stream's edge words, which
  FORS's key and the layers' calls read.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The edge words

`edges[0..8]` are words of `K` (`spInK`). Three `range_row`s read `y edges[3]`, `y edges[5]` and
`y edges[7]` where a cell's high limb must be below `2^16`, so these words are below `2^16` too
(`spg_edges_lw16`: the layers' last cells `last_lo + y (last_w + x^16)`), and a fourth reads `x^16
edges[1]` where the low `16` bits of a cell must be zero, which holds for a word of `K` exactly when
it is below `2^48` (`spg_lt48`): the key's last cell `edges[0] + y (edges[1] + x^48)` (`SpEdges`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## A word of `K` whose product with `x^16` has zero low bits -/

theorem spg_mask_aux : ∀ a < 256, ∀ b < 256,
    ((a + 256 * b) ^^^ (a + 256 * b) * 2 ^^^ (a + 256 * b) * 8 ^^^ (a + 256 * b) * 16) % 2 ^ 16 = 0 →
      a + 256 * b = 0 := by
  decide +kernel

theorem spg_mask {c : ℕ} (hc : c < 2 ^ 16) (h : (c ^^^ c * 2 ^^^ c * 8 ^^^ c * 16) % 2 ^ 16 = 0) : c = 0 := by
  have := spg_mask_aux (c % 256) (Nat.mod_lt _ (by norm_num)) (c / 256) (by omega)
  rw [show c % 256 + 256 * (c / 256) = c by omega] at this
  exact this h

theorem spg_x27 : K.ofBits (2 ^ 16) * K.ofBits (2 ^ 48) = K.ofBits 27 := by decide +kernel

/-- **`x^16` times a word whose bits `48` to `63` are `c`**: the word below `2^48`, shifted, plus
`c` times `x^4 + x^3 + x + 1`, the reduction of `x^64`. -/
theorem spg_x16_mul {a c : ℕ} (ha : a < 2 ^ 48) (hc : c < 2 ^ 16) :
    K.ofBits (2 ^ 16) * K.ofBits (2 ^ 48 * c ^^^ a) =
      K.ofBits (2 ^ 16 * a ^^^ (c ^^^ c * 2 ^^^ c * 8 ^^^ c * 16)) := by
  have h27 : K.ofBits 27 = K.ofBits (2 ^ 0) + K.ofBits (2 ^ 1) + K.ofBits (2 ^ 3) + K.ofBits (2 ^ 4) := by
    rw [← K.ofBits_xor, ← K.ofBits_xor, ← K.ofBits_xor]
    congr 1
  have m : ∀ s, s ≤ 4 → K.ofBits (2 ^ s) * K.ofBits c = K.ofBits (2 ^ s * c) := fun s hs =>
    ofBits_two_pow_mul (by
      have : 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs
      calc 2 ^ s * c ≤ 2 ^ 4 * 2 ^ 16 := Nat.mul_le_mul this hc.le
        _ < 2 ^ 64 := by norm_num)
  rw [K.ofBits_xor, K.ofBits_xor, K.ofBits_xor, K.ofBits_xor, K.ofBits_xor, mul_add,
    ← ofBits_two_pow_mul (s := 48) (v := c) (by omega), ← mul_assoc, spg_x27, h27,
    ofBits_two_pow_mul (s := 16) (v := a) (by omega), add_mul, add_mul, add_mul, m 0 (by norm_num),
    m 1 (by norm_num), m 3 (by norm_num), m 4 (by norm_num)]
  simp only [pow_zero, one_mul, add_assoc]
  norm_num [mul_comm]
  ring

/-- **A word of `K` below `2^64` whose product with `x^16` has its low `16` bits zero is below
`2^48`.** -/
theorem spg_lt48 {n : ℕ} (hn : n < 2 ^ 64) (h : ((word (2 ^ 16) 0 * word n 0).limb 0).lane &&& 0xFFFF = 0) :
    n < 2 ^ 48 := by
  by_contra hge
  replace hge := Nat.not_lt.mp hge
  have hc : n / 2 ^ 48 < 2 ^ 16 := by omega
  have hn' : n = 2 ^ 48 * (n / 2 ^ 48) ^^^ n % 2 ^ 48 := by
    rw [two_pow_mul_xor (Nat.mod_lt _ (by norm_num))]
    omega
  have e : (word (2 ^ 16) 0 * word n 0).limb 0 =
      K.ofBits (2 ^ 16 * (n % 2 ^ 48) ^^^ ((n / 2 ^ 48) ^^^ (n / 2 ^ 48) * 2 ^^^ (n / 2 ^ 48) * 8 ^^^
        (n / 2 ^ 48) * 16)) := by
    rw [show word (2 ^ 16) 0 * word n 0 = ofK (K.ofBits (2 ^ 16) * K.ofBits n) from (ofK_mul _ _).symm]
    conv_lhs => rw [hn']
    rw [spg_x16_mul (Nat.mod_lt _ (by norm_num)) hc]
    simp
  rw [e] at h
  have h1 := congrArg UInt64.toNat h
  rw [UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod] at h1
  simp only [UInt64.toNat_zero] at h1
  have h2 : (K.ofBits (2 ^ 16 * (n % 2 ^ 48) ^^^ ((n / 2 ^ 48) ^^^ (n / 2 ^ 48) * 2 ^^^ (n / 2 ^ 48) * 8 ^^^
      (n / 2 ^ 48) * 16))).lane.toNat =
      (2 ^ 16 * (n % 2 ^ 48) ^^^ ((n / 2 ^ 48) ^^^ (n / 2 ^ 48) * 2 ^^^ (n / 2 ^ 48) * 8 ^^^
        (n / 2 ^ 48) * 16)) % 2 ^ 64 := kToNat_ofBits _
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64), Nat.xor_mod_two_pow] at h1
  simp only [Nat.mul_mod_right, Nat.zero_xor] at h1
  have := spg_mask hc h1
  omega

/-! ## The prologue's rows -/

/-- `y` times a word of `K` has that word as its high limb. -/
theorem spg_y_limb {e : E} (h : IsInK e) : (y * e).limb 1 = e.limb 0 := by
  rw [word_wnum h]
  show (yW * word (wnum e) 0).limb 1 = (word (wnum e) 0).limb 0
  rw [spy_mul]
  rfl

/-- **A `range_row`'s bounds**: its cell `2`'s high limb is below `2^16` and cell `5`'s low limb has
zero low `16` bits. -/
theorem spg_rangeRow {r : ℕ} {ua ub u16 u48 : Tm SphName} {t s : E} (h16 : u16.eval ρ = y * t)
    (h48 : u48.eval ρ = word (2 ^ 16) 0 * s) (h : (spRangeRow r ua ub u16 u48).Sat rd ρ) :
    ((y * t).limb 1).lane >>> 16 = 0 ∧ ((word (2 ^ 16) 0 * s).limb 0).lane &&& 0xFFFF = 0 := by
  have := rangeRow_facts (ua := ua.eval ρ) (ub := ub.eval ρ) (u16 := t) (u48 := s) (by
    convert h.2.2 using 3
    simp [valWords, zeroRun, Tm.eval, h16, h48, word_zero])
  exact ⟨this.2.2.1, this.2.2.2.1⟩

/-- **The rows' bounds on the edges**: `edges[3]`, `edges[5]` and `edges[7]` are below `2^16` in
their low limb, and `edges[1]` is below `2^48`. -/
theorem spg_rows (h : Cmd.SatList rd ρ spRangeRows) (hK : ∀ k, 1 ≤ k → k ≤ 7 → IsInK (ρ (.edge k))) :
    (((ρ (.edge 3)).limb 0).lane >>> 16 = 0 ∧ ((ρ (.edge 5)).limb 0).lane >>> 16 = 0 ∧
      ((ρ (.edge 7)).limb 0).lane >>> 16 = 0) ∧ wnum (ρ (.edge 1)) < 2 ^ 48 := by
  simp only [spRangeRows, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨r0, r1, r2, -⟩ := h
  have e0 : ∀ (e : Tm SphName), (Tm.mul yTm e).eval ρ = y * e.eval ρ := fun e => by simp [Tm.eval, yW_eq]
  have z16 : (kn 0 : Tm SphName).eval ρ = word (2 ^ 16) 0 * 0 := by simp [Tm.eval, word_zero]
  obtain ⟨a0, b0⟩ := spg_rangeRow (e0 _) (s := ρ (.edge 1)) (by simp [Tm.eval, mul_comm]) r0
  obtain ⟨a1, -⟩ := spg_rangeRow (e0 _) z16 r1
  obtain ⟨a2, -⟩ := spg_rangeRow (e0 _) z16 r2
  simp only [Tm.eval] at a0 a1 a2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rwa [spg_y_limb (hK 3 (by norm_num) (by norm_num))] at a0
  · rwa [spg_y_limb (hK 5 (by norm_num) (by norm_num))] at a1
  · rwa [spg_y_limb (hK 7 (by norm_num) (by norm_num))] at a2
  · refine spg_lt48 (wnum_lt _) ?_
    rw [← word_wnum (hK 1 le_rfl (by norm_num))]
    exact b0

/-- **The edges are words of `K`.** -/
theorem spg_edges_inK (h : Cmd.SatList rd ρ spInK) : IsInK (ρ (.edge 0)) ∧ ∀ k, 1 ≤ k → k ≤ 7 → IsInK (ρ (.edge k)) := by
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨⟨-, -, -, j0⟩, h3⟩, h7⟩ := h
  refine ⟨j0, fun k hk1 hk7 => ?_⟩
  by_cases hk : k = 7
  · subst hk
    exact h7.1
  · obtain ⟨a, b⟩ := h3 ((k - 1) / 2) (Nat.zero_le _) (by omega)
    rcases (by omega : k = 2 * ((k - 1) / 2) + 1 ∨ k = 2 * ((k - 1) / 2) + 2) with e | e
    · rw [e]; exact a
    · rw [e]; exact b

/-- **The edges' facts from the check's commands**: the stream's last cell's edges, the layers'
`last_w` below `2^16`, all in `K`. -/
theorem spg_edges (hs : Cmd.SatList rd ρ sphincsRef) :
    SpEdges ρ ∧ (∀ k, 1 ≤ k → k ≤ 7 → IsInK (ρ (.edge k))) ∧
      (((ρ (.edge 3)).limb 0).lane >>> 16 = 0 ∧ ((ρ (.edge 5)).limb 0).lane >>> 16 = 0 ∧
        ((ρ (.edge 7)).limb 0).lane >>> 16 = 0) := by
  obtain ⟨hin, hrr, -, -⟩ := sp_prologue hs
  obtain ⟨h0, hK⟩ := spg_edges_inK hin
  obtain ⟨hlw, h48⟩ := spg_rows hrr hK
  refine ⟨⟨wnum (ρ (.edge 0)), wnum (ρ (.edge 1)), wnum_lt _, h48, word_wnum h0,
    word_wnum (hK 1 le_rfl (by norm_num))⟩, hK, hlw⟩

end
end LeanVM.Guest.B1.Sig
