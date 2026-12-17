module

public import LeanVM.Protocol.Keccak.Candidate
import LeanVM.Guest.Value.Tower

/-!
# Output weights within one byte

The public output windows in `Spec.Verifier.Layout` contribute to the array in
`keccakOutputWeights` by addition. Shifting the bit index within a single byte
preserves membership in every window and multiplies each contribution by the
same power of the base field generator. This includes overlapping windows.
-/

@[expose] public section

namespace LeanVM.Privacy.Coordinates

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Guest.Value (gen_pow_eq_eOfNat)

private theorem window_alignment : ∀ i < keccakOutputWords, ∀ win ∈ outputWordWindows i,
    win.fromBit % 8 = 0 ∧ win.len % 8 = 0 := by
  decide +kernel

private theorem shift_scale {p d : ℕ} (h : p + d < 64) :
    eOfNat (2 ^ (p + d)) = eOfNat (2 ^ d) * eOfNat (2 ^ p) := by
  rw [← gen_pow_eq_eOfNat h, ← gen_pow_eq_eOfNat (a := d) (by omega),
    ← gen_pow_eq_eOfNat (a := p) (by omega), pow_add, mul_comm]

/-- One contiguous run of additions, as read at a single position. -/
private theorem run_weight (base len : ℕ) (v : ℕ → E) (acc : Array E)
    {i : ℕ} (hi : i < acc.size) :
    let out := (List.range len).foldl (fun a z ↦ a.modify (base + z) (· + v z)) acc
    out.size = acc.size ∧ out.getD i 0 =
      acc.getD i 0 + if base ≤ i ∧ i < base + len then v (i - base) else 0 := by
  induction len with
  | zero => simp
  | succ len ih =>
    obtain ⟨hsize, hget⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_modify]
    refine ⟨hsize, ?_⟩
    rw [getD_modify_add _ _ (by rwa [hsize]), hget]
    by_cases he : base + len = i
    · rw [ite_eq_left he, ite_eq_right (by omega), ite_eq_left (by omega),
        show i - base = len by omega, add_zero]
    · rw [ite_eq_right he, add_zero]
      split_ifs <;> first | rfl | omega

private def ByteWeights (a : Array E) : Prop :=
  a.size = 1600 ∧ ∀ i d, i + d < 1600 → i % 8 + d < 8 →
    a.getD (i + d) 0 = eOfNat (2 ^ d) * a.getD i 0

private theorem add_window {a : Array E} (ha : ByteWeights a)
    {w : Window} (halign : w.fromBit % 8 = 0 ∧ w.len % 8 = 0) (hfit : WinFits w)
    (c : E) : ByteWeights ((List.range w.len).foldl (fun acc z ↦
      acc.modify (64 * w.slot + w.fromBit + z) (· + c * eOfNat (2 ^ (w.toBit + z)))) a) := by
  let base := 64 * w.slot + w.fromBit
  let v := fun z ↦ c * eOfNat (2 ^ (w.toBit + z))
  have hbase : base % 8 = 0 := by unfold base; omega
  have htop := hfit.2.2.2
  obtain ⟨hs, hshift⟩ := ha
  have hget (i : ℕ) (hi : i < 1600) := run_weight base w.len v a (i := i) (by rwa [hs])
  refine ⟨(hget 0 (by decide)).1.trans hs, fun i d hi hd ↦ ?_⟩
  rw [(hget (i + d) hi).2, (hget i (by omega)).2, hshift i d hi hd, mul_add]
  by_cases hm : base ≤ i ∧ i < base + w.len
  · have hm' : base ≤ i + d ∧ i + d < base + w.len := by omega
    rw [ite_eq_left hm', ite_eq_left hm]
    have h : w.toBit + (i + d - base) = w.toBit + (i - base) + d := by omega
    unfold v
    rw [h, shift_scale (by omega), mul_left_comm c]
  · have hm' : ¬ (base ≤ i + d ∧ i + d < base + w.len) := by omega
    rw [ite_eq_right hm', ite_eq_right hm, mul_zero]

private theorem output_bytes (words : List E) :
    ByteWeights (keccakOutputWeights words).toArray := by
  rw [keccakOutputWeights_eq, Array.toArray_toList]
  refine List.foldlRecOn (motive := ByteWeights) _ _ ?_ fun a ha i hi ↦ ?_
  · refine ⟨by rw [Array.size_replicate]; rfl, fun i d h _ ↦ ?_⟩
    simp [Array.getD_eq_getD_getElem?, show keccakBits = 1600 from rfl,
      show i < 1600 by omega, h]
  · have hi' := List.mem_range.mp hi
    refine List.foldlRecOn (motive := ByteWeights) _ _ ha fun b hb w hw ↦ ?_
    exact add_window hb (window_alignment i hi' w hw) (outputWindows_fit i hi' w hw).1 _

/-- The first label's output weights at any two positions in the same byte.
The multiplier is the bit pattern `2^d` embedded into the extension field. -/
theorem output_weight_shift (words : List E) {i d : ℕ} (hi : i + d < 1600)
    (hd : i % 8 + d < 8) :
    (keccakOutputWeights words).toArray.getD (i + d) 0 =
      eOfNat (2 ^ d) * (keccakOutputWeights words).toArray.getD i 0 :=
  (output_bytes words).2 i d hi hd

end LeanVM.Privacy.Coordinates

end
