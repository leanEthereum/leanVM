module

public import Bridge.Elf.X64.Spec.Got
public import Elf.X64.Sym.Run
public import ProverAsm.Runtime.Bytes

/-!
# The runtime's GOT slots, as a call through them reads them

`RtPre` states the runtime's GOT slots: each holds its function's address, does not wrap and is not
the runtime's (`GotSlots`), and none is on the call's stack (`GotOffStack`). The cut framework reads
a call's slots as the loader's `GotAt`: `RtPre.gotAt` gives it for some of the runtime's symbols,
apart from the stack and from areas that hold no byte of a slot (`GotApart`).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- Byte `i` of a little-endian number below `256 ^ n` of digits `b`. -/
theorem digits_div {b : Nat → Nat} (hb : ∀ j, b j < 256) :
    ∀ n, ((List.range n).map fun j ↦ b j * 256 ^ j).sum < 256 ^ n ∧
      ∀ i < n, ((List.range n).map fun j ↦ b j * 256 ^ j).sum / 256 ^ i % 256 = b i
  | 0 => by simp
  | n + 1 => by
    obtain ⟨hlt, hdig⟩ := digits_div hb n
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    generalize ((List.range n).map fun j ↦ b j * 256 ^ j).sum = s at hlt hdig
    have hbn := hb n
    have hP : 0 < 256 ^ n := Nat.pow_pos (by decide)
    have hm : b n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by rw [Nat.pow_succ]; omega, fun i hi ↦ ?_⟩
    rcases Nat.lt_or_ge i n with hin | hin
    · have hsplit : 256 ^ n = 256 ^ i * (256 * 256 ^ (n - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm (b n), Nat.mul_assoc, Nat.add_mul_div_left _ _
        (Nat.pow_pos (by decide)), Nat.mul_left_comm, Nat.add_mul_mod_self_left]
      exact hdig i hin
    · obtain rfl : i = n := by omega
      rw [Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt hbn]

/-- **A word's bytes**: byte `i` of a word `v` in memory is `v`'s digit `i` in base `256`. -/
theorem WordAt.get? {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  have hdig := (digits_div (b := fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat)
    (fun j ↦ UInt8.toNat_lt _) n).2 i hi
  have hw : wordOf d a n = v := h.2
  unfold wordOf at hw
  rw [hw, hx] at hdig
  simp only [Option.getD_some] at hdig
  rw [hx, ← UInt8.ofNat_mod_size (x := v / 256 ^ i), show 2 ^ 8 = 256 from rfl, hdig,
    UInt8.ofNat_toNat]

/-- The `n` bytes from `a`, which do not wrap, are apart from a GOT slot none of whose bytes they
hold. -/
theorem apart_of_not_inRange {s a : BitVec 64} {n : Nat} (hs : NoWrap s 8) (ha : NoWrap a n)
    (hn : 0 < n) (h : ∀ i < 8, ¬InRange a n (s + BitVec.ofNat 64 i)) : Apart s 8 a n := by
  unfold NoWrap at hs ha
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hsa : s.toNat ≤ a.toNat
  · have h0 := h (a.toNat - s.toNat) (by omega)
    rw [Sym.inRange_iff ha, Sym.toNat_add_ofNat _ _ (by omega)] at h0
    omega
  · have h0 := h 0 (by omega)
    rw [Sym.inRange_iff ha, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    omega

/-- **The runtime's GOT slots, as the loader's**: from `RtPre`, the slots of `syms` (of
`runtimeSyms`) hold their functions, do not wrap, are pairwise apart, apart from the stack and from
`areas` (which do not wrap, are not empty and hold no byte of a slot), and are not the runtime's. -/
theorem RtPre.gotAt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) {syms : List Label} (hs : syms.Sublist runtimeSyms)
    {areas : List (BitVec 64 × Nat)} (ha : ∀ x ∈ areas, NoWrap x.1 x.2 ∧ 0 < x.2 ∧ GotApart x.1 x.2) :
    GotAt m S areas syms ∧ ∀ l ∈ syms, ∀ i < 8, ¬σ.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, ⟨hslot, -, hpw⟩, hoff⟩ := h
  have hstk : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    have hx := (rspOf m).isLt
    unfold NoWrap
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : S < 2 ^ 64)]
    omega
  refine ⟨⟨fun l hl ↦ ?_, hpw.sublist hs⟩, fun l hl ↦ (hslot l (hs.subset hl)).2.2⟩
  have hl' := hs.subset hl
  obtain ⟨hw, hnw, -⟩ := hslot l hl'
  refine ⟨fun i hi ↦ ?_, hnw, apart_of_not_inRange hnw hstk (by omega) (hoff l hl'), fun x hx ↦
    apart_of_not_inRange hnw (ha x hx).1 (ha x hx).2.1 fun i hi ↦ (ha x hx).2.2 l hl' i hi⟩
  simp only [Int.toBytes_length] at hi
  have hv := Sym.toBytes_setWidth (Kraken.Labels.label! l).toBitVec 8 i hi
  simp only [BitVec.setWidth_eq] at hv
  rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi), Option.some.injEq] at hv
  rw [hw.get? hi, hv, Sym.byteOf, Nat.pow_mul]

end

end ProverAsm.Runtime
