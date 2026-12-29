module

public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract

/-!
# `stack_offsets`' constant pools are apart, from their words and their alignment

`PoolsAt` asks that the five pools (`poolWords`) be pairwise apart. No fact of the linked image says so: the
linker may place two constants over each other where their bytes agree. Here their bytes do not agree:

- the words are below `256`, so all but the low byte of each is `0`, and a word that starts inside another
  would have a low byte equal to the other's or `0` (`word_not_inside`);
- one overlap is left, a step's zero bytes over the lanes' first word (`0`): the step would start less than
  `8` bytes before `.LCPI1167_0`, which its alignment to `8` excludes.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

public section

/-- A nonzero word below `256` does not start inside another word below `256`. -/
theorem word_not_inside {d : DataMem} {a b : BitVec 64} {v w : Nat} (ha : UsizeAt d a v) (hb : UsizeAt d b w)
    (hv : v < 256) (hw : w < 256) (hw0 : 0 < w) (hne : v ≠ w) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat < a.toNat + 8) : False := by
  have e : b + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (b.toNat - a.toNat) := by
    refine BitVec.eq_of_toNat_eq ?_
    have := b.isLt
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h := ProverAsm.Bus.X64.bytes_of_usizeAt hb 0 (by decide)
  rw [e, ProverAsm.Bus.X64.bytes_of_usizeAt ha _ (by omega), ProverAsm.Bus.X64.byteOf_ofNat ha.1,
    ProverAsm.Bus.X64.byteOf_ofNat hb.1, Option.some.injEq] at h
  have h := congrArg UInt8.toNat h
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (a := w) hw] at h
  rcases Nat.eq_zero_or_pos (b.toNat - a.toNat) with h0 | h0
  · rw [h0, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv] at h
    exact hne h
  · have hp : 256 ^ 1 ≤ 256 ^ (b.toNat - a.toNat) := Nat.pow_le_pow_right (by decide) h0
    rw [Nat.div_eq_of_lt (by omega)] at h
    omega

/-- Two different nonzero words below `256` are apart. -/
theorem words_apart {d : DataMem} {a b : BitVec 64} {v w : Nat} (ha : UsizeAt d a v) (hb : UsizeAt d b w)
    (hv : v < 256) (hw : w < 256) (hv0 : 0 < v) (hw0 : 0 < w) (hne : v ≠ w) : Apart a 8 b 8 := by
  unfold Apart
  rcases Nat.lt_or_ge b.toNat (a.toNat + 8) with h | h
  · rcases Nat.lt_or_ge a.toNat (b.toNat + 8) with h' | h'
    · rcases Nat.le_total a.toNat b.toNat with hab | hab
      · exact (word_not_inside ha hb hv hw hw0 hne hab h).elim
      · exact (word_not_inside hb ha hw hv hv0 (Ne.symm hne) hab h').elim
    · exact .inr h'
  · exact .inl h

/-- The lanes `0, 1, 2, 3` at `p`, aligned to `32`, are apart from a word from `4` to `255` aligned to `8`. -/
theorem lanes_apart {d : DataMem} {p b : BitVec 64} {w : Nat} (hp : UsizesAt d p [0, 1, 2, 3])
    (hb : UsizeAt d b w) (hw : w < 256) (h4 : 4 ≤ w) (hp32 : p.toNat % 32 = 0) (hb8 : b.toNat % 8 = 0) :
    Apart p (8 * 4) b (8 * 1) := by
  unfold Apart
  have hnw : p.toNat + 32 ≤ 2 ^ 64 := hp.1
  rcases Nat.lt_or_ge b.toNat (p.toNat + 32) with h | h
  · rcases Nat.lt_or_ge b.toNat p.toNat with h' | h'
    · exact .inr (by omega)
    · have key : ∀ t (ht : t < 4), b.toNat < p.toNat + 8 * t + 8 → p.toNat + 8 * t ≤ b.toNat → False :=
        fun t ht h1 h2 => by
          have hu := hp.2 t ht
          have he : (off p (8 * t)).toNat = p.toNat + 8 * t := by
            show (p + BitVec.ofNat 64 (8 * t)).toNat = _
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          have hv : ([0, 1, 2, 3] : List Nat)[t]'ht < 4 := by
            have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> simp
          exact word_not_inside hu hb (by omega) hw (by omega) (by omega) (by omega) (by omega)
      exact (key ((b.toNat - p.toNat) / 8) (by omega) (by omega) (by omega)).elim
  · exact .inl (by omega)

/-- **The pools pairwise apart**, as `PoolsAt` asks: from their words, the alignment of the lanes to `32`
(`PoolsAt`'s own) and that of the four steps to `8`. -/
theorem pools_pairwise_apart [Kraken.Labels] {d : DataMem}
    (h : ∀ p ∈ poolWords, UsizesAt d (labelAddr p.1) p.2) (h0 : (labelAddr ".LCPI1167_0").toNat % 32 = 0)
    (h8 : ∀ p ∈ poolWords, (labelAddr p.1).toNat % 8 = 0) :
    poolWords.Pairwise fun p q ↦ Apart (labelAddr p.1) (8 * p.2.length) (labelAddr q.1) (8 * q.2.length) := by
  have one : ∀ {l : Label} {w : Nat}, UsizesAt d (labelAddr l) [w] → UsizeAt d (labelAddr l) w := fun h => by
    have := h.2 0 Nat.zero_lt_one
    rwa [show off (labelAddr _) (8 * 0) = labelAddr _ from BitVec.add_zero _] at this
  simp only [poolWords, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h h8
  obtain ⟨p0, p1, p2, p3, p4⟩ := h
  obtain ⟨-, a1, a2, a3, a4⟩ := h8
  have q1 := one p1
  have q2 := one p2
  have q3 := one p3
  have q4 := one p4
  unfold poolWords
  refine .cons (fun q hq => ?_) (.cons (fun q hq => ?_) (.cons (fun q hq => ?_) (.cons (fun q hq => ?_)
    (.cons (fun q hq => ?_) .nil))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact lanes_apart p0 q1 (by decide) (by decide) h0 a1
    · exact lanes_apart p0 q2 (by decide) (by decide) h0 a2
    · exact lanes_apart p0 q3 (by decide) (by decide) h0 a3
    · exact lanes_apart p0 q4 (by decide) (by decide) h0 a4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact words_apart q1 q2 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact words_apart q1 q3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact words_apart q1 q4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact words_apart q2 q3 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact words_apart q2 q4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact words_apart q3 q4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · cases hq

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
