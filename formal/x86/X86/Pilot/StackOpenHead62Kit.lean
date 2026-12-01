module

public import X86.Pilot.StackOpenHead47Kit2

/-!
# `stack_open::open`'s head, cut 62: the ring's assertions as numbers

The instructions on `q_keccak_vars` below 64 (`and $63`, `bzhi`, `shlx`) by one decision over the 64 values
(`and63`, `low8`, `shl1`); `qkeccak_vars` and the ring's words from memory (`qv_pos`, `qv_zero`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs

@[expose] public section

theorem small_eq {x : BitVec 64} (h : x.toNat < 64) : ∃ n : Fin 64, x = BitVec.ofNat 64 n.val :=
  ⟨⟨x.toNat, h⟩, BitVec.eq_of_toNat_eq (by simp)⟩

theorem and63_all : ∀ n : Fin 64, BinOp.apply .and .W32 (BitVec.ofNat 64 n.val) 63#64 = BitVec.ofNat 64 n.val := by
  decide +kernel

theorem low8_all : ∀ n : Fin 64, (low .W8 (BitVec.ofNat 64 n.val)).toNat = n.val := by
  decide +kernel

theorem shl1_all : ∀ n : Fin 64, BinOp.apply .shl .W64 1#64 (BitVec.ofNat 64 n.val) = BitVec.ofNat 64 (2 ^ n.val) := by
  decide +kernel

/-- `and $63` on a value below 64. -/
theorem and63 {x : BitVec 64} (h : x.toNat < 64) : BinOp.apply .and .W32 x 63#64 = x := by
  obtain ⟨n, rfl⟩ := small_eq h; exact and63_all n

/-- `bzhi` by a value below 64. -/
theorem bzhi_small (x : BitVec 64) {y : BitVec 64} (h : y.toNat < 64) :
    (BinOp.apply .bzhi .W64 x y).toNat = x.toNat % 2 ^ y.toNat := by
  obtain ⟨n, rfl⟩ := small_eq h
  rw [bzhi_toNat _ _ (by rw [low8_all]; exact n.isLt), low8_all, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans n.isLt (by decide))]

/-- `shlx` of one by a value below 64. -/
theorem shl1 {y : BitVec 64} (h : y.toNat < 64) : BinOp.apply .shl .W64 1#64 y = BitVec.ofNat 64 (2 ^ y.toNat) := by
  obtain ⟨n, rfl⟩ := small_eq h
  rw [shl1_all, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans n.isLt (by decide))]

/-- A sum below `2^64` as numbers. -/
theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x y).toNat = x.toNat + y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem vecE_length (d : DataMem) (v : BitVec 64) : (vecE d v).length = lenAt d v := by
  simp [vecE, esAt]

omit [XHostV] [AllocModel] in
/-- `qkeccak_vars` with points: the first point's length. -/
theorem qv_pos {m : MachineData} (h : 0 < nPts m) : (ringOf m).qVars = lenAt m.dmem (ptsP m) := by
  unfold RingOpen.qVars ringOf
  obtain ⟨k, hk⟩ : ∃ k, nPts m = k + 1 := ⟨nPts m - 1, by omega⟩
  simp only [nPts] at hk
  rw [hk, List.range_succ_eq_map]
  simp only [List.map_cons, List.head?_cons, Option.map_some, Option.getD_some, vecE_length, Nat.mul_zero]
  simp only [at', ptsP, BitVec.add_zero]

omit [XHostV] [AllocModel] in
/-- `qkeccak_vars` without points: zero. -/
theorem qv_zero {m : MachineData} (h : nPts m = 0) : (ringOf m).qVars = 0 := by
  unfold RingOpen.qVars ringOf
  simp only [nPts] at h
  rw [h]
  rfl

omit [XHostV] [AllocModel] in
/-- A byte of a range is in no range apart from it. -/
theorem notIn_of_apart {a b q : BitVec 64} {n k : Nat} (hA : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : InRange a n q) : ¬InRange b k q := by
  have := not_inRange_of_apart hA ha hb (i := (q - a).toNat) h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- Region 0 is apart from a range outside the stack. -/
theorem apart_G {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ q, InRange a n q → ¬InRange (Stack K m).1 (Stack K m).2 q) : Apart (G m) 5456 a n := by
  obtain ⟨hB, hG, -, -, h0, h8⟩ := geo hpre
  exact apart_nb (by decide) hn fun q h1 h2 =>
    h q h2 (stack_in hpre (b := G m) (n := 5456) (by omega) (by omega) h1)

omit [XHostV] in
/-- A range of the entry's data memory is apart from a fresh block's. -/
theorem apart_blk {m : MachineData} {d : DataMem} {p a b : BitVec 64} {c n k : Nat} (hb : WdcModel.Blk m d p c)
    (hn : 0 < n) (hk : 0 < k) (hs : ∀ q, InRange a n q → InRange p (c * 8) q) (hm : Mapped m.dmem b k) :
    Apart a n b k := apart_nb hn hk fun q h1 h2 => by
  have h3 := hm (q - b).toNat h2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, blk_none hb (hs q h1)] at h3
  exact absurd h3 (by decide)

end

end

end X86.Pilot.StackOpenHead
