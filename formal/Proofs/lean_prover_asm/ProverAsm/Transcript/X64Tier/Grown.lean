module

public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import NativeRustcX64.Hasher.Bytes

/-!
# A `Vec<u8>` grown by `do_reserve_and_handle`

`ReserveSpecFor`'s postcondition (`RawVec.GrownPost`) on a `Vec<u8>`, as the tier's proofs carry a
`Vec<u8>`: the live blocks after the call (`liveSwap_of_grown`, the old block taken off the list
by `List.erase`, which takes off its one occurrence among pairwise apart blocks,
`mem_erase_iff_of_apart`), and the `Vec<u8>` holding the same bytes in the new block
(`bytesVecAt_of_grown`).
-/

namespace ProverAsm.Transcript.X64Tier

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

theorem pairwise_mem {α : Type} {R : α → α → Prop} {l : List α} (hl : l.Pairwise R) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => cases hx
  | cons z t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hx with hx1 | hx1 <;> rcases List.mem_cons.mp hy with hy1 | hy1
    · exact absurd (hx1.trans hy1.symm) hne
    · subst hx1; exact .inl (hl.1 y hy1)
    · subst hy1; exact .inr (hl.1 x hx1)
    · exact ih hl.2 hx1 hy1

theorem apart_self {a : BitVec 64} {n : Nat} (h : Apart a n a n) : n = 0 := by
  unfold Apart at h
  omega

/-- A block of positive size occurs once in a list of pairwise apart blocks. -/
theorem not_mem_erase_self {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {x : Region} (hx : 0 < x.2) : x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons y t ih =>
    rw [List.pairwise_cons] at hl
    by_cases hxy : y = x
    · subst hxy
      rw [List.erase_cons_head]
      intro hm
      have := apart_self (hl.1 y hm)
      omega
    · rw [List.erase_cons_tail (by simpa using hxy)]
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact hxy h.symm
      · exact ih hl.2 h

theorem mem_erase_iff_of_apart {l : List Region}
    (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {x b : Region} (hx : 0 < x.2) :
    b ∈ l.erase x ↔ b ∈ l ∧ b ≠ x := by
  by_cases hb : b = x
  · subst hb
    exact ⟨fun h => absurd h (not_mem_erase_self hl hx), fun h => absurd rfl h.2⟩
  · rw [List.mem_erase_of_ne hb]
    exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩

/-- **The live blocks after a growth**: the new block in place of the old one. -/
theorem liveSwap_of_grown {σ σ' : RtState} {h h' : VecHdr} (hpw : LiveDisjoint σ)
    (heq : σ'.live = h'.block 1 ++ (h.block 1).foldl List.erase σ.live) :
    LiveSwap σ σ' (h.block 1) (h'.block 1) := by
  intro b
  rw [heq, List.mem_append]
  by_cases hc : h.cap = 0
  · have e : h.block 1 = [] := by unfold VecHdr.block; exact ite_eq_left hc
    rw [e]
    simp [or_comm]
  · have e : h.block 1 = [(h.ptr, 1 * h.cap.toNat)] := by unfold VecHdr.block; exact ite_eq_right hc
    have hpos : 0 < (h.ptr, 1 * h.cap.toNat).2 := by
      have : h.cap.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simpa using h0))
      simp only
      omega
    rw [e, List.foldl_cons, List.foldl_nil, mem_erase_iff_of_apart hpw hpos, List.mem_singleton]
    exact or_comm

/-- **The `Vec<u8>` after a growth**: its `RawVecInner` and live block, the old block's bytes in
the new one, the length word kept. -/
theorem bytesVecAt_of_grown {σ' : RtState} {d d' : DataMem} {a : BitVec 64} {h h' : VecHdr}
    {bytes : List UInt8} (hr : RawVecAt d' a h') (hl : BlocksLive σ' d' (h'.block 1))
    (hb : BytesAt d' h'.ptr (bytesOf d h.ptr (1 * bytes.length))) (hold : BytesAt d h.ptr bytes)
    (hw : WordAt d' (a + 16#64) 8 bytes.length) (hle : bytes.length ≤ h'.cap.toNat) :
    BytesVecAt σ' d' a h' bytes := by
  rw [Nat.one_mul, NativeRustcX64.Hasher.bytesOf_of_bytesAt hold] at hb
  exact ⟨⟨hr.1, hr.2, hw, hle⟩, hl, hb⟩

end

end ProverAsm.Transcript.X64Tier
