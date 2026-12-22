module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Model.Merkle.Complete.Finish

/-!
# The block flags give `finish` a tree

`FlagsAt` (`absorb`'s contract) holds of `new`'s builder (`flagsAt_new`), and once every flag is set,
the model's `finish` returns a tree (`flagsAt_finish`): every flag set is every block done, and the
`Stage` of every block done has every node from the cut up written (`Builder.stage_all`). This is what
`MerkleBuilder::finish` needs of the flags it checks.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- `new`'s builder: no flags, no block done. -/
theorem flagsAt_new (d : DataMem) (numLeaves rowWords dataWords leafWords lanes : Nat) :
    FlagsAt d (Builder.new numLeaves rowWords dataWords leafWords lanes) none fun _ ↦ false := by
  refine ⟨?_, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  show (if numLeaves ≥ cutFrom then cutLevels else 0) ≤ 8
  split <;> decide

/-- **Every flag set: the model's `finish` returns a tree**, for a tree of `2^h` leaves and a batch width
between `1` and `512`. -/
theorem flagsAt_finish {d : DataMem} {st : Builder} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
    (hf : FlagsAt d st fp done) {h : Nat} (hN : st.numLeaves = 2 ^ h) (hl0 : 0 < st.lanes)
    (hl : st.lanes ≤ 512) :
    ∀ f n, fp = some (f, n) → (∀ g < n, d.get? (off f g) ≠ some 0) → st.finish.isSome := by
  rintro f n rfl hset
  obtain ⟨-, b, hnb, hcb, hbytes, -, hS⟩ := hf
  have hbh : b ≤ h := by
    have : 2 ^ b ∣ 2 ^ h := ⟨n, by rw [← hN, ← hnb, Nat.mul_comm]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp this
  have hn : n = 2 ^ (h - b) := by
    rw [← Nat.pow_div hbh (by decide), ← hN, ← hnb, Nat.mul_div_cancel _ (Nat.two_pow_pos b)]
  have hall : ∀ g < 2 ^ (h - st.cut - (b - st.cut)), done g = true := by
    intro g hg
    rw [show h - st.cut - (b - st.cut) = h - b by omega, ← hn] at hg
    have := hbytes g hg
    cases hd : done g
    · rw [hd] at this; exact absurd this (hset g hg)
    · rfl
  have hw := stage_all hN hl0 hl 64 st.cut (b - st.cut) done st (by omega) hS hall
  have hcond : ((List.range (Nat.log2 st.numLeaves + 1 - st.cut)).all fun j ↦
      (List.range (st.width (st.cut + j))).all fun i ↦ (st.nodes (st.cut + j) i).isSome) = true := by
    simp only [List.all_eq_true, List.mem_range, width, hN, Nat.log2_two_pow]
    intro j hj i hi
    rw [shiftRight_two_pow rfl (by omega)] at hi
    exact hw (st.cut + j) i (by omega) (by omega) hi
  unfold finish
  rw [ite_eq_left hcond]
  rfl

end

/-- info: 'ProverAsm.Contract.Commit.Merkle.flagsAt_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flagsAt_finish

end ProverAsm.Contract.Commit.Merkle
