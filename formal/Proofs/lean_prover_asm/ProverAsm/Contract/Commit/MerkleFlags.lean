module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Model.Merkle.Complete.Finish

/-!
# The block flags give `finish` a tree

`FlagsAt` (`absorb`'s contract) holds of `new`'s builder (`flagsAt_new`), and once every flag is set,
the model's `finish` returns a tree (`flagsAt_finish`): every flag set is every block done, and the
`Stage` of every block done has every node from the cut up written (`Builder.stage_all`). This is what
`MerkleBuilder::finish` needs of the flags it checks.

The flags are linearizable for the sink: claims absorbed whole, in any order, leave `FlagsAt` of the
same blocks done (`flagsAt_absorbAll`, `flagsAt_absorbAll_perm`). Each claim's `complete` keeps the
`Stage` whatever the groups done before it (`Builder.complete_stage`), so the order in which the
dispatch's workers complete their claims does not change what the flags say.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Semantics ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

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

/-- **Claims absorbed whole keep `FlagsAt`**: from flags `fp` (none, or `n` flags) of the blocks
`done`, the new distinct blocks `l` of `2^b` leaves (`n * 2^b` the tree, a cut tree's block whole leaf
groups) absorbed one after another, each whole, leave `FlagsAt` of `done` and `l`, in memory `d'` whose
flags at `f` are those blocks. -/
theorem flagsAt_absorbAll {π : KeccakState → KeccakState} {d d' : DataMem} {st : Builder}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {f : BitVec 64} {n b h : Nat}
    {rows : Nat → List (List UInt8)} {l : List Nat}
    (hf : FlagsAt d st fp done) (hfp : ∀ f0 n0, fp = some (f0, n0) → n0 = n)
    (hN : st.numLeaves = 2 ^ h) (hh : h ≤ 62) (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512)
    (hb : n * 2 ^ b = st.numLeaves) (hcb : st.cut ≤ b) (hrows : ∀ k, (rows k).length = 2 ^ b)
    (hnd : l.Nodup) (hnew : ∀ k ∈ l, k < n ∧ done k = false)
    (hd' : ∀ g < n, d'.get? (off f g) = some (if done g || decide (g ∈ l) then 1 else 0)) :
    FlagsAt d' (absorbAll π b rows l st) (some (f, n)) fun g ↦ done g || decide (g ∈ l) := by
  obtain ⟨hc8, hrest⟩ := hf
  have hbh : b ≤ h := by
    have : 2 ^ b ∣ 2 ^ h := ⟨n, by rw [← hN, ← hb, Nat.mul_comm]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp this
  have hn : n = 2 ^ (h - b) := by
    rw [← Nat.pow_div hbh (by decide), ← hN, ← hb, Nat.mul_div_cancel _ (Nat.two_pow_pos b)]
  -- Before the claims: no block from `n` on done, and the `Stage` of `done` in blocks of `2^b` leaves.
  have hpre : (∀ g, n ≤ g → done g = false) ∧
      Stage st.numLeaves st.lanes 64 st.cut (2 ^ (b - st.cut)) done st := by
    cases fp with
    | none =>
      obtain ⟨hd, hu⟩ := hrest
      obtain rfl : done = fun _ ↦ false := funext hd
      exact ⟨fun _ _ ↦ rfl, stage_none hN hl0 hl hu (by omega) (by omega)⟩
    | some x =>
      obtain ⟨f0, n0⟩ := x
      obtain rfl := hfp f0 n0 rfl
      obtain ⟨b', hnb', -, -, hout, hS⟩ := hrest
      have e : 2 ^ b' = 2 ^ b :=
        Nat.eq_of_mul_eq_mul_left (by rw [hn]; exact Nat.two_pow_pos _) (hnb'.trans hb.symm)
      obtain rfl : b' = b := Nat.le_antisymm ((Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_eq e))
        ((Nat.pow_le_pow_iff_right (by decide)).mp (Nat.le_of_eq e.symm))
      exact ⟨hout, hS⟩
  obtain ⟨hnl, hc, -, hla⟩ := absorbAll_fields (π := π) b rows l st
  refine ⟨hc ▸ hc8, b, hnl ▸ hb, hc ▸ hcb, hd', fun g hg ↦ ?_, ?_⟩
  · have hgl : g ∉ l := fun hm ↦ absurd hg (Nat.not_le.mpr (hnew g hm).1)
    simp [hpre.1 g hg, hgl]
  · rw [hnl, hc, hla]
    exact absorbAll_stage hN hl0 hl hcb hc8 hbh hrows l done st rfl rfl rfl hpre.2 hnd
      fun k hk ↦ ⟨hn ▸ (hnew k hk).1, (hnew k hk).2⟩

/-- **The flags are linearizable**: every order `l'` of the claims `l`, each absorbed whole, leaves the same
`FlagsAt`, the blocks `done` and `l` done, so the order in which concurrent claims complete does not
matter. -/
theorem flagsAt_absorbAll_perm {π : KeccakState → KeccakState} {d d' : DataMem} {st : Builder}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {f : BitVec 64} {n b h : Nat}
    {rows : Nat → List (List UInt8)} {l l' : List Nat}
    (hf : FlagsAt d st fp done) (hfp : ∀ f0 n0, fp = some (f0, n0) → n0 = n)
    (hN : st.numLeaves = 2 ^ h) (hh : h ≤ 62) (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512)
    (hb : n * 2 ^ b = st.numLeaves) (hcb : st.cut ≤ b) (hrows : ∀ k, (rows k).length = 2 ^ b)
    (hnd : l.Nodup) (hnew : ∀ k ∈ l, k < n ∧ done k = false)
    (hd' : ∀ g < n, d'.get? (off f g) = some (if done g || decide (g ∈ l) then 1 else 0))
    (hp : l'.Perm l) :
    FlagsAt d' (absorbAll π b rows l' st) (some (f, n)) fun g ↦ done g || decide (g ∈ l) := by
  have he : (fun g ↦ done g || decide (g ∈ l')) = fun g ↦ done g || decide (g ∈ l) := by
    funext g; simp only [hp.mem_iff]
  rw [← he]
  exact flagsAt_absorbAll hf hfp hN hh hl0 hl hb hcb hrows (hp.nodup_iff.mpr hnd)
    (fun k hk ↦ hnew k (hp.subset hk)) fun g hg ↦ by simp only [hp.mem_iff]; exact hd' g hg

end

/-- info: 'ProverAsm.Contract.Commit.Merkle.flagsAt_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flagsAt_finish

/-- info: 'ProverAsm.Contract.Commit.Merkle.flagsAt_absorbAll_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flagsAt_absorbAll_perm

end ProverAsm.Contract.Commit.Merkle
