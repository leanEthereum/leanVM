module

public import ProverAsm.Commit.X64.RunLayers.Lone.Math
public import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public import Elf.X64.Sym.Lanes
public import ProverAsm.Heavy
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Math
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts

/-!
# The closures' shuffle lookup

`run_layers`' closures fold the at most four bits of a lane's high word past `x^63` by `vpshufb` of
the table `.LCPI637_0` (lanes `w0, w1, w0, w1`: the sixteen bytes of `reduceShuffleBytes`, twice) by the
lanes `hi >> 60`. `lane_spill`: lane `j` of the shuffle is `spillOf (hi >> 60)` (`Math.lean`), from
Kraken's `BitVec.shuffleBytes` bit by bit (`getLsbD_shuffleBytes`, the mask's lanes as numbers): the
lane's byte `0` picks the table's byte `16 (j / 2) + c`, its other bytes the table's byte `16 (j / 2)`,
which is zero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Commit.X64.RunLayers

@[expose] public section

/-- The table's lanes. -/
def tabN : List Nat := [w0, w1, w0, w1]

end

public section

/-- The table's byte `c < 16` is `spillOf c`, bit by bit; the bytes past the first are zero. -/
theorem spill_bits : ∀ c < 16, ∀ i < 64,
    (spillOf (BitVec.ofNat 64 c)).getLsbD i =
      (decide (i < 8) && (BitVec.ofNat 64 (tabN.getD ((8 * c + i) / 64) 0)).getLsbD ((8 * c + i) % 64)) := by
  heavy_decide

/-- The table's bytes `0` and `16` are zero. -/
theorem zero_bits : ∀ j < 4, ∀ b < 8,
    (BitVec.ofNat 64 (tabN.getD (2 * (j / 2)) 0)).getLsbD b = false := by decide

/-- The bytes of a number below 16. -/
theorem byteAt_small (c t : Nat) (hc : c < 16) : byteAt c t = if t = 0 then c else 0 := by
  unfold byteAt
  split
  · subst_vars; simp; omega
  · rw [Nat.div_eq_of_lt (by
      calc c < 16 := hc
        _ ≤ 2 ^ (8 * t) := by
          have : 4 ≤ 8 * t := by omega
          exact le_trans (by decide) (Nat.pow_le_pow_right (by decide) this))]

/-- **The shuffle lookup**: lane `j` of `vpshufb` of the table by lanes whose lane `j` is below 16
is `spillOf` of it. -/
theorem lane_spill {x m : BitVec AvxWidth.W256.bits}
    (hx : ∀ j < 4, lane64 x j = BitVec.ofNat 64 (tabN.getD j 0)) {j : Nat} (hj : j < 4)
    (hc : (lane64 m j).toNat < 16) :
    lane64 (x.shuffleBytes m) j = spillOf (lane64 m j) := by
  let ms : List Nat := (List.range 4).map fun j => (lane64 m j).toNat
  have hm : ∀ j, 64 * j + 64 ≤ AvxWidth.W256.bits → lane64 m j = BitVec.ofNat 64 (ms.getD j 0) := by
    intro j' hj'
    have : j' < 4 := by simp [AvxWidth.bits] at hj'; omega
    simp [ms, this]
  have hmj : ms.getD j 0 = (lane64 m j).toNat := by simp [ms, hj]
  set c := (lane64 m j).toNat with hcdef
  rw [show lane64 m j = BitVec.ofNat 64 c by simp [c]]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_lane64, decide_eq_true hi, Bool.true_and, spill_bits c hc i hi,
    show 64 * j + i = 8 * (8 * j + i / 8) + i % 8 by omega,
    getLsbD_shuffleBytes x m ms hm (by simp [AvxWidth.bits]; omega) (Nat.mod_lt _ (by decide))]
  unfold shufSrc
  simp only [show (8 * j + i / 8) / 8 = j by omega, show (8 * j + i / 8) % 8 = i / 8 by omega, hmj,
    byteAt_small c _ hc]
  have hsrc : ∀ k b, k < 32 → b < 8 → x.getLsbD (8 * k + b) =
      (BitVec.ofNat 64 (tabN.getD (k / 8) 0)).getLsbD (8 * (k % 8) + b) := by
    intro k b hk hb
    have := congrArg (fun y => y.getLsbD (8 * (k % 8) + b)) (hx (k / 8) (by omega))
    simp only [getLsbD_lane64, decide_eq_true (show 8 * (k % 8) + b < 64 by omega), Bool.true_and,
      show 64 * (k / 8) + (8 * (k % 8) + b) = 8 * k + b by omega] at this
    exact this
  have hper : ∀ q < 2, ∀ e < 2, tabN.getD (2 * q + e) 0 = tabN.getD e 0 := by decide
  by_cases h8 : i / 8 = 0
  · simp only [h8, ite_true, show c < 128 by omega]
    rw [hsrc _ _ (by omega) (Nat.mod_lt _ (by decide)), decide_eq_true (show i < 8 by omega),
      Bool.true_and, show (16 * ((8 * j + 0) / 16) + c % 16) / 8 = 2 * (j / 2) + c / 8 by omega,
      hper _ (by omega) _ (by omega), show (8 * c + i) / 64 = c / 8 by omega,
      show 8 * ((16 * ((8 * j + 0) / 16) + c % 16) % 8) + i % 8 = (8 * c + i) % 64 by omega]
  · simp only [h8, ite_false, show (0 : Nat) < 128 by decide, ite_true]
    rw [hsrc _ _ (by omega) (Nat.mod_lt _ (by decide)), decide_eq_false (show ¬ i < 8 by omega),
      Bool.false_and, show (16 * ((8 * j + i / 8) / 16) + 0 % 16) / 8 = 2 * (j / 2) by omega,
      show (16 * ((8 * j + i / 8) / 16) + 0 % 16) % 8 = 0 by omega]
    exact zero_bits j hj _ (by omega)

end

end ProverAsm.Commit.X64.RunLayers.Lone
