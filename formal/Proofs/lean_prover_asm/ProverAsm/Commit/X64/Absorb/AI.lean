module

public import ProverAsm.Commit.X64.Absorb.AH

/-!
# `MerkleBuilder::absorb`: a chunk's climb to the cut

Chunk `k`'s `c` leaves climb level by level between the scratch's two halves (`Bufs`): at `cI` level `t`'s
`c >> t` nodes are at ghost 38 (`PI`), and `hash_many_from_state_uninit` writes their parents at ghost 39
(`PK`, at `cK`). The model's climb of height `t` holds them (`Builder.climb`, `climb_succ`).

- `cI0_step`: from `cL` to the climb's first level (a cut tree);
- `cK_step`: from `cI`, a level's `hash_many_from_state_uninit`, to `cK`.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf rsp_sub)
open ProverAsm.Statement (BufAt stackOf TableAt tableRegions)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

set_option Elab.async false

@[expose] public section

/-- The scratch's two halves, `x` and `y`, one each. -/
def Bufs (m0 : MachineData) (x y : BitVec 64) : Prop :=
  (x = frameAt m0 96 ∧ y = frameAt m0 8288) ∨ (x = frameAt m0 8288 ∧ y = frameAt m0 96)

theorem Bufs.swap {m0 : MachineData} {x y : BitVec 64} (h : Bufs m0 x y) : Bufs m0 y x := by
  rcases h with h | h
  exacts [.inr ⟨h.2, h.1⟩, .inl ⟨h.2, h.1⟩]

/-- The climb's level facts: chunk `k`'s climb of height `t`, its level `t`'s nodes at `X`. -/
abbrev ClimbAt (st : Builder) (first : Nat) (xs : List K) (c k t : Nat) (d : DataMem) (X : BitVec 64) : Prop :=
  LevelAt d ((cutSt st first xs c k).climb keccakF1600 0 (first + k * c) c t) t ((first + k * c) >>> t)
    (c >>> t) X

/-- At `cI`, chunk `k`'s level `t` below the cut next: its nodes at ghost 38, the other half at 39, their
count (42), the levels left (43). -/
def PI (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d ∧ t < st.cut ∧ (g 43).toNat = st.cut - t ∧
    (g 42).toNat = (g 23).toNat >>> t ∧ Bufs m0 (g 38) (g 39) ∧
    ClimbAt st first xs (g 23).toNat k t d.dmem (g 38)

/-- At `cK`, after chunk `k`'s level `t`: level `t + 1`'s nodes at ghost 39, their count (42) and bytes (44). -/
def PK (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PH rt S lanes σ0 m0 X Y st np up ups fp done first xs k g d ∧ t < st.cut ∧ (g 43).toNat = st.cut - t ∧
    (g 42).toNat = (g 23).toNat >>> (t + 1) ∧ (g 44).toNat = 32 * ((g 23).toNat >>> (t + 1)) ∧
    Bufs m0 (g 38) (g 39) ∧ ClimbAt st first xs (g 23).toNat k (t + 1) d.dmem (g 39)

/-- A level's facts across a change of memory that keeps its bytes. -/
theorem LevelAt.of_agree {d d' : DataMem} {s : Builder} {j f m : Nat} {X : BitVec 64} (h : LevelAt d s j f m X)
    (he : ∀ i < m, ∀ t < 32, d'.get? (X + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 t) =
      d.get? (X + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 t)) : LevelAt d' s j f m X := by
  intro i hi
  obtain ⟨v, hv, hb⟩ := h i hi
  refine ⟨v, hv, fun t ht => ?_⟩
  rw [length_digestBytes] at ht
  rw [← hb t (by rw [length_digestBytes]; exact ht)]
  exact he i hi t ht

/-- **The chunk's sizes**: `c = 2^q` leaves, `cut ≤ q ≤ 8`, its first leaf a multiple of `c`. -/
theorem chunk_shape {st : Builder} {first : Nat} {xs : List K} {g : Nat → BitVec 64} (hsh : Shape st xs g)
    (hbl : Block st first g) (hc0 : st.cut ≠ 0) (hc8 : st.cut ≤ 8) (k : Nat) :
    ∃ q, (g 23).toNat = 2 ^ q ∧ st.cut ≤ q ∧ q ≤ 8 ∧ (first + k * (g 23).toNat) % (g 23).toNat = 0 := by
  obtain ⟨-, -, -, h23, -, hcs⟩ := hsh
  obtain ⟨hpow, -, hal, -⟩ := hbl
  obtain ⟨hpos, -⟩ := hcs hc0
  generalize (g 25).toNat = b at hpow
  rw [hpow, Nat.shiftRight_eq_div_pow] at hpos
  have hcb : st.cut ≤ b := by
    by_contra hlt
    rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hpos
    omega
  refine ⟨min b 8, ?_, by omega, by omega, ?_⟩
  · rw [h23, hpow]
    rcases Nat.le_total b 8 with h8 | h8
    · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h8), Nat.min_eq_left h8]
    · rw [Nat.min_eq_right (show 256 ≤ 2 ^ b from Nat.pow_le_pow_right (by decide) h8 |>.trans_eq' rfl),
        Nat.min_eq_right h8]; rfl
  · have hd : (g 23).toNat ∣ (g 20).toNat := by
      rw [h23, hpow]
      rcases Nat.le_total b 8 with h8 | h8
      · rw [Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h8)]
      · rw [Nat.min_eq_right (show 256 ≤ 2 ^ b from Nat.pow_le_pow_right (by decide) h8 |>.trans_eq' rfl)]
        exact Nat.pow_dvd_pow 2 h8
    rw [Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero hal))

/-- Below the cut, a level's count and first index are even. -/
theorem level_even {c f q cut t : Nat} (hc : c = 2 ^ q) (hcq : cut ≤ q) (hf : f % c = 0) (ht : t < cut) :
    (c >>> t) % 2 = 0 ∧ (f >>> t) % 2 = 0 ∧ 2 ≤ c >>> t := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  obtain ⟨r, rfl⟩ : 2 ^ q ∣ f := Nat.dvd_of_mod_eq_zero (hc ▸ hf)
  have h1 : 2 ^ q / 2 ^ t = 2 ^ (q - t) := Nat.pow_div (by omega) (by decide)
  have h2 : 2 ^ q * r / 2 ^ t = 2 ^ (q - t) * r := by
    rw [Nat.mul_comm, Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega)), h1, Nat.mul_comm]
  have h3 : 2 ^ (q - t) = 2 * 2 ^ (q - t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [hc, h1, h2, h3]
  refine ⟨by simp, by rw [Nat.mul_assoc]; simp, by have := Nat.two_pow_pos (q - t - 1); omega⟩

end

end ProverAsm.Commit.X64.Absorb
