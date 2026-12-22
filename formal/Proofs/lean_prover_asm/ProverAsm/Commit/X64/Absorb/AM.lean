module

public import ProverAsm.Commit.X64.Absorb.AI

/-!
# `MerkleBuilder::absorb`: a chunk's tops into the tree

After chunk `k`'s climb to the cut, `memcpy` copies its `c >> cut` tops from the scratch into their slots of
the tree's level `cut` (to `cM`, `PM`): the builder is the model's after chunk `k` (`cutSt (k + 1)`).
The model's climb writes the levels `1 ..= cut` only, of level `cut` the chunk's tops only
(`climb_nodes_above`, `climb_nodes_top`); the tops' slots are the nodes' buffer plus `32` times their index
(`tops_apply`).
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
open ProverAsm.Statement.Keccak (lanesOf)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

/-- A climb from level `0` writes no level above its height. -/
theorem climb_nodes_above (s : Builder) (f n : Nat) :
    ∀ t j i, t < j → (s.climb keccakF1600 0 f n t).nodes j i = s.nodes j i
  | 0, _, _, _ => rfl
  | t + 1, j, i, h => by
    rw [climb_succ, climbLevel_nodes, Nat.zero_add]
    split
    · omega
    · exact climb_nodes_above s f n t j i (by omega)

/-- A climb from level `0` of height `t ≥ 1` writes of level `t` only the parents `f >> t ..` of its nodes. -/
theorem climb_nodes_top (s : Builder) (f n t i : Nat)
    (hi : i < f >>> (t + 1) ∨ f >>> (t + 1) + n >>> (t + 1) ≤ i) :
    (s.climb keccakF1600 0 f n (t + 1)).nodes (t + 1) i = s.nodes (t + 1) i := by
  rw [Nat.shiftRight_add, Nat.shiftRight_add] at hi
  rw [climb_succ, climbLevel_nodes, Nat.zero_add, ← Nat.shiftRight_one, ← Nat.shiftRight_one]
  split
  · omega
  · exact climb_nodes_above s f n t (t + 1) i (by omega)

/-- The builder after chunk `k`: chunk `k`'s climb to the cut of the builder before it. -/
theorem cutSt_succ (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    cutSt st first xs c (k + 1) = (cutSt st first xs c k).climb keccakF1600 0 (first + k * c) c st.cut := by
  rw [cutSt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scratchStep, cutSt_cut]

/-! ## The tops' slots -/

/-- **The tops' slots**: the nodes' buffer `np` plus `32` times the tops' index, `(f >> cut) + m kk`; the flat
start of the cut, from `N`'s count, is the buffer's own. -/
theorem tops_apply {np N f m kk : BitVec 64} {cut : Nat} (hcut : cut ≤ 8)
    (h : 32 * ((f.toNat >>> cut) + m.toNat * kk.toNat) < 2 ^ 64) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 np (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 cut)))
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N)
        (BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63)))) (BitVec.ofNat 64 5)))
      (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 f
        (BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 5))
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 m kk) (BitVec.ofNat 64 5))) =
      np + BitVec.ofNat 64 (32 * ((f.toNat >>> cut) + m.toNat * kk.toNat)) := by
  have he : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 cut) =
      BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63) := by
    interval_cases cut <;> rfl
  have hs : BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63) = BitVec.ofNat 64 cut := by
    interval_cases cut <;> rfl
  rw [he, hs]
  have h0 : BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N)
      (BitVec.ofNat 64 cut)) (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N) (BitVec.ofNat 64 cut)))
      (BitVec.ofNat 64 5) = 0 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_self, BitVec.zero_shiftLeft]
    rfl
  rw [h0]
  have hq : (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)).toNat = f.toNat >>> cut :=
    shr_apply_toNat _ (by omega)
  have hm : (BinOp.apply .mul .W64 m kk).toNat = m.toNat * kk.toNat := mul_apply_toNat (by omega)
  have h1 := shl5_toNat (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)) (by rw [hq]; omega)
  have h2 := shl5_toNat (BinOp.apply .mul .W64 m kk) (by rw [hm]; omega)
  rw [hq] at h1
  rw [hm] at h2
  generalize BinOp.apply .shl .W64 (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)) (BitVec.ofNat 64 5) = A at h1 ⊢
  generalize BinOp.apply .shl .W64 (BinOp.apply .mul .W64 m kk) (BitVec.ofNat 64 5) = B at h2 ⊢
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  show (np + (0 : BitVec 64) + (A + B)).toNat = _
  rw [show np + (0 : BitVec 64) = np from BitVec.add_zero np, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1, h2,
    Nat.mod_eq_of_lt (show 32 * (f.toNat >>> cut) + 32 * (m.toNat * kk.toNat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 32 * (f.toNat >>> cut + m.toNat * kk.toNat) < 2 ^ 64 by omega), Nat.mul_add]

/-- At `cM`, after chunk `k`'s tops: the builder after chunk `k`, chunk `k + 1`'s index (ghost 46), rows (47)
and bytes left (45). -/
def PM (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB rt S lanes σ0 m0 X Y st np up ups fp done first xs (cutSt st first xs (g 23).toNat (k + 1)) g d ∧
    ChunkG m0 xs g (k + 1) 46 47 45 ∧ k + 1 ≤ (g 20).toNat / (g 23).toNat

/-- **A chunk's tops**: chunk `k`'s first leaf `f = first + k c` and its `c = 2^q` leaves, a multiple of
`2^cut`: its tops at level `cut` are `f >> cut = (first >> cut) + k (c >> cut)` on, inside the level. -/
theorem tops_index {first c k cut q : Nat} (hc : c = 2 ^ q) (hcq : cut ≤ q) :
    (first + k * c) >>> cut = first >>> cut + k * (c >>> cut) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.add_div_of_dvd_left (Nat.dvd_mul_left_of_dvd (hc ▸ Nat.pow_dvd_pow 2 hcq) k),
    Nat.mul_div_assoc _ (hc ▸ Nat.pow_dvd_pow 2 hcq)]


section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **The slot of a node of the cut tree from the cut up**, by address: `np` plus `32` times its flat index,
which is below `2^(K - cut)` exactly at level `cut`. -/
theorem slot_index {K j i : Nat}
    (hK : st.numLeaves = 2 ^ K) (hcj : st.cut ≤ j) (hjK : j ≤ K) (hi : i < 2 ^ (K - j)) :
    (j = st.cut → flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i = i) ∧
    (st.cut < j → 2 ^ (K - st.cut) ≤ flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i) ∧
    flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i < (2 * st.numLeaves) >>> st.cut - 1 := by
  have hsl := slot_lt (k := K) hcj hjK (by rw [shift_pow hjK]; exact hi)
  rw [← hK] at hsl
  refine ⟨fun hj => by subst hj; omega, fun hj => ?_, hsl⟩
  rw [hK, flatStart_sub hcj (by omega)]
  have h1 : 2 ^ (K + 1 - j) ≤ 2 ^ (K - st.cut) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (K + 1 - st.cut) = 2 * 2 ^ (K - st.cut) := by
    rw [show K + 1 - st.cut = (K - st.cut) + 1 by omega, Nat.pow_succ]; omega
  omega

end

end

end ProverAsm.Commit.X64.Absorb
