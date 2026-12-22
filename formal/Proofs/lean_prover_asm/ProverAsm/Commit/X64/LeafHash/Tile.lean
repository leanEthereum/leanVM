module

public import ProverAsm.Commit.X64.LeafHash.Callee

/-!
# `LeafHasher::hash`: the `Staged` arm's numbers and its tile

`Stg`: the facts of a `Staged` hasher the arm uses (`image` in `(0, STAGE_TILE_BYTES]`,
`row_bytes` positive, a tile of rows below `2^64` bytes). From them the tile's numbers: `perTile`
slots, `pt` digests a tile, `nt` tiles, `nr t` digests in tile `t`, `kept` bytes of each row.

`Mem`: memory at a cut of the loop: the direction flag clear, the run's frame (`Fr`), each slot's
zeros, the slots `f` filled of tile `t`, the first `done` digests at `out`. `GL`: the loop's
ghosts.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

namespace Call

variable (c : Call)

/-- `kept`: the bytes of a row its slot holds, `min image row_bytes`. -/
abbrev kept : Nat := min c.img c.rb
/-- The tiles: the digests' count over `pt`, rounded up. -/
abbrev nt : Nat := (c.count + c.pt - 1) / c.pt
/-- The digests of tile `t`. -/
abbrev nr (t : Nat) : Nat := min (c.count - t * c.pt) c.pt
/-- The frame's base. -/
abbrev base : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz
/-- The tile: `200(%rsp)` in the loop. -/
abbrev tile : BitVec 64 := c.base + BitVec.ofNat 64 208
/-- The `Staged` hasher's state. -/
abbrev st0 := lanesOf (bytesOf c.m0.dmem (c.h + 24#64) 200)
/-- The rows' bytes. -/
abbrev rowB : List UInt8 := bytesOf c.m0.dmem c.rows c.rowsLen
/-- The first `n` digests of `LeafHashPost`. -/
abbrev dig (n : Nat) : List UInt8 := leafDigests true c.rb c.img c.st0 c.rowB n

end Call

/-- **A `Staged` hasher**: the tag `1`, the rows `count` rows of `row_bytes`, `image` in
`(0, STAGE_TILE_BYTES]`, a tile of rows below `2^64` bytes; the slices' bounds. -/
structure Stg (c : Call) : Prop where
  tag : c.tag = 1
  rows : c.rowsLen = c.count * c.rb
  rb : 0 < c.rb
  img : 0 < c.img
  imgLe : c.img ≤ 16384
  rbT : 16384 * c.rb < 2 ^ 64
  rowsLt : c.rowsLen < 2 ^ 63
  outLt : 32 * c.count < 2 ^ 63

section
variable [Host]

/-- Memory at a cut of the loop: `done` digests written, the slots `f` of tile `t` filled. -/
structure Mem (c : Call) (d : MachineData) (done t f : Nat) : Prop where
  df : d.df = false
  fr : c.Fr d
  zero : ∀ s < c.perTile, ∀ b < c.img - c.kept,
    d.dmem.get? (c.tile + BitVec.ofNat 64 (s * c.img + b)) = some 0
  fill : ∀ s < f, ∀ b < c.kept,
    d.dmem.get? (c.tile + BitVec.ofNat 64 (s * c.img + (c.img - c.kept) + b)) =
      c.m0.dmem.get? (c.rows + BitVec.ofNat 64 ((t * c.pt + s) * c.rb + (c.rb - c.kept) + b))
  out : BytesAt d.dmem c.out (c.dig done)

/-- The loop's ghosts at tile `t`: the entry's `div`s', `image`, `row_bytes`, `pt`, `kept`, the
tiles, `t`, the tile's first rows' tails, its digests. -/
structure GL (c : Call) (g : Nat → BitVec 64) (t : Nat) : Prop where
  low : ∀ j, 40 ≤ j → j < 47 → g j = gE c j
  img : g 48 = BitVec.ofNat 64 c.img
  rb : g 49 = BitVec.ofNat 64 c.rb
  pt : g 50 = BitVec.ofNat 64 c.pt
  kept : g 51 = BitVec.ofNat 64 c.kept
  nt : g 52 = BitVec.ofNat 64 c.nt
  tt : g 53 = BitVec.ofNat 64 t
  src0 : g 54 = c.rows + BitVec.ofNat 64 (c.rb - c.kept + t * c.cb)
  src1 : g 55 = c.rows + BitVec.ofNat 64 (2 * c.rb - c.kept + t * c.cb)
  nr : g 57 = BitVec.ofNat 64 (c.nr t)

/-- **At the outer loop's head**, tile `t`: its ghosts, `t * pt` digests written. -/
def PL (c : Call) (t : Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  t < c.nt ∧ GL c g t ∧ Mem c d (t * c.pt) t 0

end

end

public section

namespace Call

variable (c : Call)

theorem perTile_mul : c.perTile * c.img ≤ 16384 := Nat.div_mul_le_self _ _

theorem perTile_le : c.perTile ≤ 16384 := Nat.div_le_self _ _

theorem pt_le : c.pt ≤ c.perTile := by
  unfold Call.pt
  split
  · exact Nat.div_mul_le_self _ _
  · exact Nat.le_refl _

theorem kept_le_img : c.kept ≤ c.img := Nat.min_le_left _ _

theorem kept_le_rb : c.kept ≤ c.rb := Nat.min_le_right _ _

theorem nr_le {t : Nat} : c.nr t ≤ c.pt := Nat.min_le_right _ _

end Call

theorem length_digestBytes (v : Vector UInt64 4) :
    (LeanVM.Protocol.KeccakHash.digestBytes v).length = 32 := by
  obtain ⟨⟨l⟩, hl⟩ := v
  simp only [List.size_toArray] at hl
  match l, hl with
  | [_, _, _, _], _ => rfl

theorem length_leafDigests {s : Bool} {r i : Nat} {st} {rows : List UInt8} {n : Nat} :
    (leafDigests s r i st rows n).length = 32 * n := by
  simp only [leafDigests, List.length_flatMap, length_digestBytes, List.map_const',
    List.length_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih]; omega

namespace Stg

variable {c : Call} (hs : Stg c)
include hs

theorem perTile_pos : 1 ≤ c.perTile :=
  (Nat.le_div_iff_mul_le hs.img).mpr (by have := hs.imgLe; simp only [stageTileBytes]; omega)

theorem pt_pos : 1 ≤ c.pt := by
  have h1 := hs.perTile_pos
  unfold Call.pt
  split
  · rename_i h
    have : 4 ≤ c.perTile := (Nat.le_div_iff_mul_le hs.img).mpr (by simp only [stageTileBytes]; omega)
    omega
  · exact h1

omit hs in
theorem pt_mul : c.pt * c.img ≤ 16384 :=
  Nat.le_trans (Nat.mul_le_mul_right _ c.pt_le) c.perTile_mul

theorem cb_lt : c.cb < 2 ^ 64 := by
  have := hs.rbT
  have := Nat.mul_le_mul_right c.rb (Nat.le_trans c.pt_le c.perTile_le)
  unfold Call.cb
  omega

theorem cb_pos : 0 < c.cb := Nat.mul_pos hs.pt_pos hs.rb

/-- The tiles' digests: tile `t < nt` starts below `count`. -/
theorem lt_count {t : Nat} (ht : t < c.nt) : t * c.pt < c.count := by
  have hp := hs.pt_pos
  have : (t + 1) * c.pt ≤ c.count + c.pt - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp ht
  rw [Nat.succ_mul] at this
  omega

theorem nr_pos {t : Nat} (ht : t < c.nt) : 1 ≤ c.nr t := by
  have := hs.lt_count ht
  have := hs.pt_pos
  unfold Call.nr
  omega

/-- The last tile ends the digests. -/
theorem nr_last {t : Nat} (ht : t < c.nt) (hl : ¬t + 1 < c.nt) : t * c.pt + c.nr t = c.count := by
  have hp := hs.pt_pos
  have h1 : c.count + c.pt - 1 < (t + 2) * c.pt := by
    have : c.nt < t + 2 := by omega
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp this
  rw [show (t + 2) * c.pt = t * c.pt + 2 * c.pt by rw [Nat.add_mul]] at h1
  have := hs.lt_count ht
  unfold Call.nr
  omega

/-- A tile not the last is full. -/
theorem nr_full {t : Nat} (hl : t + 1 < c.nt) : t * c.pt + c.nr t = (t + 1) * c.pt := by
  have := hs.lt_count hl
  rw [Nat.succ_mul] at this ⊢
  unfold Call.nr
  omega

theorem count_lt : c.count < 2 ^ 63 := by have := hs.outLt; omega

theorem nt_pos (hc : 0 < c.count) : 0 < c.nt := by
  have := hs.pt_pos
  exact Nat.div_pos (by omega) (by omega)

theorem nt_le : c.nt ≤ c.count := by
  have := hs.pt_pos
  have : c.nt < c.count + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.succ_mul]
    have := Nat.le_mul_of_pos_right c.count (show 0 < c.pt by omega)
    omega)
  omega

/-- The tile's rows' bytes: `nr t` rows. -/
theorem rowsT {t : Nat} :
    min (c.rowsLen - t * c.cb) c.cb = c.nr t * c.rb := by
  rw [hs.rows]
  unfold Call.nr Call.cb
  rw [← Nat.mul_assoc, ← Nat.sub_mul]
  by_cases h : c.count - t * c.pt ≤ c.pt
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right _ h)]
  · rw [Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega : c.pt ≤ c.count - t * c.pt)),
      Nat.min_eq_right (by omega : c.pt ≤ c.count - t * c.pt)]

end Stg

end

end ProverAsm.Commit.X64.LeafHash
