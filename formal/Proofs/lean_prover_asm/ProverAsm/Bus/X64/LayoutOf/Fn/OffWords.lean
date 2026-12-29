module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Arr
import ProverAsm.Heavy

/-!
# A coordinate as four words

`WOk c w0 w1 w2 w3 h`: the words of the coordinate `c`, its heap blocks `h`. A `sum`'s header is `w1` to `w3`; a word
that a coordinate does not use has any value. `wOk_read`, `wOk_write`: from and to the memory. `wOk_offset`: the words
that `offset_coords` makes. `OffOk base c`: the global indices of `c` are below `2^64`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt VecAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Bus.Callees (LCoordAt)
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Bus.X64.LayoutOf.Body
open LeanVM.Parameters (K)

@[expose] public section

mutual

/-- The global indices of the coordinate, from the table's base, are below `2^64`. -/
def OffOk (base : Nat) : Coord → Prop
  | .col i => base + i < 2 ^ 64
  | .scaled i _ => base + i < 2 ^ 64
  | .prod i j _ => base + i < 2 ^ 64 ∧ base + j < 2 ^ 64
  | .sum cs => OffsOk base cs
  | _ => True

/-- Those of each coordinate. -/
def OffsOk (base : Nat) : List Coord → Prop
  | [] => True
  | c :: cs => OffOk base c ∧ OffsOk base cs

end

/-- **A coordinate's four words**, with its heap blocks. -/
def WOk (c : Coord) (w0 w1 w2 w3 : BitVec 64) (h : List Blk) (d : DataMem) : Prop :=
  match c with
  | .const v => w0.toNat = 0 ∧ w1.toNat = v.lane.toNat ∧ h = []
  | .col i => w0.toNat = 1 ∧ w1.toNat = i ∧ h = []
  | .scaled i k => w0.toNat = 2 ∧ w1.toNat = i ∧ w2.toNat = k.lane.toNat ∧ h = []
  | .prod i j k => w0.toNat = 3 ∧ w1.toNat = i ∧ w2.toNat = j ∧ w3.toNat = k.lane.toNat ∧ h = []
  | .index => w0.toNat = 4 ∧ h = []
  | .pub s => w0.toNat = 5 ∧ w1.toNat = s ∧ h = []
  | .sum cs => w0.toNat = 6 ∧ w3.toNat = cs.length ∧ BufAt CoordE 32 d w1.toNat w2 cs h

end

public section

variable {d d' : DataMem} {a : BitVec 64} {w0 w1 w2 w3 : BitVec 64} {h : List Blk} {c : Coord}

theorem uq {n m : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a m) : n = m := by
  have h1 := ProverAsm.Bus.X64.word_of_usizeAt h
  rw [ProverAsm.Bus.X64.word_of_usizeAt h'] at h1
  have := congrArg BitVec.toNat h1
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at this
  exact this.symm

/-- The bytes of a field element are a word. -/
theorem lane_iff {v : K} : BytesAt d a v.toBytes ↔ UsizeAt d a v.lane.toNat := by
  have he : v.lane.toNat.toUInt64 = v.lane := UInt64.ofNat_toNat ..
  unfold UsizeAt K.toBytes
  rw [he]
  exact ⟨fun h ↦ ⟨v.lane.toNat_lt, h⟩, fun h ↦ h.2⟩

theorem wOk_read (hc : CoordE d a c h) (h0 : UsizeAt d a w0.toNat) (h1 : UsizeAt d (off a 8) w1.toNat)
    (h2 : UsizeAt d (off a 16) w2.toNat) (h3 : UsizeAt d (off a 24) w3.toNat) : WOk c w0 w1 w2 w3 h d := by
  cases c with
  | sum cs =>
    obtain ⟨ht, cap, p, ⟨e1, e2, e3⟩, hb⟩ := coordE_sum.mp hc
    rw [off_off] at e2 e3
    have e4 : p = w2 := BitVec.eq_of_toNat_eq (uq e2 h2)
    rw [uq e1 h1, e4] at hb
    exact ⟨uq h0 ht, uq h3 e3, hb⟩
  | const v =>
    obtain ⟨⟨e0, e1⟩, rfl⟩ := hc
    exact ⟨uq h0 e0, uq h1 (lane_iff.mp e1), by simp only [coordBlocks]⟩
  | col i =>
    obtain ⟨⟨e0, e1⟩, rfl⟩ := hc
    exact ⟨uq h0 e0, uq h1 e1, by simp only [coordBlocks]⟩
  | scaled i k =>
    obtain ⟨⟨e0, e1, e2⟩, rfl⟩ := hc
    exact ⟨uq h0 e0, uq h1 e1, uq h2 (lane_iff.mp e2), by simp only [coordBlocks]⟩
  | prod i j k =>
    obtain ⟨⟨e0, e1, e2, e3⟩, rfl⟩ := hc
    exact ⟨uq h0 e0, uq h1 e1, uq h2 e2, uq h3 (lane_iff.mp e3), by simp only [coordBlocks]⟩
  | index =>
    obtain ⟨e0, rfl⟩ := hc
    exact ⟨uq h0 e0, by simp only [coordBlocks]⟩
  | pub s =>
    obtain ⟨⟨e0, e1⟩, rfl⟩ := hc
    exact ⟨uq h0 e0, uq h1 e1, by simp only [coordBlocks]⟩

theorem wOk_write (hc : WOk c w0 w1 w2 w3 h d) (h0 : UsizeAt d a w0.toNat) (h1 : UsizeAt d (off a 8) w1.toNat)
    (h2 : UsizeAt d (off a 16) w2.toNat) (h3 : UsizeAt d (off a 24) w3.toNat) : CoordE d a c h := by
  cases c with
  | sum cs =>
    obtain ⟨e0, e3, hb⟩ := hc
    rw [e0] at h0
    rw [e3] at h3
    exact coordE_sum.mpr ⟨h0, _, _, ⟨h1, by rw [off_off]; exact h2, by rw [off_off]; exact h3⟩, hb⟩
  | const v =>
    obtain ⟨e0, e1, rfl⟩ := hc
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨⟨h0, lane_iff.mpr h1⟩, by simp only [coordBlocks]⟩
  | col i =>
    obtain ⟨e0, e1, rfl⟩ := hc
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨⟨h0, h1⟩, by simp only [coordBlocks]⟩
  | scaled i k =>
    obtain ⟨e0, e1, e2, rfl⟩ := hc
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    exact ⟨⟨h0, h1, lane_iff.mpr h2⟩, by simp only [coordBlocks]⟩
  | prod i j k =>
    obtain ⟨e0, e1, e2, e3, rfl⟩ := hc
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    exact ⟨⟨h0, h1, h2, lane_iff.mpr h3⟩, by simp only [coordBlocks]⟩
  | index =>
    obtain ⟨e0, rfl⟩ := hc
    rw [e0] at h0
    exact ⟨h0, by simp only [coordBlocks]⟩
  | pub s =>
    obtain ⟨e0, e1, rfl⟩ := hc
    rw [e0] at h0
    rw [e1] at h1
    exact ⟨⟨h0, h1⟩, by simp only [coordBlocks]⟩

theorem WOk.move (hc : WOk c w0 w1 w2 w3 h d) (hs : ∀ y, InRegions h y → d'.get? y = d.get? y) :
    WOk c w0 w1 w2 w3 h d' := by
  cases c with
  | sum cs => exact ⟨hc.1, hc.2.1, hc.2.2.move coordE_movable hs⟩
  | _ => exact hc

end

#guard_axioms wOk_read
#guard_axioms wOk_write

end ProverAsm.Bus.X64.LayoutOf.Fn
