module

public import X86.Pilot.NodeAggModel
public import X86.Pilot.Drop4

/-!
# An `RHint`'s meaning from its bytes

`rhintOf b v`: the hint (`NodeAggModel.RH`: the words its variant keeps, its tag first, an `AllocArm`'s sizes, a
name's bytes) of an `RHint`'s 40 bytes `b` (its owned vector's capacity and pointer cleared,
`NodeAggCallees.rhView`) and its vector's bytes `v`. A variant's fields are the `u32`s at its offsets (`lay`), as
`Program::from_bytes`' decode arms (`.LJTI79_1` in `leanvm_fv_prove`) store them and `apply_hint`'s arms read them.
No other byte is read: the decode leaves stale values in padding (the default arm's offsets 32 and 36).
-/

namespace X86.Pilot.RHint

open X86.Pilot.NodeAggModel

@[expose] public section

/-- The little-endian `u32` at byte `o` of `b`. -/
def u32 (b : List UInt8) (o : Nat) : Nat := Nat.ofBytes ((List.range 4).map fun i => b.getD (o + i) 0)

/-- **The layout**: for tag `t` (and, for `DigitDecomposeExp`, whether `start_cell` is set), each kept word's index
in the hint record (the tag at 0, as `Reader::hint` numbers them) and its `u32`'s offset in the `RHint`. -/
def lay (t : Nat) (f : Bool) : List (Nat × Nat) :=
  match t with
  | 0 | 15 => [(1, 4)]
  | 1 => [(1, 4), (2, 8), (3, 12), (4, 24), (5, 28), (6, 16)]
  | 7 | 13 => [(1, 4), (2, 8), (3, 12)]
  | 8 => [(1, 16), (2, 20), (3, 4), (4, 8), (5, 12)]
  | 9 | 10 => [(1, 4), (2, 12), (3, 16), (4, 8)]
  | 11 => [(1, 4), (2, 24), (3, 28), (4, 8), (5, 12), (6, 16), (7, 20), (8, 32)] ++ if f then [(9, 36)] else []
  | 12 => [(1, 4), (2, 24), (3, 28), (4, 8), (5, 12), (6, 16), (7, 20)]
  | 2 | 3 | 4 | 5 | 6 | 14 => [(1, 4), (2, 8)]
  | _ => []

/-- The little-endian `u32`s of `v`, four bytes each. -/
def u32s : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: r => Nat.ofBytes [b0, b1, b2, b3] :: u32s r
  | _ => []

/-- **An `RHint`'s meaning**: the tag, its variant's fields (`lay`, `start_cell`'s flag at 32), an `AllocArm`'s sizes
(tag 4, the vector's `u32`s), a name (tags 6, 7, 15, the vector's bytes). -/
def rhintOf (b v : List UInt8) : RH :=
  (u32 b 0 :: (lay (u32 b 0) (u32 b 32 = 1)).map (fun p => u32 b p.2), if u32 b 0 = 4 then u32s v else [],
    if u32 b 0 = 6 ∨ u32 b 0 = 7 ∨ u32 b 0 = 15 then v else [])

/-! ## The table's facts -/

/-- The kept words are the record's first, in order. -/
theorem lay_idx : ∀ t < 16, ∀ f : Bool, (lay t f).map (·.1) = (List.range (lay t f).length).map (· + 1) := by
  decide

/-- At most nine fields. -/
theorem lay_len : ∀ t < 16, ∀ f : Bool, (lay t f).length ≤ 9 := by decide

/-- Only `DigitDecomposeExp` reads its flag. -/
theorem lay_flag : ∀ t < 16, ∀ f : Bool, t ≠ 11 → lay t f = lay t false := by decide

/-- The flag's own word, kept by `DigitDecomposeExp`. -/
theorem lay_11 (f : Bool) : (8, 32) ∈ lay 11 f := by cases f <;> decide

/-- Every field inside the 40 bytes, apart from the owned vector's capacity and pointer. -/
theorem lay_ok : ∀ t < 16, ∀ f : Bool, ∀ p ∈ lay t f,
    p.2 + 4 ≤ 40 ∧ (Drop4.cls t).all (fun c => p.2 + 4 ≤ c || c + 16 ≤ p.2) := by
  decide

end

end X86.Pilot.RHint
