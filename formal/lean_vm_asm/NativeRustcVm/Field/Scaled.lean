module

public import NativeRustcVm.Transcript.Rep
public import NativeRustcVm.Transcript.Frame
public import NativeRustcVm.Transcript.Loop
public import NativeRustcVm.MemLemmas

/-!
# `Scaled` in memory

`field.rs`'s `Scaled` (`#[repr(C)]`, `tables: [[EW; 2^WINDOW]; 2·WINDOWS]`, 22528 bytes) holds
the model's `NativeVm.Model.Scaled` (`ScaledAt`): table `k` from byte `scaledTableBytes · k`, its
`2^scaledWindow` entries end to end.
-/

namespace NativeRustcVm.Field

open NativeVm.Model
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- A table's bytes: `2^WINDOW` elements. -/
def scaledTableBytes : Nat := 16 * 2 ^ scaledWindow

/-- The tables: two limbs' `WINDOWS` each. -/
def scaledTables : Nat := 2 * scaledWindows

/-- A `Scaled`'s bytes. -/
def scaledBytes : Nat := scaledTableBytes * scaledTables

/-- **The `Scaled` at `p` holds `s`**: its `2·WINDOWS` tables of `2^WINDOW` elements. -/
def ScaledAt (d : Mem 64) (p : BitVec 64) (s : Scaled) : Prop :=
  s.tables.size = scaledTables ∧ ∀ k (h : k < s.tables.size),
    s.tables[k].size = 2 ^ scaledWindow ∧ EWsAt d (off p (scaledTableBytes * k)) s.tables[k].toList

theorem scaledBytes_val : scaledBytes = 22528 := rfl

/-- **The `Scaled` kept** where memory changed only apart from its bytes. -/
theorem ScaledAt.keep {d d' : Mem 64} {p : BitVec 64} {s : Scaled} (h : ScaledAt d p s)
    (hnw : NoWrap p scaledBytes) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, InRange p scaledBytes q → ¬ R q) : ScaledAt d' p s := by
  refine ⟨h.1, fun k hk ↦ ⟨(h.2 k hk).1, ?_⟩⟩
  have hk' : k < scaledTables := h.1 ▸ hk
  refine BytesAt.of_sameOutside (h.2 k hk).2 hs fun j hj ↦ hR _ ?_
  rw [NativeRustcVm.Transcript.length_flatMap_ewBytes, Array.length_toList, (h.2 k hk).1] at hj
  unfold NoWrap at hnw
  have hb : scaledTableBytes * k + j < scaledBytes := by
    unfold scaledBytes scaledTableBytes at *
    have : k + 1 ≤ scaledTables := hk'
    have := Nat.mul_le_mul_left (16 * 2 ^ scaledWindow) this
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [NativeRustcVm.Transcript.off_add]
  exact NativeRustcVm.Transcript.inRange_off_self hb (by omega)

end

end NativeRustcVm.Field
