module

public import ProverAsm.Model.Shim.Decode
public import ProverAsm.Model.End.Layout

/-!
# `decode_op`'s contract: `isa::Op` in memory

`OpAt d a op`: the 48-byte `isa::Op` at `a` holds `op` (`ProverAsm.Model.Execute.Op`). The layout
is rustc's for the pinned build, read off `decode_op`'s stores (`.LBB20_38` of
`leanvm_prover_pin::decode_op` in `rustc_prover/shim/asm/prover-x86v3clmul.s`): the tag byte at
`0` in declaration order (`movb %r11b, (%rdi)`, `r11b` `0` to `5` on the arms of `.LJTI20_0`);
the three `u32` offsets of `Xor`, `Mul`, `Deref`, `Jump` at `4`, `8`, `12` (`movl %r8d, 4(%rdi)`,
`movq %rax, 8(%rdi)` of `rec[2] | rec[3] << 32`); `Deref`'s mode byte at `1` (`movb %al, 1(%rdi)`,
`rec[4]`, `Cell`, `Pc`, `Fp` as `0`, `1`, `2`); `Set`'s offset at `4` and its constant's limbs at
`8`, `16`, `24`; `Keccak`'s flag bytes at `1` to `7` (`in_odd`, `out_odd`, `val`, `state`, `two`,
then the `Option<u8>` place: its tag and the byte), its offsets `m[0..4]` at `8` to `20`, `tail`,
`b8`, `cap`, `out` at `24` to `36`, `x[0..2]` at `40`, `44`. The model's placed write at cell `c` is
the Rust's at byte `2c`. This is a fact of `start`'s proof, not of its statement.

`StatusOpAt`: `Status<Op>` (`Result<Op, u32>`, the error the niche tag `0xff` with the status at
`4`) holding `decodeOp`'s result.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics ProverAsm.Model.End
open ProverAsm.Model.Execute (Op)

@[expose] public section

/-- The byte at `a + o`. -/
def byteAt (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ((d.get? (a + BitVec.ofNat 64 o)).getD 0).toNat

/-- The `u32` at `a + o`. -/
def u32At (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) 4

/-- The `u64` at `a + o`. -/
def u64At (d : DataMem) (a : BitVec 64) (o : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) 8

/-- `isa::DerefMode`'s discriminant. -/
def derefIdx : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- Three `u32` offsets at `4`, `8`, `12`. -/
def Offs3 (d : DataMem) (a : BitVec 64) (x y z : Nat) : Prop :=
  u32At d a 4 = x ∧ u32At d a 8 = y ∧ u32At d a 12 = z

/-- **`isa::Op` at `a`** holds `op`. -/
def OpAt (d : DataMem) (a : BitVec 64) : Op → Prop
  | .xor x y z => byteAt d a 0 = 0 ∧ Offs3 d a x y z
  | .mul x y z => byteAt d a 0 = 1 ∧ Offs3 d a x y z
  | .set o k => byteAt d a 0 = 2 ∧ u32At d a 4 = o ∧ u64At d a 8 = k.c0.lane.toNat ∧
      u64At d a 16 = k.c1.lane.toNat ∧ u64At d a 24 = k.c2.lane.toNat
  | .deref o1 o2 o3 mode => byteAt d a 0 = 3 ∧ byteAt d a 1 = derefIdx mode ∧ Offs3 d a o1 o2 o3
  | .jump x y z => byteAt d a 0 = 4 ∧ Offs3 d a x y z
  | .keccak m tail b8 cap out x f => byteAt d a 0 = 5 ∧
      byteAt d a 1 = f.odd.toNat ∧ byteAt d a 2 = f.outOdd.toNat ∧ byteAt d a 3 = f.val.toNat ∧
      byteAt d a 4 = f.state.toNat ∧ byteAt d a 5 = f.two.toNat ∧
      byteAt d a 6 = f.place.isSome.toNat ∧ (∀ c, f.place = some c → byteAt d a 7 = 2 * c.val) ∧
      u32At d a 8 = m[0] ∧ u32At d a 12 = m[1] ∧ u32At d a 16 = m[2] ∧ u32At d a 20 = m[3] ∧
      u32At d a 24 = tail ∧ u32At d a 28 = b8 ∧ u32At d a 32 = cap ∧ u32At d a 36 = out ∧
      u32At d a 40 = x[0] ∧ u32At d a 44 = x[1]

/-- **`Status<Op>` at `a`** holds `r`: the op, or the niche tag `0xff` and the status. -/
def StatusOpAt (d : DataMem) (a : BitVec 64) : Except Nat Op → Prop
  | .ok op => OpAt d a op
  | .error s => byteAt d a 0 = 255 ∧ u32At d a 4 = s

/-! ## `decodeOp` on the arms but `KECCAK` -/

section
open ProverAsm.Model.Shim

theorem getD_rec (w : Nat → Nat) {i : Nat} (hi : i < 12) :
    ((List.range 12).map w).getD i 0 = w i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The words past the first `n` are zero. -/
def ZeroFrom (w : Nat → Nat) (n : Nat) : Prop := ∀ k, n ≤ k → k < 12 → w k = 0

instance (w : Nat → Nat) (n : Nat) : Decidable (ZeroFrom w n) :=
  decidable_of_iff (∀ k < 12, n ≤ k → w k = 0) ⟨fun h k h1 h2 ↦ h k h2 h1, fun h k h2 h1 ↦ h k h1 h2⟩

theorem drop_all_zero (w : Nat → Nat) (n : Nat) :
    (((List.range 12).map w).drop n).all (· == 0) = decide (ZeroFrom w n) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h k h1 h2
    have := h (w k) (by
      rw [List.mem_iff_getElem?]
      refine ⟨k - n, ?_⟩
      rw [List.getElem?_drop, show n + (k - n) = k by omega, List.getElem?_map,
        List.getElem?_range h2]
      rfl)
    simpa using this
  · intro h x hx
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    rw [List.getElem?_drop, List.getElem?_map] at hj
    by_cases hj' : n + j < 12
    · rw [List.getElem?_range hj'] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      subst hj
      simpa using h (n + j) (by omega) hj'
    · rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj

theorem drop_zero_iff (w : Nat → Nat) (n : Nat) :
    (∀ x ∈ ((List.range 12).map w).drop n, x = 0) ↔ ZeroFrom w n := by
  have h := drop_all_zero w n
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff] at h
  rw [← h]
  simp

theorem decodeOp_xor (w : Nat → Nat) (h0 : w 0 = 0) :
    decodeOp ((List.range 12).map w) =
      if w 1 < 2 ^ 32 ∧ w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32 ∧ ZeroFrom w 4 then
        .ok (.xor (w 1) (w 2) (w 3)) else .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide), h0, getD_rec w (show 1 < 12 by decide),
    getD_rec w (show 2 < 12 by decide), getD_rec w (show 3 < 12 by decide)]
  by_cases h1 : w 1 < 4294967296 <;> by_cases h2 : w 2 < 4294967296 <;>
    by_cases h3 : w 3 < 4294967296 <;> by_cases hz : ZeroFrom w 4 <;>
    simp [drop_zero_iff, u32Of, h1, h2, h3, hz, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

theorem decodeOp_mul (w : Nat → Nat) (h0 : w 0 = 1) :
    decodeOp ((List.range 12).map w) =
      if w 1 < 2 ^ 32 ∧ w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32 ∧ ZeroFrom w 4 then
        .ok (.mul (w 1) (w 2) (w 3)) else .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide), h0, getD_rec w (show 1 < 12 by decide),
    getD_rec w (show 2 < 12 by decide), getD_rec w (show 3 < 12 by decide)]
  by_cases h1 : w 1 < 4294967296 <;> by_cases h2 : w 2 < 4294967296 <;>
    by_cases h3 : w 3 < 4294967296 <;> by_cases hz : ZeroFrom w 4 <;>
    simp [drop_zero_iff, u32Of, h1, h2, h3, hz, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

theorem decodeOp_jump (w : Nat → Nat) (h0 : w 0 = 4) :
    decodeOp ((List.range 12).map w) =
      if w 1 < 2 ^ 32 ∧ w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32 ∧ ZeroFrom w 4 then
        .ok (.jump (w 1) (w 2) (w 3)) else .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide), h0, getD_rec w (show 1 < 12 by decide),
    getD_rec w (show 2 < 12 by decide), getD_rec w (show 3 < 12 by decide)]
  by_cases h1 : w 1 < 4294967296 <;> by_cases h2 : w 2 < 4294967296 <;>
    by_cases h3 : w 3 < 4294967296 <;> by_cases hz : ZeroFrom w 4 <;>
    simp [drop_zero_iff, u32Of, h1, h2, h3, hz, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]

theorem decodeOp_set (w : Nat → Nat) (h0 : w 0 = 2) :
    decodeOp ((List.range 12).map w) =
      if w 1 < 2 ^ 32 ∧ ZeroFrom w 5 then
        .ok (.set (w 1) (eOf [w 2, w 3, w 4])) else .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide), h0, getD_rec w (show 1 < 12 by decide),
    getD_rec w (show 2 < 12 by decide), getD_rec w (show 3 < 12 by decide),
    getD_rec w (show 4 < 12 by decide)]
  by_cases h1 : w 1 < 4294967296 <;> by_cases hz : ZeroFrom w 5 <;>
    simp [drop_zero_iff, u32Of, h1, hz, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-- `DerefMode` of a word below `3`. -/
def modeOf : Nat → DerefMode
  | 0 => .cell
  | 1 => .pc
  | _ => .fp

theorem derefIdx_modeOf {n : Nat} (h : n < 3) : derefIdx (modeOf n) = n := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  all_goals rfl

theorem decodeOp_deref (w : Nat → Nat) (h0 : w 0 = 3) :
    decodeOp ((List.range 12).map w) =
      if w 1 < 2 ^ 32 ∧ w 2 < 2 ^ 32 ∧ w 3 < 2 ^ 32 ∧ w 4 < 3 ∧ ZeroFrom w 5 then
        .ok (.deref (w 1) (w 2) (w 3) (modeOf (w 4)))
      else .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide), h0, getD_rec w (show 1 < 12 by decide),
    getD_rec w (show 2 < 12 by decide), getD_rec w (show 3 < 12 by decide),
    getD_rec w (show 4 < 12 by decide)]
  rcases Nat.lt_or_ge (w 4) 3 with h4 | h4
  · have : w 4 = 0 ∨ w 4 = 1 ∨ w 4 = 2 := by omega
    rcases this with h | h | h <;>
    by_cases h1 : w 1 < 4294967296 <;> by_cases h2 : w 2 < 4294967296 <;>
      by_cases h3 : w 3 < 4294967296 <;> by_cases hz : ZeroFrom w 5 <;>
      simp [drop_zero_iff, derefModeOf, modeOf, u32Of, h, h1, h2, h3, hz, bind, Except.bind, pure, Except.pure, throw,
        throwThe, MonadExceptOf.throw]
  · have hn : derefModeOf (w 4) = none := by
      unfold derefModeOf
      split <;> first | rfl | (exfalso; omega)
    simp [hn, show ¬ w 4 < 3 by omega, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- A tag past `5`. -/
theorem decodeOp_bad (w : Nat → Nat) (h0 : 5 < w 0) :
    decodeOp ((List.range 12).map w) = .error badInput := by
  simp only [decodeOp, getD_rec w (show 0 < 12 by decide)]
  split <;> first | omega | rfl

/-! ## `decodeOp` on `KECCAK` -/

theorem u32Of_bind {β : Type} (x : Nat) (k : Nat → Except Nat β) :
    ((ProverAsm.Model.Shim.u32Of x : Except Nat Nat) >>= k) =
      if x < 2 ^ 32 then k x else .error badInput := by
  unfold ProverAsm.Model.Shim.u32Of
  split <;> rfl

theorem ok_bind {α β : Type} (a : α) (k : α → Except Nat β) : (Except.ok a >>= k) = k a := rfl

theorem error_bind {α β : Type} (e : Nat) (k : α → Except Nat β) :
    (Except.error e >>= k) = .error e := rfl


end

end

end ProverX64V3Clmul.Shim.DecodeOp
