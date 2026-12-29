module

public import ProverAsm.Bus.X64.LayoutOf.Body.SegA
public import ProverAsm.Bus.X64.LayoutOf.Body.Blocks
public import ProverAsm.Bus.X64.LayoutOf.Body.CutsB
public import ProverAsm.Bus.X64.LayoutOf.Body.Calls
public import ProverAsm.Model.Layout.LayoutOf
import Elf.X64.Sym.LinSound
import ProverAsm.Heavy

/-!
# `layout_of`'s body: what its ghosts are

- `Gh rows L c g`: `taus`, the pointers `L` aligned, the words `c` known;
- `pow_step`, `exp_eval`: the arithmetic of `g_pow`'s loop, which multiplies by the square of the square;
- `bytecodeCoords`: `bytecode_block`'s coordinates from its return.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.FieldE (mul64 square64 kOf kOf_mul64 kOf_square64)
open ProverX64V3Clmul.Field.Inv (sqT mulT eval_sqT eval_mulT sqP_eq)
open ProverAsm.Model.Layout (Coord bytecodeBlock Block)
open LeanVM.Parameters (K)

set_option Elab.async false

@[expose] public section

/-- **The ghosts' values**: `taus`; the pointers of `L` aligned; each word of `c` with its value. -/
def Gh (rows : Vector Nat 6) (L : List Nat) (c : List (Nat × Nat)) (g : Nat → BitVec 64) : Prop :=
  Taus rows g ∧ (∀ j ∈ L, Al8 (g j)) ∧ ∀ q ∈ c, (g q.1).toNat = q.2

/-- The ghosts that `Gh` reads. -/
def ghJ (L : List Nat) (c : List (Nat × Nat)) : List Nat := [70, 71, 72, 73, 74, 75] ++ L ++ c.map (·.1)

/-- The power's word. -/
def Pw (lb : Nat) (g : Nat → BitVec 64) : Prop := kOf (g 51) = LeanVM.Parameters.g ^ (2 ^ lb - 1)

/-- The loop's invariant, at the exponent `e`. -/
def Lp (lb e : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 50).toNat = e ∧ e ≠ 0 ∧ kOf (g 51) * kOf (g 52) ^ e = LeanVM.Parameters.g ^ (2 ^ lb - 1)

end

public section

section
variable {rows : Vector Nat 6} {L : List Nat} {c : List (Nat × Nat)} {g g' : Nat → BitVec 64}

theorem Gh.congr (h : Gh rows L c g) (hg : ∀ j ∈ ghJ L c, g' j = g j) : Gh rows L c g' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hg (70 + j) ?_]
    · exact h1 j hj
    · have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      unfold ghJ
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [hg j (by unfold ghJ; simp [hj])]
    exact h2 j hj
  · rw [hg q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))]
    exact h3 q hq

theorem Gh.al (h : Gh rows L c g) {j : Nat} (hj : Al8 (g j)) : Gh rows (j :: L) c g :=
  ⟨h.1, List.forall_mem_cons.mpr ⟨hj, h.2.1⟩, h.2.2⟩

theorem Gh.wd (h : Gh rows L c g) {j v : Nat} (hj : (g j).toNat = v) : Gh rows L ((j, v) :: c) g :=
  ⟨h.1, h.2.1, List.forall_mem_cons.mpr ⟨hj, h.2.2⟩⟩

end

/-! ## The power's loop -/

/-- A shift right by one, as `shrdq $1` from a zero high word gives it. -/
theorem half_eval (x : BitVec 64) : TernOp.apply .shrd .W64 x (BitVec.ofNat 64 0) (BitVec.ofNat 64 1) = x >>> 1 := by
  rw [Lin.shrd_eq x _ _ (s := 1) rfl (by decide) (by decide)]
  simp

theorem half_toNat (x : BitVec 64) : (x >>> 1).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

/-- The test of the low bit. -/
theorem odd_test (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0) :=
        by
  have h : BinOp.apply .and .W8 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat % 2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Width.bits]
    have h1 : 1 % 2 ^ 64 % 2 ^ 8 = 2 ^ 1 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h <;> rw [h] <;> decide

theorem zero_test (x : BitVec 64) : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ BitVec.eq_of_toNat_eq (by rw [h]; rfl)⟩

/-- One round on an even exponent. -/
theorem pow_even {r b : BitVec 64} {e : Nat} (h : e % 2 = 0) :
    kOf r * kOf (square64 b) ^ (e / 2) = kOf r * kOf b ^ e := by
  rw [kOf_square64, ← pow_mul, show 2 * (e / 2) = e by omega]

/-- One round on an odd exponent. -/
theorem pow_odd {r b : BitVec 64} {e : Nat} (h : e % 2 = 1) :
    kOf (mul64 r b) * kOf (square64 b) ^ (e / 2) = kOf r * kOf b ^ e := by
  rw [kOf_square64, kOf_mul64, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

/-- The exponent at the loop's entry. -/
theorem exp_eval {x : BitVec 64} (h : x.toNat ≤ 31) : (UnOp.apply .not .W32 (BinOp.apply .shl .W32
    (BitVec.ofNat 64 4294967295) (BinOp.apply .and .W32 x (BitVec.ofNat 64 31)))).toNat = 2 ^ x.toNat - 1 := by
  have key : ∀ l : Fin 32, (UnOp.apply .not .W32 (BinOp.apply .shl .W32 (BitVec.ofNat 64 4294967295)
      (BinOp.apply .and .W32 (BitVec.ofNat 64 l.val) (BitVec.ofNat 64 31)))).toNat = 2 ^ l.val - 1 := by decide +kernel
  have := key ⟨x.toNat, by omega⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

/-- The test that skips the loop. -/
theorem skip_test {x : BitVec 64} (h : x.toNat ≤ 31) : CmpOp.apply .eq .W32
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 31)) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  have key : ∀ l : Fin 32, CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 l.val) (BitVec.ofNat 64 31))
      (BitVec.ofNat 64 0) = decide (l.val = 0) := by decide +kernel
  have := key ⟨x.toNat, by omega⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

/-- `1 << log_mem`. -/
theorem shl_eval {x : BitVec 64} (h : x.toNat ≤ 32) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat := by
  have key : ∀ l : Fin 33, (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 l.val)).toNat = 2 ^ l.val := by
    decide +kernel
  have := key ⟨x.toNat, by omega⟩
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using this

/-! ## The coordinates of `bytecode_block` -/

/-- A `Const` count's or a `Col` count's coordinate from its 32 bytes. -/
theorem cnt_word {d d1 : DataMem} {q b : BitVec 64} {o v : Nat}
    (h : BytesAt d q (NativeRustcX64.bytesOf d1 b 32)) (ho : o + 8 ≤ 32) (hv : UsizeAt d1 (off b o) v) :
    UsizeAt d (off q o) v := ProverAsm.Bus.X64.UsizeAt.of_bytesOf h ho hv

/-- **The bytecode's `Block`**, from the closure's return. -/
theorem bytecodeCoords {d : DataMem} {q : BitVec 64} {cnt : List UInt8} {c : Coord} {lb : Nat}
    (h : LayoutOf.Bytecode.BlockCoordsAt d q cnt) (hc : LCoordAt d (off q 64) c) :
    LCoordsAt d q (bytecodeBlock lb c).coords := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  have hl : (bytecodeBlock lb c).coords = [.const LeanVM.Protocol.Verifier.sepBytecode.c0, .index, c, .pub 3, .pub 4,
    .pub 5, .pub 6, .pub 7, .pub 8, .pub 9, .pub 10, .pub 11, .pub 12, .pub 13, .pub 14, .pub 15] := rfl
  have hp : ∀ s < 13, LCoordAt d (off q (32 * (3 + s))) (.pub (3 + s)) := fun s hs ↦ by
    obtain ⟨a, b⟩ := h5 s hs
    refine pubAt ?_ ?_
    · rw [show 32 * (3 + s) = 96 + 32 * s by omega]
      exact a
    · rw [off_off, show 32 * (3 + s) + 8 = 104 + 32 * s by omega]
      exact b
  rw [hl]
  refine lcoordsAt_of fun i hi ↦ ?_
  simp only [List.length_cons, List.length_nil] at hi
  match i, hi with
  | 0, _ =>
    rw [show off q (32 * 0) = q from BitVec.add_zero q]
    exact constAt h1 h2 (by decide +kernel)
  | 1, _ => exact indexAt h3
  | 2, _ => exact hc
  | s + 3, hs =>
    have := hp s (by omega)
    rw [Nat.add_comm 3 s] at this
    have hs' : s < 13 := by omega
    interval_cases s <;> exact this

end

#guard_axioms bytecodeCoords
#guard_axioms exp_eval

end ProverAsm.Bus.X64.LayoutOf.Body
