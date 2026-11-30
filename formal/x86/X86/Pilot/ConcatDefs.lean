module

public import X86.Pilot.MallocKit
public import X86.Pilot.Memcpy
public import X86.Pilot.ConcatWalks
public import X86.Cfg.Tac

/-!
# `<[&[F128]] as Concat<F128>>::concat`: the contract

`concat(out, slices, n)` (`alloc::slice`): `size = sum of the slices' lengths` (wrapping), `Vec::with_capacity(size)`
(a trap when `16 size` exceeds `isize::MAX - 7`; for `size = 0` the dangling pointer 8, else `malloc(16 size)`, a trap
on null), then `extend_from_slice` of each slice in order (`reserve` when the capacity left is short, which a sum
without overflow never is; `memcpy` of a nonempty slice), and `out = Vec { cap: size, ptr, len }`. LTO made the sum a
loop that runs at least once: the precondition asks `n ≥ 1`, and a sum without overflow, as Rust's capacity check needs.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def srcOf (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat

/-- Slice `i`'s pointer and length, in the array of `&[F128]` at `s`. -/
def ptrAt (d : DataMem) (s : BitVec 64) (i : Nat) : BitVec 64 := word d (s + BitVec.ofNat 64 (16 * i))
def lenWord (d : DataMem) (s : BitVec 64) (i : Nat) : BitVec 64 := word d (s + BitVec.ofNat 64 (16 * i + 8))
def lenAt (d : DataMem) (s : BitVec 64) (i : Nat) : Nat := (lenWord d s i).toNat

/-- The first `j` slices' total length. -/
def pre (d : DataMem) (s : BitVec 64) : Nat → Nat
  | 0 => 0
  | j + 1 => pre d s j + lenAt d s j

/-- Slice `i`'s elements, as bytes. -/
def sliceBytes (d : DataMem) (s : BitVec 64) (i : Nat) : List UInt8 := bytesOf d (ptrAt d s i) (16 * lenAt d s i)

/-- `concat` of the first `n` slices, as bytes. -/
def concat (d : DataMem) (s : BitVec 64) (n : Nat) : List UInt8 := ((List.range n).map (sliceBytes d s)).flatten

/-- The total length. -/
def T (m : MachineData) : Nat := pre m.dmem (srcOf m) (nOf m)

section
variable [AllocModel]

/-- `memcpy`'s red zone. -/
def Zc (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 136

/-- A nonempty slice's elements: data memory, not wrapping, apart from the stack, the red zone and the registry. -/
structure SliceOk (m : MachineData) (p : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem p n
  nw : NoWrap p n
  w : Apart p n (W 96 m) (stack + 104)
  z : Apart p n (Zc m) 48
  g : Apart p n base size

/-- The precondition: `n ≥ 1` (LTO's loop), `16 size ≤ isize::MAX - 7` with `size` the sum of the lengths as a number
(no overflow); the stack `malloc` and the pushes use (`Stk 96`), aligned as at a call, and `memcpy`'s red zone; `out`'s
24 bytes and the array of slices data memory, not wrapping, apart from the stack, the red zone and the registry; each
nonempty slice likewise. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 96 m
  al : (rspOf m).toNat % 16 = 8
  zLo : 136 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (Zc m) 48
  zNw : NoWrap (Zc m) 48
  zG : Apart (Zc m) 48 base size
  n1 : 1 ≤ nOf m
  tot : 16 * T m ≤ 9223372036854775800
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oZ : Apart (outOf m) 24 (Zc m) 48
  oG : Apart (outOf m) 24 base size
  aMap : Mapped m.dmem (srcOf m) (16 * nOf m)
  aNw : NoWrap (srcOf m) (16 * nOf m)
  aW : Apart (srcOf m) (16 * nOf m) (W 96 m) (stack + 104)
  aZ : Apart (srcOf m) (16 * nOf m) (Zc m) 48
  aG : Apart (srcOf m) (16 * nOf m) base size
  sl : ∀ i < nOf m, lenAt m.dmem (srcOf m) i ≠ 0 →
    SliceOk m (ptrAt m.dmem (srcOf m) i) (16 * lenAt m.dmem (srcOf m) i)

/-- The vector's pointer, as `out` holds it after the call. -/
def blk (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)

/-- The block: dangling (8) for `size = 0`, else fresh, 16-byte aligned, `16 size` bytes, in the registry. -/
structure Blk (m : MachineData) (b : BitVec 64) (d : DataMem) : Prop where
  z : T m = 0 → b = BitVec.ofNat 64 8 ∧ Same m.dmem d
  nz : T m ≠ 0 → b ≠ 0 ∧ b.toNat % 16 = 0 ∧ Fresh m.dmem d b (16 * T m) ∧ Adds m.dmem d b (16 * T m)

/-- What the function may write: the block, the registry, the stack below the return address, the red zone. -/
def Out (m : MachineData) (b q : BitVec 64) : Prop :=
  InRange b (16 * T m) q ∨ InRange base size q ∨ InRange (W 96 m) (stack + 96) q ∨ InRange (Zc m) 40 q

/-- The postcondition: `out` is `Vec { cap: size, ptr, len: size }`, `ptr` the block (`Blk`) holding `concat` of the
slices; every byte outside `out` and `Out` as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (T m) ∧ word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (T m) ∧
    Blk m (blk m m') m'.dmem ∧ bytesOf m'.dmem (blk m m') (16 * T m) = concat m.dmem (srcOf m) (nOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Out m (blk m m') q) ∧ Saved m m'

/-- The caller's words: the pushes and the return address, from the frame's base `R 96 m`. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(48, reg m .rbx), (56, reg m .r12), (64, reg m .r13), (72, reg m .r14), (80, reg m .r15), (88, reg m .rbp),
    (96, word m.dmem (rspOf m))]

theorem Blk.keep {m : MachineData} {b : BitVec 64} {d d' : DataMem} (h : Blk m b d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) (hk : Kept d d') : Blk m b d' := by
  have hl : ∀ q, live d' q = live d q := live_eq hf hX
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨h1, h2⟩ := h.z h0
    exact ⟨h1, fun q => (hl q).trans (h2 q)⟩
  · obtain ⟨h1, h2, ⟨f1, f2, f3, f4⟩, a1, a2, a3⟩ := h.nz h0
    exact ⟨h1, h2, ⟨f1, f2, f3.of_kept hk, f4⟩, by rw [hl]; exact a1, fun q hq => (hl q).trans (a2 q hq), a3⟩

end

/-! ## The model -/

theorem pre_mono (d : DataMem) (s : BitVec 64) {j k : Nat} (h : j ≤ k) : pre d s j ≤ pre d s k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hj | hj
    · exact Nat.le_trans (ih (by omega)) (by simp only [pre]; omega)
    · rw [show j = k + 1 by omega]; exact Nat.le_refl _

theorem concat_succ (d : DataMem) (s : BitVec 64) (j : Nat) :
    concat d s (j + 1) = concat d s j ++ sliceBytes d s j := by
  simp only [concat, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem bytesOf_append (d : DataMem) (a : BitVec 64) (x y : Nat) :
    bytesOf d a (x + y) = bytesOf d a x ++ bytesOf d (a + BitVec.ofNat 64 x) y := by
  simp only [bytesOf, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

/-! ## The capacity check -/

/-- Two byte flags ANDed and tested, as the binary decides the capacity check. -/
theorem andflags (x y : BitVec 64) (u v : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(u && v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

/-- The check, over the sum `x`: `x >> 60 = 0` and `16 x < isize::MAX - 6`. -/
def ovf (x : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.bin .shr .W64 x (.lit 60)) (.ite (.cmp .eq .W64
    (.bin .shr .W64 x (.lit 60)) (.lit 0)) (.lit 1) (.lit 0))) (.bin .merge .W8 (.lit 9223372036854775801)
    (.ite (.cmp .ult .W64 (.bin .shl .W64 x (.lit 4)) (.lit 9223372036854775801)) (.lit 1) (.lit 0)))) (.lit 0))

theorem shl4 (v : BitVec 64) : (BinOp.apply .shl .W64 v (BitVec.ofNat 64 4)).toNat = (16 * v.toNat) % 2 ^ 64 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

/-- The check passes for `16 x ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} {x : Sym} (h : 16 * (x.eval env).toNat ≤ 9223372036854775800) :
    (ovf x).eval env = true := by
  have hc : (BitVec.ofNat 64 9223372036854775801).toNat = 9223372036854775801 := rfl
  have hu : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 60)) (BitVec.ofNat 64 0) =
      true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rw [show (x.eval env).ushiftRight 60 = x.eval env >>> 60 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  have hv : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 9223372036854775801) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, shl4, hc, decide_eq_true_eq]
    omega
  simp only [ovf, SBool.eval, Sym.eval]
  rw [Bool.not_eq_true']
  refine (andflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

end

end X86.Pilot.Concat
