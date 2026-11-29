module

public import X86.Sym.Facts
public import X86.Spec.Word

/-!
# Byte assemblies

A word the executor builds from bytes, where a load overlaps byte writes (`assemble`): `b₀ + (b₁ + (...) << 8) << 8`,
little-endian, as `chainS` writes it. `eval_chainS` gives its value as `Nat.ofBytes` of the bytes' values, `word_eq`
a word of memory the same way, so a word with a byte changed (a padding byte `xorb` set) compares byte by byte.
-/

namespace X86.Sym

@[expose] public section

/-- The executor's little-endian assembly of byte values. -/
def chainS : List Sym → Sym
  | [] => .lit 0
  | [b] => b
  | b :: bs => .bin .add .W64 b (.bin .shl .W64 (chainS bs) (.lit 8))

/-- A byte XORed with a literal, as `xorb` leaves it. -/
def xorByteS (b : Sym) (c : Nat) : Sym := .un (.bytes 0 1) .W64 (.bin .xor .W8 b (.lit c))

theorem toNat_uint8_ofNat : ∀ x < 256, (UInt8.ofNat x).toNat = x := by decide +kernel

variable [Labels]

theorem eval_chainS (E : Env) : ∀ (bs : List Sym), (∀ b ∈ bs, (b.eval E).toNat < 256) →
    (chainS bs).eval E = BitVec.ofNat 64 (Nat.ofBytes (bs.map fun b => UInt8.ofNat (b.eval E).toNat))
  | [], _ => rfl
  | [b], h => by
    have hb := h b (by simp)
    apply BitVec.eq_of_toNat_eq
    simp only [chainS, List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, Nat.zero_mul,
      Nat.zero_add, toNat_uint8_ofNat _ hb, BitVec.toNat_ofNat]
    omega
  | b :: b' :: bs, h => by
    have hb := h b (by simp)
    have ih := eval_chainS E (b' :: bs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hlt := X86.Sym.natOfBytes_lt ((b' :: bs).map fun b => UInt8.ofNat (b.eval E).toNat)
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .add .W64 (b.eval E) (BinOp.apply .shl .W64 ((chainS (b' :: bs)).eval E)
      (BitVec.ofNat 64 8))).toNat = _
    rw [ih]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 8) = 8 from rfl,
      BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show ∀ (g : Sym → UInt8) (l : List Sym), Nat.ofBytes ((b :: l).map g) = Nat.ofBytes (l.map g) * 256 +
      (g b).toNat from fun _ _ => rfl, toNat_uint8_ofNat _ hb]
    omega

theorem eval_xorByteS (E : Env) (b : Sym) (c : Nat) :
    (xorByteS b c).eval E = BitVec.ofNat 64 ((b.eval E).toNat % 256 ^^^ c % 256) := by
  apply BitVec.eq_of_toNat_eq
  simp only [xorByteS, Sym.eval, UnOp.apply, BinOp.apply, bytesOf, low, ext, Width.bits, BitVec.toNat_ofNat,
    BitVec.toNat_setWidth, BitVec.toNat_xor]
  rw [Nat.mod_mod_of_dvd c (show 2 ^ 8 ∣ 2 ^ 64 by decide)]
  have hlt : (b.eval E).toNat % 2 ^ 8 ^^^ c % 2 ^ 8 < 2 ^ 8 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one] at hlt ⊢
  omega

theorem eval_xorByteS_lt (E : Env) (b : Sym) (c : Nat) : ((xorByteS b c).eval E).toNat < 256 := by
  simp only [xorByteS, Sym.eval, UnOp.apply, bytesOf, BitVec.toNat_ofNat]
  omega

end

end X86.Sym

namespace X86

open X86.Sym

@[expose] public section

/-- A one-byte load of a machine environment: the byte there. -/
theorem eval_load1 [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {r : Nat} {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (o : Nat) :
    (Sym.load r o 1).eval (Env.ofMachine m R vars ret) =
      BitVec.ofNat 64 ((m.dmem.get? (b + BitVec.ofNat 64 o)).getD 0).toNat := by
  show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun i =>
    (m.dmem.get? ((Env.ofMachine m R vars ret).base r + BitVec.ofNat 64 (o + i))).getD 0)) = _
  rw [Env.base_eq (b := b) (n := sz) hr]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
    Int.zero_mul, Int.zero_add, Nat.add_zero, BitVec.ofInt_natCast]

/-- A mapped word: the little-endian value of its bytes. -/
theorem word_eq {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    word d a = BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => (d.get? (a + BitVec.ofNat 64 t)).getD 0)) := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]

end

end X86
