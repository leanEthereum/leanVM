module

public import X86.Pilot.NewCall0SKit12
public import X86.Pilot.NewCall0XKit11

/-!
# `__aggregate_with`'s witness task (`New_call`): `ADRS` from a walk's stores

`bytes_adrs`, `adrs_eq`: an address's 32 bytes from its six fields' bytes. `bytes4_word`: a word's first four bytes.
The arithmetic of the stored fields: `shl_nat`, `add32`, `leafS_lt`. `fcur_succ`: a FORS node over its children.
-/

namespace X86.Pilot.NewCall0SKit13

open X86 X86.Sym X86.Model X86.Pilot.NewCall0XModel X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SBytes

@[expose] public section

theorem bytes_adrs (d : DataMem) (a : BitVec 64) :
    bytesOf d a 32 = bytesOf d a 8 ++ bytesOf d (a + BitVec.ofNat 64 8) 8 ++ bytesOf d (a + BitVec.ofNat 64 16) 4 ++
      bytesOf d (a + BitVec.ofNat 64 20) 4 ++ bytesOf d (a + BitVec.ofNat 64 24) 4 ++
      bytesOf d (a + BitVec.ofNat 64 28) 4 := by
  rw [← bytesOf_add d a 8 8, ← bytesOf_add d a 16 4, ← bytesOf_add d a 20 4, ← bytesOf_add d a 24 4,
    ← bytesOf_add d a 28 4]

/-- **An address from its fields**. -/
theorem adrs_eq {d : DataMem} {a : BitVec 64} {L T t K A B : Nat} (h0 : bytesOf d a 8 = be32 L ++ [0, 0, 0, 0])
    (h1 : bytesOf d (a + BitVec.ofNat 64 8) 8 = be64 T) (h2 : bytesOf d (a + BitVec.ofNat 64 16) 4 = be32 t)
    (h3 : bytesOf d (a + BitVec.ofNat 64 20) 4 = be32 K) (h4 : bytesOf d (a + BitVec.ofNat 64 24) 4 = be32 A)
    (h5 : bytesOf d (a + BitVec.ofNat 64 28) 4 = be32 B) : bytesOf d a 32 = adrs L T t K A B := by
  rw [bytes_adrs, h0, h1, h2, h3, h4, h5]
  rfl

/-- A mapped word's first four bytes. -/
theorem bytes4_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    bytesOf d a 4 = (List.range 4).map (byteOf (word d a)) :=
  List.map_congr_left fun t ht => by
    rw [get?_of_word hm (by have := List.mem_range.mp ht; omega)]
    rfl

/-- A 64-bit left shift that does not overflow. -/
theorem shl_nat {e s : Nat} (he : e * 2 ^ s < 2 ^ 64) (hs : s < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 e) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (e * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  have he' : e < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right e (Nat.two_pow_pos s)) he
  simp only [BinOp.apply, shiftCount, shiftMask, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hs8 : s % 2 ^ 64 % 2 ^ 8 = s := by
    rw [Nat.mod_eq_of_lt (by omega_only [hs]), Nat.mod_eq_of_lt (by omega_only [hs])]
  rw [hs8, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.mod_eq_of_lt (show s < 2 ^ 6 by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt he]

/-- A 32-bit sum that does not overflow. -/
theorem add32 {a b : Nat} (h : a + b < 2 ^ 32) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fold_bits_lt (f : Nat → Nat) (hf : ∀ j, f j < 2) :
    ∀ n, (List.range n).foldl (fun v j => 2 * v + f j) 0 < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
    have := fold_bits_lt f hf n
    have := hf n
    omega

theorem leafS_lt (d : DataMem) (T : BitVec 64) (c : Nat) : leafS d T c < 1024 :=
  fold_bits_lt _ (fun _ => Nat.mod_lt _ (by decide)) 10

theorem fcur_succ (d : DataMem) (T : BitVec 64) (c n : Nat) :
    fcur d T c (n + 1) = fnode d T c (n + 1) (leafS d T c / 2 ^ (n + 1))
      ((fkids d T c (fcur d T c n) n).1 ++ (fkids d T c (fcur d T c n) n).2) := by
  rw [fcur, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

end

end X86.Pilot.NewCall0SKit13
