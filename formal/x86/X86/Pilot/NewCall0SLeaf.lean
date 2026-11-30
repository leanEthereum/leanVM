module

public import X86.Pilot.NewCall0SDig

/-!
# `H_msg`'s leaves and index through the unrolled loops

After `H_msg`'s second call (565) the digest's 64 bytes are the bytes at 336 (the first call's output) and 272 (the
second's) of region 0 (`dOff`). The unrolled loops build FORS tree `c`'s leaf from ten bits by Horner's rule (`horner`
reads the form: each bit `(byte >> s) & 1` of a byte of region 0, `bitSrc`) and the index from bytes 30 to 33
(`idxE`). `lbits c`: the bits leaf `c` reads; `hval` their value.
-/

namespace X86.Pilot.NewCall0SLeaf

open X86 X86.Sym

@[expose] public section

/-- A bit: `(zext(byte k of the word at o) >> s) & 1`; the byte's offset in region 0 and `s`. -/
def bitSrc : Sym → Option (Nat × Nat)
  | .bin .and .W32 (.bin .shr .W64 (.un (.zext .W8) .W32 (.un (.bytes k n) w (.load r o sz))) (.lit s)) (.lit one) =>
    if n = 1 ∧ w = .W64 ∧ r = 0 ∧ sz = 8 ∧ k < 8 ∧ one = 1 ∧ s < 8 then some (o + k, s) else none
  | _ => none

/-- Bits by Horner's rule (`b + 2 r`): the bits, the first the most significant. -/
def horner : Sym → Option (List (Nat × Nat))
  | .bin .add .W64 b (.bin .mul .W64 r (.lit two)) =>
    if two = 2 then (match horner r, bitSrc b with
      | some l, some x => some (l ++ [x])
      | _, _ => none) else none
  | v => (bitSrc v).map fun x => [x]

/-- A bit's value. -/
def bitV (env : Env) (x : Nat × Nat) : Nat :=
  ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 x.1)).getD 0).toNat / 2 ^ x.2 % 2

/-- Bits' value, the first the most significant. -/
def hval (env : Env) (L : List (Nat × Nat)) : Nat := L.foldl (fun v x => 2 * v + bitV env x) 0

/-- The digest's byte `t` in region 0. -/
def dOff (t : Nat) : Nat := if t < 32 then 336 + t else 240 + t

/-- The bits of FORS tree `c`'s leaf. -/
def lbits (c : Nat) : List (Nat × Nat) :=
  (List.range 10).map fun j => (dOff ((10 * c + j) / 8), 7 - (10 * c + j) % 8)

/-- A byte zero-extended: byte `k` of the word at `o`. -/
def zb (k o : Nat) : Sym := .un (.zext .W8) .W32 (.un (.bytes k 1) .W64 (.load 0 o 8))

/-- The index from the digest's bytes 30 to 33. -/
def idxE : Sym :=
  .bin .or .W64 (.bin .and .W32 (.bin .shl .W32 (.bin .or .W64 (.bin .shl .W64 (.bin .or .W64
    (.bin .shl .W64 (zb 6 360) (.lit 8)) (zb 7 360)) (.lit 8)) (zb 0 272)) (.lit 8)) (.lit 67108608)) (zb 1 272)

theorem foldl_bit_le (env : Env) : ∀ (L : List (Nat × Nat)) (v : Nat),
    L.foldl (fun v x => 2 * v + bitV env x) v < (v + 1) * 2 ^ L.length
  | [], v => by simp
  | x :: L, v => by
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have h1 := foldl_bit_le env L (2 * v + bitV env x)
    have h2 : bitV env x < 2 := Nat.mod_lt _ (by decide)
    have h3 : (2 * v + bitV env x + 1) * 2 ^ L.length ≤ (v + 1) * (2 ^ L.length * 2) := by
      rw [Nat.mul_comm (2 ^ L.length) 2, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem hval_lt (env : Env) (L : List (Nat × Nat)) : hval env L < 2 ^ L.length := by
  have := foldl_bit_le env L 0
  unfold hval
  omega

theorem and1_shr (Z : BitVec 64) {s : Nat} (hs : s < 64) :
    (BinOp.apply .and .W32 (BinOp.apply .shr .W64 Z (BitVec.ofNat 64 s)) (BitVec.ofNat 64 1)).toNat =
      Z.toNat / 2 ^ s % 2 := by
  simp only [BinOp.apply, low_W64, ext_W64, NewCall0SDig.sc_lit]
  rw [toNat_ext, show Z.ushiftRight (s % 64) = Z >>> (s % 64) from rfl, Nat.mod_eq_of_lt hs]
  simp only [low, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Width.bits]
  rw [show (1 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod_of_dvd _ (show 2 ^ 1 ∣ 2 ^ 32 by decide)]

theorem or_add (x y n : Nat) (hy : y < 2 ^ n) : (x * 2 ^ n) ||| y = x * 2 ^ n + y := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hy]

theorem mask_eq (x : Nat) : (x * 2 ^ 8) &&& 67108608 = x % 2 ^ 18 * 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (67108608 : Nat) = (2 ^ 18 - 1) * 2 ^ 8 from rfl, Nat.testBit_mul_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (8 ≤ i) <;> cases x.testBit (i - 8) <;> simp

theorem shl64 (x : BitVec 64) (hx : x.toNat < 2 ^ 56) : (BinOp.apply .shl .W64 x (BitVec.ofNat 64 8)).toNat =
    x.toNat * 2 ^ 8 := by
  simp only [BinOp.apply, low_W64, ext_W64, NewCall0SDig.sc_lit, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simp only [Nat.reducePow, Nat.reduceMod] at hx ⊢; omega)

theorem or64 (x y : BitVec 64) {x' : Nat} (hx : x.toNat = x' * 2 ^ 8) (hy : y.toNat < 2 ^ 8) :
    (BinOp.apply .or .W64 x y).toNat = x' * 2 ^ 8 + y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, hx]
  exact or_add _ _ _ hy

theorem shl32 (x : BitVec 64) (hx : x.toNat < 2 ^ 24) : (BinOp.apply .shl .W32 x (BitVec.ofNat 64 8)).toNat =
    x.toNat * 2 ^ 8 := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 8) = 8 := by decide
  simp only [BinOp.apply, hs]
  rw [toNat_ext]
  simp only [low, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq, Width.bits]
  simp only [Nat.reducePow] at hx ⊢
  omega

theorem and32 (x : BitVec 64) {x' : Nat} (hx : x.toNat = x' * 2 ^ 8) (hx' : x.toNat < 2 ^ 32) :
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 67108608)).toNat = x' % 2 ^ 18 * 2 ^ 8 := by
  simp only [BinOp.apply]
  rw [toNat_ext]
  simp only [low, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hx', hx, show 67108608 % 2 ^ 64 % 2 ^ 32 = 67108608 from rfl, mask_eq]

/-- The index's value from its four bytes. -/
theorem idx_val (A B C D : BitVec 64) (ha : A.toNat < 2 ^ 8) (hb : B.toNat < 2 ^ 8) (hc : C.toNat < 2 ^ 8)
    (hd : D.toNat < 2 ^ 8) :
    (BinOp.apply .or .W64 (BinOp.apply .and .W32 (BinOp.apply .shl .W32 (BinOp.apply .or .W64 (BinOp.apply .shl .W64
      (BinOp.apply .or .W64 (BinOp.apply .shl .W64 A (BitVec.ofNat 64 8)) B) (BitVec.ofNat 64 8)) C)
      (BitVec.ofNat 64 8)) (BitVec.ofNat 64 67108608)) D).toNat =
      (A.toNat * 65536 + B.toNat * 256 + C.toNat) % 2 ^ 18 * 256 + D.toNat := by
  have e1 := shl64 A (Nat.lt_of_lt_of_le ha (by decide))
  have e2 := or64 _ B e1 hb
  have e3 := shl64 _ (by rw [e2]; simp only [Nat.reducePow] at ha hb ⊢; omega)
  rw [e2] at e3
  have e4 := or64 _ C e3 hc
  have e5 := shl32 _ (by rw [e4]; simp only [Nat.reducePow] at ha hb hc ⊢; omega)
  rw [e4] at e5
  have e6 := and32 _ e5 (by rw [e5]; simp only [Nat.reducePow] at ha hb hc ⊢; omega)
  rw [or64 _ D e6 hd]
  simp only [Nat.reducePow]
  omega

section
variable [Labels] {env : Env}

omit [Labels] in
theorem zb_toNat {k o : Nat} (hk : k < 8) :
    (UnOp.apply (.zext .W8) .W32 (Sym.bytesOf (env.load 0 o 8) k 1)).toNat =
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + k))).getD 0).toNat := by
  have hb : (Sym.bytesOf (env.load 0 o 8) k 1).toNat =
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + k))).getD 0).toNat := by
    rw [← byteOf_load (env := env) hk (by decide), byteOf_mod, UInt8.toNat_ofNat', Sym.bytesOf, BitVec.toNat_ofNat]
    simp only [Nat.mul_one, Nat.reducePow]
    omega
  simp only [UnOp.apply]
  rw [toNat_ext]
  simp only [low, BitVec.toNat_setWidth, Width.bits]
  rw [hb]
  have := UInt8.toNat_lt ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + k))).getD 0)
  omega

/-- **The index**: from the bytes at 366, 367, 272, 273 of region 0. -/
theorem idxE_eval : (idxE.eval env).toNat =
    ((((env.mem0.get? (env.base 0 + BitVec.ofNat 64 366)).getD 0).toNat * 65536 +
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 367)).getD 0).toNat * 256 +
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 272)).getD 0).toNat) % 2 ^ 18) * 256 +
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 273)).getD 0).toNat := by
  have z : ∀ k o, k < 8 → ((zb k o).eval env).toNat =
      ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + k))).getD 0).toNat := fun k o hk => zb_toNat hk
  have lt : ∀ k o, k < 8 → ((zb k o).eval env).toNat < 2 ^ 8 := fun k o hk => by
    rw [z k o hk]
    exact UInt8.toNat_lt _
  show (BinOp.apply .or .W64 (BinOp.apply .and .W32 (BinOp.apply .shl .W32 (BinOp.apply .or .W64 (BinOp.apply .shl .W64
      (BinOp.apply .or .W64 (BinOp.apply .shl .W64 ((zb 6 360).eval env) (BitVec.ofNat 64 8)) ((zb 7 360).eval env))
      (BitVec.ofNat 64 8)) ((zb 0 272).eval env)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 67108608))
      ((zb 1 272).eval env)).toNat = _
  rw [idx_val _ _ _ _ (lt 6 360 (by decide)) (lt 7 360 (by decide)) (lt 0 272 (by decide)) (lt 1 272 (by decide)),
    z 6 360 (by decide), z 7 360 (by decide), z 0 272 (by decide), z 1 272 (by decide)]

theorem bitSrc_eval {v : Sym} {x : Nat × Nat} (h : bitSrc v = some x) : (v.eval env).toNat = bitV env x := by
  unfold bitSrc at h
  split at h
  · rename_i k n w r o sz s one
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, hk, rfl, hs⟩ := hc
      cases h
      show (BinOp.apply .and .W32 (BinOp.apply .shr .W64 (UnOp.apply (.zext .W8) .W32
        (Sym.bytesOf (env.load 0 o 8) k 1)) (BitVec.ofNat 64 s)) (BitVec.ofNat 64 1)).toNat = _
      rw [and1_shr _ (by omega), zb_toNat hk]
      rfl
    · cases h
  · cases h

omit [Labels] in
theorem hval_snoc (L : List (Nat × Nat)) (x : Nat × Nat) : hval env (L ++ [x]) = 2 * hval env L + bitV env x := by
  unfold hval
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Bits `horner` reads**: their value. -/
theorem horner_eval {v : Sym} {L : List (Nat × Nat)} (h : horner v = some L) (hl : L.length ≤ 60) :
    (v.eval env).toNat = hval env L := by
  unfold horner at h
  split at h
  · rename_i b r two
    split at h
    · rename_i h2
      subst h2
      split at h
      · rename_i _ _ l x hr hb
        cases h
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        have er := horner_eval hr (by omega)
        have eb := bitSrc_eval (env := env) hb
        have hlt := hval_lt env l
        have hbt : bitV env x < 2 := Nat.mod_lt _ (by decide)
        have hp : 2 ^ l.length ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
        show (BinOp.apply .add .W64 (b.eval env) (BinOp.apply .mul .W64 (r.eval env) (BitVec.ofNat 64 2))).toNat = _
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, er, eb]
        rw [hval_snoc]
        have h4 : hval env l < 2 ^ 59 := Nat.lt_of_lt_of_le hlt hp
        simp only [Nat.reducePow, Nat.reduceMod] at h4 ⊢
        omega
      · cases h
    · cases h
  · cases hb : bitSrc v with
    | none => rw [hb] at h; cases h
    | some x =>
      rw [hb] at h
      cases h
      rw [bitSrc_eval hb]
      unfold hval
      simp

end

theorem foldl_congr' {α β : Type} (f g : α → β → α) :
    ∀ (l : List β) (a : α), (∀ a, ∀ b ∈ l, f a b = g a b) → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | b :: l, a, h => by
    rw [List.foldl_cons, List.foldl_cons, h a b List.mem_cons_self]
    exact foldl_congr' f g l _ fun a b hb => h a b (List.mem_cons_of_mem _ hb)

/-- **The leaves' bits**: with the digest's bytes `dg` at `dOff`, leaf `c` of `lbits`. -/
theorem hval_lbits {env : Env} {dg : List UInt8}
    (hd : ∀ t < 64, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (dOff t))).getD 0 = dg.getD t 0) {c : Nat}
    (hc : c < 24) :
    hval env (lbits c) = (List.range 10).foldl (fun v j => 2 * v + NewCall0SModel.dbit dg (10 * c + j)) 0 := by
  unfold hval lbits
  rw [List.foldl_map]
  refine foldl_congr' _ _ _ _ fun v j hj => ?_
  have hj' := List.mem_range.mp hj
  unfold bitV NewCall0SModel.dbit
  dsimp only
  rw [hd _ (by omega)]

end

end X86.Pilot.NewCall0SLeaf
