module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Kit

/-!
# `decode_hint`'s arm `AllocArm`: the copy of `vec_with`'s result

After `vec_with`, `.LBB18_10` copies the result's 24 bytes from the frame's `8` to its `32` in four
moves (`movq`, `movl`, an unaligned `movq`, `movl`). The walk writes them as pieces of the result's
words: the first word, the low `u32` of the second (`bytes 0 4`), the eight bytes from the second's
byte `4` (`cpMid`, byte by byte), the high `u32` of the third (`bytes 4 4`). `byteOf_cat0`, `byteOf_catS` and
`byteOf_bytes` read a byte of such a piece; `vecAt_copy` gives the copied `Vec`'s words.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)

set_option Elab.async false

@[expose] public section

/-- A byte `a` and the bytes `r` above it, little-endian (`add a (shl r 8)`). -/
def cat (a r : Sym) : Sym := .bin .add .W64 a (.bin .shl .W64 r (.lit 8))

/-- Byte `t` of `x` alone. -/
def b1 (t : Nat) (x : Sym) : Sym := .un (.bytes t 1) .W64 x

/-- The eight bytes from byte `4` of `x`: `x`'s bytes `4` to `7`, then `y`'s `0` to `3`. -/
def cpMid (x y : Sym) : Sym :=
  cat (b1 4 x) (cat (b1 5 x) (cat (b1 6 x) (cat (b1 7 x) (cat (b1 0 y) (cat (b1 1 y)
    (cat (b1 2 y) (b1 3 y)))))))

/-- The copy's pieces at the frame's `32 + t`: the value written and the byte of it. -/
def cpSym (t : Nat) : Sym :=
  if t < 8 then .var 42 else if t < 12 then .un (.bytes 0 4) .W64 (.var 43)
  else if t < 20 then cpMid (.var 43) (.var 44) else .un (.bytes 4 4) .W64 (.var 44)

def cpIdx (t : Nat) : Nat :=
  if t < 8 then t else if t < 12 then t - 8 else if t < 20 then t - 12 else t - 20

end

public section

/-! ## Bytes -/

theorem byteOf_toNat {x y : BitVec 64} {t t' : Nat} (h : x.toNat / 2 ^ (8 * t) % 256 = y.toNat / 2 ^ (8 * t') % 256) :
    byteOf x t = byteOf y t' := by
  unfold byteOf
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  exact h

theorem toNat_bytes [Kraken.Labels] (E : Env) (x : Sym) {s n : Nat} (hn : n ≤ 8) :
    ((Sym.un (.bytes s n) .W64 x).eval E).toNat = (x.eval E).toNat / 2 ^ (8 * s) % 2 ^ (8 * n) := by
  show (NativeRustcX64.Sym.bytesOf (x.eval E) s n).toNat = _
  unfold NativeRustcX64.Sym.bytesOf
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Digit `i` of `v / 256 ^ s` below `256 ^ n` is digit `s + i` of `v`. -/
theorem digit_shift (v s n i : Nat) (hi : i < n) :
    v / 2 ^ (8 * s) % 2 ^ (8 * n) / 2 ^ (8 * i) % 256 = v / 2 ^ (8 * (s + i)) % 256 := by
  have e1 : 2 ^ (8 * n) = 2 ^ (8 * i) * (2 ^ (8 * (n - i - 1)) * 256) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e1, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _),
    Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add]

/-- **A byte of some bytes of `x`** is `x`'s. -/
theorem byteOf_bytes [Kraken.Labels] (E : Env) (x : Sym) {s n i : Nat} (hn : n ≤ 8) (hi : i < n) :
    byteOf ((Sym.un (.bytes s n) .W64 x).eval E) i = byteOf (x.eval E) (s + i) := by
  refine byteOf_toNat ?_
  rw [toNat_bytes E x hn, digit_shift _ _ _ _ hi]

theorem toNat_cat [Kraken.Labels] (E : Env) (a r : Sym) (ha : (a.eval E).toNat < 256) :
    ((cat a r).eval E).toNat = (a.eval E).toNat + 256 * ((r.eval E).toNat % 2 ^ 56) := by
  have hr := (r.eval E).isLt
  show (BinOp.apply .add .W64 (a.eval E) (BinOp.apply .shl .W64 (r.eval E) (BitVec.ofNat 64 8))).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_8, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  rw [show (2 : Nat) ^ 64 = 256 * 2 ^ 56 from rfl, show (2 : Nat) ^ 8 = 256 from rfl,
    Nat.mul_comm _ 256, Nat.mul_mod_mul_left]
  have hX : (r.eval E).toNat % 2 ^ 56 < 2 ^ 56 := Nat.mod_lt _ (by decide)
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right ha _) ?_)
  rw [show 256 + 256 * ((r.eval E).toNat % 2 ^ 56) = 256 * ((r.eval E).toNat % 2 ^ 56 + 1) by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]]
  exact Nat.mul_le_mul_left _ hX

/-- **The low byte of `cat a r`** is `a`'s. -/
theorem byteOf_cat0 [Kraken.Labels] (E : Env) (a r : Sym) (ha : (a.eval E).toNat < 256) :
    byteOf ((cat a r).eval E) 0 = byteOf (a.eval E) 0 := by
  refine byteOf_toNat ?_
  rw [toNat_cat E a r ha]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]

/-- **Byte `j + 1` of `cat a r`** is `r`'s byte `j`, for `j < 7`. -/
theorem byteOf_catS [Kraken.Labels] (E : Env) (a r : Sym) (ha : (a.eval E).toNat < 256) {j : Nat}
    (hj : 0 < j) (hj8 : j < 8) : byteOf ((cat a r).eval E) j = byteOf (r.eval E) (j - 1) := by
  refine byteOf_toNat ?_
  rw [toNat_cat E a r ha]
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha,
    Nat.zero_add, Nat.add_sub_cancel]
  have := digit_shift (r.eval E).toNat 0 7 i (by omega)
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show 8 * 7 = 56 from rfl, Nat.zero_add] at this
  exact this

theorem b1_lt [Kraken.Labels] (E : Env) (t : Nat) (x : Sym) : ((b1 t x).eval E).toNat < 256 := by
  rw [b1, toNat_bytes E x (by decide)]
  exact Nat.mod_lt _ (by decide)

theorem byteOf_b1 [Kraken.Labels] (E : Env) (t : Nat) (x : Sym) :
    byteOf ((b1 t x).eval E) 0 = byteOf (x.eval E) t := by
  rw [b1, byteOf_bytes E x (by decide) (by decide), Nat.add_zero]

/-- **A byte of the copy's middle piece**: `x`'s bytes `4` to `7`, then `y`'s `0` to `3`. -/
theorem byteOf_cpMid [Kraken.Labels] (E : Env) (x y : Sym) {j : Nat} (hj : j < 8) :
    byteOf ((cpMid x y).eval E) j =
      if j < 4 then byteOf (x.eval E) (4 + j) else byteOf (y.eval E) (j - 4) := by
  unfold cpMid
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  all_goals simp (disch := first | exact b1_lt _ _ _ | decide) only [byteOf_cat0, byteOf_catS,
    byteOf_b1, Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, Nat.reduceLT]

/-- **The copy's byte `t`** is byte `t mod 8` of the result's word `t / 8` (ghosts `42` to `44`). -/
theorem byteOf_cp [Kraken.Labels] (E : Env) {t : Nat} (ht : t < 24) :
    byteOf ((cpSym t).eval E) (cpIdx t) = byteOf ((Sym.var (42 + t / 8)).eval E) (t % 8) := by
  unfold cpSym cpIdx
  by_cases h8 : t < 8
  · simp only [h8, ↓reduceIte, Nat.div_eq_of_lt h8, Nat.add_zero, Nat.mod_eq_of_lt h8]
  by_cases h12 : t < 12
  · simp only [h8, h12, ↓reduceIte]
    rw [byteOf_bytes E _ (by decide) (by omega), show 42 + t / 8 = 43 by omega,
      show t % 8 = 0 + (t - 8) by omega]
  by_cases h20 : t < 20
  · simp only [h8, h12, h20, ↓reduceIte]
    rw [byteOf_cpMid E _ _ (by omega)]
    by_cases h16 : t - 12 < 4
    · rw [ite_eq_left h16, show 42 + t / 8 = 43 by omega, show 4 + (t - 12) = t % 8 by omega]
    · rw [ite_eq_right h16, show 42 + t / 8 = 44 by omega, show t - 12 - 4 = t % 8 by omega]
  · simp only [h8, h12, h20, ↓reduceIte]
    rw [byteOf_bytes E _ (by decide) (by omega), show 42 + t / 8 = 44 by omega,
      show 4 + (t - 20) = t % 8 by omega]

/-- **The copied `Vec`**: the frame's 24 bytes from `32` the walk's pieces (`cpSym`) make the
result's words (ghosts `42` to `44`). -/
theorem vecAt_copy [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    {m0 : MachineData} {n : Nat} (hr : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 frameSize, n))
    (hn : 56 ≤ n) (hf : ∀ t < 24, findWrite 0 (32 + t) Sy.mem = some (cpSym t, cpIdx t)) :
    VecAt d.dmem m0 (E.vars 42).toNat (E.vars 43).toNat (E.vars 44).toNat := by
  have hw : ∀ k < 3, fieldOf d.dmem (vecA m0) k = (E.vars (42 + k)).toNat := fun k hk ↦ by
    unfold fieldOf
    refine (wordAt_of_byteOf fun i hi ↦ ?_).2
    simp only [List.length_map, List.length_range] at hi
    have e : vecA m0 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 frameSize + BitVec.ofNat 64 (32 + (8 * k + i)) := by
      rw [addr_add (rspOf m0 - BitVec.ofNat 64 frameSize + 32#64) (8 * k) i,
        show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, addr_add]
    rw [e, hm.mem 0 _ n hr (32 + (8 * k + i)) (by omega)]
    unfold memByte
    rw [hf (8 * k + i) (by omega)]
    dsimp only
    rw [byteOf_cp E (by omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show (8 * k + i) / 8 = k by omega, show (8 * k + i) % 8 = i by omega]
    rfl
  exact ⟨hw 0 (by decide), hw 1 (by decide), hw 2 (by decide)⟩

end

end ProverX64V3Clmul.Shim.DecodeHint
