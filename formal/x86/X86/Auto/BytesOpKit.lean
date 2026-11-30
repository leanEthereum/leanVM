module

public import X86.Sym.Copy
public import X86.Spec.Word

/-!
# Bytes known at an entry, bytes a leaf copied

Generic facts for a cut that knows memory words (a jump table, a tag) and a leaf that copies a record's fields:
`get_of_wordN` (a word's value gives its bytes, as a known write states them), `byteSrc2`/`copyOk2`/`Match.copy2`
(`Copy.lean`'s copy check, also through `x | y << 32` of a 4-byte load `x`, the compiler's way to pack two `u32`s),
`Match.byteW` (a byte a leaf wrote), `wordN_of_bytes` (a value read back from copied bytes).
-/

namespace X86.Auto

open X86 X86.Sym

@[expose] public section

/-- **A word's bytes from its value.** -/
theorem get_of_wordN {d : DataMem} {a v : BitVec 64} {n : Nat} (hm : Mapped d a n) (hn : n ≤ 8)
    (h : wordN d a n = v) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i) := by
  have hget : ∀ j < n, d.get? (a + BitVec.ofNat 64 j) = some ((d.get? (a + BitVec.ofNat 64 j)).getD 0) := by
    intro j hj
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm j hj)
    rw [hy]
    rfl
  have hl := natOfBytes_lt ((List.range n).map fun j => (d.get? (a + BitVec.ofNat 64 j)).getD 0)
  simp only [List.length_map, List.length_range] at hl
  unfold wordN at h
  rw [loadInt_of_get? _ _ n _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast] at h
  have h8 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hget i hi, ← h, byteOf_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl h8),
    natOfBytes_div _ i (by simp; omega)]
  simp

/-- A 4-byte load `x` and `y` packed as `x | y << 32`: its parts. -/
def orShl? : Sym → Option (Nat × Nat × Sym)
  | .bin .or .W64 (.load r o 4) (.bin .shl .W64 y (.lit 32)) => some (r, o, y)
  | _ => none

theorem orShl?_eq {v : Sym} {r o : Nat} {y : Sym} (h : orShl? v = some (r, o, y)) :
    v = .bin .or .W64 (.load r o 4) (.bin .shl .W64 y (.lit 32)) := by
  unfold orShl? at h
  split at h
  · cases h
    rfl
  · cases h

/-- `byteSrc`, and the bytes of a packed pair. -/
def byteSrc2 (v : Sym) (t : Nat) : Option (Nat × Nat) :=
  match orShl? v with
  | some (r, o, y) => if t < 4 then some (r, o + t) else if t < 8 then byteSrc y (t - 4) else none
  | none => byteSrc v t

/-- `copyOk` with `byteSrc2`. -/
def copyOk2 (ws : List Write) (d dOff s sOff n : Nat) : Bool :=
  (List.range n).all fun i => match findWrite d (dOff + i) ws with
    | some (v, t) => byteSrc2 v t == some (s, sOff + i)
    | none => false

theorem byteOf_orShl {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) {t : Nat} (h8 : t < 8) :
    byteOf (x ||| y <<< 32) t = if t < 4 then byteOf x t else byteOf y (t - 4) := by
  split
  · apply byteOf_congr
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 8 * t + i < 32 by omega]
  · rename_i ht
    apply byteOf_congr
    intro i hi
    have hx0 : x.getLsbD (8 * t + i) = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hx0, Bool.false_or]
    simp [show ¬(8 * t + i < 32) by omega, show 8 * t + i < 64 by omega,
      show 8 * t + i - 32 = 8 * (t - 4) + i by omega]

variable [Labels] {env : Env}

omit [Labels] in
theorem load4_lt (r o : Nat) : (env.load r o 4).toNat < 2 ^ 32 := by
  unfold Env.load
  have hl := natOfBytes_lt ((List.range 4).map fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0)
  simp only [List.length_map, List.length_range] at hl
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hl

theorem byteSrc2_eval {v : Sym} {t r o : Nat} (h : byteSrc2 v t = some (r, o)) :
    byteOf (v.eval env) t = (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0 := by
  unfold byteSrc2 at h
  split at h
  · rename_i r' o' y hv
    rw [orShl?_eq hv]
    have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs]
    split at h
    · rename_i ht
      cases h
      rw [byteOf_orShl (load4_lt _ _) (by omega)]
      simp only [ht, ↓reduceIte]
      exact byteOf_load ht (by decide)
    · rename_i ht
      split at h
      · rename_i h8
        rw [byteOf_orShl (load4_lt r' o') h8]
        simp only [ht, ↓reduceIte]
        exact byteSrc_eval h
      · cases h
  · exact byteSrc_eval h

/-- **A copy**, `Match.copy` through packed pairs. -/
theorem Match.copy2 {S : SState} {m : MachineData} (hm : Match env S m) {d dOff s sOff n : Nat}
    (h : copyOk2 S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : env.regions[d]? = some (bd, szd)) (hdn : dOff + n ≤ szd) (hs : env.regions[s]? = some (bs, szs))
    {i : Nat} (hi : i < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dOff + i)) =
      some ((env.mem0.get? (bs + BitVec.ofNat 64 (sOff + i))).getD 0) := by
  rw [hm.mem d bd szd hd (dOff + i) (by omega)]
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold memByte
  split at hc
  · rename_i v t hf
    simp only [hf]
    rw [beq_iff_eq] at hc
    rw [byteSrc2_eval hc, Env.base_eq hs]
  · cases hc

/-- **A byte a leaf wrote.** -/
theorem Match.byteW {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (ho : o < sz) {v : Sym} {t : Nat} (hf : findWrite r o S.mem = some (v, t)) :
    m.dmem.get? (b + BitVec.ofNat 64 o) = some (byteOf (v.eval env) t) := by
  rw [hm.mem r b sz hb o ho]
  unfold memByte
  rw [hf]

omit [Labels] in
/-- **A value read back from copied bytes.** -/
theorem wordN_of_bytes {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0))
    (hm : Mapped d a n) : wordN d' a' n = wordN d a n := by
  have hget : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hy]
    rfl
  unfold wordN
  rw [loadInt_of_get? _ _ n _ h, loadInt_of_get? _ _ n _ hget]

end

end X86.Auto
