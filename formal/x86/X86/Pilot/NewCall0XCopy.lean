module

public import X86.Sym.Copy

/-!
# Bytes moved, through byte assemblies

`Sym.byteSrc` extended by the forms the generator leaves for an unaligned copy's merged word: a byte picked out of a
value (`.un (.bytes k 1)`), and a byte added under another value shifted by eight (`a + (b << 8)`, `a` a byte).
`copyX` is `copyOk` over it; `Match.copyX` makes it a fact about memory.
-/

namespace X86.Pilot.NewCall0XCopy

open X86 X86.Sym

@[expose] public section

/-- The value is one byte picked out of another. -/
def isByte : Sym → Bool
  | .un (.bytes _ 1) _ _ => true
  | _ => false

/-- Byte `t` of `v` as a byte of a region's initial memory, through `byteSrc`'s forms and byte assemblies. -/
def byteSrcX : Sym → Nat → Option (Nat × Nat)
  | .un (.bytes k 1) _ x, t => if t = 0 then byteSrcX x k else none
  | .bin .add .W64 a (.bin .shl .W64 b (.lit 8)), t =>
    if isByte a then (if t = 0 then byteSrcX a 0 else if t < 8 then byteSrcX b (t - 1) else none) else none
  | v, t => byteSrc v t

/-- `copyOk` over `byteSrcX`. -/
def copyX (ws : List Write) (d dOff s sOff n : Nat) : Bool :=
  (List.range n).all fun i => match findWrite d (dOff + i) ws with
    | some (v, t) => byteSrcX v t == some (s, sOff + i)
    | none => false

theorem byteOf_bytes1 (x : BitVec 64) (k : Nat) : byteOf (X86.Sym.bytesOf x k 1) 0 = byteOf x k := by
  rw [byteOf_mod, byteOf_mod, X86.Sym.bytesOf, BitVec.toNat_ofNat]
  congr 1
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show 2 ^ (8 * 1) = 256 from rfl]
  have := Nat.mod_lt (x.toNat / 2 ^ (8 * k)) (show 0 < 256 by decide)
  rw [Nat.mod_eq_of_lt (show x.toNat / 2 ^ (8 * k) % 256 < 2 ^ 64 by omega), Nat.mod_mod]

theorem asm_toNat {A B : BitVec 64} (hA : A.toNat < 256) :
    (A + B <<< 8).toNat = A.toNat + 256 * (B.toNat % 2 ^ 56) := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h1 : B.toNat * 2 ^ 8 % 2 ^ 64 = 256 * (B.toNat % 2 ^ 56) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 56 * 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl, Nat.mul_mod_mul_right,
      Nat.mul_comm]
  rw [h1]
  have := Nat.mod_lt B.toNat (show 0 < 2 ^ 56 by decide)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem byteOf_asm0 {A B : BitVec 64} (hA : A.toNat < 256) : byteOf (A + B <<< 8) 0 = byteOf A 0 := by
  rw [byteOf_mod, byteOf_mod, asm_toNat hA]
  congr 1
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

theorem byteOf_asm {A B : BitVec 64} (hA : A.toNat < 256) {t : Nat} (ht : t < 7) :
    byteOf (A + B <<< 8) (t + 1) = byteOf B t := by
  rw [byteOf_mod, byteOf_mod, asm_toNat hA]
  congr 1
  have e1 : 2 ^ (8 * (t + 1)) = 256 * 2 ^ (8 * t) := by
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
  rw [e1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hA, Nat.zero_add]
  have e2 : 2 ^ 56 = 2 ^ (8 * t) * (256 * 2 ^ (48 - 8 * t)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    omega
  rw [e2, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

variable [Labels] {env : Env}

/-- **A byte `byteSrcX` places is that byte of initial memory.** -/
theorem byteSrcX_eval {v : Sym} {t r o : Nat} (h : byteSrcX v t = some (r, o)) :
    byteOf (v.eval env) t = (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0 := by
  unfold byteSrcX at h
  split at h
  · rename_i k w x
    split at h
    · rename_i ht
      subst ht
      rw [← byteSrcX_eval h]
      exact byteOf_bytes1 _ _
    · cases h
  · rename_i a b
    split at h
    · rename_i ha
      have hA : (a.eval env).toNat < 256 := by
        match a, ha with
        | .un (.bytes _ 1) _ _, _ =>
          show (X86.Sym.bytesOf _ _ 1).toNat < 256
          rw [X86.Sym.bytesOf, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
      have ev : (Sym.bin .add .W64 a (.bin .shl .W64 b (.lit 8))).eval env = a.eval env + b.eval env <<< 8 := by
        show BinOp.apply .add .W64 (a.eval env) (BinOp.apply .shl .W64 (b.eval env) (BitVec.ofNat 64 8)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
      rw [ev]
      split at h
      · rename_i ht
        subst ht
        rw [byteOf_asm0 hA]
        exact byteSrcX_eval h
      · split at h
        · rename_i ht0 ht
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [byteOf_asm hA (by omega)]
          exact byteSrcX_eval h
        · cases h
    · cases h
  · exact byteSrc_eval h

/-- **A copy**: where `copyX` holds of a state's writes, each byte of the destination range is the source range's
byte in initial memory. -/
theorem Match.copyX {S : SState} {m : MachineData} (hm : Match env S m) {d dOff s sOff n : Nat}
    (h : copyX S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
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
    rw [byteSrcX_eval hc, Env.base_eq hs]
  · cases hc

end

end X86.Pilot.NewCall0XCopy
