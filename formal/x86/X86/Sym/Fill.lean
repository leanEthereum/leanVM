module

public import X86.Sym.Copy
public import X86.Sym.Lanes

/-!
# Bytes filled, by reflection

`byteFill x v t`: byte `t` of the symbolic value `v` is byte 0 of `x`, through truncations, zero extensions, narrow
register merges, the shift and OR that double a byte, the multiplication of a zero-extended byte by `0x0101...01`,
and the lanes of a byte broadcast (`vecFill`). `fillOk ws d dOff n x`: bytes `[dOff, dOff + n)` of region `d` after
the writes `ws` are all byte 0 of `x`, which the kernel decides on a literal state; `Match.fill` makes it a fact
about memory. A fill (`memset`) is then one check on a walk's state.
-/

namespace X86.Sym

@[expose] public section

/-- `0x01` repeated over the bytes of `w`. -/
def repByte : Width → Nat
  | .W8 => 0x01
  | .W16 => 0x0101
  | .W32 => 0x01010101
  | .W64 => 0x0101010101010101

mutual
/-- Byte `t` of `v` is byte 0 of `x`. -/
def byteFill (x : Sym) : Sym → Nat → Bool
  | .un op w y, t => (Sym.un op w y == x && t == 0) || (match op with
    | .trunc => t < w.bytes && byteFill x y t
    | .zext w' => t < w'.bytes && t < w.bytes && byteFill x y t
    | _ => false)
  | .bin op w a b, t => (Sym.bin op w a b == x && t == 0) || (match op, w, a, b with
    | .or, .W32, .bin .shl .W32 y (.lit 8), .un (.zext .W8) .W32 z =>
      (t == 0 && byteFill x z 0) || (t == 1 && byteFill x y 0)
    | .mul, w, .un (.zext .W8) w' y, .lit c => t < w.bytes && 8 ≤ w'.bits && c == repByte w && byteFill x y 0
    | .mul, w, .lit c, .un (.zext .W8) w' y => t < w.bytes && 8 ≤ w'.bits && c == repByte w && byteFill x y 0
    | _, _, _, _ => false)
  | .vlane u k, t => (Sym.vlane u k == x && t == 0) || (t < 8 && vecFill x u (8 * k + t))
  | v, t => v == x && t == 0

/-- Byte `i` of the vector `v` is byte 0 of `x`. -/
def vecFill (x : Sym) : VSym → Nat → Bool
  | .un .low w v, i => i < w.bytes && vecFill x v i
  | .un (.broadcast 8) w (.lanes4 a _ _ _), i => i < w.bytes && byteFill x a 0
  | _, _ => false
end

/-- Bytes `[dOff, dOff + n)` of region `d` after the writes `ws` are all byte 0 of `x`. -/
def fillOk (ws : List Write) (d dOff n : Nat) (x : Sym) : Bool :=
  (List.range n).all fun i => match findWrite d (dOff + i) ws with
    | some (v, t) => byteFill x v t
    | none => false

/-- Byte `i` of a vector. -/
def vbyte (y : BitVec 512) (i : Nat) : UInt8 := UInt8.ofNat (y.toNat / 2 ^ (8 * i))

theorem vbyte_congr {x y : BitVec 512} {t t' : Nat}
    (h : ∀ i < 8, x.getLsbD (8 * t + i) = y.getLsbD (8 * t' + i)) : vbyte x t = vbyte y t' := by
  unfold vbyte
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat']
  apply Nat.eq_of_testBit_eq
  intro i
  try simp only [show (256 : Nat) = 2 ^ 8 from rfl]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    rw [Nat.add_comm i, Nat.add_comm i]
    exact h i hi
  · simp [hi]

theorem byteOf_vbyte {x : BitVec 64} {y : BitVec 512} {t i : Nat}
    (h : ∀ j < 8, x.getLsbD (8 * t + j) = y.getLsbD (8 * i + j)) : byteOf x t = vbyte y i := by
  rw [byteOf_mod]
  unfold vbyte
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]
  apply Nat.eq_of_testBit_eq
  intro j
  try simp only [show (256 : Nat) = 2 ^ 8 from rfl]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    rw [Nat.add_comm j, Nat.add_comm j]
    exact h j hj
  · simp [hj]

theorem mul_rep_byte64 : ∀ b < 256, ∀ t < 8,
    UInt8.ofNat (b * 0x0101010101010101 % 2 ^ 64 / 2 ^ (8 * t)) = UInt8.ofNat b := by decide +kernel

theorem mul_rep_byte32 : ∀ b < 256, ∀ t < 4,
    UInt8.ofNat (b * 0x01010101 % 2 ^ 32 / 2 ^ (8 * t)) = UInt8.ofNat b := by decide +kernel

theorem mul_rep_byte16 : ∀ b < 256, ∀ t < 2,
    UInt8.ofNat (b * 0x0101 % 2 ^ 16 / 2 ^ (8 * t)) = UInt8.ofNat b := by decide +kernel

theorem mul_rep_byte : ∀ w : Width, ∀ b < 256, ∀ t < w.bytes,
    UInt8.ofNat (b * repByte w % 2 ^ w.bits / 2 ^ (8 * t)) = UInt8.ofNat b := by
  intro w
  cases w
  · intro b hb t ht
    obtain rfl : t = 0 := by simp [Width.bytes] at ht; omega
    simp only [repByte, Width.bits, Nat.mul_one, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt hb]
  · exact mul_rep_byte16
  · exact mul_rep_byte32
  · exact mul_rep_byte64

/-! ## The shapes' bytes -/

theorem byte_or_shl (y z : BitVec 64) :
    byteOf (ext .W32 (low .W32 (ext .W32 (low .W32 y <<< shiftCount .W32 (BitVec.ofNat 64 8))) |||
      low .W32 (ext .W32 ((low .W8 z).zeroExtend Width.W32.bits)))) 0 = byteOf z 0 ∧
    byteOf (ext .W32 (low .W32 (ext .W32 (low .W32 y <<< shiftCount .W32 (BitVec.ofNat 64 8))) |||
      low .W32 (ext .W32 ((low .W8 z).zeroExtend Width.W32.bits)))) 1 = byteOf y 0 := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 8) = 8 := by decide
  rw [hs]
  constructor
  · apply byteOf_congr
    intro i hi
    simp [ext, low, Width.bits, hi, show i < 32 by omega, show i < 64 by omega]
  · apply byteOf_congr
    intro i hi
    simp [ext, low, Width.bits, show 8 + i < 32 by omega, show 8 + i < 64 by omega, show i < 64 by omega,
      show ¬(8 + i < 8) by omega]

theorem byte_vlane (u : BitVec 512) (k t : Nat) (ht : t < 8) :
    byteOf (u.extractLsb' (64 * k) 64) t = vbyte u (8 * k + t) := by
  apply byteOf_vbyte
  intro j hj
  rw [BitVec.getLsbD_extractLsb']
  simp only [show 8 * t + j < 64 by omega, decide_true, Bool.true_and]
  congr 1
  omega

theorem vbyte_low (w : AvxWidth) (x : BitVec 512) {i : Nat} (hi : i < w.bytes) :
    vbyte (vext w (vlow w x)) i = vbyte x i := by
  apply vbyte_congr
  intro j hj
  have hb : 8 * i + j < w.bits := by cases w <;> simp [AvxWidth.bits, AvxWidth.bytes] at hi ⊢ <;> omega
  simp [vext, vlow, BitVec.take, hb, show 8 * i + j < 512 by cases w <;>
    simp [AvxWidth.bits] at hb ⊢ <;> omega]

theorem vbyte_bcast (w : AvxWidth) (L : BitVec 512) (a : BitVec 64) (hL : ∀ j < 64, L.getLsbD j = a.getLsbD j)
    {i : Nat} (hi : i < w.bytes) :
    vbyte (vext w (BitVec.ofLanes w.bits 8 fun _ => (vlow .W128 L).take 8)) i = byteOf a 0 := by
  refine (byteOf_vbyte fun j hj => ?_).symm
  have hb : 8 * i + j < w.bits := by cases w <;> simp [AvxWidth.bits, AvxWidth.bytes] at hi ⊢ <;> omega
  have hle : w.bits / 8 * 8 ≤ w.bits := Nat.div_mul_le_self _ _
  have hlt : 8 * i + j < w.bits / 8 * 8 := by cases w <;> simp [AvxWidth.bits] at hb ⊢ <;> omega
  have hdiv : (8 * i + j) / 8 = i := by omega
  have hmod : (8 * i + j) % 8 = j := by omega
  rw [Nat.mul_zero, Nat.zero_add, ← hL j (by omega)]
  simp only [vext, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.ofLanes]
  rw [BitVec.getLsbD_ofLanes_fold _ (by decide) _ _ hle]
  have h512 : 8 * i + j < 512 := by cases w <;> simp [AvxWidth.bits] at hb ⊢ <;> omega
  simp [hlt, hmod, BitVec.take, vlow, hj, AvxWidth.bits, h512]

theorem byte_mul (w w' : Width) (y : BitVec 64) (hw' : 8 ≤ w'.bits) {t : Nat} (ht : t < w.bytes) :
    byteOf (ext w (low w (ext w' ((low .W8 y).zeroExtend w'.bits)) * low w (BitVec.ofNat 64 (repByte w)))) t =
      byteOf y 0 := by
  have hb := y.toNat.mod_lt (show 0 < 256 by decide)
  have hr := mul_rep_byte w (y.toNat % 256) hb t ht
  have h1 : (low w (BitVec.ofNat 64 (repByte w))).toNat = repByte w := by cases w <;> rfl
  have h2 : (low w (ext w' ((low .W8 y).zeroExtend w'.bits))).toNat = y.toNat % 256 := by
    cases w <;> cases w' <;> simp [low, ext, Width.bits] at hw' ⊢ <;> omega
  have hv : (ext w (low w (ext w' ((low .W8 y).zeroExtend w'.bits)) * low w (BitVec.ofNat 64 (repByte w)))).toNat =
      y.toNat % 256 * repByte w % 2 ^ w.bits := by
    rw [ext, BitVec.toNat_setWidth, BitVec.toNat_mul, h1, h2]
    have : y.toNat % 256 * repByte w % 2 ^ w.bits < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by cases w <;> decide))
    rw [Nat.mod_eq_of_lt this]
  rw [byteOf_mod, byteOf_mod, hv]
  apply UInt8.toNat.inj
  have := congrArg UInt8.toNat hr
  simp only [UInt8.toNat_ofNat'] at this ⊢
  simp only [Nat.pow_zero, Nat.mul_zero, Nat.div_one, Nat.mod_mod] at this ⊢
  omega

theorem byte_mul' (w w' : Width) (y : BitVec 64) (hw' : 8 ≤ w'.bits) {t : Nat} (ht : t < w.bytes) :
    byteOf (ext w (low w (BitVec.ofNat 64 (repByte w)) * low w (ext w' ((low .W8 y).zeroExtend w'.bits)))) t =
      byteOf y 0 := by
  rw [BitVec.mul_comm]
  exact byte_mul w w' y hw' ht

variable [Labels] {env : Env}

mutual
/-- **A byte `byteFill` accepts is byte 0 of `x`.** -/
theorem byteFill_eval {x : Sym} : ∀ {v : Sym} {t : Nat}, byteFill x v t = true →
    byteOf (v.eval env) t = byteOf (x.eval env) 0
  | v, t, h => by
    unfold byteFill at h
    split at h
    · rename_i op w y
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · split at h
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [← byteFill_eval h.2]
          exact byteOf_trunc _ _ h.1
        · rename_i w'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [← byteFill_eval h.2]
          exact byteOf_zext _ _ _ h.1.1 h.1.2
        · cases h
    · rename_i op w a b
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · rfl
      · split at h
        · rename_i y z
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
          · rw [← byteFill_eval h]; exact (byte_or_shl _ _).1
          · rw [← byteFill_eval h]; exact (byte_or_shl _ _).2
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨ht, hw'⟩, rfl⟩, h⟩ := h
          rw [← byteFill_eval h]
          exact byte_mul _ _ _ hw' ht
        · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨ht, hw'⟩, rfl⟩, h⟩ := h
          rw [← byteFill_eval h]
          exact byte_mul' _ _ _ hw' ht
        · cases h
    · rename_i u k
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨ht, h⟩
      · rfl
      · rw [show (Sym.vlane u k).eval env = (u.eval env).extractLsb' (64 * k) 64 from rfl, byte_vlane _ _ _ ht]
        exact vecFill_eval h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  termination_by v t _ => sizeOf v

/-- **A vector byte `vecFill` accepts is byte 0 of `x`.** -/
theorem vecFill_eval {x : Sym} : ∀ {v : VSym} {i : Nat}, vecFill x v i = true → vbyte (v.eval env) i = byteOf (x.eval env) 0
  | v, i, h => by
    unfold vecFill at h
    split at h
    · rename_i w u
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [show (VSym.un .low w u).eval env = vext w (vlow w (u.eval env)) from rfl, vbyte_low _ _ h.1]
      exact vecFill_eval h.2
    · rename_i w a b c d
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rw [show (VSym.un (.broadcast 8) w (.lanes4 a b c d)).eval env = vext w (BitVec.ofLanes w.bits 8 fun _ =>
        (vlow .W128 ((VSym.lanes4 a b c d).eval env)).take 8) from rfl, vbyte_bcast _ _ (a.eval env) (fun j hj => by
          simp only [VSym.eval, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
            show j < 512 by omega, show j < 128 by omega, hj, decide_true, Bool.true_and, ↓reduceIte]) h.1]
      exact byteFill_eval h.2
    · cases h
  termination_by v i _ => sizeOf v
end

/-- **A fill**: where `fillOk` holds of a state's writes, each byte of the range is byte 0 of `x`. -/
theorem Match.fill {S : SState} {m : MachineData} (hm : Match env S m) {d dOff n : Nat} {x : Sym}
    (h : fillOk S.mem d dOff n x = true) {bd : BitVec 64} {szd : Nat} (hd : env.regions[d]? = some (bd, szd))
    (hdn : dOff + n ≤ szd) {i : Nat} (hi : i < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dOff + i)) = some (byteOf (x.eval env) 0) := by
  rw [hm.mem d bd szd hd (dOff + i) (by omega)]
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold memByte
  split at hc
  · rename_i v t hf
    simp only [hf]
    rw [byteFill_eval hc]
  · cases hc

end

end X86.Sym
