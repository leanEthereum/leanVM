module

public import X86.Sym.Run

/-!
# Bytes moved, by reflection

`byteSrc v t`: byte `t` of the symbolic value `v` as a byte of a region's initial memory, through loads, truncations,
zero extensions and the merges of a narrow register write. `copyOk ws d dOff s sOff n`: bytes `[dOff, dOff + n)` of
region `d` after the writes `ws` are bytes `[sOff, sOff + n)` of region `s` before them, which the kernel decides on
a literal state; `Match.copy` makes it a fact about memory. A copy (`memcpy`, a struct move) is then one check on a
walk's state, whatever loads and stores, overlapping or through the stack, carry the bytes.
-/

namespace X86.Sym

@[expose] public section

/-- Byte `t` of `v`, when it is a byte of a region's initial memory: the region and the offset. -/
def byteSrc : Sym → Nat → Option (Nat × Nat)
  | .load r o w, t => if t < w ∧ w ≤ 8 then some (r, o + t) else none
  | .un .trunc w x, t => if t < w.bytes then byteSrc x t else none
  | .un (.zext w') w x, t => if t < w'.bytes ∧ t < w.bytes then byteSrc x t else none
  | .bin .merge w x y, t => if t < w.bytes then byteSrc y t else byteSrc x t
  | _, _ => none

/-- Bytes `[dOff, dOff + n)` of region `d` after the writes `ws` are bytes `[sOff, sOff + n)` of region `s` before
them. -/
def copyOk (ws : List Write) (d dOff s sOff n : Nat) : Bool :=
  (List.range n).all fun i => match findWrite d (dOff + i) ws with
    | some (v, t) => byteSrc v t == some (s, sOff + i)
    | none => false

/-- Two bytes with the same bits are equal. -/
theorem byteOf_congr {x y : BitVec 64} {t t' : Nat} (h : ∀ i < 8, x.getLsbD (8 * t + i) = y.getLsbD (8 * t' + i)) :
    byteOf x t = byteOf y t' := by
  rw [byteOf_mod, byteOf_mod]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_div_two_pow, BitVec.testBit_toNat, BitVec.testBit_toNat]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    rw [Nat.add_comm i, Nat.add_comm i]
    exact h i hi
  · simp [hi]

theorem width_bits (w : Width) : w.bits = 8 * w.bytes := by cases w <;> rfl

theorem width_bytes_le (w : Width) : w.bytes ≤ 8 := by cases w <;> decide

theorem byteOf_trunc (x : BitVec 64) (w : Width) {t : Nat} (ht : t < w.bytes) :
    byteOf (ext w (low w x)) t = byteOf x t := by
  apply byteOf_congr
  intro i hi
  have := width_bytes_le w
  simp only [ext, low, BitVec.getLsbD_setWidth, width_bits]
  simp [show 8 * t + i < 8 * w.bytes by omega, show 8 * t + i < 64 by omega]

theorem byteOf_zext (x : BitVec 64) (w' w : Width) {t : Nat} (ht : t < w'.bytes) (ht' : t < w.bytes) :
    byteOf (ext w ((low w' x).zeroExtend w.bits)) t = byteOf x t := by
  apply byteOf_congr
  intro i hi
  have := width_bytes_le w
  have := width_bytes_le w'
  simp only [ext, low, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, width_bits]
  simp [show 8 * t + i < 8 * w.bytes by omega, show 8 * t + i < 8 * w'.bytes by omega, show 8 * t + i < 64 by omega]

theorem replaceLow_bit (x y : BitVec 64) (w : Width) {j : Nat} (hj : j < 64) :
    (x.replaceLow (low w y)).getLsbD j = if j < w.bits then y.getLsbD j else x.getLsbD j := by
  have := width_bytes_le w
  simp only [BitVec.replaceLow, low]
  rw [BitVec.getLsbD_setWidth, show BitVec.append (x.drop w.bits) (BitVec.setWidth w.bits y) =
    x.drop w.bits ++ BitVec.setWidth w.bits y from rfl, BitVec.getLsbD_append]
  by_cases h : j < w.bits
  · simp [h, hj]
  · simp only [hj, decide_true, Bool.true_and, h, ↓reduceIte, BitVec.drop, BitVec.getLsbD_extractLsb']
    have := width_bytes_le w
    rw [width_bits] at h ⊢
    simp only [show j - 8 * w.bytes < 64 - 8 * w.bytes by omega, decide_true, Bool.true_and]
    congr 1
    omega

theorem byteOf_merge_lo (x y : BitVec 64) (w : Width) {t : Nat} (ht : t < w.bytes) :
    byteOf (x.replaceLow (low w y)) t = byteOf y t := by
  apply byteOf_congr
  intro i hi
  have := width_bytes_le w
  rw [replaceLow_bit _ _ _ (by omega)]
  simp only [show 8 * t + i < w.bits by rw [width_bits]; omega, ↓reduceIte]

theorem byteOf_merge_hi (x y : BitVec 64) (w : Width) {t : Nat} (ht : ¬t < w.bytes) :
    byteOf (x.replaceLow (low w y)) t = byteOf x t := by
  apply byteOf_congr
  intro i hi
  by_cases h64 : 8 * t + i < 64
  · rw [replaceLow_bit _ _ _ h64]
    simp only [show ¬(8 * t + i < w.bits) by rw [width_bits]; omega, ↓reduceIte]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]

variable [Labels] {env : Env}

/-- **A byte `byteSrc` places is that byte of initial memory.** -/
theorem byteSrc_eval : ∀ {v : Sym} {t r o : Nat}, byteSrc v t = some (r, o) →
    byteOf (v.eval env) t = (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0
  | .load r' o' w, t, r, o, h => by
    simp only [byteSrc] at h
    split at h
    · rename_i hw
      cases h
      exact byteOf_load hw.1 hw.2
    · cases h
  | .un op w x, t, r, o, h => by
    cases op with
    | trunc =>
      simp only [byteSrc] at h
      split at h
      · rename_i ht
        rw [← byteSrc_eval h]
        exact byteOf_trunc _ _ ht
      · cases h
    | zext w' =>
      simp only [byteSrc] at h
      split at h
      · rename_i ht
        rw [← byteSrc_eval h]
        exact byteOf_zext _ _ _ ht.1 ht.2
      · cases h
    | _ => simp [byteSrc] at h
  | .bin op w x y, t, r, o, h => by
    cases op with
    | merge =>
      simp only [byteSrc] at h
      split at h
      · rename_i ht
        rw [← byteSrc_eval h]
        exact byteOf_merge_lo _ _ _ ht
      · rename_i ht
        rw [← byteSrc_eval h]
        exact byteOf_merge_hi _ _ _ ht
    | _ => simp [byteSrc] at h
  | .lit _, _, _, _, h | .reg _, _, _, _, h | .var _, _, _, _, h | .ptr _ _, _, _, _, h | .label _, _, _, _, h
  | .gotSlot _, _, _, _, h | .loadx _ _ _ _, _, _, _, h | .retAddr, _, _, _, h | .tern _ _ _ _ _, _, _, _, h
  | .vlane _ _, _, _, _, h | .ite _ _ _, _, _, _, h => by simp [byteSrc] at h

/-- **A copy**: where `copyOk` holds of a state's writes, each byte of the destination range is the source range's
byte in initial memory. -/
theorem Match.copy {S : SState} {m : MachineData} (hm : Match env S m) {d dOff s sOff n : Nat}
    (h : copyOk S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : env.regions[d]? = some (bd, szd)) (hdn : dOff + n ≤ szd) (hs : env.regions[s]? = some (bs, szs))
    {i : Nat} (hi : i < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dOff + i)) = some ((env.mem0.get? (bs + BitVec.ofNat 64 (sOff + i))).getD 0) := by
  rw [hm.mem d bd szd hd (dOff + i) (by omega)]
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold memByte
  split at hc
  · rename_i v t hf
    simp only [hf]
    rw [beq_iff_eq] at hc
    rw [byteSrc_eval hc, Env.base_eq hs]
  · cases hc

end

end X86.Sym
