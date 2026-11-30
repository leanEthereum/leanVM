module

public import X86.Pilot.NewCall0SCopy
public import X86.Pilot.NewCall0SKit20

/-!
# `Enc`'s digits through the unrolled loops

The loop at 861 reads the digest's first 16 bytes big endian into two registers (`bs0`, `bs1`, the words at 2256 and
2264 of region 0 byte-swapped) and stores digit `i` as the low two bits of their shift by `c = 126 - 2 i`; the sum
loop adds the stored digits, and a 64-byte copy moves them. `xDg`, `byteDg`, `sumDg` and `condDg` recognize those
forms and give the shifts; their values are `dv`: the two bits at `c` of the 16 bytes, read big endian.
-/

namespace X86.Pilot.NewCall0SDig

open X86 X86.Sym X86.Pilot.NewCall0XCopy

@[expose] public section

/-- The digest's words byte-swapped (RDX, RAX). -/
def bs0 : Sym := .un .byteSwap .W64 (.load 0 2256 8)
def bs1 : Sym := .un .byteSwap .W64 (.load 0 2264 8)

/-- A digit's shifted value: the 128-bit `bs0 : bs1` shifted right by `c`. -/
def xDg : Sym → Option Nat
  | .bin .shr .W64 a (.lit c) => if a = bs0 ∧ 64 ≤ c ∧ c ≤ 126 ∧ c % 2 = 0 then some c else none
  | .tern .shrd .W64 a b (.lit c) => if a = bs1 ∧ b = bs0 ∧ c ≤ 62 ∧ c % 2 = 0 then some c else none
  | _ => none

/-- The low two bits of `xDg`'s value, as a byte register keeps them. -/
def mergeDg : Sym → Option Nat
  | .un .trunc .W8 (.bin .merge .W8 x (.bin .and .W8 y (.lit k))) => if x = y ∧ k = 3 then xDg x else none
  | _ => none

/-- Byte `t` of `v` as a digit: its shift. -/
def byteDg : Sym → Nat → Option Nat
  | .un (.bytes k n) w v, t => if k = 0 ∧ n = 1 ∧ w = .W64 ∧ t = 0 then mergeDg v else none
  | .bin .add .W64 a (.bin .shl .W64 b (.lit s)), t =>
    if isByte a ∧ s = 8 then (if t = 0 then byteDg a 0 else if t < 8 then byteDg b (t - 1) else none) else none
  | _, _ => none

/-- A sum of digits: their shifts. -/
def sumDg : Sym → Option (List Nat)
  | .bin .add .W64 a b => match sumDg a, sumDg b with
    | some la, some lb => some (la ++ lb)
    | _, _ => none
  | .un (.zext .W8) .W32 x => (byteDg x 0).map fun c => [c]
  | _ => none

/-- The sum's test against 128: the shifts. -/
def condDg : SBool → Option (List Nat)
  | .not (.cmp .eq .W64 s (.lit k)) => if k = 128 then sumDg s else none
  | _ => none

/-- The byte the stores leave at offset `o` of region 0 as a digit. -/
def dgW (ws : List Write) (o : Nat) : Option Nat :=
  match findWrite 0 o ws with
  | some (v, t) => byteDg v t
  | none => none

/-- The digits' shifts, digit 63 first. -/
def L861 : List Nat := (List.range 64).reverse.map fun i => 126 - 2 * i

/-- The two bits at `c` of the 16 bytes at 2256 of region 0, big endian. -/
def dv (env : Env) (c : Nat) : Nat :=
  ((env.mem0.get? (env.base 0 + BitVec.ofNat 64 (2256 + (15 - c / 8)))).getD 0).toNat / 2 ^ (c % 8) % 4

theorem dv_lt (env : Env) (c : Nat) : dv env c < 4 := Nat.mod_lt _ (by decide)

theorem sc_lit (s : Nat) : shiftCount .W64 (BitVec.ofNat 64 s) = s % 64 := by
  simp only [shiftCount, shiftMask, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show (63 : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Two bits of a word at an even shift: two bits of its byte. -/
theorem div_four (y : BitVec 64) {s : Nat} (he : s % 2 = 0) :
    y.toNat / 2 ^ s % 4 = (byteOf y (s / 8)).toNat / 2 ^ (s % 8) % 4 := by
  rw [byteOf_mod, UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod]
  have hs : s = 8 * (s / 8) + s % 8 := by omega
  conv => lhs; rw [hs, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize y.toNat / 2 ^ (8 * (s / 8)) = A
  have hr : s % 8 = 0 ∨ s % 8 = 2 ∨ s % 8 = 4 ∨ s % 8 = 6 := by omega
  rcases hr with h | h | h | h <;> rw [h] <;> simp only [Nat.reducePow] <;> omega

theorem shrd_mod4 (A B : BitVec 64) {c : Nat} (hc : c ≤ 62) :
    (TernOp.apply .shrd .W64 A B (BitVec.ofNat 64 c)).toNat % 4 = A.toNat / 2 ^ c % 4 := by
  have hsc : shiftCount .W64 (BitVec.ofNat 64 c) = c := by rw [sc_lit]; omega
  simp only [TernOp.apply, hsc]
  by_cases h0 : c = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, ext, low, BitVec.toNat_setWidth, Width.bits, Nat.pow_zero,
      Nat.div_one]
    simp only [Nat.mod_mod_of_dvd _ (show (4 : Nat) ∣ 2 ^ 64 by decide)]
  · simp only [show (c == 0) = false from by simp [h0], Bool.false_eq_true, ↓reduceIte, ext, low,
      BitVec.toNat_setWidth, BitVec.take, BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Width.bits]
    rw [show BitVec.append (BitVec.setWidth 64 B) (BitVec.setWidth 64 A) = B ++ A by simp, BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt A.isLt, Nat.shiftLeft_eq, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
    have e : B.toNat * 2 ^ 64 = 2 ^ c * (4 * (2 ^ (62 - c) * B.toNat)) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 ^ c * 4 * 2 ^ (62 - c) = 2 ^ 64 by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add, ← Nat.pow_add]; congr 1; omega, Nat.mul_comm]
    rw [e, Nat.mul_add_div (Nat.two_pow_pos c)]
    simp only [Nat.mod_mod_of_dvd _ (show (4 : Nat) ∣ 2 ^ 64 by decide)]
    generalize A.toNat / 2 ^ c = X
    generalize 2 ^ (62 - c) * B.toNat = Y
    omega

theorem shr_mod4 (B : BitVec 64) {c : Nat} (h1 : 64 ≤ c) (h2 : c < 128) :
    (BinOp.apply .shr .W64 B (BitVec.ofNat 64 c)).toNat % 4 = B.toNat / 2 ^ (c - 64) % 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, sc_lit]
  rw [show B.ushiftRight (c % 64) = B >>> (c % 64) from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show c % 64 = c - 64 by omega]

section
variable [Labels] {env : Env}

theorem bs_byte {o : Nat} {q : Nat} (hq : q < 8) :
    byteOf ((Sym.un .byteSwap .W64 (.load 0 o 8)).eval env) q =
      (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + (7 - q)))).getD 0 := by
  show byteOf (UnOp.apply .byteSwap .W64 (env.load 0 o 8)) q = _
  rw [NewCall0SKit20.swap64_byte _ hq, byteOf_load (by omega) (by decide)]

theorem xDg_eval {x : Sym} {c : Nat} (h : xDg x = some c) : (x.eval env).toNat % 4 = dv env c := by
  unfold xDg at h
  split at h
  · rename_i a c'
    split at h
    · rename_i hc
      obtain ⟨rfl, h1, h2, h3⟩ := hc
      cases h
      show (BinOp.apply .shr .W64 (bs0.eval env) (BitVec.ofNat 64 c)).toNat % 4 = _
      rw [shr_mod4 _ h1 (by omega), div_four _ (by omega), bs0, bs_byte (by omega)]
      unfold dv
      rw [show 2256 + (7 - (c - 64) / 8) = 2256 + (15 - c / 8) by omega, show (c - 64) % 8 = c % 8 by omega]
    · cases h
  · rename_i a b c'
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      cases h
      show (TernOp.apply .shrd .W64 (bs1.eval env) (bs0.eval env) (BitVec.ofNat 64 c)).toNat % 4 = _
      rw [shrd_mod4 _ _ h1, div_four _ h2, bs1, bs_byte (by omega)]
      unfold dv
      rw [show 2264 + (7 - c / 8) = 2256 + (15 - c / 8) by omega]
    · cases h
  · cases h

theorem mergeDg_eval {v : Sym} {c : Nat} (h : mergeDg v = some c) : (byteOf (v.eval env) 0).toNat = dv env c := by
  unfold mergeDg at h
  split at h
  · rename_i x y k
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [← xDg_eval h]
      show (byteOf (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 (x.eval env)
        (BinOp.apply .and .W8 (x.eval env) (BitVec.ofNat 64 3)))) 0).toNat = _
      simp only [UnOp.apply]
      rw [byteOf_trunc _ _ (by decide)]
      simp only [BinOp.apply]
      rw [byteOf_merge_lo _ _ _ (by decide), byteOf_mod, UInt8.toNat_ofNat', toNat_ext]
      simp only [low, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
    · cases h
  · cases h

/-- **A byte `byteDg` places is a digit's two bits.** -/
theorem byteDg_eval {v : Sym} {t c : Nat} (h : byteDg v t = some c) : (byteOf (v.eval env) t).toNat = dv env c := by
  unfold byteDg at h
  split at h
  · rename_i k n w x
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      show (byteOf (Sym.bytesOf (x.eval env) 0 1) 0).toNat = _
      rw [byteOf_bytes1]
      exact mergeDg_eval h
    · cases h
  · rename_i a b s
    split at h
    · rename_i hc
      obtain ⟨ha, rfl⟩ := hc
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
        exact byteDg_eval h
      · split at h
        · rename_i ht0 ht
          obtain ⟨t'', rfl⟩ : ∃ t'', t = t'' + 1 := ⟨t - 1, by omega⟩
          rw [byteOf_asm hA (by omega)]
          exact byteDg_eval h
        · cases h
    · cases h
  · cases h

omit [Labels] in
theorem sum_le (L : List Nat) : (L.map (dv env)).sum ≤ 3 * L.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := dv_lt env c
    omega

/-- **A sum `sumDg` reads is the digits' sum.** -/
theorem sumDg_eval {v : Sym} {L : List Nat} (h : sumDg v = some L) (hl : L.length ≤ 64) :
    (v.eval env).toNat = (L.map (dv env)).sum := by
  unfold sumDg at h
  split at h
  · split at h
    · rename_i a b _ _ la lb ha hb
      cases h
      simp only [List.length_append] at hl
      have ea := sumDg_eval ha (by omega)
      have eb := sumDg_eval hb (by omega)
      show (BinOp.apply .add .W64 (a.eval env) (b.eval env)).toNat = _
      have h1 := sum_le (env := env) la
      have h2 := sum_le (env := env) lb
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, ea, eb, List.map_append, List.sum_append]
      exact Nat.mod_eq_of_lt (by omega)
    · cases h
  · rename_i x
    cases hx : byteDg x 0 with
    | none => rw [hx] at h; cases h
    | some c =>
      rw [hx] at h
      cases h
      show (UnOp.apply (.zext .W8) .W32 (x.eval env)).toNat = _
      simp only [UnOp.apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [toNat_ext, ← byteDg_eval hx, byteOf_mod, UInt8.toNat_ofNat']
      simp only [low, BitVec.toNat_setWidth, Width.bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega
  · cases h

/-- **The sum's test**: true when the digits' sum is not 128. -/
theorem condDg_eval {b : SBool} {L : List Nat} (h : condDg b = some L) (hl : L.length ≤ 64) :
    b.eval env = !decide ((L.map (dv env)).sum = 128) := by
  unfold condDg at h
  split at h
  · rename_i s k
    split at h
    · rename_i hk
      subst hk
      have e := sumDg_eval (env := env) h hl
      show (!CmpOp.apply .eq .W64 (s.eval env) (BitVec.ofNat 64 128)) = _
      simp only [CmpOp.apply, low_W64]
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro h2
        rw [← e, h2]
        rfl
      · intro h1
        exact BitVec.eq_of_toNat_eq (by rw [e, h1]; rfl)
    · cases h
  · cases h

/-- **A stored digit**: where `dgW` places one, the byte is its two bits. -/
theorem match_dg {S : SState} {m : MachineData} (hm : Match env S m) {o c : Nat} (h : dgW S.mem o = some c)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[0]? = some (b, sz)) (ho : o < sz) :
    m.dmem.get? (b + BitVec.ofNat 64 o) = some (UInt8.ofNat (dv env c)) := by
  rw [hm.mem 0 b sz hb o ho]
  unfold memByte
  unfold dgW at h
  split at h
  · rename_i v t hf
    simp only [hf]
    congr 1
    apply UInt8.toNat.inj
    rw [byteDg_eval h, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (dv_lt env c) (by decide))]
  · cases h

end

/-! ## The model's digits -/

theorem foldl_sum (f : Nat → Nat) : ∀ (l : List Nat) (a : Nat), l.foldl (fun a i => a + f i) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_sum f l, List.map_cons, List.sum_cons]
    omega

/-- **The digits from the bytes**: with the 16 bytes `e`, the shift `126 - 2 j` is digit `j`. -/
theorem dv_dgt {env : Env} {e : List UInt8}
    (he : ∀ q < 16, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (2256 + q))).getD 0 = e.getD q 0) {j : Nat}
    (hj : j < 64) : dv env (126 - 2 * j) = NewCall0SModel.dgt e j := by
  unfold dv NewCall0SModel.dgt
  rw [show 15 - (126 - 2 * j) / 8 = j / 4 by omega, he _ (by omega), show (126 - 2 * j) % 8 = 6 - 2 * (j % 4) by omega]

/-- **The digits' sum** over `L861`. -/
theorem sum_L861 {env : Env} {e : List UInt8}
    (he : ∀ q < 16, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (2256 + q))).getD 0 = e.getD q 0) :
    (L861.map (dv env)).sum = NewCall0SModel.dsum e := by
  have h1 : L861.map (dv env) = ((List.range 64).map (NewCall0SModel.dgt e)).reverse := by
    unfold L861
    rw [List.map_map, List.map_reverse]
    congr 1
    exact List.map_congr_left fun j hj => dv_dgt he (List.mem_range.mp hj)
  rw [h1, List.sum_reverse]
  unfold NewCall0SModel.dsum
  rw [foldl_sum, Nat.zero_add]

theorem L861_length : L861.length = 64 := by simp [L861]

end

end X86.Pilot.NewCall0SDig
