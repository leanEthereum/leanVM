module

public import X86Bridge.FieldInvE
public import X86.Pilot.GPow
public import X86.Pilot.ImageFacts
public import X86.Pilot.VecBytes
public import Statement.Verifier.Multilinear

/-!
# `g_pow`'s tables: the x86 model is `formal/`'s power of `g`

`isa::g_pow` (`crates/isa/src/program.rs`) reads two tables of `2^16` words, `G_LOW` and `G_HIGH`, which the
program's data holds as a Lean computation (`X86.Tables.gLow`, `gHigh`: `powers` by the shift-and-add product
`Tables.mul`, little-endian bytes). No entry is evaluated: `Tables.timesX` is the product by `x` (`kOf_timesX`),
`Tables.mul` is `K`'s product (`kOf_tmul`), entry `i` of `powers s` is `s^i` (`powers_spec`), and a word read over
the bytes is the entry (`word_bytes`). Hence `G_LOW[i] = x^i`, `G_HIGH[i] = x^(2^16 i)` (`gLow_word`, `gHigh_word`), and
`GPow.gpowM`, the binary's `g_pow(e)`, is `addressOfIndex e` (`gpowM_eq`), `formal/`'s `gpow e` in limb `0`
(`ofK_addressOfIndex`). The tables' bytes in memory are `ImageFacts.gPow_tables` of the loaded image
(`gpowM_eq_of_image`).
-/

@[expose] public section

namespace X86Bridge.Field

open LeanVM.Parameters LeanVM.Prover.Fast
open X86.Tables (timesX)
open X86 (BytesAt word)

/-! ## The product by `x` -/

theorem shr63_cases (c : BitVec 64) : c >>> 63 = 0 ∨ c >>> 63 = 1 := by
  have : (c >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := c.isLt
    omega
  rcases (show (c >>> 63).toNat = 0 ∨ (c >>> 63).toNat = 1 by omega) with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

/-- `Tables.timesX` is `mul_by_g`. -/
theorem timesX_eq (v : UInt64) : (timesX v).toBitVec = X86.Pilot.F128Inv.mulByG v.toBitVec := by
  have h63 : (v >>> 63).toBitVec = v.toBitVec >>> 63 := shr63 v
  unfold timesX X86.Pilot.F128Inv.mulByG
  rw [UInt64.toBitVec_xor, shl1]
  rcases shr63_cases v.toBitVec with h | h
  · have hv : v >>> 63 = 0 := UInt64.toBitVec_inj.mp (h63.trans h)
    rw [hv, h]
    rfl
  · have hv : v >>> 63 = 1 := UInt64.toBitVec_inj.mp (h63.trans h)
    rw [hv, h]
    rfl

/-- **`Tables.timesX` is the product by `x` in `K`.** -/
theorem kOf_timesX (v : UInt64) : kOf (timesX v) = g * kOf v := by
  show BF64.ofBitVec (timesX v).toBitVec = _
  rw [timesX_eq, kOf_mulByG]
  rfl

/-! ## The shift-and-add product -/

/-- The low `n` bits of `b`. -/
def lowW (b : UInt64) (n : Nat) : BitVec 64 := BitVec.ofNat 64 (b.toNat % 2 ^ n)

theorem lowW_zero (b : UInt64) : lowW b 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [lowW, Nat.mod_one]

theorem lowW_64 (b : UInt64) : lowW b 64 = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [lowW]

theorem lowW_succ (b : UInt64) {n : Nat} (hn : n < 64) :
    lowW b (n + 1) = lowW b n ^^^ (if b.toNat.testBit n then 1#64 <<< n else 0#64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : (if b.toNat.testBit n then 1#64 <<< n else 0#64).getLsbD i = (b.toNat.testBit n && decide (n = i)) := by
    by_cases hb : b.toNat.testBit n
    · rw [ite_eq_left hb, hb, show (1#64 <<< n) = BitVec.twoPow 64 n from rfl, BitVec.getLsbD_twoPow]
      simp [*]
    · rw [ite_eq_right hb]
      simp [*]
  rw [BitVec.getLsbD_xor, hs]
  simp only [lowW, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  rcases Nat.lt_trichotomy i n with h | rfl | h
  · have h1 : i < n + 1 := by omega
    have h2 : n ≠ i := by omega
    simp [*]
  · simp [*]
  · have h1 : ¬i < n + 1 := by omega
    have h2 : n ≠ i := by omega
    have h3 : ¬i < n := by omega
    simp [*]

/-- `x^n` as a word. -/
theorem kB_shl (n : Nat) (hn : n < 64) : BF64.ofBitVec (1#64 <<< n) = g ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : (1#64 <<< n) >>> 63 = 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show 1 % 2 ^ 64 * 2 ^ n < 2 ^ 64 by
          rw [show 1 % 2 ^ 64 = 1 by decide, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega))]
      rw [show 1 % 2 ^ 64 = 1 by decide, Nat.one_mul, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      rfl
    have hm : X86.Pilot.F128Inv.mulByG (1#64 <<< n) = 1#64 <<< (n + 1) := by
      rw [X86.Pilot.F128Inv.mulByG, h0, show (27#64 : BitVec 64) * 0 = 0#64 by decide, BitVec.xor_zero,
        ← BitVec.shiftLeft_add]
    rw [← hm, kOf_mulByG, ih (by omega), kOf_gW, pow_succ, mul_comm]

/-- Bit `i` of `b` as `Tables.mul` tests it. -/
theorem bit_eq (b : UInt64) {i : Nat} (hi : i < 64) : ((b >>> i.toUInt64) &&& 1 == 1) = b.toNat.testBit i := by
  have h1 : ((b >>> i.toUInt64) &&& 1).toNat = b.toNat / 2 ^ i % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_one, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    congr 3
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h1]
  cases h : ((b >>> i.toUInt64) &&& 1) == 1
  · have : ¬((b >>> i.toUInt64) &&& 1) = 1 := by simpa using h
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    exact this (UInt64.toNat_inj.mp (by rw [h2]; rfl))
  · have : ((b >>> i.toUInt64) &&& 1) = 1 := by simpa using h
    rw [this]
    rfl

/-- The product's loop after `n` turns: the accumulator `a b_{<n}`, the multiplicand `x^n a`. -/
theorem mulLoop (a b : UInt64) : ∀ n ≤ 64,
    kOf ((List.range n).foldl (fun (p : UInt64 × UInt64) i =>
        (if (b >>> i.toUInt64) &&& 1 == 1 then p.1 ^^^ p.2 else p.1, timesX p.2)) (0, a)).1 =
      kOf a * BF64.ofBitVec (lowW b n) ∧
    kOf ((List.range n).foldl (fun (p : UInt64 × UInt64) i =>
        (if (b >>> i.toUInt64) &&& 1 == 1 then p.1 ^^^ p.2 else p.1, timesX p.2)) (0, a)).2 = g ^ n * kOf a
  | 0, _ => by
    rw [lowW_zero]
    exact ⟨by rw [List.range_zero, List.foldl_nil]; exact (mul_zero _).symm,
      by rw [List.range_zero, List.foldl_nil, pow_zero, one_mul]⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := mulLoop a b n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ((List.range n).foldl (fun (p : UInt64 × UInt64) i =>
      (if (b >>> i.toUInt64) &&& 1 == 1 then p.1 ^^^ p.2 else p.1, timesX p.2)) (0, a)) = p at h1 h2
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [bit_eq b (by omega), lowW_succ b (by omega)]
      by_cases hb : b.toNat.testBit n
      · rw [ite_eq_left hb, ite_eq_left hb, kOf_xor, h1, h2]
        show _ = kOf a * (BF64.ofBitVec (lowW b n) + BF64.ofBitVec (1#64 <<< n))
        rw [kB_shl n (by omega)]
        ring
      · rw [ite_eq_right hb, ite_eq_right hb, h1]
        show _ = kOf a * (BF64.ofBitVec (lowW b n) + BF64.ofBitVec 0#64)
        rw [show BF64.ofBitVec 0#64 = 0 from rfl, add_zero]
    · dsimp only
      rw [kOf_timesX, h2, pow_succ]
      ring

/-- **`Tables.mul` is `K`'s product.** -/
theorem kOf_tmul (a b : UInt64) : kOf (X86.Tables.mul a b) = kOf a * kOf b := by
  have h := (mulLoop a b 64 le_rfl).1
  rw [lowW_64] at h
  exact h

/-! ## The powers -/

/-- **Entry `i` of the powers of `s` is `s^i`.** -/
theorem powers_spec (s : UInt64) : ∀ n,
    ((List.range n).foldl (fun (t : Array UInt64) (_ : Nat) => t.push (X86.Tables.mul t.back! s)) #[1]).size = n + 1 ∧
      ∀ i, i < n + 1 → kOf ((List.range n).foldl
        (fun (t : Array UInt64) (_ : Nat) => t.push (X86.Tables.mul t.back! s)) #[1])[i]! = kOf s ^ i
  | 0 => ⟨rfl, fun i h => by
      rw [show i = 0 by omega]
      rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := powers_spec s n
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ((List.range n).foldl (fun (t : Array UInt64) (_ : Nat) => t.push (X86.Tables.mul t.back! s))
      #[1]) = t at h1 h2
    refine ⟨by rw [Array.size_push, h1], fun i hi => ?_⟩
    have hb : t.back! = t[n]! := by
      rw [Array.back!, h1, Nat.add_sub_cancel]
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · rw [getElem!_pos _ i (by rw [Array.size_push]; omega), Array.getElem_push_lt (by omega),
        ← getElem!_pos t i (by omega)]
      exact h2 i h
    · have hsz : n + 1 < (t.push (X86.Tables.mul t.back! s)).size := by rw [Array.size_push, h1]; omega
      rw [show i = n + 1 by omega, getElem!_pos _ (n + 1) hsz]
      have hx : (t.push (X86.Tables.mul t.back! s))[n + 1]'hsz = X86.Tables.mul t.back! s := by
        simp [Array.getElem_push, h1]
      rw [hx]
      rw [kOf_tmul, hb, h2 n (by omega), pow_succ]

theorem powers_size (s : UInt64) : (X86.Tables.powers s).size = 2 ^ 16 := (powers_spec s (2 ^ 16 - 1)).1

theorem kOf_powers (s : UInt64) {i : Nat} (hi : i < 2 ^ 16) : kOf (X86.Tables.powers s)[i]! = kOf s ^ i :=
  (powers_spec s (2 ^ 16 - 1)).2 i (by omega)

/-! ## The bytes -/

/-- Element `i * c + k` of blocks of `c` elements. -/
theorem getElem?_flatMap_const {α β : Type} (c : Nat) (g : α → List β) (hg : ∀ x, (g x).length = c) :
    ∀ (L : List α) (i k : Nat), k < c → (L.flatMap g)[c * i + k]? = L[i]?.bind fun x => (g x)[k]?
  | [], _, _, _ => by simp
  | x :: L, i, k, hk => by
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hg]; exact hk)]
      simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [hg]; nlinarith), hg,
        show c * (i + 1) + k - c = c * i + k by rw [Nat.mul_succ]; omega, getElem?_flatMap_const c g hg L i k hk]
      simp

/-- The bytes of the words, as a list. -/
theorem bytes_toList (ws : Array UInt64) : (X86.Tables.bytes ws).data.toList =
    ws.toList.flatMap fun w => (List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8 := by
  simp [X86.Tables.bytes]

theorem bytes_length (ws : Array UInt64) : (X86.Tables.bytes ws).data.toList.length = 8 * ws.size := by
  rw [bytes_toList, List.length_flatMap]
  simp [Nat.mul_comm]

/-- Eight little-endian bytes of a word are the word. -/
theorem ofBytes_le (w : UInt64) :
    Nat.ofBytes ((List.range 8).map fun k => (w >>> (8 * k).toUInt64).toUInt8) = w.toNat := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [X86.Pilot.VecBytes.testBit_ofBytes, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hp : p / 8 < 8
  · rw [List.getElem?_range hp, Option.map_some, Option.getD_some, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
      show (8 * (p / 8)).toUInt64.toNat % 64 = 8 * (p / 8) by simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
      Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt p (by decide)),
      Bool.true_and, Nat.testBit_shiftRight, show 8 * (p / 8) + p % 8 = p by omega]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega), Option.map_none, Option.getD_none,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

/-- **A word over the bytes of words is the word.** -/
theorem word_bytes {d : DataMem} {a : BitVec 64} {ws : Array UInt64}
    (h : BytesAt d a (X86.Tables.bytes ws).data.toList) {i : Nat} (hi : i < ws.size) :
    word d (a + BitVec.ofNat 64 (8 * i)) = ws[i].toBitVec := by
  have hl := bytes_length ws
  have hs := (h.drop (8 * i))
  rw [X86.Pilot.ImageFacts.word_of_bytesAt hs (by rw [List.length_drop]; omega)]
  have he : (((X86.Tables.bytes ws).data.toList.drop (8 * i)).take 8) =
      (List.range 8).map fun k => (ws[i] >>> (8 * k).toUInt64).toUInt8 := by
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < 8
    · rw [List.getElem?_take, ite_eq_left hk, List.getElem?_drop, bytes_toList,
        getElem?_flatMap_const 8 _ (fun _ => by simp) _ i k hk, Array.getElem?_toList,
        Array.getElem?_eq_getElem hi]
      simp
    · rw [List.getElem?_take, ite_eq_right hk, List.getElem?_eq_none (by simp; omega)]
  rw [he, ofBytes_le]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  rfl

/-! ## The tables -/

/-- `x^16 * x^65535`, the step of `G_HIGH`. -/
theorem kOf_hiStep : kOf (timesX (X86.Tables.powers 2).back!) = g ^ 65536 := by
  rw [kOf_timesX, Array.back!, powers_size, kOf_powers 2 (by decide), show kOf 2 = g from rfl, ← pow_succ']
  norm_num

/-- **`G_LOW[i]` is `x^i`.** -/
theorem gLow_word {d : DataMem} {a : BitVec 64} (h : BytesAt d a X86.Tables.gLow.data.toList) {i : Nat}
    (hi : i < 2 ^ 16) : BF64.ofBitVec (word d (a + BitVec.ofNat 64 (8 * i))) = addressOfIndex i := by
  rw [word_bytes h (by rw [powers_size]; exact hi), ← getElem!_pos (X86.Tables.powers 2) i
    (by rw [powers_size]; exact hi)]
  exact kOf_powers 2 hi

/-- **`G_HIGH[i]` is `x^(2^16 i)`.** -/
theorem gHigh_word {d : DataMem} {a : BitVec 64} (h : BytesAt d a X86.Tables.gHigh.data.toList) {i : Nat}
    (hi : i < 2 ^ 16) : BF64.ofBitVec (word d (a + BitVec.ofNat 64 (8 * i))) = addressOfIndex (65536 * i) := by
  rw [word_bytes h (by rw [powers_size]; exact hi), ← getElem!_pos (X86.Tables.powers _) i
    (by rw [powers_size]; exact hi)]
  show kOf _ = _
  rw [kOf_powers _ hi, kOf_hiStep, ← pow_mul]

section
variable {hHost : X86.XHost}

open X86.Pilot.GPow in
/-- **`g_pow(e)` is `x^e`**, given the tables' bytes. -/
theorem gpowM_eq {m : MachineData} (hlo : BytesAt m.dmem loT X86.Tables.gLow.data.toList)
    (hhi : BytesAt m.dmem hiT X86.Tables.gHigh.data.toList) :
    BF64.ofBitVec (gpowM m) = addressOfIndex (eOf m) := by
  have he : eOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold gpowM
  by_cases h0 : eOf m / 65536 = 0
  · rw [ite_eq_left h0]
    exact gLow_word hlo (i := eOf m) (by omega)
  · rw [ite_eq_right h0, kOf_mulF64, aOf, bOf, gLo, gHi, gLow_word hlo (i := eOf m % 65536) (by omega),
      gHigh_word hhi (i := eOf m / 65536) (by omega),
      ← pow_add, Nat.mod_add_div]

open X86.Pilot.GPow in
/-- **`g_pow(e)` is `x^e`** in the loaded image. -/
theorem gpowM_eq_of_image {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BF64.ofBitVec (gpowM m) = addressOfIndex (eOf m) :=
  gpowM_eq (X86.Pilot.ImageFacts.gPow_tables h).1 (X86.Pilot.ImageFacts.gPow_tables h).2

end

/-- `formal/`'s `gpow e` is `x^e` in limb `0`. -/
theorem ofK_addressOfIndex (e : Nat) : ofK (addressOfIndex e) = LeanVM.Protocol.Verifier.gpow e :=
  (map_pow (algebraMap K E) g e)

end X86Bridge.Field

end
