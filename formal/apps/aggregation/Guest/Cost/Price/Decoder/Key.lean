module

public import Guest.Cost.Price.Decoder.Lanes
public import Guest.DecodeR.Decode
public import Guest.DecoderTables.Bounds

/-!
# The fast decoder's prices: the entry map's keys

A key's digits are packed in base `keyBase = 2^64 + 1`, the most significant first: a packing of
`s` digits is below `keyBase^s`, at most `s + 3` limbs (`keyBase_pow_le`), and each digit pushed
multiplies it by the base, a price linear in its limbs, so a key's packing is quadratic in its
words.

* **The replay's key** (`entryAddrR`, `Guest/DecodeR/Decode.lean`): a word pushed `276 + 6s`
  onto `s` digits (`pushWord.priceModel_le`), the packing below `keyBase^(s + 2n)`
  (`packWordsR_lt`); the compiled key is bounded in `LinkReplay.lean`.
* **The readers' key** (`callAddr`, a call's key as a list): its digits (`keyDigits`, `541` a
  word), packed (`packF`, `183 + 3s` a digit); the entry map's read (`emGet`), the readers'
  frame lookup (`frR`): at most `8w² + 1380w + 2057` for a key of `w ≤ 94` words
  (`frR.priceModel_le`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Located Common.Parameters Cost.Ram
open Cost.Machine
open Cost.Machine (Op limbs)

@[expose] public section

/-! ## Packings' sizes -/

theorem keyBase_pos : 1 < keyBase := by unfold keyBase; omega

theorem lt_keyBase {x : ℕ} (h : x < 2 ^ 64) : x < keyBase := by unfold keyBase; omega

/-- A packing of `s ≤ 192` digits has at most `s + 3` limbs. -/
theorem keyBase_pow_le {s : ℕ} (hs : s ≤ 192) : keyBase ^ s ≤ 2 ^ (64 * (s + 3)) :=
  calc keyBase ^ s ≤ (2 ^ 65) ^ s := Nat.pow_le_pow_left (by unfold keyBase; omega) s
    _ = 2 ^ (65 * s) := by rw [← pow_mul]
    _ ≤ 2 ^ (64 * (s + 3)) := Nat.pow_le_pow_right (by omega) (by omega)

/-- A digit pushed onto `s` digits. -/
theorem push_lt {x y s : ℕ} (hx : x < keyBase) (hy : y < keyBase ^ s) :
    y * keyBase + x < keyBase ^ (s + 1) :=
  calc y * keyBase + x < (y + 1) * keyBase := by rw [Nat.succ_mul]; omega
    _ ≤ keyBase ^ s * keyBase := Nat.mul_le_mul_right _ hy
    _ = keyBase ^ (s + 1) := (pow_succ _ _).symm

/-- Shifted by a tag, one limb more. -/
theorem mul256_lt {k e : ℕ} (h : k < 2 ^ (64 * e)) : k * 256 + 255 < 2 ^ (64 * (e + 1)) := by
  rw [show 64 * (e + 1) = 64 * e + 64 by ring, pow_add]
  have h1 : (k + 1) * 256 ≤ 2 ^ (64 * e) * 256 := Nat.mul_le_mul_right _ h
  have h2 : 2 ^ (64 * e) * 256 ≤ 2 ^ (64 * e) * 2 ^ 64 := Nat.mul_le_mul_left _ (by norm_num)
  rw [Nat.succ_mul] at h1
  omega

theorem mul_keyBase_lt {y s : ℕ} (hy : y < keyBase ^ s) : y * keyBase < keyBase ^ (s + 1) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ 0) (push_lt (by unfold keyBase; omega) hy)

theorem pow_le_pow_keyBase {s t : ℕ} (h : s ≤ t) : keyBase ^ s ≤ keyBase ^ t :=
  Nat.pow_le_pow_right (by unfold keyBase; omega) h

/-- One digit pushed onto `s`, the values below `2^(64(s+4))`: `36 + 3(s + 4)`. -/
theorem pushDigit_le {acc x s : ℕ} (hx : x < keyBase) (hacc : acc < keyBase ^ s)
    (hs : s + 1 ≤ 192) :
    Price.op .multiply acc keyBase + Price.op .add (acc * keyBase) x ≤ 36 + 3 * (s + 4) := by
  have hP : keyBase ^ (s + 1) ≤ 2 ^ (64 * (s + 4)) := keyBase_pow_le hs
  have h1 := (mul_keyBase_lt hacc).trans_le hP
  have h2 := (push_lt hx hacc).trans_le hP
  have h0 := (hacc.trans_le (pow_le_pow_keyBase (Nat.le_succ s))).trans_le hP
  have hx1 : x < keyBase ^ (s + 1) :=
    hx.trans_le (by simpa using pow_le_pow_keyBase (show 1 ≤ s + 1 by omega))
  have m1 := Glue.op_mul_le_limbs (a := acc) (b := keyBase) (m := s + 4) (by omega) h0
    (by unfold keyBase; omega) h1
  have m2 := Glue.op_add_le_limbs (a := acc * keyBase) (b := x) (m := s + 4) (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h2) (hx1.trans_le hP) h2
  clear hP h1 h2 h0 hx1
  simp only [Glue.values] at m1 m2
  omega

/-! ## The replay's key -/

/-- **`pushWord acc w`**: the word's limbs and their lanes, two digits pushed. -/
def pushWord.priceModel (acc : ℕ) (w : E) : ℕ :=
  2 * Price.field + 2 * (Price.call 1 + laneCode.priceModel) +
    Price.op .multiply acc keyBase + Price.op .add (acc * keyBase) (laneCode (w.limb 0)) +
    Price.op .multiply (acc * keyBase + laneCode (w.limb 0)) keyBase +
    Price.op .add ((acc * keyBase + laneCode (w.limb 0)) * keyBase) (laneCode (w.limb 1)) +
    Price.body

theorem laneCode_lt (x : K) : laneCode x < keyBase := lt_keyBase (UInt64.toNat_lt_size _)

/-- **A word pushed onto `s` digits: at most `276 + 6s`**, the packing then `s + 2` digits. -/
theorem pushWord.priceModel_le {acc s : ℕ} (w : E) (hacc : acc < keyBase ^ s)
    (hs : s + 2 ≤ 192) :
    pushWord.priceModel acc w ≤ 276 + 6 * s ∧ pushWord acc w < keyBase ^ (s + 2) := by
  have h0 := push_lt (laneCode_lt (w.limb 0)) hacc
  have p1 := pushDigit_le (laneCode_lt (w.limb 0)) hacc (by omega)
  have p2 := pushDigit_le (laneCode_lt (w.limb 1)) h0 (by omega)
  refine ⟨?_, push_lt (laneCode_lt (w.limb 1)) h0⟩
  unfold pushWord.priceModel
  simp only [laneCode.priceModel, Glue.values] at p1 p2 ⊢
  omega

/-- **`n` words packed onto `s` digits: `s + 2n` digits.** -/
theorem packWordsR_lt (d : Dict) {κ : ℕ} (L : MemoryImage κ) :
    ∀ (n : ℕ) (a : K) (acc s : ℕ), acc < keyBase ^ s → s + 2 * n ≤ 192 →
      (packWordsR d L a n acc).1 < keyBase ^ (s + 2 * n)
  | 0, a, acc, s, h, _ => by simpa [packWordsR] using h
  | n + 1, a, acc, s, h, hs => by
    have hv := (pushWord.priceModel_le (wordR d L a) h (by omega)).2
    rw [packWordsR, show s + 2 * (n + 1) = s + 2 + 2 * n by omega]
    exact packWordsR_lt d L n _ _ (s + 2) hv (by omega)

/-! ## The readers' key -/

/-- **`codeDigits ps`**: per code its two lanes consed. -/
def codeDigits.priceModel : List (ℕ × ℕ) → ℕ
  | [] => Glue.listE
  | _ :: ps => codeDigits.priceModel ps + Price.case + Price.fields 2 + 2 * Price.field +
      2 * Price.ctor 2 + Price.call 1 + Price.body

theorem codeDigits.priceModel_eq : ∀ ps, codeDigits.priceModel ps = 221 * ps.length + 54
  | [] => by simp only [codeDigits.priceModel, Glue.values, List.length_nil]
  | _ :: ps => by
    rw [codeDigits.priceModel, codeDigits.priceModel_eq ps, List.length_cons]
    simp only [Glue.values]; omega

theorem length_codeDigits : ∀ ps : List (ℕ × ℕ), (codeDigits ps).length = 2 * ps.length
  | [] => rfl
  | _ :: ps => by
    simp only [codeDigits, List.length_cons, length_codeDigits ps]; omega

/-- `xs ++ ys`, `n` the length of `xs`: per element the `case`, the cons, the recursive call. -/
def appendP (n : ℕ) : ℕ :=
  (Price.case + Price.fields 2 + Price.ctor 2 + Price.call 2 + Price.body) * n + Glue.listE

/-- **`keyDigits k`**: the key's parts, both codes' digits, the separator consed, the append,
the callee's index consed. -/
def keyDigits.priceModel (k : CallKey) : ℕ :=
  4 * Price.field + 2 * Price.call 1 + codeDigits.priceModel k.2.1 +
    codeDigits.priceModel k.2.2 + Price.ctor 2 + Price.call 2 +
    appendP (codeDigits k.2.1).length + Price.ctor 2 + Price.body

theorem keyDigits.priceModel_le (k : CallKey) :
    keyDigits.priceModel k ≤ 541 * (k.2.1.length + k.2.2.length) + 444 := by
  simp only [keyDigits.priceModel, codeDigits.priceModel_eq, length_codeDigits, appendP,
    Glue.values]
  omega

theorem length_keyDigits (k : CallKey) :
    (keyDigits k).length = 2 * (k.2.1.length + k.2.2.length) + 2 := by
  simp only [keyDigits, List.length_cons, List.length_append, length_codeDigits]; omega

/-- A key the map tells apart has digits below the base. -/
theorem keyDigits_lt {k : CallKey} (hk : KeyOk k) : ∀ x ∈ keyDigits k, x < keyBase := by
  intro x hx
  rw [keyDigits, List.mem_cons, List.mem_append, List.mem_cons] at hx
  have hl := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.1)
    fun p hp ↦ hk.2 p (List.mem_append_left _ hp)
  have hr := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.2)
    fun p hp ↦ hk.2 p (List.mem_append_right _ hp)
  unfold keyBase
  rcases hx with rfl | hx | rfl | hx
  · exact hk.1.trans (by omega)
  · exact (hl x hx).trans (by omega)
  · exact Nat.lt_succ_self _
  · exact (hr x hx).trans (by omega)

/-- **`packF keyBase acc xs`**: per digit the `case`, the product by the base and the sum, the
recursive call. -/
def packF.priceModel : ℕ → List ℕ → ℕ
  | _, [] => Glue.listE
  | acc, x :: xs => Price.case + Price.fields 2 + Price.op .multiply acc keyBase +
      Price.op .add (acc * keyBase) x + Price.call 3 + packF.priceModel (acc * keyBase + x) xs +
      Price.body

/-- **`n` digits packed onto `s`: `183 + 3s` a digit, `2` a digit squared**, the packing then
`s + n` digits. -/
theorem packF.priceModel_le : ∀ (xs : List ℕ) (acc s : ℕ), acc < keyBase ^ s →
    (∀ x ∈ xs, x < keyBase) → s + xs.length ≤ 192 →
      packF.priceModel acc xs ≤ (183 + 3 * s) * xs.length + 2 * (xs.length * xs.length) + 54 ∧
        packF keyBase acc xs < keyBase ^ (s + xs.length)
  | [], acc, s, h, _, _ => ⟨by simp only [packF.priceModel, Glue.values]; omega, h⟩
  | x :: xs, acc, s, h, hx, hs => by
    rw [List.length_cons] at hs ⊢
    have hd := pushDigit_le (hx x List.mem_cons_self) h (by omega)
    obtain ⟨ih, ihv⟩ := packF.priceModel_le xs (acc * keyBase + x) (s + 1)
      (push_lt (hx x List.mem_cons_self) h) (fun y hy ↦ hx y (List.mem_cons_of_mem _ hy))
      (by omega)
    refine ⟨?_, by rw [packF]; rwa [show s + (xs.length + 1) = s + 1 + xs.length by omega]⟩
    generalize xs.length = n at *
    have e1 : (183 + 3 * (s + 1)) * n = 186 * n + 3 * (s * n) := by ring
    have e2 : (183 + 3 * s) * (n + 1) = 183 * n + 183 + 3 * (s * n) + 3 * s := by ring
    have e3 : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by ring
    rw [packF.priceModel]
    simp only [Glue.values] at ih hd ⊢
    omega

/-- **`callAddr k`**: the digits, their packing onto `1`, `tagKey`. -/
def callAddr.priceModel (k : CallKey) : ℕ :=
  Price.call 1 + keyDigits.priceModel k + Price.call 3 + packF.priceModel 1 (keyDigits k) +
    Price.call 2 + tagKey.priceModel tagEntries (packF keyBase 1 (keyDigits k)) + Price.body

/-- The key's number of a key of `w ≤ 94` words, its digits `2w + 2`: below `2^(64(2w+6))`. -/
theorem callAddr_lt {k : CallKey} (hk : KeyOk k) (hw : k.2.1.length + k.2.2.length ≤ 94) :
    packF keyBase 1 (keyDigits k) < 2 ^ (64 * (2 * (k.2.1.length + k.2.2.length) + 6)) := by
  have := (packF.priceModel_le (keyDigits k) 1 1 (by rw [pow_one]; exact keyBase_pos)
    (keyDigits_lt hk) (by rw [length_keyDigits]; omega)).2
  rw [length_keyDigits] at this
  exact Nat.lt_of_lt_of_le this ((keyBase_pow_le (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **The key's number, of a key of `w ≤ 94` words**: at most `8w² + 937w + 1127`. -/
theorem callAddr.priceModel_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    callAddr.priceModel k ≤ 8 * ((k.2.1.length + k.2.2.length) * (k.2.1.length + k.2.2.length)) +
      937 * (k.2.1.length + k.2.2.length) + 1127 := by
  have hP := (packF.priceModel_le (keyDigits k) 1 1 (by rw [pow_one]; exact keyBase_pos)
    (keyDigits_lt hk) (by rw [length_keyDigits]; omega)).1
  have hK := keyDigits.priceModel_le k
  have hl := callAddr_lt hk hw
  rw [length_keyDigits] at hP
  generalize k.2.1.length + k.2.2.length = w at *
  have ht := tagKey.priceModel_le (t := tagEntries) (m := 2 * w + 6 + 1)
    (k := packF keyBase 1 (keyDigits k)) (by decide) (by omega)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (mul256_lt hl))
  clear hl
  have e : (2 * w + 2) * (2 * w + 2) = 4 * (w * w) + 8 * w + 4 := by ring
  unfold callAddr.priceModel
  simp only [Glue.values] at *
  omega

/-- The entry map's key of a key of `w ≤ 94` words, plus one, has at most `2w + 7` limbs. -/
theorem limbs_callAddr_le {k : CallKey} (hk : KeyOk k) (hw : k.2.1.length + k.2.2.length ≤ 94) :
    limbs (callAddr k + 1) ≤ 2 * (k.2.1.length + k.2.2.length) + 7 := by
  have hl := callAddr_lt hk hw
  generalize k.2.1.length + k.2.2.length = w at *
  apply Price.limbs_le (m := 2 * w + 6 + 1) (by omega)
  rw [callAddr, tagKey_eq (by decide)]
  exact Nat.lt_of_le_of_lt (by unfold tagEntries; omega) (mul256_lt hl)

/-- **`emGet d k`**: `callAddr k`, the read, on `c + 1` the frame `K.ofLane (UInt64.ofNat c)`,
`some`. -/
def emGet.priceModel (k : CallKey) : ℕ :=
  Price.call 1 + callAddr.priceModel k + Price.dictGet (callAddr k) + Price.letIn +
    Glue.caseNat 0 (Glue.wide + Price.ctor 1) + Price.body

/-- **The entry map's read of a key of `w ≤ 94` words**: at most `8w² + 943w + 1393`. -/
theorem emGet.priceModel_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    emGet.priceModel k ≤ 8 * ((k.2.1.length + k.2.2.length) * (k.2.1.length + k.2.2.length)) +
      943 * (k.2.1.length + k.2.2.length) + 1393 := by
  have h1 := callAddr.priceModel_le hk hw
  have h2 := limbs_callAddr_le hk hw
  simp only [emGet.priceModel, Price.dictGet, Price.dictCell, Glue.values, A]
  omega

/-- **`frR d j args rets`**: the callee's canonical index (two comparisons, the `if`), the call's
key (`callKey`: both lists' codes, `List.map`), the map's read. -/
def frR.priceModel (j : ℕ) (args rets : List E) : ℕ :=
  Price.call 1 + 2 * Glue.wide + 2 * Price.case + Price.body + Price.call 3 +
    (2 * (Price.field + Price.call 1 + laneCode.priceModel) + Price.ctor 2 + Price.body + 223) *
      (args.length + rets.length) + 2 * Glue.listE + 2 * (Price.closure 0 + Price.call 2) +
    2 * Price.ctor 2 + Price.body + Price.call 2 +
    emGet.priceModel (callKey (Fast.canonIndex j) args rets) + Price.body

/-- **The readers' frame lookup, a key of `w ≤ 94` words: at most `8w² + 1380w + 2057`.** -/
theorem frR.priceModel_le (j : ℕ) {args rets : List E} (hw : args.length + rets.length ≤ 94) :
    frR.priceModel j args rets ≤ 8 * ((args.length + rets.length) *
      (args.length + rets.length)) + 1380 * (args.length + rets.length) + 2057 := by
  have hk := keyOk_callKey ((canonIndex_lt j).trans nFns_lt) args rets
  have hl : (callKey (Fast.canonIndex j) args rets).2.1.length +
      (callKey (Fast.canonIndex j) args rets).2.2.length = args.length + rets.length := by
    simp [callKey]
  have h := emGet.priceModel_le hk (by rw [hl]; exact hw)
  rw [hl] at h
  simp only [frR.priceModel, laneCode.priceModel, Glue.values]
  omega

end

end LeanVM.Guest.DecodeR
