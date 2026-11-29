module

public import LeanVM.Ram.Price.Decoder.Lanes

/-!
# The fast decoder's prices: the entry map

The models of `Guest/DecodeR/Tables.lean`'s entry map: a key's digits (`keyDigits`), their
packing into one number (`packDigits`, `callAddr`), the read and the write (`emGet`, `emSet`).
On a key of `w` words (`KeyOk`, `w ≤ 94`):

* the digits: `2w + 2` (`length_keyDigits`), built at `541` a word (`keyDigits.priceModel_le`);
* **the packing is quadratic**: the `i`-th digit from the end multiplies a number of `i + 4`
  limbs by the base, `3i + 172` (`packDigits.priceModel_le`);
* `callAddr`: at most `6w² + 898w + 1128` (`callAddr.priceModel_le`); `emGet`, `emSet` add the
  dictionary's access at the key's `2w + 7` limbs: `6w² + 904w + 1394`, `6w² + 904w + 1320`
  (`emGet.priceModel_le`, `emSet.priceModel_le`).

At the guest's widest key (`w = 66`, `134` digits) `callAddr` is at most `86532`: the packing
`49835`, of which its quadratic part `26733` (`3/2` a digit squared), the digits' list `36150`.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Ram LeanVM.Parameters LeanVM.Guest.Located
open LeanVM.Machine (Op limbs)

@[expose] public section

/-! ## The digits -/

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
theorem keyDigits_lt {k : CallKey} (hk : KeyOk k) : ∀ x ∈ keyDigits k, x < 2 ^ 64 + 1 := by
  intro x hx
  rw [keyDigits, List.mem_cons, List.mem_append, List.mem_cons] at hx
  have hl := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.1)
    fun p hp ↦ hk.2 p (List.mem_append_left _ hp)
  have hr := lt_of_mem_codeDigits (M := 2 ^ 64) (ps := k.2.2)
    fun p hp ↦ hk.2 p (List.mem_append_right _ hp)
  rcases hx with rfl | hx | rfl | hx
  · exact hk.1.trans (by omega)
  · exact (hl x hx).trans (by omega)
  · exact Nat.lt_succ_self _
  · exact (hr x hx).trans (by omega)

/-! ## The packing -/

/-- **`packDigits B xs`**: per digit the `case`, the recursive call, the product by `B` and the
sum. -/
def packDigits.priceModel (B : ℕ) : List ℕ → ℕ
  | [] => Glue.listE
  | x :: xs => packDigits.priceModel B xs + Price.case + Price.fields 2 + Price.call 2 +
      Price.op .multiply B (packDigits B xs) + Price.op .add x (B * packDigits B xs) + Price.body

theorem packDigits_lt {B : ℕ} (hB : 1 < B) :
    ∀ {xs : List ℕ}, (∀ x ∈ xs, x < B) → packDigits B xs < B ^ (xs.length + 1)
  | [], _ => by simpa [packDigits] using hB
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hp := packDigits_lt hB (xs := xs) fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hp)
    rw [Nat.mul_succ] at this
    rw [packDigits, List.length_cons, pow_succ' B (xs.length + 1)]
    omega

/-- A packing of `n ≤ 190` digits below `B ≤ 2^65` has at most `n + 4` limbs, and the entry
map's key of it (`8p + 1`), plus one, `n + 5`. -/
theorem limbs_pack_le {B : ℕ} (hB1 : 1 < B) (hB : B ≤ 2 ^ 65) {xs : List ℕ}
    (h : ∀ x ∈ xs, x < B) (hn : xs.length ≤ 190) :
    limbs (packDigits B xs) ≤ xs.length + 4 ∧ limbs (8 * packDigits B xs + 2) ≤ xs.length + 5 := by
  have hp := packDigits_lt hB1 h
  have hB' : B ^ (xs.length + 1) ≤ 2 ^ (65 * (xs.length + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hB _
  generalize packDigits B xs = p at *
  generalize xs.length = n at *
  have hp' : p < 2 ^ (65 * (n + 1)) := lt_of_lt_of_le hp hB'
  constructor
  · apply (LeanVM.Cost.limbs_le_iff (by omega)).2
    exact lt_of_lt_of_le hp' (Nat.pow_le_pow_right (by norm_num) (by omega))
  · apply (LeanVM.Cost.limbs_le_iff (by omega)).2
    calc 8 * p + 2 < 2 ^ 3 * 2 ^ (65 * (n + 1)) := by omega
      _ = 2 ^ (65 * (n + 1) + 3) := by rw [pow_add, Nat.mul_comm]
      _ ≤ 2 ^ (64 * (n + 5)) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The packing of `n ≤ 190` digits** in a base `B ≤ 2^65`: twice its price at most
`3n² + 341n + 108`. -/
theorem packDigits.priceModel_le {B : ℕ} (hB1 : 1 < B) (hB : B ≤ 2 ^ 65) (hB2 : limbs B ≤ 2) :
    ∀ {xs : List ℕ}, (∀ x ∈ xs, x < B) → xs.length ≤ 190 →
      2 * packDigits.priceModel B xs ≤ 3 * (xs.length * xs.length) + 341 * xs.length + 108
  | [], _, _ => by norm_num [packDigits.priceModel, Glue.values]
  | x :: xs, h, hn => by
    have hx := h x List.mem_cons_self
    have h' : ∀ y ∈ xs, y < B := fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons] at hn
    have ih := packDigits.priceModel_le hB1 hB hB2 h' (by omega)
    have hl := (limbs_pack_le hB1 hB h' (by omega)).1
    have hl' := (limbs_pack_le hB1 hB h (by rw [List.length_cons]; omega)).1
    rw [packDigits, List.length_cons] at hl'
    have hx2 : limbs x ≤ 2 := Price.limbs_le_two (by omega)
    rw [packDigits.priceModel, List.length_cons]
    generalize packDigits.priceModel B xs = P at *
    generalize packDigits B xs = p at *
    have m1 : limbs (B * p) ≤ limbs (x + B * p) := LeanVM.Cost.limbs_mono (by omega)
    have m2 : limbs B * limbs p ≤ 2 * limbs p := Nat.mul_le_mul_right _ hB2
    have hsq : (xs.length + 1) * (xs.length + 1) =
        xs.length * xs.length + 2 * xs.length + 1 := by ring
    simp only [Price.op, Price.opBody, Op.price, Op.eval, Glue.values]
    omega

theorem keyBase_facts : 1 < 2 ^ 64 + 1 ∧ 2 ^ 64 + 1 ≤ 2 ^ 65 ∧ limbs (2 ^ 64 + 1) ≤ 2 :=
  ⟨by norm_num, by norm_num, Price.limbs_le_two (by norm_num)⟩

/-! ## The key's number, the read and the write -/

/-- **`callAddr k`**: the base `2^64 + 1`, the digits, their packing, `tagKey 1`. -/
def callAddr.priceModel (k : CallKey) : ℕ :=
  2 * Glue.wide + Price.call 1 + keyDigits.priceModel k + Price.call 2 +
    packDigits.priceModel (2 ^ 64 + 1) (keyDigits k) + Price.call 2 +
    tagKey.priceModel 1 (packDigits (2 ^ 64 + 1) (keyDigits k)) + Price.body

/-- The entry map's key of a key of `w ≤ 94` words, plus one, has at most `2w + 7` limbs. -/
theorem limbs_callAddr_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    limbs (callAddr k + 1) ≤ 2 * (k.2.1.length + k.2.2.length) + 7 := by
  have := (limbs_pack_le keyBase_facts.1 keyBase_facts.2.1 (keyDigits_lt hk)
    (by rw [length_keyDigits]; omega)).2
  rw [length_keyDigits] at this
  rw [callAddr, tagKey, show 8 * packDigits (2 ^ 64 + 1) (keyDigits k) + 1 + 1 =
    8 * packDigits (2 ^ 64 + 1) (keyDigits k) + 2 by omega]
  omega

/-- **The key's number, of a key of `w ≤ 94` words**: at most `6w² + 898w + 1128`. -/
theorem callAddr.priceModel_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    callAddr.priceModel k ≤ 6 * ((k.2.1.length + k.2.2.length) * (k.2.1.length + k.2.2.length)) +
      898 * (k.2.1.length + k.2.2.length) + 1128 := by
  have hd := keyDigits_lt hk
  have hlen := length_keyDigits k
  obtain ⟨hB1, hB, hB2⟩ := keyBase_facts
  have hP := packDigits.priceModel_le hB1 hB hB2 hd (by omega)
  have hl := limbs_pack_le hB1 hB hd (by omega)
  have hK := keyDigits.priceModel_le k
  rw [hlen] at hP hl
  have h8 : limbs (8 * packDigits (2 ^ 64 + 1) (keyDigits k)) ≤
      limbs (8 * packDigits (2 ^ 64 + 1) (keyDigits k) + 2) := LeanVM.Cost.limbs_mono (by omega)
  have h81 : limbs (8 * packDigits (2 ^ 64 + 1) (keyDigits k) + 1) ≤
      limbs (8 * packDigits (2 ^ 64 + 1) (keyDigits k) + 2) := LeanVM.Cost.limbs_mono (by omega)
  have hl8 : limbs 8 = 1 := limbs_eq_one (by norm_num)
  have hl1 : limbs 1 = 1 := limbs_eq_one (by norm_num)
  unfold callAddr.priceModel tagKey.priceModel
  generalize packDigits.priceModel (2 ^ 64 + 1) (keyDigits k) = P at *
  generalize packDigits (2 ^ 64 + 1) (keyDigits k) = p at *
  generalize k.2.1.length + k.2.2.length = w at *
  have hsq : (2 * w + 2) * (2 * w + 2) = 4 * (w * w) + 8 * w + 4 := by ring
  simp only [Price.op, Price.opBody, Op.price, Op.eval, hl8, hl1, Nat.one_mul, Glue.values]
  omega

/-- **`emGet d k`**: `callAddr k`, the read, on `c + 1` the frame `K.ofLane (UInt64.ofNat c)`
(`c &&& (2^64 - 1)`, on a word), `some`. -/
def emGet.priceModel (k : CallKey) : ℕ :=
  Price.call 1 + callAddr.priceModel k + Price.dictGet (callAddr k) + Price.letIn +
    Glue.caseNat 0 (Glue.wide + Price.ctor 1) + Price.body

/-- **`emSet d k fp`**: `callAddr k`, `laneCode fp + 1`, the write. -/
def emSet.priceModel (k : CallKey) : ℕ :=
  Price.call 1 + callAddr.priceModel k + Price.call 1 + laneCode.priceModel + Glue.wide +
    Price.dictSet (callAddr k) + Price.body

/-- **The entry map's read of a key of `w ≤ 94` words**: at most `6w² + 904w + 1394`. -/
theorem emGet.priceModel_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    emGet.priceModel k ≤ 6 * ((k.2.1.length + k.2.2.length) * (k.2.1.length + k.2.2.length)) +
      904 * (k.2.1.length + k.2.2.length) + 1394 := by
  have h1 := callAddr.priceModel_le hk hw
  have h2 := limbs_callAddr_le hk hw
  simp only [emGet.priceModel, Price.dictGet, Price.dictCell, Glue.values, A]
  omega

/-- **The entry map's write at a key of `w ≤ 94` words**: at most `6w² + 904w + 1320`. -/
theorem emSet.priceModel_le {k : CallKey} (hk : KeyOk k)
    (hw : k.2.1.length + k.2.2.length ≤ 94) :
    emSet.priceModel k ≤ 6 * ((k.2.1.length + k.2.2.length) * (k.2.1.length + k.2.2.length)) +
      904 * (k.2.1.length + k.2.2.length) + 1320 := by
  have h1 := callAddr.priceModel_le hk hw
  have h2 := limbs_callAddr_le hk hw
  simp only [emSet.priceModel, Price.dictSet, Price.dictCell, laneCode.priceModel, Glue.values, A]
  omega

end

end LeanVM.Guest.DecodeR
