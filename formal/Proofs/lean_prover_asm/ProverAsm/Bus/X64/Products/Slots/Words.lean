module

public import ProverAsm.Bus.X64.Products.Slots.Effect
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# A slot's value as 64-bit words

The trampolines hold a slot's value, `k` `F192`s, as `3 k` words in `ymm` lanes. `accW xs w` is word
`w` of the list `xs`: limb `w % 3` of its `w / 3`th `F192`. A sum is the words' XOR (`accW_zipWith`),
the claim's sum after task `i` the sum before XOR task `i`'s value (`accW_accAt_succ`); a slot's
values are its words (`accW_vals`); a value in memory gives its words (`wordOf_esAt`); and the bytes
the claim puts in its slot are the tag and the words (`slotBytes_getD`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Bus LeanVM.Parameters
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length E_limb_bytes)

@[expose] public section

/-- Word `w` of the `F192`s `xs`: limb `w % 3` of the `w / 3`th. -/
def accW (xs : List E) (w : Nat) : BitVec 64 :=
  ((xs.getD (w / 3) 0).limb ⟨w % 3, Nat.mod_lt _ (by decide)⟩).lane.toBitVec

/-- The claim's sum after its tasks `start … i - 1`, from the slot's values `v0`. -/
def accAt (val : Nat → List E) (start : Nat) (v0 : List E) (i : Nat) : List E :=
  (List.range' start (i - start)).foldl (fun acc j ↦ List.zipWith (· + ·) acc (val j)) v0

end

public section

private theorem getD_lt {α : Type} (l : List α) (d : α) {n : Nat} (hn : n < l.length) :
    l.getD n d = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

/-- Byte `t` of `wordBytes x` is byte `t` of its bits. -/
private theorem wordBytes_getElem? (x : UInt64) {t : Nat} (ht : t < 8) :
    (LeanVM.Protocol.KeccakHash.wordBytes x)[t]? = some (Sym.byteOf x.toBitVec t) := by
  rw [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * t).toUInt64.toNat % 64 = 8 * t by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem E_limb_add (x y : E) (l : Fin 3) : ((x + y).limb l).lane = (x.limb l).lane ^^^ (y.limb l).lane := by
  match l with
  | 0 | 1 | 2 => rfl

/-- **A sum's words are the words' XOR.** -/
theorem accW_zipWith {a b : List E} {w : Nat} (ha : w / 3 < a.length) (hb : w / 3 < b.length) :
    accW (List.zipWith (· + ·) a b) w = accW a w ^^^ accW b w := by
  unfold accW
  rw [getD_lt _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    getD_lt _ _ ha, getD_lt _ _ hb, E_limb_add, UInt64.toBitVec_xor]

theorem length_accAt {val : Nat → List E} {k : Nat} (hval : ∀ j, (val j).length = k) (start : Nat)
    {v0 : List E} (h0 : v0.length = k) (i : Nat) : (accAt val start v0 i).length = k := by
  unfold accAt
  generalize List.range' start (i - start) = l
  induction l generalizing v0 with
  | nil => exact h0
  | cons j l ih =>
    rw [List.foldl_cons]
    exact ih (by rw [List.length_zipWith, h0, hval]; omega)

theorem accAt_start (val : Nat → List E) (start : Nat) (v0 : List E) : accAt val start v0 start = v0 := by
  simp [accAt]

theorem accAt_succ (val : Nat → List E) {start i : Nat} (h : start ≤ i) (v0 : List E) :
    accAt val start v0 (i + 1) = List.zipWith (· + ·) (accAt val start v0 i) (val i) := by
  unfold accAt
  rw [show i + 1 - start = (i - start) + 1 by omega, List.range'_1_concat, List.foldl_append,
    show start + (i - start) = i by omega]
  rfl

/-- **The sum after task `i`**: word by word, the sum before XOR task `i`'s value. -/
theorem accW_accAt_succ {val : Nat → List E} {k : Nat} (hval : ∀ j, (val j).length = k)
    {start i : Nat} (h : start ≤ i) {v0 : List E} (h0 : v0.length = k) {w : Nat} (hw : w < 3 * k) :
    accW (accAt val start v0 (i + 1)) w = accW (accAt val start v0 i) w ^^^ accW (val i) w := by
  rw [accAt_succ val h, accW_zipWith (by rw [length_accAt hval start h0]; omega)
    (by rw [hval]; omega)]

/-- Words of zeros are zero. -/
theorem accW_replicate (k w : Nat) : accW (List.replicate k 0) w = 0 := by
  have h0 : (List.replicate k (0 : E)).getD (w / 3) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  unfold accW
  rw [h0]
  match (⟨w % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-- Limb `l` of the `F192` at `a` is the word at `a + 8 l`. -/
theorem eOf_limb (d : DataMem) (a : BitVec 64) (l : Fin 3) :
    ((eOf d a).limb l).lane.toBitVec = BitVec.ofNat 64 (wordOf d (off a (8 * l.val)) 8) := by
  apply BitVec.eq_of_toNat_eq
  match l with
  | 0 => simp [eOf, E.limb, off]
  | 1 => simp [eOf, E.limb]
  | 2 => simp [eOf, E.limb]

/-- **A slot's values' words** are its words, its tag set; zero, its tag clear. -/
theorem accW_vals (y : SlotView) (d : DataMem) (a : BitVec 64) {w : Nat} (hw : w < 3 * y.k) :
    accW (y.vals d a) w =
      if wordOf d a 8 % 2 = 1 then BitVec.ofNat 64 (wordOf d (off a (8 + 8 * w)) 8) else 0 := by
  unfold SlotView.vals
  split
  · unfold accW
    rw [getD_lt _ _ (by simp; omega), List.getElem_map, List.getElem_range, eOf_limb, off, off_add,
      show 8 + 24 * (w / 3) + 8 * (w % 3) = 8 + 8 * w by omega]
  · exact accW_replicate _ _

/-- The bytes of a list of `F192`s: those of the `q`th from `24 q`. -/
theorem flatMap_toBytes_getElem : ∀ (xs : List E) (q i : Nat) (_hq : q < xs.length) (_hi : i < 24),
    (xs.flatMap E.toBytes)[24 * q + i]? = xs[q].toBytes[i]?
  | [], _, _, hq, _ => absurd hq (by simp)
  | x :: xs, 0, i, _, hi => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add,
      List.getElem?_append_left (by rw [E_toBytes_length]; omega), List.getElem_cons_zero]
  | x :: xs, q + 1, i, hq, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [E_toBytes_length]; omega),
      E_toBytes_length, show 24 * (q + 1) + i - 24 = 24 * q + i by omega]
    exact flatMap_toBytes_getElem xs q i (by simpa using hq) hi

/-- Byte `t` of word `w` of the bytes of a list of `F192`s. -/
theorem flatMap_toBytes_word (xs : List E) {w t : Nat} (hw : w < 3 * xs.length) (ht : t < 8) :
    (xs.flatMap E.toBytes)[8 * w + t]? = some (Sym.byteOf (accW xs w) t) := by
  have hq : w / 3 < xs.length := by omega
  have hl : 8 * (w % 3) + t < xs[w / 3].toBytes.length := by rw [E_toBytes_length]; omega
  rw [show 8 * w + t = 24 * (w / 3) + (8 * (w % 3) + t) by omega,
    flatMap_toBytes_getElem xs _ _ hq (by omega), List.getElem?_eq_getElem hl,
    E_limb_bytes xs[w / 3] ⟨w % 3, Nat.mod_lt _ (by decide)⟩ t ht, ← List.getElem?_eq_getElem,
    wordBytes_getElem? _ ht]
  unfold accW
  rw [getD_lt _ _ hq]

/-- **A value in memory gives its words.** -/
theorem wordOf_esAt {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) {w : Nat}
    (hw : w < 3 * xs.length) : BitVec.ofNat 64 (wordOf d (off a (8 * w)) 8) = accW xs w := by
  have hb : ∀ t < 8, d.get? (off a (8 * w) + BitVec.ofNat 64 t) = some (Sym.byteOf (accW xs w) t) := by
    intro t ht
    have hx := flatMap_toBytes_word xs hw ht
    obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hx
    rw [off_add, h.2 _ hl, he]
  have := wordAt_of_usizeAt (usizeAt_of_bytes (d := d) (a := off a (8 * w)) (x := accW xs w) hb)
  rw [this.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverAsm.Bus.X64.Products
