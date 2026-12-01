module

public import LeanVM.Ram.Rules.CoreArrays
public import LeanVM.Ram.Rules.Words
public import LeanVM.Ram.Lang.Rewrite
import EthLib.Cryptography.Proofs.Hash.Keccak.State

/-!
# Rules: arrays, vectors, `Fin`, `E`, bit vectors, two lanes, bytes, 32-bit words

The compiler's rules on arrays and their kin (`arrSize` to `bvOfNat`): an array primitive costs its
`Price` (`arrSize`, `arrGet`, `arrOfList n`, `arrToList n`, `arrReplicate n`), a rule that only
changes a value's type nothing.

There is no rule for an array's mutators (`push`, `++`, `setIfInBounds`, `extract`): a compiled
function builds an array whole (`Array.ofFn`, `List.toArray`), and updates in place go through the
dictionary.
-/

namespace LeanVM.Ram.Rule

open LeanVM.Ram.Lang (MachineValue MachineProgram Term MachineEncoding encodeValue enc_word)
open LeanVM.Parameters (E K)

@[expose] public section

variable {P : MachineProgram} {env : List MachineValue} {α : Type} [MachineEncoding α]

/-! ## Arrays -/

theorem arrSize {t : Term} {a : Array α} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.primitive .arraySize [t]) (encodeValue a.size) (c + Price.arrSize) := by
  have h' := Runs.arrSize (RunsList.cons h RunsList.nil)
  rw [Array.size_map, Nat.add_zero] at h'
  exact h'

theorem arrReplicate {t u : Term} {n : ℕ} {x : α} {c d : ℕ}
    (h : Runs P env t (encodeValue n) c) (hb : Runs P env u (encodeValue x) d) :
    Runs P env (.primitive .arrayReplicate [t, u]) (encodeValue (Array.replicate n x))
      (c + d + Price.arrReplicate n) := by
  have h' := Runs.arrReplicate (RunsList.cons h (RunsList.cons hb RunsList.nil))
  rw [← Array.map_replicate] at h'
  exact h'.of_eq (by omega)

theorem arrToList {t : Term} {a : Array α} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env (.primitive .arrayToList [t]) (encodeValue a.toList)
      (c + Price.arrToList a.size) := by
  have h' := Runs.arrToList (RunsList.cons h RunsList.nil)
  rw [Array.toList_map, Array.size_map, Nat.add_zero] at h'
  exact h'

theorem listToArray {t : Term} {l : List α} {c : ℕ} (h : Runs P env t (encodeValue l) c) :
    Runs P env (.primitive .arrayOfList [t]) (encodeValue l.toArray)
      (c + Price.arrOfList l.length) := by
  have h' := Runs.arrOfList (xs := l.map encodeValue) (RunsList.cons h RunsList.nil)
  rw [← List.map_toArray, List.length_map, Nat.add_zero] at h'
  exact h'

theorem arrayMk {t : Term} {l : List α} {c : ℕ} (h : Runs P env t (encodeValue l) c) :
    Runs P env (.primitive .arrayOfList [t]) (encodeValue (Array.mk l))
      (c + Price.arrOfList l.length) :=
  listToArray h

theorem arrGetD {t u w : Term} {a : Array α} {i : ℕ} {x : α} {c d e : ℕ}
    (h : Runs P env t (encodeValue a) c) (hi : Runs P env u (encodeValue i) d)
    (hx : Runs P env w (encodeValue x) e) :
    Runs P env (.primitive .arrayGet [t, u, w]) (encodeValue (a.getD i x))
      (c + d + e + Price.arrGet) := by
  have h' := Runs.arrGet (RunsList.cons h (RunsList.cons hi (RunsList.cons hx RunsList.nil)))
  rw [show (a.map encodeValue).getD i (encodeValue x) = encodeValue (a.getD i x) by
    simp [Array.getD_eq_getD_getElem?]] at h'
  exact h'.of_eq (by omega)

/-- `a[i]'h`: an entry in bounds. -/
theorem arrGetElem {t u : Term} {a : Array α} {i : ℕ} {h : i < a.size} {c d : ℕ}
    (ha : Runs P env t (encodeValue a) c) (hi : Runs P env u (encodeValue i) d) :
    Runs P env (.primitive .arrayGet [t, u, .literal (.constructor 0 [])]) (encodeValue (a[i]'h))
      (c + d + Price.arrGet) := by
  have h' := Runs.arrGet (RunsList.cons ha (RunsList.cons hi (RunsList.cons
    (Runs.val (.constructor 0 [])) RunsList.nil)))
  rw [show (a.map encodeValue).getD i (.constructor 0 []) = encodeValue a[i] by simp [h]] at h'
  exact h'.of_eq (by omega)

/-- `a[i]?`: `i < a.size`, then the entry. -/
theorem arrGetElem? {t u : Term} {a : Array α} {i : ℕ} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hi : Runs P env u (encodeValue i) d) :
    Runs P env (.case (.primitive .lessThan [u, .primitive .arraySize [t]]) [.constructor 0 [],
        .constructor 1 [.primitive .arrayGet [t, u, .literal (.constructor 0 [])]]] [0, 0])
      (encodeValue a[i]?) (d + (c + Price.arrSize) + Price.op .lessThan i a.size +
        (if i < a.size then c + d + Price.arrGet + Price.ctor 1 else 0) + Price.case) := by
  have hlt := nat₂ (o := .lessThan) hi (arrSize h) rfl
  by_cases hia : i < a.size
  · have hc : MachineValue.ofBool (decide (i < a.size)) = .constructor 1 [] := by
      simp [MachineValue.ofBool, hia]
    rw [Array.getElem?_eq_getElem hia]
    exact (Runs.case (k := 1) (fs := []) (hc ▸ hlt) rfl rfl (Runs.ctor (List.cons_ne_nil _ _)
      (RunsList.cons (arrGetElem (h := hia) h hi) RunsList.nil))).of_eq
      (by simp only [hia, ↓reduceIte, List.length_singleton, List.length_nil, Price.fields_zero]
          omega)
  · have hc : MachineValue.ofBool (decide (i < a.size)) = .constructor 0 [] := by
      simp [MachineValue.ofBool, hia]
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hia)]
    exact (Runs.case (k := 0) (fs := []) (hc ▸ hlt) rfl rfl (Runs.tag 0)).of_eq
      (by simp only [hia, ↓reduceIte, List.length_nil, Price.fields_zero])

/-- A subtype's value: the same value. -/
theorem subtypeVal {t : Term} {p : α → Prop} {x : Subtype p} {c : ℕ}
    (h : Runs P env t (encodeValue x) c) : Runs P env t (encodeValue x.val) c := h

/-- A subtype's element: the same value. -/
theorem subtypeMk {t : Term} {p : α → Prop} {x : α} {hx : p x} {c : ℕ}
    (h : Runs P env t (encodeValue x) c) : Runs P env t (encodeValue (⟨x, hx⟩ : Subtype p)) c := h

/-- An array of numbers given by a list, as a literal of the program: its encoding
(`Term.literal`), written through the list (`List.map`, which the kernel evaluates structurally
where it measures the program, unlike `Array.map`). The compiler applies it to the constants the
rules table lists (the guest decoder's tables), whose encodings are far smaller than their
code. -/
theorem literalNats (l : List ℕ) :
    Runs P env (.literal (.array (l.map encodeValue).toArray)) (encodeValue l.toArray) 0 := by
  have h : encodeValue l.toArray = MachineValue.array (l.map encodeValue).toArray := by
    show MachineValue.array (l.toArray.map encodeValue) = _
    simp
  rw [h]; exact Runs.val _

/-- An array of arrays of numbers given by a list of lists, as a literal of the program. -/
theorem literalNatArrays (l : List (List ℕ)) :
    Runs P env (.literal (.array (l.map fun r ↦ MachineValue.array (r.map
        encodeValue).toArray).toArray))
      (encodeValue (l.map List.toArray).toArray) 0 := by
  have h : encodeValue (l.map List.toArray).toArray =
      MachineValue.array (l.map fun r ↦ .array (r.map encodeValue).toArray).toArray := by
    show MachineValue.array ((l.map List.toArray).toArray.map encodeValue) = _
    simp only [List.map_toArray, List.map_map]
    congr 2
    apply List.map_congr_left
    intro r _
    show MachineValue.array (r.toArray.map encodeValue) = _
    simp
  rw [h]; exact Runs.val _

/-! ## Functions of `Fin n`, vectors -/

/-- A function of a finite domain at `i`: entry `i` of its array. -/
theorem finFunApp {t u : Term} {n : ℕ} {f : Fin n → α} {i : Fin n} {c d : ℕ}
    (h : Runs P env t (encodeValue f) c) (hi : Runs P env u (encodeValue i) d) :
    Runs P env (.primitive .arrayGet [t, u, .literal (.constructor 0 [])]) (encodeValue (f i))
      (c + d + Price.arrGet) := by
  have h' := Runs.arrGet (xs := Array.ofFn fun j ↦ encodeValue (f j)) (RunsList.cons h
    (RunsList.cons hi (RunsList.cons (Runs.val (.constructor 0 [])) RunsList.nil)))
  rw [show (Array.ofFn fun j ↦ encodeValue (f j)).getD i.val (.constructor 0 []) =
    encodeValue (f i) by simp] at h'
  exact h'.of_eq (by omega)

/-- A function of a finite domain as data: the array of its values. -/
theorem finFunOfArray {t : Term} {n : ℕ} {f : Fin n → α} {c : ℕ}
    (h : Runs P env t (encodeValue (Array.ofFn f)) c) : Runs P env t (encodeValue f) c := by
  have : encodeValue (Array.ofFn f) = encodeValue f := by
    show MachineValue.array ((Array.ofFn f).map encodeValue) =
      MachineValue.array (Array.ofFn fun i ↦ encodeValue (f i))
    rw [Array.map_ofFn]; rfl
  exact this ▸ h

/-- A vector's `get`: its array. -/
theorem vecGet {t : Term} {n : ℕ} {v : Vector α n} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) : Runs P env t (encodeValue v.get) c := by
  have : encodeValue v.get = encodeValue v := by
    show MachineValue.array (Array.ofFn fun i ↦ encodeValue (v.get i)) =
      MachineValue.array (v.toArray.map encodeValue)
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2; simp [Vector.get]
  rw [this]; exact h

/-- A vector's array: the same value. -/
theorem vecToArray {t : Term} {n : ℕ} {v : Vector α n} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) : Runs P env t (encodeValue v.toArray) c := h

/-- A Keccak state's lanes as a vector: the same value. -/
theorem lanesVector {t : Term} {s : EthLib.Cryptography.Hash.Keccak.State} {c : ℕ}
    (h : Runs P env t (encodeValue s) c) : Runs P env t (encodeValue (Lang.lanesVector s)) c := h

/-- The Keccak state of a vector of lanes: the same value. -/
theorem ofLanesVector {t : Term} {v : Vector UInt64 25} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) : Runs P env t (encodeValue (Lang.ofLanesVector v)) c := by
  have hv : Lang.lanesVector (Lang.ofLanesVector v) = v := by
    ext i hi
    unfold Lang.lanesVector Lang.ofLanesVector
    rw [Vector.getElem_ofFn, EthLib.Cryptography.Hash.Keccak.State.get_ofFn]
    rfl
  have : encodeValue (Lang.ofLanesVector v) = encodeValue v := by
    conv_rhs => rw [← hv]
    rfl
  rw [this]; exact h

/-- A vector of an array: the same value. -/
theorem vecMk {t : Term} {n : ℕ} {a : Array α} {ha : a.size = n} {c : ℕ}
    (h : Runs P env t (encodeValue a) c) : Runs P env t (encodeValue (Vector.mk a ha)) c := h

/-- `v[i]'h` of a vector: an entry in bounds. -/
theorem vecGetElem {t u : Term} {n : ℕ} {v : Vector α n} {i : ℕ} {h : i < n} {c d : ℕ}
    (hv : Runs P env t (encodeValue v) c) (hi : Runs P env u (encodeValue i) d) :
    Runs P env (.primitive .arrayGet [t, u, .literal (.constructor 0 [])]) (encodeValue (v[i]'h))
      (c + d + Price.arrGet) := by
  have h' := Runs.arrGet (RunsList.cons hv (RunsList.cons hi (RunsList.cons
    (Runs.val (.constructor 0 [])) RunsList.nil)))
  rw [show (v.toArray.map encodeValue).getD i (.constructor 0 []) = encodeValue v[i] by
    simp [h]] at h'
  exact h'.of_eq (by omega)

theorem vecToList {t : Term} {n : ℕ} {v : Vector α n} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) :
    Runs P env (.primitive .arrayToList [t]) (encodeValue v.toList) (c + Price.arrToList n) := by
  have h' := Runs.arrToList (RunsList.cons h RunsList.nil)
  rw [Array.toList_map, Array.size_map, Vector.size_toArray, Nat.add_zero] at h'
  exact h'

/-! ## `E` -/

/-- Limb `0` of a word of `E`: field `0`. -/
theorem eLimb0 {t : Term} {x : E} {c : ℕ} (h : Runs P env t (encodeValue x) c) :
    Runs P env (.field 0 t) (encodeValue (x.limb 0)) (c + Price.field) :=
  Runs.field (k := 0) (fs := [encodeValue (x.limb 0), encodeValue (x.limb 1)]) h rfl

/-- Limb `1` of a word of `E`: field `1`. -/
theorem eLimb1 {t : Term} {x : E} {c : ℕ} (h : Runs P env t (encodeValue x) c) :
    Runs P env (.field 1 t) (encodeValue (x.limb 1)) (c + Price.field) :=
  Runs.field (k := 0) (fs := [encodeValue (x.limb 0), encodeValue (x.limb 1)]) h rfl

/-- A word of `E` from its limbs. -/
theorem eOfLimbs {ta tb : Term} {a b : K} {ca cb : ℕ} (ha : Runs P env ta (encodeValue a) ca)
    (hb : Runs P env tb (encodeValue b) cb) :
    Runs P env (.constructor 0 [ta, tb]) (encodeValue (E.ofLimbs a b)) (ca + cb + Price.ctor 2) :=
  (Runs.ctor (k := 0) (List.cons_ne_nil _ _)
    (RunsList.cons ha (RunsList.cons hb RunsList.nil))).of_eq
    (by simp only [List.length_cons, List.length_nil, Nat.reduceAdd]; omega)

/-! ## `Fin`, bit vectors

The machine's encoding of `BitVec w` is `.nat v.toNat`: each rule takes it as an instance with
its defining equation, which the compiler proves by `rfl`. -/

/-- `Fin.val`: the same number. -/
theorem finVal {t : Term} {n : ℕ} {i : Fin n} {c : ℕ} (h : Runs P env t (encodeValue i) c) :
    Runs P env t (encodeValue i.val) c := h

/-- `Fin.mk`: the same number. -/
theorem finMk {t : Term} {n i : ℕ} {hi : i < n} {c : ℕ} (h : Runs P env t (encodeValue i) c) :
    Runs P env t (encodeValue (⟨i, hi⟩ : Fin n)) c := h

/-- `BitVec.ofFin`: the same number. -/
theorem bvOfFin {w : ℕ} [MachineEncoding (BitVec w)]
    (henc : ∀ v : BitVec w, encodeValue v = .nat v.toNat) {t : Term} {i : Fin (2 ^ w)} {c : ℕ}
    (h : Runs P env t (encodeValue i) c) : Runs P env t (encodeValue (BitVec.ofFin i)) c := by
  rw [henc]; exact h

/-- `BitVec.toNat`: the same number. -/
theorem bvToNat {w : ℕ} [MachineEncoding (BitVec w)]
    (henc : ∀ v : BitVec w, encodeValue v = .nat v.toNat) {t : Term} {v : BitVec w} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) : Runs P env t (encodeValue v.toNat) c := by
  rw [henc] at h; exact h

/-- `BitVec.toFin`: the same number. -/
theorem bvToFin {w : ℕ} [MachineEncoding (BitVec w)]
    (henc : ∀ v : BitVec w, encodeValue v = .nat v.toNat) {t : Term} {v : BitVec w} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) : Runs P env t (encodeValue v.toFin) c := by
  rw [henc] at h; exact h

/-- `BitVec.ofNat w n`: `n &&& (2^w - 1)`. -/
theorem bvOfNat {w : ℕ} [MachineEncoding (BitVec w)]
    (henc : ∀ v : BitVec w, encodeValue v = .nat v.toNat) {t : Term} {n : ℕ} {c : ℕ}
    (h : Runs P env t (encodeValue n) c) :
    Runs P env (.primitive .bitwiseAnd [t, .literal (.nat (2 ^ w - 1))])
      (encodeValue (BitVec.ofNat w n)) (c + Price.op .bitwiseAnd n (2 ^ w - 1)) :=
  (nat₂ h (Runs.val _) (by
    rw [henc, BitVec.toNat_ofNat]
    show some (MachineValue.nat _) = _
    rw [Nat.and_two_pow_sub_one_eq_mod])).of_eq (by omega)

/-- `UInt64.toBitVec`: the same number. -/
theorem uint64ToBitVec {t : Term} {a : UInt64} {c : ℕ} (h : Runs P env t (encodeValue a) c) :
    Runs P env t (encodeValue a.toBitVec) c := h

/-- `UInt64.ofBitVec`: the same number. -/
theorem uint64OfBitVec {t : Term} {v : BitVec 64} {c : ℕ} (h : Runs P env t (encodeValue v) c) :
    Runs P env t (encodeValue (UInt64.ofBitVec v)) c := h

/-- `a ++ b` of bit vectors, `b` of width `m`: `a <<< m ||| b`. -/
theorem bvAppend {n m : ℕ} {t u : Term} {a : BitVec n} {b : BitVec m} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseOr [.primitive .shiftLeft [t, .literal (.nat m)], u])
      (encodeValue (a ++ b))
      (c + 0 + Price.op .shiftLeft a.toNat m + d + Price.op .bitwiseOr (a.toNat <<< m) b.toNat) :=
  (nat₂ (nat₂ h (Runs.val (.nat m)) rfl) hb (by
    show some (MachineValue.nat _) = some (MachineValue.nat _)
    rw [BitVec.toNat_append])).of_eq (by omega)

/-- `x.extractLsb' s l`: `(x >>> s) &&& (2^l - 1)`. -/
theorem bvExtractLsb' {n s l : ℕ} {t u : Term} {x : BitVec n} {c d : ℕ}
    (h : Runs P env t (encodeValue x) c) (hs : Runs P env u (encodeValue s) d) :
    Runs P env (.primitive .bitwiseAnd [.primitive .shiftRight [t, u], .literal (.nat (2 ^ l - 1))])
      (encodeValue (x.extractLsb' s l))
      (c + d + Price.op .shiftRight x.toNat s + 0 +
        Price.op .bitwiseAnd (x.toNat >>> s) (2 ^ l - 1)) :=
  (nat₂ (nat₂ h hs rfl) (Runs.val (.nat (2 ^ l - 1))) (by
    show some (MachineValue.nat _) = some (MachineValue.nat _)
    rw [BitVec.extractLsb'_toNat, Nat.and_two_pow_sub_one_eq_mod])).of_eq (by omega)

/-- `^^^` of bit vectors: of their numbers. -/
theorem bvXor {n : ℕ} {t u : Term} {a b : BitVec n} {c d : ℕ}
    (h : Runs P env t (encodeValue a) c) (hb : Runs P env u (encodeValue b) d) :
    Runs P env (.primitive .bitwiseXor [t, u]) (encodeValue (a ^^^ b))
      (c + d + Price.op .bitwiseXor a.toNat b.toNat) :=
  nat₂ h hb (by
    show some (MachineValue.nat _) = some (MachineValue.nat _)
    rw [BitVec.toNat_xor])

/-! ## Two lanes, bytes, 32-bit words

The machine encodes two lanes as the number they make (`lanes2Nat`), bytes as their little-endian
number (`bytesNat`) and a `UInt32` as its number: each rule keeps the run. -/

/-- `lanes2OfFin`: the same number. -/
theorem lanes2OfFin {t : Term} {i : Fin (2 ^ 128)} {c : ℕ} (h : Runs P env t (encodeValue i) c) :
    Runs P env t (encodeValue (LeanVM.Ram.Lang.lanes2OfFin i)) c := by
  show Runs P env t (.nat (LeanVM.Ram.Lang.lanes2Nat (LeanVM.Ram.Lang.lanes2OfFin i))) c
  rw [LeanVM.Ram.Lang.lanes2Nat_lanes2OfFin]; exact h

/-- `lanes2Nat`: the same number. -/
theorem lanes2Nat {t : Term} {w : EthLib.Cryptography.Hash.Keccak.Lanes2} {c : ℕ}
    (h : Runs P env t (encodeValue w) c) :
    Runs P env t (encodeValue (LeanVM.Ram.Lang.lanes2Nat w)) c := h

/-- `UInt32.ofNatLT`: the same number. -/
theorem uint32OfNatLT {t : Term} {n : ℕ} {hn : n < UInt32.size} {c : ℕ}
    (h : Runs P env t (encodeValue n) c) : Runs P env t (encodeValue (UInt32.ofNatLT n hn)) c := by
  show Runs P env t (.nat (UInt32.ofNatLT n hn).toNat) c
  rw [UInt32.toNat_ofNatLT]; exact h

/-- `UInt32.ofBitVec`: the same number. -/
theorem uint32OfBitVec {t : Term} {v : BitVec 32} {c : ℕ} (h : Runs P env t (encodeValue v) c) :
    Runs P env t (encodeValue (UInt32.ofBitVec v)) c := h

/-- `bytesOfFin`: the same number. -/
theorem bytesOfFin {n : ℕ} {t : Term} {i : Fin (2 ^ (8 * n))} {c : ℕ}
    (h : Runs P env t (encodeValue i) c) :
    Runs P env t (encodeValue (LeanVM.Ram.Lang.bytesOfFin i)) c := by
  show Runs P env t (.nat (LeanVM.Ram.Lang.bytesNat (LeanVM.Ram.Lang.bytesOfFin i))) c
  rw [LeanVM.Ram.Lang.bytesNat_bytesOfFin]; exact h

/-- `bytesNat`: the same number. -/
theorem bytesNat {n : ℕ} {t : Term} {v : Vector UInt8 n} {c : ℕ}
    (h : Runs P env t (encodeValue v) c) :
    Runs P env t (encodeValue (LeanVM.Ram.Lang.bytesNat v)) c := h

/-- `UInt32.toNat`: the same number. -/
theorem uint32ToNat {t : Term} {x : UInt32} {c : ℕ} (h : Runs P env t (encodeValue x) c) :
    Runs P env t (encodeValue x.toNat) c := h

end

end LeanVM.Ram.Rule
