/-
  LeanVM.Guest.B1.Sig.SharedSpl

  What leanSPHINCS's layer reads off its names, and the bytes of its address and counter cells.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.Addr
public import Common.LeanSphincs.OverPermutation
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# What `sp_layer` reads off its names

In a layer's call (a valuation `ρl` of `LName`): chain `i`'s digit is the arm its dispatch takes
(`spDigit`), the counter's four bytes are the exponents of its hinted `ctr` (`spCounterBytes`), and
chain `i`'s value is the signature's: its hinted start, or at its top digit, which the call does not
walk, the end the key's rows read, in the slot `vals` for the first two chains and in the grid for
the others (`spChainValue`).

The counter slot `[counter + 2^32, 0]` holds the counter's four bytes, then the padding's `0x01`
(`spl_counter_slot`). The call's cells `c0`, `t` and `kp` spell `P ‖ ADRS` (`SpLayerCells`): the
T cell plus a type constant at byte `13` (`spl_cellBytes_type`), the address cell plus a chain
step's constant at bytes `5` and `9` (`spl_addr_chain`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The layer's values -/

/-- In a layer's call, chain `i`'s digit: the arm its dispatch takes. -/
noncomputable def spDigit (ρl : LName → E) (i : ℕ) : ℕ := logG (ρl (.dig i)) 16

/-- Chain `i`'s end as the key reads it: the first two chains' in the slot `vals`, the others' in
the grid, whose cells are as the call computes them (`slSt`). -/
noncomputable def slEnd (ρl : LName → E) (i : ℕ) : List UInt8 :=
  if i / 2 = 0 then slotValue (ρl (.vals (2 * i))) (ρl (.vals (2 * i + 1)))
  else gridValue (fun k => (slSt k).eval ρl) i

/-- In a layer's call, chain `i`'s value in the signature: its hinted start, or at its top digit,
which the call does not walk, its end the key reads. -/
noncomputable def spChainValue (ρl : LName → E) (i : ℕ) : List UInt8 :=
  if spDigit ρl i = 15 then slEnd ρl i
  else slotValue (ρl (.start (2 * i))) (ρl (.start (2 * i + 1)))

/-- In a layer's call, the counter's four bytes, hinted in the exponent. -/
noncomputable def spCounterBytes (ρl : LName → E) : List UInt8 :=
  (List.range 4).map fun j => (logG (ρl (.ctr j)) 256).toUInt8

/-- Layer `l`'s chains' values. -/
noncomputable def spChainBytes (ρl : LName → E) : HashSig.HashInput :=
  (List.range Sphincs.chainCount).flatMap fun i => spChainValue ρl i

theorem length_spChainValue (ρl : LName → E) (i : ℕ) : (spChainValue ρl i).length = 20 := by
  unfold spChainValue slEnd
  split
  · split
    · exact length_slotValue _ _
    · exact length_gridValue _ _
  · exact length_slotValue _ _

/-! ## The counter slot -/

theorem spl_word_add_word (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [word, word, word, add_limbs, K.ofBits_xor, K.ofBits_xor, K.ofBits_zero, add_zero]

theorem spl_word_mul_two_pow {a s : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word a 0 * word (2 ^ s) 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, mul_comm, Value.ofBits_two_pow_mul h]
  rfl

theorem spl_word_add_low {a b s : ℕ} (hb : b < 2 ^ s) :
    word (2 ^ s * a) 0 + word b 0 = word (2 ^ s * a + b) 0 := by
  rw [spl_word_add_word, Value.two_pow_mul_xor hb, Nat.xor_self]

/-- A slot holding a word of `K` below `2^64`: its eight bytes, then zeros. -/
theorem spl_slotValue_word {N : ℕ} (h : N < 2 ^ 64) :
    slotValue (word N 0) (word 0 0) = leBytes N 8 ++ List.replicate 12 0 := by
  rw [slotValue_eq]
  have e0 : K.toBytes ((word N 0).limb 0) = leBytes N 8 := toBytes_ofBits h
  have e1 : K.toBytes ((word N 0).limb 1) = leBytes 0 8 := toBytes_ofBits (by positivity)
  have e2 : K.toBytes ((word 0 0).limb 0) = leBytes 0 8 := toBytes_ofBits (by positivity)
  rw [show (word N 0).limb 0 = K.ofBits N from rfl, show (word N 0).limb 1 = K.ofBits 0 from rfl,
    show (word 0 0).limb 0 = K.ofBits 0 from rfl, toBytes_ofBits h, toBytes_ofBits (by positivity)]
  have z : leBytes 0 8 = List.replicate 8 0 := by native_decide
  rw [z, show List.replicate 12 (0 : UInt8) = List.replicate 8 0 ++ List.replicate 4 0 from rfl,
    ← List.append_assoc]
  simp

/-- **The counter slot** `[counter + 2^32, 0]`, the counter `b0 + b1 g^8 + b2 g^16 + b3 g^24` of
four bytes' words: the four bytes, the padding's `0x01`, zeros. -/
theorem spl_counter_slot {n0 n1 n2 n3 : ℕ} (h0 : n0 < 256) (h1 : n1 < 256) (h2 : n2 < 256)
    (h3 : n3 < 256) :
    slotValue (word n0 0 + word n1 0 * word (2 ^ 8) 0 + word n2 0 * word (2 ^ 16) 0 +
      word n3 0 * word (2 ^ 24) 0 + word (2 ^ 32) 0) (word 0 0) =
      [UInt8.ofNat n0, UInt8.ofNat n1, UInt8.ofNat n2, UInt8.ofNat n3, 1] ++ List.replicate 15 0 := by
  rw [spl_word_mul_two_pow (by omega), spl_word_mul_two_pow (by omega), spl_word_mul_two_pow (by omega),
    add_comm (word n0 0), spl_word_add_low (by omega), add_comm (word (2 ^ 8 * n1 + n0) 0),
    spl_word_add_low (by omega), add_comm (word (2 ^ 16 * n2 + (2 ^ 8 * n1 + n0)) 0),
    spl_word_add_low (by omega), add_comm, show (2 : ℕ) ^ 32 = 2 ^ 32 * 1 from rfl,
    spl_word_add_low (by omega), spl_slotValue_word (by omega)]
  have e : leBytes (2 ^ 32 * 1 + (2 ^ 24 * n3 + (2 ^ 16 * n2 + (2 ^ 8 * n1 + n0)))) 8 =
      [UInt8.ofNat n0, UInt8.ofNat n1, UInt8.ofNat n2, UInt8.ofNat n3, 1, 0, 0, 0] := by
    apply List.ext_getElem (by simp)
    intro k hk _
    rw [getElem_leBytes]
    simp only [length_leBytes] at hk
    apply UInt8.toNat_inj.mp
    interval_cases k <;> simp <;> omega
  rw [e]
  rfl

/-! ## The call's cells -/

/-- Eight bytes of a `K` word are its limb's bytes xored. -/
theorem spl_toBytes_add (a b : K) :
    K.toBytes (a + b) = List.zipWith (· ^^^ ·) (K.toBytes a) (K.toBytes b) := by
  apply List.ext_getElem (by simp [K.toBytes])
  intro k h1 h2
  simp only [K.toBytes, wordBytes_eq_map, List.length_map, List.length_range] at h1
  simp [K.toBytes, wordBytes_eq_map]

/-- A cell's bytes, added: xored. -/
theorem spl_cellBytes_add (a b : E) :
    cellBytes (a + b) = List.zipWith (· ^^^ ·) (cellBytes a) (cellBytes b) := by
  unfold cellBytes
  rw [limb_add, limb_add, spl_toBytes_add, spl_toBytes_add,
    List.zipWith_append (by simp [K.toBytes])]

/-- The prefix of a row, from its three cells' bytes: `EP0`'s, the T cell's, the address cell's first
ten. -/
theorem spl_thPre_eq (c0 t a : E) : thPre c0 t a = cellBytes c0 ++ cellBytes t ++ (cellBytes a).take 10 := by
  unfold thPre cellBytes
  rw [List.take_append (l₁ := K.toBytes (a.limb 0)), show 10 = 8 + 2 from rfl]
  simp [K.toBytes]

/-- The bytes of a number's word, below `2^128`. -/
theorem spl_cellBytes_wordN {n : ℕ} (h : n < 2 ^ 128) : cellBytes (wordN n) = leBytes n 16 := by
  rw [cellBytes_eq_leBytes]
  congr 1
  unfold cellNat wordN
  show Protocol.Verifier.kToNat (K.ofBits (n % 2 ^ 64)) + 2 ^ 64 * Protocol.Verifier.kToNat (K.ofBits (n / 2 ^ 64)) = n
  rw [Value.kToNat_ofBits, Value.kToNat_ofBits, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : n / 2 ^ 64 < 2 ^ 64)]
  omega

theorem spl_zipWith_xor_zero : ∀ A : List UInt8, List.zipWith (· ^^^ ·) A (List.replicate A.length 0) = A
  | [] => rfl
  | a :: A => by simp [List.replicate_succ, spl_zipWith_xor_zero A]

/-- **The T cell plus a type constant**: the byte `13` of the T cell is the type's. -/
theorem spl_cellBytes_type {x : E} {A X : List UInt8} {ty : ℕ} (hA : A.length = 13) (hX : X.length = 2)
    (hty : ty < 256) (h : cellBytes x = A ++ 0 :: X) :
    cellBytes (x + wordN (ty * 2 ^ 104)) = A ++ UInt8.ofNat ty :: X := by
  rw [spl_cellBytes_add, h, spl_cellBytes_wordN (by omega)]
  have e : leBytes (ty * 2 ^ 104) 16 = List.replicate 13 0 ++ UInt8.ofNat ty :: [0, 0] := by
    apply List.ext_getElem (by simp)
    intro k hk _
    rw [getElem_leBytes]
    simp only [length_leBytes] at hk
    apply UInt8.toNat_inj.mp
    interval_cases k <;> simp <;> omega
  rw [e]
  obtain ⟨x0, x1, rfl⟩ : ∃ x0 x1, X = [x0, x1] := by
    match X, hX with
    | [x0, x1], _ => exact ⟨x0, x1, rfl⟩
  rw [List.zipWith_append (by simp [hA]), ← hA, spl_zipWith_xor_zero]
  simp

/-- **A chain step's address cell**: the key pair's cell plus `adrsW i j = i 2^40 + j 2^72` has `i` at byte `5`
and `j` at byte `9`. -/
theorem spl_addr_chain {a : E} {Y : List UInt8} {i j : ℕ} (hi : i < 256) (hj : j < 256)
    (h : (cellBytes a).take 10 = Y ++ List.replicate 8 0) (hY : Y.length = 2) :
    (cellBytes (a + wordN (adrsW i j))).take 10 =
      Y ++ [0, 0, 0, UInt8.ofNat i] ++ [0, 0, 0, UInt8.ofNat j] := by
  rw [adrsW_small hj]
  rw [spl_cellBytes_add, List.take_zipWith, h, spl_cellBytes_wordN (by omega)]
  have e : (leBytes (i * 2 ^ 40 + j * 2 ^ 72) 16).take 10 = [0, 0, 0, 0, 0, UInt8.ofNat i, 0, 0, 0, UInt8.ofNat j] := by
    apply List.ext_getElem (by simp)
    intro k hk _
    rw [List.getElem_take, getElem_leBytes]
    have hk' : k < 10 := by simpa using hk
    apply UInt8.toNat_inj.mp
    interval_cases k <;> simp <;> omega
  rw [e]
  obtain ⟨y0, y1, rfl⟩ : ∃ y0 y1, Y = [y0, y1] := by
    match Y, hY with
    | [y0, y1], _ => exact ⟨y0, y1, rfl⟩
  simp

/-! ## A layer's cells -/

/-- **A layer's cells**: `c0` is `EP0`, `P`'s first 16 bytes; `t` the hashes' cell 1, `P`'s last
four bytes, the layer, the tree, a zero type byte and the key pair's first two bytes; `kp` the key
pair's last two bytes and two zero words (`ADRS` of type zero), whose bytes `10` on are free. -/
structure SpLayerCells (ρ : LName → E) (P : HashSig.HashInput) (l tree leaf : ℕ) : Prop where
  len : P.length = 20
  c0 : cellBytes (ρ .c0) = P.take 16
  t : cellBytes (ρ .t) = P.drop 16 ++ HashSig.bigEndian 1 l ++ HashSig.bigEndian 8 tree ++
    0 :: (HashSig.bigEndian 4 leaf).take 2
  kp : (cellBytes (ρ .kp)).take 10 = (HashSig.bigEndian 4 leaf).drop 2 ++ List.replicate 8 0

/-- **A row's prefix is `P ‖ ADRS`** when its T cell holds the type `ty` at byte `13` and its address
cell the words `i` and `j`. -/
theorem spl_pre {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf)
    {T a : E} {ty i j : ℕ}
    (hT : cellBytes T = P.drop 16 ++ HashSig.bigEndian 1 l ++ HashSig.bigEndian 8 tree ++
      HashSig.bigEndian 1 ty ++ (HashSig.bigEndian 4 leaf).take 2)
    (hA : (cellBytes a).take 10 = (HashSig.bigEndian 4 leaf).drop 2 ++ HashSig.bigEndian 4 i ++
      HashSig.bigEndian 4 j) :
    thPre (ρ .c0) T a = P ++ HashSig.address l tree ty leaf i j := by
  rw [spl_thPre_eq, hc.c0, hT, hA, HashSig.address]
  conv_rhs => rw [← List.take_append_drop 16 P]
  conv_rhs => rw [show (HashSig.bigEndian 4 leaf) = (HashSig.bigEndian 4 leaf).take 2 ++
    (HashSig.bigEndian 4 leaf).drop 2 from (List.take_append_drop 2 _).symm]
  simp only [List.append_assoc]

theorem spl_bigEndian_one (x : ℕ) : HashSig.bigEndian 1 x = [UInt8.ofNat x] := by
  simp [HashSig.bigEndian, Nat.toUInt8]

theorem spl_bigEndian_four (x : ℕ) (hx : x < 256) :
    HashSig.bigEndian 4 x = [0, 0, 0, UInt8.ofNat x] := by
  show [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] = _
  rw [Nat.div_eq_of_lt (by omega : x < 256 ^ 3), Nat.div_eq_of_lt (by omega : x < 256 ^ 2),
    Nat.div_eq_of_lt (by omega : x < 256 ^ 1)]
  simp [Nat.toUInt8]

/-- The T cell plus a type constant. -/
theorem spl_T {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf)
    {ty : ℕ} (hty : ty < 256) :
    cellBytes (ρ .t + wordN (ty * 2 ^ 104)) = P.drop 16 ++ HashSig.bigEndian 1 l ++
      HashSig.bigEndian 8 tree ++ HashSig.bigEndian 1 ty ++ (HashSig.bigEndian 4 leaf).take 2 := by
  have h := spl_cellBytes_type (A := P.drop 16 ++ HashSig.bigEndian 1 l ++ HashSig.bigEndian 8 tree)
    (X := (HashSig.bigEndian 4 leaf).take 2) (by simp [hc.len, HashSig.bigEndian])
    (by simp [HashSig.bigEndian]) hty hc.t
  simpa [List.append_assoc, spl_bigEndian_one] using h

theorem spEncType_eq : spEncType = Sphincs.OverPermutation.AddressType.encoding * 2 ^ 104 := by
  simp only [spEncType, Sphincs.OverPermutation.AddressType.encoding]
  native_decide

theorem spPkType_eq : spPkType = Sphincs.OverPermutation.AddressType.wotsPublicKey * 2 ^ 104 := by
  simp only [spPkType, Sphincs.OverPermutation.AddressType.wotsPublicKey]
  native_decide

theorem slT_eval {ρ : LName → E} {ty : ℕ} (h : ty ≠ 0) : (slT ty).eval ρ = ρ .t + wordN ty := by
  simp [slT, h, Tm.eval]

theorem slAddr_eval (ρ : LName → E) {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    (slAddr i j).eval ρ = ρ .kp + wordN (adrsW i j) := chainStepAddr_eval hi hj

/-- The address cell of the encoding and the key's rows: the key pair's cell. -/
theorem spl_kp {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    (cellBytes (ρ .kp)).take 10 = (HashSig.bigEndian 4 leaf).drop 2 ++ HashSig.bigEndian 4 0 ++
      HashSig.bigEndian 4 0 := by
  rw [hc.kp, spl_bigEndian_four 0 (by norm_num)]
  simp [List.replicate_succ]

/-- **The encoding row's prefix**: `P ‖ ADRS(encoding)`. -/
theorem sl_preE {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    thPre (ρ .c0) ((slT spEncType).eval ρ) ((lv .kp).eval ρ) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf := by
  rw [slT_eval (by rw [spEncType_eq]; native_decide)]
  have := spl_pre hc (ty := Sphincs.OverPermutation.AddressType.encoding) (i := 0) (j := 0)
    (T := ρ .t + wordN spEncType) (a := ρ .kp)
    (by rw [spEncType_eq]; exact spl_T hc (by native_decide)) (spl_kp hc)
  exact this

/-- **The key's prefix**: `P ‖ ADRS(WOTS_PK)`. -/
theorem sl_prePk {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    thPre (ρ .c0) ((slT spPkType).eval ρ) ((lv .kp).eval ρ) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf := by
  rw [slT_eval (by rw [spPkType_eq]; native_decide)]
  exact spl_pre hc (ty := Sphincs.OverPermutation.AddressType.wotsPublicKey) (i := 0) (j := 0)
    (T := ρ .t + wordN spPkType) (a := ρ .kp)
    (by rw [spPkType_eq]; exact spl_T hc (by native_decide)) (spl_kp hc)

/-- **Chain `i`'s step `j`'s prefix**: `P ‖ ADRS(chain, i, j)`. -/
theorem sl_preC {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf)
    {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i j).eval ρ) =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.chain leaf i j := by
  rw [slAddr_eval ρ hi hj]
  refine spl_pre hc (ty := Sphincs.OverPermutation.AddressType.chain) (T := (slT 0).eval ρ) ?_ ?_
  · simpa [slT, Tm.eval, spl_bigEndian_one, Sphincs.OverPermutation.AddressType.chain] using hc.t
  · rw [spl_addr_chain hi hj (Y := (HashSig.bigEndian 4 leaf).drop 2) (by rw [hc.kp])
      (by simp [HashSig.bigEndian]), spl_bigEndian_four i hi, spl_bigEndian_four j hj]

/-- Every command of a mapped list holds. -/
theorem spl_satList_map {X α : Type} {rd : Reader} {ρ : X → E} {F : α → Cmd X} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, spl_satList_map]
    simp

end
end LeanVM.Guest.B1.Sig
