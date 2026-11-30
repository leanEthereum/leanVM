module

public import X86.Pilot.NC10RowOp
public import X86.Pilot.NC10RowDWalks

/-!
# `New_call_10`'s row: arithmetic and tables for the dispatch, `KECCAK` and the reads

Narrow loads of known bytes (`wordN_bytes`) and of a word's bytes (`bytes_word`), a walk's narrow load
(`match_wordN`); the 32-bit sums, shifts and extensions of `mem.word`'s page lookup; the anonymous tables' entries
(decided); the slots the reads, `KECCAK` and `JUMP` write (decided).
-/

namespace X86.Pilot.NC10RowDKit

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.NC10Model X86.Pilot.NC10RowModel X86.Pilot.NC10RowPre
open X86.Pilot.NC10RowTab

@[expose] public section

/-- A narrow load of known bytes. -/
theorem wordN_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o n : Nat}
    (hn : o + n ≤ bs.length) :
    wordN d (a + BitVec.ofNat 64 o) n =
      BitVec.ofNat 64 (Nat.ofBytes ((List.range n).map fun i => bs.getD (o + i) 0)) := by
  unfold wordN
  rw [loadInt_of_get? _ _ n (fun i => bs.getD (o + i) 0) fun i hi => by
    rw [← add_ofNat_add, h (o + i) (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some], Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]

/-- A word's bytes `t .. t + n` are the narrow load there. -/
theorem bytes_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {t n : Nat} (h : t + n ≤ 8) :
    UnOp.apply (.bytes t n) .W64 (word d a) = wordN d (a + BitVec.ofNat 64 t) n := by
  unfold wordN
  rw [loadInt_of_get? _ _ n (fun i => byteOf (word d a) (t + i)) fun i hi => by
    rw [← add_ofNat_add]; exact get?_of_word hm (by omega), Option.getD_some, ofBytes_byteOf, BitVec.ofInt_natCast]
  rfl

/-- A walk's narrow load of a region. -/
theorem match_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## Arithmetic -/

theorem shl3 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  have h3 : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  show x % 2 ^ 64 * 8 % 2 ^ 64 = 8 * x % 2 ^ 64
  omega_only []

/-- `prog[pc]`'s address. -/
theorem op_eval (a : BitVec 64) (x : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 x)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3)) =
      a + BitVec.ofNat 64 (40 * x) := by
  rw [mulN, addN, shl3]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 2
  omega

theorem add32 (x y : Nat) :
    BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 ((x + y) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

theorem shr16 {x : Nat} (hx : x < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x / 65536) := by
  have h : shiftCount .W32 (BitVec.ofNat 64 16) = 16 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, h, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [show ∀ (y : BitVec 32) (n : Nat), y.ushiftRight n = y >>> n from fun _ _ => rfl, BitVec.toNat_ushiftRight,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow]
  omega

theorem zext16 {x : Nat} (hx : x < 2 ^ 32) :
    UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

/-- A page's (or a cell's) offset, `24 q` on 32 bits. -/
theorem pg_eval {q : Nat} (hq : q < 65536) :
    BinOp.apply .shl .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 q) (BinOp.apply .mul .W64 (BitVec.ofNat 64 q)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (24 * q) := by
  have h : shiftCount .W32 (BitVec.ofNat 64 3) = 3 := by decide
  rw [mulN, addN]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, h, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Width.bits, Nat.shiftLeft_eq, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (a := q + q * 2) (by omega), Nat.mod_eq_of_lt (a := q + q * 2) (by omega),
    Nat.mod_eq_of_lt (a := (q + q * 2) * 8) (by omega), Nat.mod_eq_of_lt (a := (q + q * 2) * 8) (by omega),
    Nat.mod_eq_of_lt (a := 24 * q) (by omega)]
  omega

theorem trunc32 {a : BitVec 64} (h : a.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 a = a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
  omega

/-- `16 in_odd` on 32 bits, `16 cell`. -/
theorem odd_eval {x : Nat} (hx : x < 256) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * x) := by
  have h : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, low, ext, h, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Width.bits, Nat.shiftLeft_eq, Nat.reducePow]
  omega

theorem shl4 (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have h4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  show x % 2 ^ 64 * 16 % 2 ^ 64 = 16 * x % 2 ^ 64
  omega_only []

/-- A byte flag's test: `test r, r` on its merged low byte, or `test r, 1`. -/
theorem test8 (x : BitVec 64) {b : Nat} (hb : b < 2) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)))
      (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)))) (BitVec.ofNat 64 0) = decide (b = 0) := by
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

theorem test1 (x : BitVec 64) {b : Nat} (hb : b < 2) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (b = 0) := by
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals decide

/-- `setne` into a cleared register. -/
theorem setne_eval (x : BitVec 64) (c : Bool) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8 (BinOp.apply .merge .W8 x
      (if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) =
      if c = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  simp only [BinOp.apply, UnOp.apply, Gf2.low8_replaceLow]
  cases c <;> decide

/-- A read's entry past another: equal to the entries' end exactly at the last. -/
theorem lab_eq (A : BitVec 64) {e L : Nat} (he : e < L) (hL : L ≤ 3) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (A + BitVec.ofNat 64 (24 * e)))
      (A + BitVec.ofNat 64 (24 * L)) = decide (e + 1 = L) := by
  have h1 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (A + BitVec.ofNat 64 (24 * e)) =
      A + BitVec.ofNat 64 (24 * (e + 1)) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * e + 24 = 24 * (e + 1) by omega]
  rw [h1]
  simp only [CmpOp.apply, low_W64]
  by_cases h : e + 1 = L
  · rw [h, beq_self_eq_true]; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro h'
    rw [BitVec.add_right_inj] at h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega_only [he, hL]), Nat.mod_eq_of_lt (by omega_only [he, hL])] at this
    omega

/-! ## Tables -/

/-- A reads table's label. -/
def rdN (tab : Nat) : String := if tab = 3 then "37" else if tab = 4 then "38" else "39"

theorem rdL_eq : ∀ tab, NC10RowCuts.rdL tab = anL (rdN tab) := by
  intro tab
  unfold NC10RowCuts.rdL rdN anL
  by_cases h3 : tab = 3
  · simp only [h3, ↓reduceIte]; rfl
  · by_cases h4 : tab = 4
    · simp only [h4, ↓reduceIte]; rfl
    · simp only [h3, h4, ↓reduceIte]; rfl

/-- A read's entry, `(operand, column, both limbs)` at `24 e`. -/
def ent (tab e : Nat) : Nat × Nat × Bool := (readsT tab).getD e (0, 0, false)
/-- The little-endian number of `n` bytes from `o`. -/
def nb (bs : List UInt8) (o n : Nat) : Nat := Nat.ofBytes ((List.range n).map fun i => bs.getD (o + i) 0)

/-- The reads tables but `SET`'s and `KECCAK`'s. -/
theorem tab4 {tab : Nat} (h : tab < 5) (h2 : tab ≠ 2) : tab = 0 ∨ tab = 1 ∨ tab = 3 ∨ tab = 4 := by omega

theorem rd_ent {tab : Nat} (h : tab < 5) (h2 : tab ≠ 2) : ∀ e < (readsT tab).length, (ent tab e).1 < 3 ∧
    nb (rdB tab) (24 * e) 8 = (ent tab e).1 ∧ nb (rdB tab) (24 * e + 8) 8 = (ent tab e).2.1 ∧
    nb (rdB tab) (24 * e + 16) 1 = (if (ent tab e).2.2 then 1 else 0) ∧ 24 * e + 24 ≤ (rdB tab).length ∧
    (rdB tab).length = 24 * (readsT tab).length ∧ (readsT tab).length ≤ 3 ∧ 2 ≤ (readsT tab).length := by
  rcases tab4 h h2 with rfl | rfl | rfl | rfl <;> decide +kernel

theorem fl_ent : ∀ x < 2, nb flB (16 * x) 8 = (freeLimb x).1 ∧ nb flB (16 * x + 8) 1 =
    (if (freeLimb x).2 then 1 else 0) ∧ (freeLimb x).1 < 26 := by
  decide +kernel

theorem kc_ent : ∀ c < 26, nb kcB (16 * c) 8 = (keccakCells c).1 ∧ nb kcB (16 * c + 8) 4 = (keccakCells c).2 ∧
    (keccakCells c).1 < 8 ∧ (keccakCells c).2 < 16 := by
  decide +kernel

theorem z_ent : ∀ o < 17, nb zB o 8 = 0 := by decide +kernel

theorem flB_len : flB.length = 32 := by decide +kernel
theorem kcB_len : kcB.length = 416 := by decide +kernel
theorem zB_len : zB.length = 24 := by decide +kernel

/-! ## The slots written -/

/-- A read writes its slots, within the width. -/
theorem slot_rd {tab : Nat} (h : tab < 5) (h2 : tab ≠ 2) : ∀ e < (readsT tab).length,
    (ent tab e).2.1 + 2 ≤ tget widthT tab ∧ slotOf tab (ent tab e).2.1 = .rd (ent tab e).1 false ∧
    ((ent tab e).2.2 = true → slotOf tab ((ent tab e).2.1 + 1) = .rd (ent tab e).1 true) := by
  rcases tab4 h h2 with rfl | rfl | rfl | rfl <;> decide +kernel

/-- `JUMP`'s witness, indicator and condition. -/
theorem slot_jmp : slotOf 4 12 = .w ∧ slotOf 4 13 = .b ∧ tget widthT 4 = 14 ∧ ent 4 0 = (0, 5, false) ∧
    ent 4 2 = (2, 7, false) ∧ (readsT 4).length = 3 := by
  decide +kernel

/-- `KECCAK`'s free limb and outputs. -/
theorem slot_kec : slotOf 5 14 = .free ∧ (∀ q < 25, slotOf 5 (15 + q) = .out q) ∧ tget widthT 5 = 67 ∧
    tget opEndT 5 = 14 ∧ csOf 5 = 40 ∧ cntN 5 = 27 := by
  decide +kernel

/-- Every slot of a row but `KECCAK`'s free limb and outputs: an operand, a count or a read. -/
theorem slot_all {tab : Nat} (h : tab < 5) : ∀ k < tget widthT tab, k < tget opEndT tab ∨
    (csOf tab ≤ k ∧ k < csOf tab + cntN tab) ∨ (tab ≠ 2 ∧ ∃ e < (readsT tab).length,
      k = (ent tab e).2.1 ∨ ((ent tab e).2.2 = true ∧ k = (ent tab e).2.1 + 1)) ∨
    (tab = 4 ∧ (k = 12 ∨ k = 13)) := by
  obtain rfl | rfl | rfl | rfl | rfl : tab = 0 ∨ tab = 1 ∨ tab = 2 ∨ tab = 3 ∨ tab = 4 := by omega
  all_goals decide +kernel

end

end X86.Pilot.NC10RowDKit
