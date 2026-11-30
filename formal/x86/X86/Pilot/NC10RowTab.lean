module

public import X86.Pilot.NC10RowPre

/-!
# `New_call_10`'s row: the switch tables

`BPt`: the five switch tables' bytes (`row_len` twice, `operands().end`, the counts' end and start), which the
program's image holds (`NC10Program`); a byte read at the table as the table's entry (`tbyte`, `swv`), `zext8`, and
`apart_in`, apartness of parts of apart ranges.
-/

namespace X86.Pilot.NC10RowTab

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10RowModel X86.Pilot.NC10RowPre
open X86.Pilot.NC10RowLoopWalks

@[expose] public section

/-- The tables' bytes. -/
def rowLenB : List UInt8 := [6, 6, 4, 6, 6, 29]
def opEndB : List UInt8 := [5, 5, 5, 7, 5, 14]
def cntEndB : List UInt8 := [13, 13, 7, 14, 12, 92]
def cntStartB : List UInt8 := [9, 9, 5, 10, 8, 65]

/-- A number's eight little-endian bytes, for numbers below 256. -/
def le8 (n : Nat) : List UInt8 := [n.toUInt8, 0, 0, 0, 0, 0, 0, 0]
/-- The anonymous tables' bytes: a zero cell, `KECCAK_CELLS`, `FREE_LIMB`, a reads table. -/
def zB : List UInt8 := List.replicate 24 0
def kcB : List UInt8 := (List.range 26).flatMap fun c => le8 (keccakCells c).1 ++ le8 (keccakCells c).2
def flB : List UInt8 := le8 8 ++ le8 1 ++ le8 0 ++ le8 0
def rdB (tab : Nat) : List UInt8 := (readsT tab).flatMap fun e => le8 e.1 ++ le8 e.2.1 ++ le8 (if e.2.2 then 1 else 0)

/-- **The switch tables' bytes**, the anonymous tables', `F64::inv`'s. -/
structure BPt [Labels] (m : MachineData) : Prop where
  sw0 : BytesAt m.dmem (swA "") rowLenB
  sw1 : BytesAt m.dmem (swA ".803") rowLenB
  sw2 : BytesAt m.dmem (swA ".804") opEndB
  sw3 : BytesAt m.dmem (swA ".805") cntEndB
  sw4 : BytesAt m.dmem (swA ".806") cntStartB
  z : BytesAt m.dmem (anA "33") zB
  kc : BytesAt m.dmem (anA "34") kcB
  fl : BytesAt m.dmem (anA "36") flB
  r37 : BytesAt m.dmem (anA "37") (rdB 3)
  r38 : BytesAt m.dmem (anA "38") (rdB 4)
  r39 : BytesAt m.dmem (anA "39") (rdB 0)
  inv : BytesAt m.dmem (Labels.label F64Inv.tL).toBitVec F64Inv.stepBytes

theorem rowLenB_eq : ∀ tab (h : tab < rowLenB.length), (rowLenB[tab]'h).toNat = tget rowLenT tab := by decide +kernel
theorem opEndB_eq : ∀ tab (h : tab < opEndB.length), (opEndB[tab]'h).toNat = tget opEndT tab := by decide +kernel
theorem cntEndB_eq : ∀ tab (h : tab < cntEndB.length), (cntEndB[tab]'h).toNat = tget cntEndT tab := by decide +kernel
theorem cntStartB_eq : ∀ tab (h : tab < cntStartB.length), (cntStartB[tab]'h).toNat = tget cntStartT tab :=
    by decide +kernel

/-- A byte's one-byte load is the byte. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (wordN d a 1).toNat = ((d.get? a).getD 0).toNat := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

/-- A table's byte, one-byte loaded. -/
theorem tbyte {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {i : Nat} (hi : i < bs.length) :
    wordN d (a + BitVec.ofNat 64 i) 1 = BitVec.ofNat 64 (bs[i]'hi).toNat := by
  have hm : Mapped d (a + BitVec.ofNat 64 i) 1 := fun j hj => by
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero, h i hi]
    rfl
  apply BitVec.eq_of_toNat_eq
  rw [wordN1 hm, h i hi, BitVec.toNat_ofNat]
  have := (bs[i]'hi).toNat_lt
  simp only [Option.getD_some]
  omega

theorem zext8 : ∀ b < 2 ^ 8, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  decide +kernel

/-- Parts of apart ranges are apart. -/
theorem apart_in {a b x y : BitVec 64} {n k w w' : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ x.toNat)
    (h2 : x.toNat + w ≤ a.toNat + n) (h3 : b.toNat ≤ y.toNat) (h4 : y.toNat + w' ≤ b.toNat + k) : Apart x w y w' := by
  unfold Apart at h ⊢
  omega

/-- A part of a range that does not wrap, as numbers. -/
theorem part_nat {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (ho : o < n) :
    (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  unfold NoWrap at hn
  exact toNat_add_ofNat _ _ (by omega)

end

end X86.Pilot.NC10RowTab
