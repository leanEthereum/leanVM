module

public import X86.Pilot.PairValuesStore

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a `Table` turn's stores and the loop control (203 to 176
or 261)

`s203`: the turn's eight rows `l + reduce(challenge (l + h))` stored, then the next turn (176), the next chunk (176),
or past the last chunk `Summand::pair` over the rows' two halves (then 244 to the tail) when there are `2 BITS` rows,
else zero values (to the tail).
-/

namespace X86.Pilot.PairValuesTurn

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesStore
open X86.Pilot.PairValuesCongr (Xo V_congr RowsOk_congr)

@[expose] public section

/-- `Summand::pair`'s label. -/
def pairL : Label := "_RNvMs_NtCs115nMNGgPDe_17stable_keccak_gkr5tableNtB4_7Summand4pair"

/-- The values past the last chunk with `2 BITS` rows: `Summand::pair` over the rows' halves. -/
theorem V_tab {m : MachineData} (ht : IsTab m) (hr : 3200 ≤ rowsN m) (d : DataMem) (j c : Nat) :
    V m d j c = pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c := by
  unfold V
  rw [ite_eq_left ht, ite_eq_left hr]

/-- A `BitVec` equality of two small numbers. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

variable [XHostV]

end

end X86.Pilot.PairValuesTurn
