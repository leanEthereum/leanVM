module

public import X86.Pilot.PairValuesModel

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values_4db91217`): the contract for the new binary

`PairValuesModel`'s model and contract with the stack the new code needs. `pair_values` calls `Source::write`
(`Write_125463c8`, 192 bytes below its return address), which realigns its frame to 32 bytes and calls
`PackFold::rows` (11752 bytes below its own return address, itself at most 816 below `write`'s): 12760 bytes below
the return address, where the old contract gave 12224. The old contract's `Pre` is therefore too weak for the new
code (`SweepNC6Program.writePairsTask`'s hypothesis `hPairValues` is not provable); its callers' stacks must grow by
536 bytes. The entry RSP is `8 mod 16` (the ABI's; `write` splits on it mod 32).
-/

namespace X86.Auto.PVN

open X86.Sym X86.Pilot X86.Pilot.PairValuesModel

@[expose] public section

/-- The stack the function and its callees use: 12760 bytes below the return address. -/
def Wb (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 12760

/-- What may change: the result, the rows, the stack below the return address. -/
def Wr (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (outP m) 64 p ∨ InRange (rowsP m) (16 * rowsN m) p ∨ InRange (Wb m) 12760 p

/-- The postcondition (`PairValuesModel.Post`'s, the stack `Wb`). -/
def Post (m m' : MachineData) : Prop :=
  (∀ k < 2, ∀ e < 4, word m'.dmem (outP m + BitVec.ofNat 64 (32 * k + 8 * e)) =
    mulW (V m m'.dmem k 0) (V m m'.dmem k 1) (eqW m 0) (eqW m 1) e) ∧
  RowsOk m m'.dmem ∧ SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

section
variable [XHostV]

/-- A read-only object: data memory, not wrapping, apart from what the function writes. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (Wb m) 12784
  r : Apart a n (rowsP m) (16 * rowsN m)
  o : Apart a n (outP m) 64

structure TabPre (m : MachineData) : Prop where
  tbl : RO m (tblP m) (16 * tblN m)
  bound : 6400 * pN m + 2 * rowsN m ≤ tblN m
  al : (srcP m).toNat % 32 = 0
  st : Apart (srcP m) 160 (tblP m) (16 * tblN m)

structure WitPre (m : MachineData) : Prop where
  lay : RO m (layP m) 16
  hdr : RO m (l0 m) 56
  sl : Apart (srcP m) 160 (layP m) 16
  sh : Apart (srcP m) 160 (l0 m) 56
  lh : Apart (layP m) 16 (l0 m) 56
  nb0 : nb m ≠ 0
  fold : RO m (foldP m) 4096

structure WrPre (m : MachineData) : Prop where
  hi : gI m < (lw m 16).toNat
  elem : RO m (lw m 8 + BitVec.ofNat 64 (24 * gI m)) 24
  ho : (18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64).toNat ≤
    (word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + 16))).toNat
  hr : 12800 ≤ (word m.dmem (lw m 8 + BitVec.ofNat 64 (24 * gI m + 16)) -
    (18446744073709538816#64 + ((BitVec.ofNat 64 (seg m) + 1) * lw m 32 - l1 m) * 12800#64)).toNat
  blk : RO m (blkP m) 102400
  rows : 3200 ≤ rowsN m

structure PadPre (m : MachineData) : Prop where
  lt : seg m < padN m
  arr : RO m (padP m) (56 * padN m)
  sp : Apart (srcP m) 160 (padP m) (56 * padN m)
  len : pvN m = rowsN m
  rows : RO m (pvP m) (16 * rowsN m)

/-- **The precondition** (`PairValuesModel.Pre`'s, the stack `Wb`, RSP `8 mod 16`, `Source` apart from the table). -/
structure Pre (m : MachineData) : Prop where
  sp : 12760 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (Wb m) 12784
  kNw : NoWrap (Wb m) 12784
  oMap : Mapped m.dmem (outP m) 64
  oNw : NoWrap (outP m) 64
  oK : Apart (outP m) 64 (Wb m) 12784
  rMap : Mapped m.dmem (rowsP m) (16 * rowsN m)
  rNw : NoWrap (rowsP m) (16 * rowsN m)
  rK : Apart (rowsP m) (16 * rowsN m) (Wb m) 12784
  rO : Apart (rowsP m) (16 * rowsN m) (outP m) 64
  src : RO m (srcP m) 160
  sm : RO m (smP m) 25616
  wLo : 1600 ≤ (word m.dmem (smP m + BitVec.ofNat 64 8)).toNat
  wts : RO m (word m.dmem (smP m)) 25600
  t1At : BytesAt m.dmem T1
    [8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  t1 : RO m T1 32
  t1Al : T1.toNat % 32 = 0
  t2At : BytesAt m.dmem T2 [1, 2, 4, 8, 16, 32, 64, 128]
  t2 : RO m T2 8
  t12 : Apart T1 32 T2 8
  tg : RO m TG 16
  tg0 : word m.dmem TG = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  tg1 : word m.dmem (TG + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  tab : IsTab m → TabPre m
  wit : ¬IsTab m → WitPre m
  wr : ¬IsTab m → seg m < segs m → gI m < wrt m → WrPre m
  pad : ¬IsTab m → seg m < segs m → wrt m ≤ gI m → PadPre m
  df : m.df = false

end

end

end X86.Auto.PVN
