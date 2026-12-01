module

public import X86.Pilot.PairValuesModel
public import X86.Pilot.MapSums
public import X86.Pilot.LayerState
public import X86.Pilot.AccReduce

/-!
# `Source::write` (`Write_125463c8`): the model and the contract

`Source::write(&self, p, rows)` (`crates/stable_prover/keccak_gkr/src/table.rs:182`) writes pair of rows `p` into
`rows` and returns the pair's values where they are known without the rows (`Option<[F128; 2]>`: the tag word, then
the values from 8). Arguments: RDI the result's slot (40 bytes), RSI `&Source`, RDX `p`, RCX and R8 `rows`. The
layouts are `PairValuesModel`'s; the model is its, read at this function's registers (`pv`): `PairValuesModel`'s
`RowsOk` for the rows, and the values `Some(0)` (`Table` with fewer than `2 BITS` rows, `Witness` past the segments),
`None` (a written block, `Table` otherwise), the padding's (a padding block).

The frame is realigned to 32 bytes: 776 or 792 bytes below the return address (by the entry RSP mod 32), the calls'
return slot 8 below it; `PackFold::rows` uses 11752 bytes below its return address, so the function and its callees
use 12568 bytes below its return address.
-/

namespace X86.Auto.WrM

open X86.Sym X86.Pilot

@[expose] public section

/-- The result's slot. -/
def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi

/-- The machine at `pair_values`' registers: `&Source` in RDX, `p` in RCX, `rows` in R8 and R9 (`PairValuesModel`'s
model is read through it). -/
def pv (m : MachineData) : MachineData :=
  { m with regs := ((((m.regs.set64 .r9 (m.regs.get64 .r8)).set64 .r8 (m.regs.get64 .rcx)).set64 .rcx
    (m.regs.get64 .rdx)).set64 .rdx (m.regs.get64 .rsi)) }

open PairValuesModel in
/-- The values where they are known without the rows: tag `1` and value `k`'s coefficient `c`, or tag `0`. -/
def Val (m : MachineData) : Option (Nat → Nat → BitVec 64) :=
  if IsTab (pv m) then (if rowsN (pv m) < 3200 then some fun _ _ => 0 else none)
  else if segs (pv m) ≤ seg (pv m) then some fun _ _ => 0
  else if gI (pv m) < wrt (pv m) then none
  else some (padV (pv m))

/-- The stack the function and its callees use: 12568 bytes below the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 12568

/-- What may change: the result's slot, the rows, the stack below the return address. -/
def Wr (m : MachineData) (a : BitVec 64) : Prop :=
  InRange (outP m) 40 a ∨ InRange (PairValuesModel.rowsP (pv m)) (16 * PairValuesModel.rowsN (pv m)) a ∨
    InRange (W m) 12568 a

/-- The postcondition: the rows (`RowsOk`), the result's tag and values, nothing else written but the stack, the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  PairValuesModel.RowsOk (pv m) m'.dmem ∧
  (match Val m with
    | some v => word m'.dmem (outP m) = 1#64 ∧
      ∀ k < 2, ∀ c < 2, word m'.dmem (outP m + BitVec.ofNat 64 (8 + 16 * k + 8 * c)) = v k c
    | none => word m'.dmem (outP m) = 0#64) ∧
  SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

section
variable [XHostV]

open PairValuesModel

/-- A read-only object: data memory, not wrapping, apart from what the function writes. -/
structure RO (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  k : Apart a n (W m) 12576
  r : Apart a n (rowsP (pv m)) (16 * rowsN (pv m))
  o : Apart a n (outP m) 40

/-- `Source::Table`'s part: the table's rows `4 p` to `4 p + 2 rows.len / 1600` inside it, the challenge 32-byte
aligned. -/
structure TabPre (m : MachineData) : Prop where
  tbl : RO m (tblP (pv m)) (16 * tblN (pv m))
  bound : 6400 * pN (pv m) + 2 * rowsN (pv m) ≤ tblN (pv m)
  al : (srcP (pv m)).toNat % 32 = 0
  st : Apart (srcP (pv m)) 160 (tblP (pv m)) (16 * tblN (pv m))

/-- `Source::Witness`'s part (`PairValuesModel.WitPre`'s). -/
structure WitPre (m : MachineData) : Prop where
  lay : RO m (layP (pv m)) 16
  hdr : RO m (l0 (pv m)) 56
  sl : Apart (srcP (pv m)) 160 (layP (pv m)) 16
  sh : Apart (srcP (pv m)) 160 (l0 (pv m)) 56
  lh : Apart (layP (pv m)) 16 (l0 (pv m)) 56
  nb0 : nb (pv m) ≠ 0
  fold : RO m (foldP (pv m)) 4096

/-- A written block's part (`PairValuesModel.WrPre`'s). -/
structure WrPre (m : MachineData) : Prop where
  hi : gI (pv m) < (lw (pv m) 16).toNat
  elem : RO m (lw (pv m) 8 + BitVec.ofNat 64 (24 * gI (pv m))) 24
  ho : (18446744073709538816#64 + ((BitVec.ofNat 64 (seg (pv m)) + 1) * lw (pv m) 32 - l1 (pv m)) *
    12800#64).toNat ≤ (word m.dmem (lw (pv m) 8 + BitVec.ofNat 64 (24 * gI (pv m) + 16))).toNat
  hr : 12800 ≤ (word m.dmem (lw (pv m) 8 + BitVec.ofNat 64 (24 * gI (pv m) + 16)) -
    (18446744073709538816#64 + ((BitVec.ofNat 64 (seg (pv m)) + 1) * lw (pv m) 32 - l1 (pv m)) * 12800#64)).toNat
  blk : RO m (blkP (pv m)) 102400
  rows : 3200 ≤ rowsN (pv m)

/-- A padding block's part (`PairValuesModel.PadPre`'s). -/
structure PadPre (m : MachineData) : Prop where
  lt : seg (pv m) < padN (pv m)
  arr : RO m (padP (pv m)) (56 * padN (pv m))
  sp : Apart (srcP (pv m)) 160 (padP (pv m)) (56 * padN (pv m))
  len : pvN (pv m) = rowsN (pv m)
  rows : RO m (pvP (pv m)) (16 * rowsN (pv m))

/-- **The precondition**: the stack (12568 bytes below the return address, and it; RSP `8 mod 16`), the result's slot
and the rows data memory, not wrapping, apart; `Source` read-only; `transpose_bytes`' and `Acc8::reduce`'s tables;
each branch's part; DF clear. The bounds are the binary's traps' (the Rust's slice bounds and `copy_from_slice`). -/
structure Pre (m : MachineData) : Prop where
  sp : 12568 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  kMap : Mapped m.dmem (W m) 12576
  kNw : NoWrap (W m) 12576
  oMap : Mapped m.dmem (outP m) 40
  oNw : NoWrap (outP m) 40
  oK : Apart (outP m) 40 (W m) 12576
  rMap : Mapped m.dmem (rowsP (pv m)) (16 * rowsN (pv m))
  rNw : NoWrap (rowsP (pv m)) (16 * rowsN (pv m))
  rK : Apart (rowsP (pv m)) (16 * rowsN (pv m)) (W m) 12576
  rO : Apart (rowsP (pv m)) (16 * rowsN (pv m)) (outP m) 40
  src : RO m (srcP (pv m)) 160
  t1At : BytesAt m.dmem TransposeBytes.T1 TransposeBytes.t1Bytes
  t1 : RO m TransposeBytes.T1 32
  t1Al : TransposeBytes.T1.toNat % 32 = 0
  t2At : BytesAt m.dmem TransposeBytes.T2 TransposeBytes.t2Bytes
  t2 : RO m TransposeBytes.T2 8
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8
  tg : RO m AccReduce.T 16
  tg0 : word m.dmem AccReduce.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  tg1 : word m.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  tab : IsTab (pv m) → TabPre m
  wit : ¬IsTab (pv m) → WitPre m
  wr : ¬IsTab (pv m) → seg (pv m) < segs (pv m) → gI (pv m) < wrt (pv m) → WrPre m
  pad : ¬IsTab (pv m) → seg (pv m) < segs (pv m) → wrt (pv m) ≤ gI (pv m) → PadPre m
  df : m.df = false

end

end

end X86.Auto.WrM
