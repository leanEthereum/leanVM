module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewAt
public import X86.Auto.AddScalarV
public import X86.Auto.SampleV
public import X86.Auto.FInvDefs
public import X86.Auto.PEDefs
public import X86.Pilot.RoundDefs
public import X86.Auto.ViewGrp

/-!
# `Sumcheck::round` (`Round_2cec2052`): the contract as views

`Sumcheck::round(&mut self, ps, zero, one, infinity, r)` (`crates/stable_prover/keccak_gkr/src/layer.rs:143`):
`c1 = zero + one + infinity` for `Some(one)`, else `mul(value + c0, r.inv()) + c2`; `ps.add_round_poly(&[c0, c1, c2],
true)` sends `c1`, `c2`; the challenge `ps.sample()`; `value = poly_eval(&coeffs, challenge)`; the challenge pushed on
`point`. The model is the kept classic one (`Round.sent`, `t2`, `ch0`, `ch1`, `nv`).

`PreV`: the prover state with its stream as views (`PSV`) over the cells below, `point`'s block a cell of its own (a
static one: `grow_one` moves it only at the end), the stack from the callees' window to the stack arguments one cell.
`PostV`: the state `sample` leaves with `c1`, `c2` pushed on the stream (`PSAt`), `value`, `point` with the challenge
pushed, the two vectors' move (`Mov2`: every byte outside the old blocks and the written cells kept, the new blocks
fresh), the challenge in RAX:RDX, the callee-saved registers and DF kept. It implies the classic `Round.Post`'s facts
(the new vectors' items, the moves `OldV`/`LiveK`).
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Auto.V
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The owned cells: the stack from the callees' window to the stack arguments (`add_round_poly`'s window below the
frame, the frame, `infinity`'s high half and `r`), `ps`, the `Sumcheck`, `point`'s block at the entry (a static cell:
only `grow_one`, at the end, moves it). -/
def own (m : MachineData) : List Rng :=
  [(W 760 m, stack + 792), (psOf m, 256), (selfOf m, 40)] ++ blkCells m.dmem (selfOf m) 16

/-- The read-only cells: `one`, the round constants, `lanes::x86::mul`'s table, `F128::inv`'s two tables. -/
def ro (m : MachineData) : List Rng :=
  [(oneP m, 24), (tbl rcL, 192), (FieldMul.tableAddr, 16), (F128Inv.G, 16), (X86.Pilot.F64Inv.T, 128)]

/-- The stream at the entry, and `point`. -/
def ys0 (m : MachineData) : List (List (BitVec 64)) := RustStd.items (RustStd.Dec.words 2) m.dmem (vS (psOf m))
def yp0 (m : MachineData) : List (List (BitVec 64)) := RustStd.items (RustStd.Dec.words 2) m.dmem (selfOf m)

/-- What the function writes beside the two blocks: `ps`, the `Sumcheck`, the stack below the return address. -/
def FS0 (m : MachineData) : List Rng := [(psOf m, 256), (selfOf m, 40), (W 760 m, stack + 760)]

/-- **How two vectors' blocks moved** (`v` the stream's header, `w` `point`'s; both may be reallocated, freed bytes
included): every byte outside the old blocks, the cells `F`, the registry and bytes not data memory unchanged; each new
block's bytes its old block's or not data memory; data memory outside the old blocks kept, and its registry entries. -/
structure Mov2 (d d' : DataMem) (v w : BitVec 64) (F : List Rng) : Prop where
  same : SameOutside d d' fun a => InBlk d v 16 a ∨ InBlk d w 16 a ∨ (∃ c ∈ F, In c a) ∨ InRange base size a ∨
    d.get? a = none
  newV : ∀ a, InBlk d' v 16 a → InBlk d v 16 a ∨ d.get? a = none
  newW : ∀ a, InBlk d' w 16 a → InBlk d w 16 a ∨ d.get? a = none
  kept : ∀ a, ¬InBlk d v 16 a → ¬InBlk d w 16 a → (d.get? a).isSome → (d'.get? a).isSome
  live : ∀ a, (d.get? a).isSome → ¬InBlk d v 16 a → ¬InBlk d w 16 a → live d' a = live d a

/-- The two vectors' blocks (the stream's, `point`'s) at `d`: the groups the function moves. -/
def blk2 (m : MachineData) (d : DataMem) : List Rng := blkCells d (vS (psOf m)) 16 ++ blkCells d (selfOf m) 16

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  ps : PSV m.dmem (own m) (ro m) (psOf m) (t0 m) (ys0 m)
  sp : stack + 760 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  vecP : VecAt m.dmem (selfOf m) 16
  fitS : (ys0 m).length + 3 < 2 ^ 58
  fitP : lenAt m.dmem (selfOf m) = capAt m.dmem (selfOf m) → ncap 16 (capAt m.dmem (selfOf m)) * 16 ≤ 2 ^ 63 - 8
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  fmA : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  fmV : gF m = EqTableSerial.gSpill
  ivG : BytesAt m.dmem F128Inv.G F128Inv.gBytes
  ivGA : F128Inv.G.toNat % 16 = 0
  ivT : BytesAt m.dmem X86.Pilot.F64Inv.T X86.Pilot.F64Inv.stepBytes

/-- **The postcondition as views.** -/
structure PostV (m m' : MachineData) : Prop where
  rax : reg m' .rax = ch0 m
  rdx : reg m' .rdx = ch1 m
  ps : PSAt m'.dmem (psOf m) (t2 m) (ys0 m ++ sent m)
  v0 : word m'.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64
  v1 : word m'.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64
  pt : VecAt m'.dmem (selfOf m) 16
  ptItems : RustStd.items (RustStd.Dec.words 2) m'.dmem (selfOf m) = yp0 m ++ [[ch0 m, ch1 m]]
  mov : Mov m.dmem m'.dmem (blk2 m m.dmem) (blk2 m m'.dmem) (FS0 m)
  regs : ∀ r, calleeSaved r = true → reg m' r = reg m r
  df : m'.df = m.df

end

end

end X86.Auto.Rnd
