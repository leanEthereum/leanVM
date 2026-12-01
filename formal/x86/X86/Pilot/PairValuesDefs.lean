module

public import X86.Pilot.PairValuesModel

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the cuts and the steps

The frame: the pushes at `SA` (RSP at the entry less 48), RSP at `FB`, 5632 below `SA` aligned down to 32. Frame words
(from `FB`): 0 `rows`' pointer, 32 its length, 8 the result, 24 `&Summand`; on `Witness`'s written path 16 the maps,
64 the rounds left, 128 the block, 448 `transpose_bytes`' output, 1504 the bytes (`[[u64; 8]; 64]`); on `Table`'s path
40 the chunks, 48 the chunk, 56 the challenge, 64 to 224 the `l` rows (spilled two elements at a time at 64, 128, 192,
160), 288 `reduce`'s output, 416 `l + h`, 1504 the accumulators; 96 the values; 224 the tail's products.

The cuts: the round head of the written path (`C67`, round `jj` of 25, 64 positions each), back from each
`transpose_bytes` (`B93`, chunk `kq` of 4) and each `map_sums` (`B135`, half `h`); `Table`'s inner head (`C176`, chunk
`r`, eight elements `i` of 200), back from `mul_unreduced` (`B200`) and `reduce` (`B203`); back from `memset` (`B155`),
`memcpy` (`B258`) and `Layer::state` (`B60`); the tail (`C261`), the values at frame 96. One step per cut (`S*`), the
entry's `S0`; `PairValuesTask` composes them.
-/

namespace X86.Pilot.PairValuesDefs

open X86.Sym X86.Pilot.PairValuesModel
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecBytes (memByte)

@[expose] public section

/-! ## The frame -/

def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
def FB (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 5632
/-- The frame's word at `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (FB m + BitVec.ofNat 64 o)

/-- The written path. -/
def IsWW (m : MachineData) : Prop := ¬IsTab m ∧ seg m < segs m ∧ gI m < wrt m

/-- `Table`'s rows `< n` written. -/
def TDone (m : MachineData) (d : DataMem) (n : Nat) : Prop := ∀ i < n, ∀ h < 2, el d (rowsP m) i h = tabW m i h

/-- The written path's rows: positions `< 64 jj` of both halves, and of the halves `< hf` positions `64 jj` to
`64 jj + 64`. -/
def WDone (m : MachineData) (d : DataMem) (jj hf : Nat) : Prop :=
  ∀ half < 2, ∀ x < 64 * jj + (if half < hf then 64 else 0), ∀ b < 16,
    memByte d (rowsP m + BitVec.ofNat 64 (16 * (1600 * half + x) + b)) = foldB m (1600 * half + x) b

/-- Round `jj`'s bytes: `bytes[t]`'s byte `B < nB` is position `64 jj + B`'s byte `t`. -/
def BytesF (m : MachineData) (d : DataMem) (jj nB : Nat) : Prop :=
  ∀ t < 64, ∀ B < nB, memByte d (FB m + BitVec.ofNat 64 (1504 + 64 * t + B)) = blkB m (64 * (64 * jj + B) + t)

/-- `transpose_bytes`' output for chunk `kq` of round `jj`: column `t`'s byte `b` is position `64 jj + 16 kq + b`'s
byte `t`. -/
def TOut (m : MachineData) (d : DataMem) (jj kq : Nat) : Prop :=
  ∀ t < 64, ∀ b < 16,
    memByte d (FB m + BitVec.ofNat 64 (448 + 16 * t + b)) = blkB m (64 * (64 * jj + 16 * kq + b) + t)

/-- Where `Table`'s body spills `l`'s element `e` (two per 32 bytes, in the order 64, 128, 192, 160). -/
def lOff (e : Nat) : Nat := [64, 80, 128, 144, 192, 208, 160, 176].getD e 0

section
variable [XHostV]

/-- RBP, the saves, DF, the kept memory. -/
structure Fix (m : MachineData) (st : MachineState) : Prop where
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  sv : ∀ i < 6, word st.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
    m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)
  df : st.data.df = m.df
  kept : Kept m.dmem st.data.dmem

/-- What every cut keeps: RSP, `Fix`, nothing written but `Wr`, the rows' words. -/
structure Base (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = FB m
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (Wr m)
  c0 : fwd m st.data.dmem 0 = rowsP m
  c32 : fwd m st.data.dmem 32 = m.regs.get64 .r9

/-- What the tail keeps: `Base` but the frame's words 0 and 32 (`Summand::pair`'s contract lets it write the 32
bytes above its return address). -/
structure TBase (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = FB m
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (Wr m)

omit [XHostV] in
theorem Base.tl {m : MachineData} {st : MachineState} (h : Base m st) : TBase m st := ⟨h.rsp, h.fix, h.frame⟩

instance {m : MachineData} {st : MachineState} : Coe (Base m st) (TBase m st) := ⟨Base.tl⟩

/-! ## The cuts -/

/-- **The tail** (261): R14 the result, the values at frame 96, the rows written. -/
structure C261 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 261)
  base : TBase m st
  r14 : st.data.regs.get64 .r14 = outP m
  vals : ∀ j < 2, ∀ c < 2, fwd m st.data.dmem (96 + 16 * j + 8 * c) = V m st.data.dmem j c
  rows : RowsOk m st.data.dmem

/-- **Back from `memset`** (155): the rows zero. -/
structure B155 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 155)
  base : Base m st
  tab : ¬IsTab m
  le : segs m ≤ seg m
  r14 : st.data.regs.get64 .r14 = outP m
  rows : ∀ i < rowsN m, ∀ h < 2, el st.data.dmem (rowsP m) i h = 0

/-- **Back from `memcpy`** (258): RBX the segment's padding, the rows its rows. -/
structure B258 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 258)
  base : Base m st
  tab : ¬IsTab m
  lt : seg m < segs m
  ge : wrt m ≤ gI m
  r14 : st.data.regs.get64 .r14 = outP m
  rbx : st.data.regs.get64 .rbx = padE m
  rows : ∀ i < rowsN m, ∀ h < 2, el st.data.dmem (rowsP m) i h = padRow m i h

/-- The written path's frame words: the result, the maps, `&Summand`. -/
structure WW (m : MachineData) (st : MachineState) : Prop where
  ww : IsWW m
  c8 : fwd m st.data.dmem 8 = outP m
  c16 : fwd m st.data.dmem 16 = foldP m
  c24 : fwd m st.data.dmem 24 = smP m

/-- **Back from `Layer::state`** (60): RAX the block. -/
structure B60 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  base : Base m st
  ww : WW m st
  rax : st.data.regs.get64 .rax = blkP m

/-- The written path in round `jj`: RBX `transpose_bytes`' output, R12 `64 jj`, the block at frame 128. -/
structure WR (m : MachineData) (jj : Nat) (st : MachineState) : Prop where
  ww : WW m st
  lt : jj < 25
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 448
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (64 * jj)
  c128 : fwd m st.data.dmem 128 = blkP m

/-- **The round head** (67): rounds `< jj` done. -/
structure C67 (k : Nat) (m : MachineData) (jj : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 67)
  base : Base m st
  wr : WR m jj st
  c64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 (25 - jj)
  rows : WDone m st.data.dmem jj 0

/-- **Back from `transpose_bytes`** (93), chunk `kq` of round `jj`: R13 `1024 kq`, R14 the round's positions, R15 the
chunk's column in the bytes; the chunks `< kq` copied. -/
structure B93 (k : Nat) (m : MachineData) (jj kq : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 93)
  base : Base m st
  wr : WR m jj st
  klt : kq < 4
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (1024 * kq)
  r14 : st.data.regs.get64 .r14 = blkP m + BitVec.ofNat 64 (4096 * jj)
  r15 : st.data.regs.get64 .r15 = FB m + BitVec.ofNat 64 (1512 + 16 * kq)
  c64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 (25 - jj)
  bytes : BytesF m st.data.dmem jj (16 * kq)
  tout : TOut m st.data.dmem jj kq
  rows : WDone m st.data.dmem jj 0

/-- **Back from `map_sums`** (135), half `h` of round `jj`: R13 `rows.len`, R14 `64 jj + 64`, R15's bit 0 set before
the second half. -/
structure B135 (k : Nat) (m : MachineData) (jj h : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 135)
  base : Base m st
  wr : WR m jj st
  hlt : h < 2
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r9
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (64 * jj + 64)
  flag : (st.data.regs.get64 .r15).toNat % 2 = (if h = 0 then 1 else 0)
  c64 : fwd m st.data.dmem 64 = BitVec.ofNat 64 (24 - jj)
  bytes : BytesF m st.data.dmem jj 64
  rows : WDone m st.data.dmem jj (h + 1)

/-- `Table`'s path at chunk `r`, eight elements `i`: the frame words (the result, `&Summand`, the chunks, the chunk,
the challenge), R12 the accumulators, RBX `l + h`, R13 and R14 the chunk's rows and table rows, R15 `128 i`. -/
structure TB (m : MachineData) (r i : Nat) (st : MachineState) : Prop where
  tab : IsTab m
  rlt : r < nch m
  ilt : i < 200
  c8 : fwd m st.data.dmem 8 = outP m
  c24 : fwd m st.data.dmem 24 = smP m
  c40 : fwd m st.data.dmem 40 = BitVec.ofNat 64 (nch m)
  c48 : fwd m st.data.dmem 48 = BitVec.ofNat 64 r
  c56 : fwd m st.data.dmem 56 = srcP m + BitVec.ofNat 64 32
  r12 : st.data.regs.get64 .r12 = FB m + BitVec.ofNat 64 1504
  rbx : st.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 416
  r13 : st.data.regs.get64 .r13 = rowsP m + BitVec.ofNat 64 (96 + 25600 * r)
  r14 : st.data.regs.get64 .r14 = tblP m + BitVec.ofNat 64 (102400 * pN m + 25696 + 51200 * r)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (128 * i)
  rows : TDone m st.data.dmem (1600 * r + 8 * i)

/-- **`Table`'s inner head** (176): R10 the challenge. -/
structure C176 (k : Nat) (m : MachineData) (r i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 176)
  base : Base m st
  tb : TB m r i st
  r10 : st.data.regs.get64 .r10 = srcP m + BitVec.ofNat 64 32

/-- The turn's `l` elements spilled. -/
def LSp (m : MachineData) (d : DataMem) (r i : Nat) : Prop :=
  ∀ e < 8, ∀ h < 2, fwd m d (lOff e + 8 * h) = tabLo m (1600 * r + 8 * i + e) h

/-- **Back from `mul_unreduced`** (200): `l` spilled, the accumulators `challenge * (l + h)`, the next turn's `128 i`
at frame 16. -/
structure B200 (k : Nat) (m : MachineData) (r i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 200)
  base : Base m st
  tb : TB m r i st
  c16 : fwd m st.data.dmem 16 = BitVec.ofNat 64 (128 * i + 128)
  lsp : LSp m st.data.dmem r i
  acc : ∀ e < 8, ∀ c < 2, ∀ q < 2, fwd m st.data.dmem (1504 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) =
    tabAcc m (1600 * r + 8 * i + e) c q

/-- **Back from `reduce`** (203): the products reduced at frame 288. -/
structure B203 (k : Nat) (m : MachineData) (r i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 203)
  base : Base m st
  tb : TB m r i st
  c16 : fwd m st.data.dmem 16 = BitVec.ofNat 64 (128 * i + 128)
  lsp : LSp m st.data.dmem r i
  red : ∀ e < 8, ∀ c < 2, fwd m st.data.dmem (288 + 16 * e + 8 * c) =
    red64 (tabAcc m (1600 * r + 8 * i + e) c 0) (tabAcc m (1600 * r + 8 * i + e) c 1)

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-! ## The steps -/

/-- The entry (0): the short `Table` and the empty past-the-segments `Witness` to the tail; `memset`, `memcpy`,
`Layer::state`; `Table`'s first turn. -/
def S0 (k : Nat) : Prop :=
  ∀ m, Pre m → Eventually (stepX)
    (fun st' => C261 k m st' ∨ B155 k m st' ∨ B258 k m st' ∨ B60 k m st' ∨ C176 k m 0 0 st')
    ⟨m, Host.addrOf k⟩

/-- Past `memset` (155 to 261). -/
def S155 (k : Nat) : Prop := ∀ m, Pre m → ∀ st, B155 k m st → Eventually (stepX) (C261 k m) st

/-- Past `memcpy` (258 to 261). -/
def S258 (k : Nat) : Prop := ∀ m, Pre m → ∀ st, B258 k m st → Eventually (stepX) (C261 k m) st

/-- Past `Layer::state` (60 to 67). -/
def S60 (k : Nat) : Prop := ∀ m, Pre m → ∀ st, B60 k m st → Eventually (stepX) (C67 k m 0) st

/-- A round's zeroing and first `transpose_bytes` (67 to 93). -/
def S67 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ jj st, C67 k m jj st → Eventually (stepX) (B93 k m jj 0) st

/-- A chunk's copy, then the next chunk's `transpose_bytes` or the first half's `map_sums` (93 to 93 or 135). -/
def S93 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ jj kq st, B93 k m jj kq st →
    Eventually (stepX) (fun st' => B93 k m jj (kq + 1) st' ∨ B135 k m jj 0 st') st

/-- The second half's `map_sums`, the next round, or `Summand::pair` and the tail (135 to 135, 67 or 261). -/
def S135 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ jj h st, B135 k m jj h st →
    Eventually (stepX) (fun st' => (h = 0 ∧ B135 k m jj 1 st') ∨ C67 k m (jj + 1) st' ∨ C261 k m st') st

/-- A turn's loads and `mul_unreduced` (176 to 200). -/
def S176 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ r i st, C176 k m r i st → Eventually (stepX) (B200 k m r i) st

/-- `reduce` (200 to 203). -/
def S200 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ r i st, B200 k m r i st → Eventually (stepX) (B203 k m r i) st

/-- A turn's stores, then the next turn, the next chunk, or `Summand::pair` or zero values and the tail (203 to 176
or 261). -/
def S203 (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ r i st, B203 k m r i st →
    Eventually (stepX) (fun st' => C176 k m r (i + 1) st' ∨ C176 k m (r + 1) 0 st' ∨ C261 k m st') st

/-- The product by `eq` and the return (261 to the return). -/
def S261 (k : Nat) : Prop := ∀ m, Pre m → ∀ st, C261 k m st → Eventually (stepX) (Ret m) st

end

end

end X86.Pilot.PairValuesDefs
