module

public import X86.Pilot.AHxLcWalks
public import X86.Pilot.AHxLcCell
public import X86.Pilot.AHxWeDefs

/-!
# `cpu::execute::apply_hint`, arm 8 (`Log2Ceil`): the contract

`RHint::Log2Ceil { bits, dst, nbits, floor }` (the `u32`s at `h + 4` for `dst`, `h + 8` for `nbits`, `h + 12` for
`floor`, `bits: BitsDest` at `h + 16` (its tag, 1 for `Heap`) and `h + 20` (its offset)):
`base = bits_base(m, g, fp, bits, nbits, ..)?`, the `u128` word with bit `j` set when cell `base + j` is not zero
(`j < nbits`), `log = 0` for a word below 2, else `128 - (word - 1).leading_zeros()`, then
`m.put(cell_at(fp, dst)?, g_word(max(log, floor)))` as a tail call. The word and the log are modelled as the binary
computes them (`wordF`: bit `j` at `j mod 128` through `shld`/`shlx`; `logF`: `lzcnt` and the unsigned `max`), the
cells read from the entry's `Mem`. `BP` asks the unwritten cell's bytes (`LabOk`) and `g_pow`'s tables
(`AHxWe.TabOk`), and `put` defined on the model. `Q`: for a stack destination `bits_base`'s box past `MAX_CELLS`, else
`OkQ` from the entry; for a heap destination `log_at`'s call and return, then its box passed on, `bits_base`'s box, or
`OkQ` from its return (`LogL`). `OkQ`: past `MAX_CELLS` for `dst + fp` a box holding `Fault::OutOfMemory`, else `Ok`
and the model's `put`.
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)
open X86.Pilot.AHxBb (BBo)
open X86.Pilot.ExecScalarsDerefA (gpT)

@[expose] public section

def dsW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def nbW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def nbOf (m : MachineData) : Nat := (nbW m).toNat
def flW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
/-- `bits`' tag, 1 for `BitsDest::Heap`. -/
def tgW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 16) 4
def tgOf (m : MachineData) : Nat := (tgW m).toNat
/-- `bits`' offset. -/
def ofW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 20) 4
def ofOf (m : MachineData) : Nat := (ofW m).toNat

/-- The stack destination's base, `fp + off`. -/
def bS (m : MachineData) : Nat := fpOf m + ofOf m
/-- The destination cell, `dst + fp` (no wrap). -/
def dsE (m : MachineData) : Nat := (dsW m).toNat + fpOf m

/-- The cell's bit: 1 when its word is not zero. -/
def bitB (v : W2) : BitVec 64 := BinOp.apply .merge .W8 (BitVec.ofNat 64 0)
  (if (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 v.2 v.1) (BitVec.ofNat 64 0)) = true then BitVec.ofNat 64 1
    else BitVec.ofNat 64 0)
/-- Bit 6 of `j`. -/
def t64B (j : BitVec 64) : Bool :=
  !CmpOp.apply .eq .W8 (BinOp.apply .and .W8 j (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0)
def shlB (v : W2) (j : BitVec 64) : BitVec 64 := BinOp.apply .shl .W64 (bitB v) j
/-- The word's halves after bit `j` of the cell `v`, as the binary computes them. -/
def loB (v : W2) (j lo : BitVec 64) : BitVec 64 :=
  BinOp.apply .or .W64 lo (if t64B j = true then BitVec.ofNat 64 0 else shlB v j)
def hiB (v : W2) (j hi : BitVec 64) : BitVec 64 := BinOp.apply .or .W64 hi
  (if t64B j = true then shlB v j else TernOp.apply .shld .W64 (BitVec.ofNat 64 0) (bitB v) (UnOp.apply .trunc .W32 j))

/-- The word of the first `j` cells from `K` (cell `(K + j) mod 2^32`), low and high halves. -/
def wordF (mw : MemW) (K : Nat) : Nat → BitVec 64 × BitVec 64
  | 0 => (BitVec.ofNat 64 0, BitVec.ofNat 64 0)
  | j + 1 => (loB (mw.get ((K + j) % 2 ^ 32)) (BitVec.ofNat 64 j) (wordF mw K j).1,
      hiB (mw.get ((K + j) % 2 ^ 32)) (BitVec.ofNat 64 j) (wordF mw K j).2)

/-- `word - 1`'s halves. -/
def mHB (lo hi : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) hi)
    (if CmpOp.apply .addC .W64 (BitVec.ofNat 64 18446744073709551615) lo = true then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0)
def mLB (lo : BitVec 64) : BitVec 64 := BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551615) lo
/-- `128 - (word - 1).leading_zeros()`. -/
def l0B (lo hi : BitVec 64) : BitVec 64 := BinOp.apply .sub .W32 (BitVec.ofNat 64 128)
  (if (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (mHB lo hi) (mHB lo hi)) (BitVec.ofNat 64 0)) = true then
    UnOp.apply .trunc .W32 (UnOp.apply .lzcnt .W64 (mHB lo hi))
  else BinOp.apply .add .W32 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64 (mLB lo)))
/-- The word below 2. -/
def ltB (lo hi : BitVec 64) : Bool :=
  if CmpOp.apply .ult .W64 lo (BitVec.ofNat 64 2) = true then CmpOp.apply (.sbbC true) .W64 hi (BitVec.ofNat 64 0)
  else CmpOp.apply (.sbbC false) .W64 hi (BitVec.ofNat 64 0)
/-- `max(log, floor)` as the binary computes it: `floor` for a word below 2, else the unsigned 32-bit maximum. -/
def logF (w : BitVec 64 × BitVec 64) (fl : BitVec 64) : BitVec 64 :=
  if ltB w.1 w.2 = true then fl
  else if (!CmpOp.apply .ult .W32 (l0B w.1 w.2) fl && !CmpOp.apply .eq .W32 (l0B w.1 w.2) fl) = true then l0B w.1 w.2
  else fl

section
variable [XHostV] [AllocModel]

/-- The word from base `K` on the entry's `Mem`, its `max(log, floor)`, the value `put` writes. -/
def wdM (m : MachineData) (K : Nat) : BitVec 64 × BitVec 64 := wordF (memOf m.dmem (MOf m)) K (nbOf m)
def lgM (m : MachineData) (K : Nat) : BitVec 64 := logF (wdM m K) (flW m)
def xvM (m : MachineData) (K : Nat) : W2 := (gpT ((lgM m K).toNat % 2 ^ 32), 0#64)

/-- The unwritten cell `Mem::cell` reads past the pages: zero bytes, below `2^32`, apart from the arm's window. -/
structure LabOk (m : MachineData) : Prop where
  lab : BytesAt m.dmem MemCell.lab (List.replicate 24 0)
  l32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  lW : Apart MemCell.lab 24 (W N m) (stack + N + 8)

/-- What a heap destination needs: `log_at`'s call precondition at every call `bits_base` may make; the `GPow`'s 96
bytes and the blocks `note` may free apart from the `Mem` and the arm's window, and from the unwritten cell with the
registry; `put` defined from every base. -/
structure HeapL (m : MachineData) : Prop where
  lp : ∀ b, BBo m m b (ofOf m) → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q ∧ ¬WinN N m q
  lsep : ∀ q, InRange MemCell.lab 24 q →
    ¬InRange (reg m .rcx) 96 q ∧ ¬GPowN.FrN m.dmem (reg m .rcx) q ∧ ¬InRange base size q
  fit : ∀ K, K + nbOf m ≤ 2 ^ 28 → dsE m < 2 ^ 28 → putE (memOf m.dmem (MOf m)) (dsE m) (xvM m K) ≠ none

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 24
  hNw : NoWrap (reg m .rdi) 24
  fh : Apart (R 240 m) 248 (reg m .rdi) 24
  hM : Apart (reg m .rdi) 24 (MOf m) 144
  heap : tgOf m = 1 → HeapL m
  mem : MemAt N m (MOf m)
  lab : LabOk m
  tab : AHxWe.TabOk m
  fit : tgOf m ≠ 1 → bS m + nbOf m ≤ 2 ^ 28 → dsE m < 2 ^ 28 →
    putE (memOf m.dmem (MOf m)) (dsE m) (xvM m (bS m)) ≠ none

/-- From the reference memory `e` (the `Mem` the entry's) and the base `K`: past `MAX_CELLS` for `dst + fp` a box,
else `Ok` and the model's `put` as an effect from `e`. -/
def OkQ (m : MachineData) (e : DataMem) (K : Nat) (m' : MachineData) : Prop :=
  (2 ^ 28 ≤ dsE m → BoxM m (withMem m e) m' (reg m' .rax) 6) ∧
  (dsE m < 2 ^ 28 → ∀ mw, (memOf m.dmem (MOf m)).put (dsE m) (xvM m K) = .ok mw →
    reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw)

/-- After `log_at` returned with memory `e`: its `Err` box passed on; `Ok(K)` past `MAX_CELLS` a box; else `OkQ`. -/
def HQo (m : MachineData) (e : DataMem) (m' : MachineData) : Prop :=
  (wordN e (R 320 m) 4 = 1 → reg m' .rax = word e (R 320 m + BitVec.ofNat 64 8) ∧
    SameOutside e m'.dmem (WinN N m) ∧ Kept e m'.dmem) ∧
  (wordN e (R 320 m) 4 = 0 →
    (2 ^ 28 < (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nbOf m → BoxM m (withMem m e) m' (reg m' .rax) 6) ∧
    ((wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nbOf m ≤ 2 ^ 28 →
      OkQ m e (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat m'))

/-- A heap destination's postcondition: `bits_base`'s call `b`, `log_at`'s call `d` and return `e`, the `Mem`'s model
at `e` the entry's, then `HQo`. -/
def LogL (m m' : MachineData) : Prop :=
  ∃ b d e : MachineData, BBo m m b (ofOf m) ∧ BitsBase.AtLog b d ∧ ExecLogAt.Post d e ∧
    memOf e.dmem (MOf m) = memOf m.dmem (MOf m) ∧ HQo m e.dmem m'

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  (tgOf m ≠ 1 → 2 ^ 28 < bS m + nbOf m → BoxM m m m' (reg m' .rax) 6) ∧
    (tgOf m ≠ 1 → bS m + nbOf m ≤ 2 ^ 28 → OkQ m m.dmem (bS m) m') ∧
    (tgOf m = 1 → LogL m m') ∧ Regs m m'

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

end

end

end X86.Pilot.AHxLc
