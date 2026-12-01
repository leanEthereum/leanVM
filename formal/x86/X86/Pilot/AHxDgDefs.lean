module

public import X86.Pilot.AHxDgWalks
public import X86.Pilot.AHxWeDefs
public import X86.Pilot.AHxBeDefs

/-!
# `cpu::execute::apply_hint`, arm 11 (`DigitDecomposeExp`): the contract

`RHint::DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell }` (the `u32`s at `h + 4` for
`value`, `h + 8` for `nbits`, `h + 12` for `ndigits`, `h + 16` for `digit_bits`, `h + 20` for `start`, `dst: BitsDest`
at `h + 24` (its tag, 1 for `Heap`) and `h + 28`, `start_cell: Option<Off>` at `h + 32` (its tag, 0 for `None`) and
`h + 36`): `n = dlog_at(m, g, fp, value, nbits, ..)?` (arm 10's call, `AHxBe.DCall`), `start` the hint's or the low
word of `dlog_at(m, g, fp, start_cell, 7, ..)?` (`DCall2`), `base = bits_base(m, g, fp, dst, ndigits, ..)?`, then for
`j < ndigits` `m.put(base + j, g_word(digit))?` with the digit of `n` at `start + digit_bits * j` (`digB`, as the binary
computes it). The postcondition is stated over `dlog_at`'s calls and returns (as arm 10's heap destination is): their
boxes passed on (`QE`), else `bits_base` and the run from the memory `e` after them (`QB`), whose `Mem` is the entry's.
`BP` asks `dlog_at`'s precondition at every call it may make and, over every such path (`Reach`), the heap
destination's needs and the run defined.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.PushKit X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)
open X86.Pilot.AHxBb (BBo LogG)
open X86.Pilot.AHxBe (DCall GW)
open X86.Pilot.AHxWe (TabQ TabOk)
open X86.Pilot.ExecScalarsDerefA (gpT)

@[expose] public section

def ndW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
def ndOf (m : MachineData) : Nat := (ndW m).toNat
def dbW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 16) 4
def dbOf (m : MachineData) : Nat := (dbW m).toNat
def stW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 20) 4
def stOf (m : MachineData) : Nat := (stW m).toNat
def tgW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 24) 4
def tgOf (m : MachineData) : Nat := (tgW m).toNat
def ofW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 28) 4
def ofOf (m : MachineData) : Nat := (ofW m).toNat
/-- `start_cell`'s tag, 0 for `None`. -/
def scT (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 32) 4
/-- `start_cell`'s offset. -/
def scW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 36) 4

/-- The stack destination's base, `fp + off`. -/
def bS (m : MachineData) : Nat := fpOf m + ofOf m

/-- The mask's complement, `!0 << digit_bits`, zero when bit 6 of `digit_bits` is set, as the binary computes it. -/
def mkB (db : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 db (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = true then
    BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) db
  else BitVec.ofNat 64 0

/-- The digit of `lo + 2^64 hi` at bit `a` (a `u32`) under the mask's complement `mk`, as the binary computes it: the
low 64 bits of the word shifted right by `a`, masked, zero past bit 127. -/
def digB (lo hi mk a : BitVec 64) : BitVec 64 :=
  if (!CmpOp.apply .ult .W32 a (BitVec.ofNat 64 127) && !CmpOp.apply .eq .W32 a (BitVec.ofNat 64 127)) = true then
    0#64
  else BinOp.apply .and .W64 (UnOp.apply .not .W64 mk)
    (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 a (BitVec.ofNat 64 64)) (BitVec.ofNat 64 0) = true then
      TernOp.apply .shrd .W64 lo hi (UnOp.apply .trunc .W32 a)
    else BinOp.apply .shr .W64 hi a)

/-- The `j`th `put`: cell `K + j` as a `u32`, `g_word` of the digit at `start + digit_bits * j` (a `u32`). -/
def fD (lo hi mk : BitVec 64) (st db K j : Nat) : Nat × W2 :=
  ((K + j) % 2 ^ 32, (gpT ((digB lo hi mk (BitVec.ofNat 64 ((st + j * db) % 2 ^ 32))).toNat % 2 ^ 32), 0#64))

section
variable [XHostV] [AllocModel]

/-- The model's run from base `K` on the entry's `Mem`, digits of `lo + 2^64 hi` from `start`. -/
def runD (m : MachineData) (lo hi : BitVec 64) (st K : Nat) : Option MemW :=
  putsF (fD lo hi (mkB (dbW m)) st (dbOf m) K) (memOf m.dmem (MOf m)) (ndOf m)

/-- The second `dlog_at`'s call from memory `x`: as `AHxBe.DCall`, on `start_cell` with `nbits = 7`. -/
structure DCall2 (m : MachineData) (x : DataMem) (d : MachineData) : Prop where
  rsp : rspOf d = R 240 m
  rdi : reg d .rdi = R 240 m + BitVec.ofNat 64 104
  rsi : reg d .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8)
  rdx : reg d .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  rcx : reg d .rcx = reg m .rcx
  r8 : reg d .r8 = BitVec.ofNat 64 (fpOf m)
  r9 : reg d .r9 = scW m
  nb : word d.dmem (R 240 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 7
  so : SameOutside x d.dmem (InRange (R 240 m) 248)
  kp : Kept x d.dmem
  df : d.df = m.df

/-- `dlog_at`'s result tag at the return `e`. -/
def tagE (m : MachineData) (e : DataMem) : BitVec 64 := wordN e (R 240 m + BitVec.ofNat 64 104) 1

/-- A path through the `dlog_at` calls to `bits_base`: memory `e` after them, the word `(lo, hi)`, `start`. -/
def Reach (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (st : Nat) : Prop :=
  ∃ d0 d1 : MachineData, DCall m d0 ∧ ExecDlogAt.Post d0 d1 ∧ tagE m d1.dmem = 0 ∧
    lo = word d1.dmem (R 240 m + BitVec.ofNat 64 120) ∧ hi = word d1.dmem (R 240 m + BitVec.ofNat 64 128) ∧
    ((scT m = 0 ∧ e = d1.dmem ∧ st = stOf m) ∨
      (scT m ≠ 0 ∧ ∃ d2 d3 : MachineData, DCall2 m d1.dmem d2 ∧ ExecDlogAt.Post d2 d3 ∧ tagE m d3.dmem = 0 ∧
        e = d3.dmem ∧ st = (wordN d3.dmem (R 240 m + BitVec.ofNat 64 120) 4).toNat))

/-- What a heap destination needs from `e`: `log_at`'s call precondition at every call `bits_base` may make; the
`GPow`'s 96 bytes and the blocks `note` may free apart from the `Mem`, the arm's window and `g_pow`'s tables; the run
defined from every base. -/
structure HeapD (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (st : Nat) : Prop where
  lp : ∀ b, BBo m (withMem m e) b (ofOf m) → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN e (reg m .rcx) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem e (MOf m) q ∧ ¬WinN N m q
  tab : ∀ q, TabQ q → ¬GPowN.FrN e (reg m .rcx) q
  fit : ∀ K, K + ndOf m ≤ 2 ^ 28 → (runD m lo hi st K).isSome

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 40
  hNw : NoWrap (reg m .rdi) 40
  fh : Apart (R 240 m) 248 (reg m .rdi) 40
  hM : Apart (reg m .rdi) 40 (MOf m) 144
  mem : MemAt N m (MOf m)
  dl : ∀ d, DCall m d → ExecDlogAt.Pre d
  dl2 : ∀ d0 d1, DCall m d0 → ExecDlogAt.Post d0 d1 → ∀ d, DCall2 m d1.dmem d → ExecDlogAt.Pre d
  gw : ∀ q, GW m q → ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q
  gA : Apart (reg m .rcx + BitVec.ofNat 64 88) 8 (R 240 m) 248
  tab : TabOk m
  heap : tgOf m = 1 → ∀ e lo hi st, Reach m e lo hi st → HeapD m e lo hi st
  fit : tgOf m ≠ 1 → ∀ e lo hi st, Reach m e lo hi st → bS m + ndOf m ≤ 2 ^ 28 → (runD m lo hi st (bS m)).isSome

/-- A `dlog_at` box passed on from its return `e`. -/
def QE (m : MachineData) (e : DataMem) (m' : MachineData) : Prop :=
  reg m' .rax = word e (R 240 m + BitVec.ofNat 64 112) ∧ SameOutside e m'.dmem (WinN N m) ∧ Kept e m'.dmem

/-- After the `dlog_at` calls with memory `e` (the `Mem` the entry's): for a stack destination `bits_base`'s box past
`MAX_CELLS`, else `Ok` and the run's `Mem` as an effect from `e`; for a heap destination `AHxBb.LogG`. -/
def QB (m : MachineData) (e : DataMem) (lo hi : BitVec 64) (st : Nat) (m' : MachineData) : Prop :=
  memOf e (MOf m) = memOf m.dmem (MOf m) ∧
  (tgOf m ≠ 1 → (2 ^ 28 < bS m + ndOf m → BoxM m (withMem m e) m' (reg m' .rax) 6) ∧
    (bS m + ndOf m ≤ 2 ^ 28 → ∀ mw, runD m lo hi st (bS m) = some mw →
      reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw)) ∧
  (tgOf m = 1 → LogG m (withMem m e) (ofOf m) (ndOf m) (runD m lo hi st) m')

/-- The postcondition: see the module doc. -/
def Q (m m' : MachineData) : Prop :=
  Regs m m' ∧ ∃ d0 d1 : MachineData, DCall m d0 ∧ ExecDlogAt.Post d0 d1 ∧
    (tagE m d1.dmem ≠ 0 → QE m d1.dmem m') ∧
    (tagE m d1.dmem = 0 →
      (scT m = 0 → QB m d1.dmem (word d1.dmem (R 240 m + BitVec.ofNat 64 120))
        (word d1.dmem (R 240 m + BitVec.ofNat 64 128)) (stOf m) m') ∧
      (scT m ≠ 0 → ∃ d2 d3 : MachineData, DCall2 m d1.dmem d2 ∧ ExecDlogAt.Post d2 d3 ∧
        (tagE m d3.dmem ≠ 0 → QE m d3.dmem m') ∧
        (tagE m d3.dmem = 0 → QB m d3.dmem (word d1.dmem (R 240 m + BitVec.ofNat 64 120))
          (word d1.dmem (R 240 m + BitVec.ofNat 64 128))
          ((wordN d3.dmem (R 240 m + BitVec.ofNat 64 120) 4).toNat) m')))

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

end

end

end X86.Pilot.AHxDg
