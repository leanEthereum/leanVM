module

public import X86.Pilot.AHxWeWalks
public import X86.Pilot.AHxBbCall
public import X86.Pilot.ExecScalarsDerefACuts

/-!
# `cpu::execute::apply_hint`, arm 12 (`WindowsExp`): the contract

`RHint::WindowsExp { value, dest, at, start, width, count }` (the `u32`s at `h + 4` for `value`, `h + 8` for `at`,
`h + 12` for `start`, `h + 16` for `width`, `h + 20` for `count`, `dest: BitsDest` at `h + 24` (its tag, 1 for `Heap`)
and `h + 28` (its offset)): `assert!(start + width * count <= 128)` (in `u32`s), `v = word_at(m, fp, value)?`,
`base = bits_base(m, g, fp, dest, at.saturating_add(count), ..)?`, then for `i < count` the window of `width` bits of
`v` from `start + i * width` (`winM`) and `m.put(base + at + i, g_word(window))?`. `word_at`'s cell and word are arm
14's (`AHxInv.c1`, `AHxInv.vE`). `g_word(k)` is `(g_pow(k as u32), 0)` over the image's tables (`gpT`): `BP` asks those
tables' bytes (`TabOk`), apart from the arm's window, the `Mem` and the `GPow`. The run of `put`s from base `K` is
`runW m K`; `BP` asks it defined and succeeding (as arm 13's). For a heap destination the postcondition is stated from
`log_at`'s return (`AHxBb.LogG`), as arm 9's.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.PushKit X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N BoxN)
open X86.Pilot.AHxBd (BoxM withMem)
open X86.Pilot.AHxBb (BBo LogG)
open X86.Pilot.ExecScalarsDerefA (gpT)

@[expose] public section

def atW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def atOf (m : MachineData) : Nat := (atW m).toNat
def stW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
def stOf (m : MachineData) : Nat := (stW m).toNat
def wdW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 16) 4
def wdOf (m : MachineData) : Nat := (wdW m).toNat
def cnW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 20) 4
def cnOf (m : MachineData) : Nat := (cnW m).toNat
/-- `dest`'s tag, 1 for `BitsDest::Heap`. -/
def tgW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 24) 4
def tgOf (m : MachineData) : Nat := (tgW m).toNat
/-- `dest`'s offset. -/
def ofW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 28) 4
def ofOf (m : MachineData) : Nat := (ofW m).toNat

/-- `at.saturating_add(count)`, `bits_base`'s count. -/
def nbE (m : MachineData) : Nat := if atOf m + cnOf m < 2 ^ 32 then atOf m + cnOf m else 2 ^ 32 - 1

/-- The stack destination's base, `fp + off`. -/
def bS (m : MachineData) : Nat := fpOf m + ofOf m

/-- The window of `w` bits of `lo + 2^64 hi` from bit `s` (`u32` indices), after `j` bits: bit `s + t` at `t mod 64`. -/
def winM (lo hi : BitVec 64) (s : Nat) : Nat → BitVec 64
  | 0 => 0
  | j + 1 => winM lo hi s j ||| BitVec.ofNat 64 (PBits.bitOf lo hi ((s + j) % 2 ^ 32)) <<< (j % 64)

/-- The `i`th `put`: cell `C + i` as a `u32` (`C = base + at`), `g_word` of window `i`, which starts at
`start + i * width` as a `u32`. -/
def fW (lo hi : BitVec 64) (st wd C i : Nat) : Nat × W2 :=
  ((C + i) % 2 ^ 32, (gpT ((winM lo hi ((st + i * wd) % 2 ^ 32) wd).toNat % 2 ^ 32), 0#64))

section
variable [XHostV]

/-- The model's run from base `K` on the entry's `Mem`. -/
def runW (m : MachineData) (K : Nat) : Option MemW :=
  putsF (fW (vE m).1 (vE m).2 (stOf m) (wdOf m) ((K + atOf m) % 2 ^ 32)) (memOf m.dmem (MOf m)) (cnOf m)

/-- `g_pow`'s tables and the byte matrix. -/
def TabQ (q : BitVec 64) : Prop :=
  InRange GPow.loT 524288 q ∨ InRange GPow.hiT 524288 q ∨ InRange GPow.mT 8 q

variable [AllocModel]

/-- `g_pow`'s tables at `m`: the image's bytes, apart from the arm's window, the registry and the `Mem`'s header,
outside the `Mem`'s blocks, the `GPow`'s 96 bytes and the blocks `note` may free. -/
structure TabOk (m : MachineData) : Prop where
  pLo : BytesAt m.dmem GPow.loT X86.Tables.gLow.data.toList
  pHi : BytesAt m.dmem GPow.hiT X86.Tables.gHigh.data.toList
  pM : BytesAt m.dmem GPow.mT GPow.mBytes
  lNw : NoWrap GPow.loT 524288
  hNw : NoWrap GPow.hiT 524288
  mNw : NoWrap GPow.mT 8
  lh : Apart GPow.loT 524288 GPow.hiT 524288
  lW : Apart GPow.loT 524288 (W N m) (stack + N + 8)
  hW : Apart GPow.hiT 524288 (W N m) (stack + N + 8)
  mW : Apart GPow.mT 8 (W N m) (stack + N + 8)
  sep : ∀ q, TabQ q → ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q ∧ ¬InRange base size q ∧
    ¬InRange (reg m .rcx) 96 q ∧ ¬GPowN.FrN m.dmem (reg m .rcx) q

/-- What a heap destination needs: `log_at`'s call precondition at every call `bits_base` may make; the `GPow`'s 96
bytes and the blocks `note` may free apart from the `Mem` and the arm's window; the run defined from every base. -/
structure HeapW (m : MachineData) : Prop where
  lp : ∀ b, BBo m m b (ofOf m) → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q ∧ ¬WinN N m q
  fit : ∀ K, K + nbE m ≤ 2 ^ 28 → (runW m K).isSome

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 32
  hNw : NoWrap (reg m .rdi) 32
  fh : Apart (R 240 m) 248 (reg m .rdi) 32
  hM : Apart (reg m .rdi) 32 (MOf m) 144
  ck : stOf m + cnOf m * wdOf m ≤ 128
  heap : tgOf m = 1 → c1 m < 2 ^ 28 → HeapW m
  mem : MemAt N m (MOf m)
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  cell : c1 m < 2 ^ 28 → CellE m
  tab : TabOk m
  fit : tgOf m ≠ 1 → c1 m < 2 ^ 28 → bS m + nbE m ≤ 2 ^ 28 → (runW m (bS m)).isSome

/-- The postcondition: `word_at`'s box past `MAX_CELLS`; for a stack destination `bits_base`'s box past it, else `Ok`
and the model's `Mem` after the run; for a heap destination `LogG`; the callee-saved registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ c1 m → BoxN m m' (reg m' .rax) 6) ∧
    (tgOf m ≠ 1 → c1 m < 2 ^ 28 → 2 ^ 28 < bS m + nbE m → BoxM m m m' (reg m' .rax) 6) ∧
    (tgOf m ≠ 1 → c1 m < 2 ^ 28 → bS m + nbE m ≤ 2 ^ 28 → ∀ mw, runW m (bS m) = some mw →
      reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (WinN N m) mw) ∧
    (tgOf m = 1 → c1 m < 2 ^ 28 → LogG m m (ofOf m) (nbE m) (runW m) m') ∧ Regs m m'

end

end

end X86.Pilot.AHxWe
