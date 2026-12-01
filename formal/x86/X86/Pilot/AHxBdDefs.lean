module

public import X86.Pilot.AHxBdWalks
public import X86.Pilot.AHxLimbDefs
public import X86.Pilot.BitsBaseDefs

/-!
# `cpu::execute::apply_hint`, arm 9 (`BitDecompose`): the contract

`RHint::BitDecompose { value, bits, nbits }` (the `u32`s at `h + 4`, `h + 8` for `nbits`, `bits: BitsDest` at
`h + 12` (its tag, 1 for `Heap`) and `h + 16` (its offset)): `assert!(nbits <= 128)`, `v = word_at(m, fp, value)?`,
`base = bits_base(m, g, fp, bits, nbits, ..)?`, then `put_bits(m, base, nbits, v)` as a tail call. `word_at`'s cell
and word are arm 14's (`AHxInv.c1`, `AHxInv.vE`). For `BitsDest::Stack(off)` the base is `fp + off`, a box holding
`Fault::OutOfMemory` when `fp + off + nbits` passes `MAX_CELLS`. For `BitsDest::Heap(off)` the base is `log_at`'s result
`K` (`log_below` on the cell at `fp + off`), whose `GPow` may free and allocate blocks, so the postcondition is stated
from `log_at`'s return (`LogQ`): its call (`BB`, `AtLog`) and contract, the `Mem`'s model unchanged, then `HQ`. `BP`
asks `log_at`'s precondition at every call `bits_base` may make, the `GPow`'s bytes and blocks apart from the `Mem` and
the arm's window, and the run defined from every base (`HeapP`). The arm needs `N = cStk + 200` bytes of stack
(`AHxLimb.N`: `put_bits` runs at the entry's RSP with `cStk + 56`, `bits_base` 40 below the arm's RSP).
-/

namespace X86.Pilot.AHxBd

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Pilot.AHxInv X86.Pilot.PushKit X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N BoxN)

@[expose] public section

/-- `nbits`. -/
def nbW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def nbOf (m : MachineData) : Nat := (nbW m).toNat
/-- `bits`' tag, 1 for `BitsDest::Heap`. -/
def tagW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4
/-- `bits`' offset. -/
def offW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 16) 4
def offOf (m : MachineData) : Nat := (offW m).toNat
/-- The stack destination's base, `fp + off`. -/
def bS (m : MachineData) : Nat := fpOf m + offOf m

section
variable [XHostV]

/-- The `j`th `put` from base `b`: cell `b + j` as a `u32`, bit `j` of the word `lo + 2^64 hi`. -/
def fBv (lo hi : BitVec 64) (b j : Nat) : Nat × W2 := ((b + j) % 2 ^ 32, (BitVec.ofNat 64 (PBits.bitOf lo hi j), 0#64))

/-- The `j`th `put` of the cell's word. -/
def fB (m : MachineData) (b j : Nat) : Nat × W2 := fBv (vE m).1 (vE m).2 b j

/-- The model's run on the stack destination. -/
def R0 (m : MachineData) : Option MemW := putsF (fB m (bS m)) (memOf m.dmem (MOf m)) (nbOf m)

variable [AllocModel]

/-- `bits_base`'s call `b` for a heap destination, from a machine `a` with the arm's RSP: RSP 32 into `R 240`, the
result slot at 104, the pages, the `GPow`, `fp`, the heap tag, the offset; memory `a`'s outside the arm's window. -/
structure BB (m a b : MachineData) : Prop where
  rsp : rspOf b = R 240 m
  rdi : reg b .rdi = R 240 m + BitVec.ofNat 64 104
  rsi : reg b .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8)
  rdx : reg b .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16)
  rcx : reg b .rcx = reg m .rcx
  r8 : reg b .r8 = BitVec.ofNat 64 (fpOf m)
  heap : BitsBase.heap b
  off : BitsBase.offOf b = offOf m
  so : SameOutside a.dmem b.dmem (WinN N m)
  kp : Kept a.dmem b.dmem
  df : b.df = false

/-- What a heap destination needs: `log_at`'s call precondition at every call `bits_base` may make; the `GPow`'s 96
bytes and the blocks `note` may free (`GPowN.FrN`) apart from the `Mem`'s header and blocks and the arm's window; the
run defined from every base below `MAX_CELLS`. -/
structure HeapP (m : MachineData) : Prop where
  lp : ∀ b, BB m m b → ∀ d, BitsBase.AtLog b d → BitsBase.LogPre b d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q ∧ ¬WinN N m q
  fit : ∀ K, K + nbOf m ≤ 2 ^ 28 → (putsF (fB m K) (memOf m.dmem (MOf m)) (nbOf m)).isSome

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 20
  hNw : NoWrap (reg m .rdi) 20
  fh : Apart (R 240 m) 248 (reg m .rdi) 20
  hM : Apart (reg m .rdi) 20 (MOf m) 144
  nb : nbOf m ≤ 128
  heap : (tagW m).toNat = 1 → c1 m < 2 ^ 28 → HeapP m
  mem : MemAt N m (MOf m)
  lab32 : MemCell.lab.toNat + 24 ≤ 2 ^ 32
  cell : c1 m < 2 ^ 28 → CellE m
  fit : (tagW m).toNat ≠ 1 → c1 m < 2 ^ 28 → bS m + nbOf m ≤ 2 ^ 28 → (R0 m).isSome

/-- A box at `b` with tag `t` the arm's callees made after `a`: fresh, in the registry; every byte outside the arm's
window, the registry and bytes that were not data memory as at `a`, and the registry entries of data memory. -/
def BoxM (m a d : MachineData) (b : BitVec 64) (t : Nat) : Prop :=
  ExecDlogAt.BoxD a.dmem d.dmem b t ∧
    SameOutside a.dmem d.dmem (fun q => WinN N m q ∨ InRange base size q ∨ a.dmem.get? q = none) ∧
    ∀ q, (a.dmem.get? q).isSome → live d.dmem q = live a.dmem q

/-- After `log_at` returned with memory `e` (its result at `R 320`), `bits_base` and `put_bits`: `log_at`'s `Err` box
passed on; `Ok(K)` past `MAX_CELLS` a box; else `Ok` and the run of `put_bits` from `K` on the model's `Mem`. -/
def HQ (m : MachineData) (lo hi : BitVec 64) (nb : Nat) (e : DataMem) (m' : MachineData) : Prop :=
  (wordN e (R 320 m) 4 = 1 → reg m' .rax = word e (R 320 m + BitVec.ofNat 64 8) ∧
    SameOutside e m'.dmem (WinN N m) ∧ Kept e m'.dmem) ∧
  (wordN e (R 320 m) 4 = 0 →
    (2 ^ 28 < (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb → BoxM m { m with dmem := e } m' (reg m' .rax) 6) ∧
    ((wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat + nb ≤ 2 ^ 28 → ∀ mw,
      putsF (fBv lo hi (wordN e (R 320 m + BitVec.ofNat 64 4) 4).toNat) (memOf m.dmem (MOf m)) nb = some mw →
      reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw))

/-- A heap destination's postcondition, from `a`: `bits_base`'s call `b`, `log_at`'s call `d` and return `e` with its
contract, the `Mem`'s model at `e` that of `a`, then `HQ`. -/
def LogQ (m a : MachineData) (lo hi : BitVec 64) (nb : Nat) (m' : MachineData) : Prop :=
  ∃ b d e : MachineData, BB m a b ∧ BitsBase.AtLog b d ∧ ExecLogAt.Post d e ∧
    memOf e.dmem (MOf m) = memOf a.dmem (MOf m) ∧ HQ m lo hi nb e.dmem m'

/-- The postcondition: `word_at`'s box past `MAX_CELLS`; for a stack destination `bits_base`'s box past it, else `Ok`
and the model's `Mem` after the run (`R0`); for a heap destination `LogQ`; the callee-saved registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ c1 m → BoxN m m' (reg m' .rax) 6) ∧
    ((tagW m).toNat ≠ 1 → c1 m < 2 ^ 28 → 2 ^ 28 < bS m + nbOf m → BoxM m m m' (reg m' .rax) 6) ∧
    ((tagW m).toNat ≠ 1 → c1 m < 2 ^ 28 → bS m + nbOf m ≤ 2 ^ 28 → ∀ mw, R0 m = some mw →
      reg m' .rax = 0 ∧ MemEff m.dmem m'.dmem (MOf m) (WinN N m) mw) ∧
    ((tagW m).toNat = 1 → c1 m < 2 ^ 28 → LogQ m m (vE m).1 (vE m).2 (nbOf m) m') ∧ Regs m m'

/-- The arm's return with its postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop := s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data

end

end

end X86.Pilot.AHxBd
