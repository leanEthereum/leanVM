module

public import X86.Pilot.AHxWhWalks
public import X86.Pilot.AHxWit
public import X86.Pilot.AHxBhLog

/-!
# `cpu::execute::apply_hint`, arm 7 (`WitnessHeap`): the contract

`RHint::WitnessHeap { name, ptr, lo, len }` (`ptr`, `lo`, `len` the `u32`s at `h + 4`, `h + 8`, `h + 12`, `name` the
slice at `h + 24`): `heap = log_at(m, g, fp, ptr, ..)?`, then `put_witness(m, advice, name, run_at(heap, lo, len)?,
len)` as a tail call. `log_at`'s `GPow` may free and allocate blocks, so the postcondition is stated from its return
`e` (`LCall`, `ExecLogAt.PostM`): its result's tag at `R 208 + 72`, `K` at `R 208 + 76`; past `MAX_CELLS` a box
against `e`; else `put_witness`'s postcondition at its entry machine `tmK m e K`. `BP` asks `log_at`'s precondition at
every call, the `GPow`'s bytes and blocks apart from the `Mem`, the arm's window and the hint, and `put_witness`'s
`Fits` at `tmK`. The arm needs `AHxLimb.N` bytes of stack.
-/

namespace X86.Pilot.AHxWh

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.ExecPages
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem)
open X86.Pilot.AHxWit (fpOf)

@[expose] public section

/-- `ptr`, `lo`, `len`. -/
def ptW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 4) 4
def loW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 8) 4
def lnW (m : MachineData) : BitVec 64 := wordN m.dmem (reg m .rdi + BitVec.ofNat 64 12) 4

/-- `log_at`'s result `K` in memory `e`. -/
def Kof (m : MachineData) (e : DataMem) : Nat := (wordN e (R 208 m + BitVec.ofNat 64 76) 4).toNat

/-- `log_at`'s result's tag in memory `e`. -/
def tagL (m : MachineData) (e : DataMem) : BitVec 64 := wordN e (R 208 m + BitVec.ofNat 64 72) 4

/-- `put_witness`'s entry machine after `log_at` returned with memory `e`, from base `K + lo`. -/
def tmK (m : MachineData) (e : DataMem) (K : Nat) : MachineData :=
  { m with dmem := e, regs := (((((m.regs.set64 .rdi (reg m .rdx)).set64 .rsi (reg m .r8)).set64 .rdx
    (word m.dmem (reg m .rdi + BitVec.ofNat 64 24))).set64 .rcx (word m.dmem (reg m .rdi + BitVec.ofNat 64 32))).set64
    .r8 (BitVec.ofNat 64 (K + (loW m).toNat))).set64 .r9 (lnW m) }

section
variable [AllocModel]

/-- `log_at`'s call: RSP `R 224`, the result slot at `R 224 + 88`, the pages, the `GPow`, `fp`, `ptr`; memory the
entry's outside the arm's window. -/
structure LCall (m d : MachineData) : Prop where
  rsp : rspOf d = R 224 m
  rdi : reg d .rdi = R 224 m + BitVec.ofNat 64 88
  rsi : reg d .rsi = word m.dmem (reg m .rdx + BitVec.ofNat 64 8)
  rdx : reg d .rdx = word m.dmem (reg m .rdx + BitVec.ofNat 64 16)
  rcx : reg d .rcx = reg m .rcx
  r8 : reg d .r8 = BitVec.ofNat 64 (fpOf m)
  r9 : reg d .r9 = ptW m
  so : SameOutside m.dmem d.dmem (WinN N m)
  kp : Kept m.dmem d.dmem
  df : d.df = false

variable [XHostV]

/-- The arm's own precondition: see the module doc. -/
structure BP (m : MachineData) : Prop where
  hMap : Mapped m.dmem (reg m .rdi) 40
  hNw : NoWrap (reg m .rdi) 40
  fh : Apart (R 224 m) 232 (reg m .rdi) 40
  hM : Apart (reg m .rdi) 40 (reg m .rdx) 24
  hW : Apart (reg m .rdi) 40 (W N m) (stack + N + 8)
  hG : Apart (reg m .rdi) 40 base size
  mem : MemAt N m (reg m .rdx)
  lp : ∀ d, LCall m d → ExecLogAt.Pre d
  sep : ∀ q, InRange (reg m .rcx) 96 q ∨ GPowN.FrN m.dmem (reg m .rcx) q →
    ¬InRange (reg m .rdx) 144 q ∧ ¬InMem m.dmem (reg m .rdx) q ∧ ¬WinN N m q ∧ ¬InRange (reg m .rdi) 40 q
  fits : ∀ d e, LCall m d → ExecLogAt.PostM d e → tagL m e.dmem = 0 →
    Kof m e.dmem + (loW m).toNat + (lnW m).toNat ≤ 2 ^ 28 → ∃ i, PWit.Fits (tmK m e.dmem (Kof m e.dmem)) i

/-- The postcondition: `log_at`'s call `d` and return `e` with its contract, the model's `Mem` unchanged; its `Err`
box passed on; past `MAX_CELLS` a box against `e`; else `put_witness`'s postcondition at `tmK`; the callee-saved
registers and DF kept. -/
def Q (m m' : MachineData) : Prop :=
  (∃ d e : MachineData, LCall m d ∧ ExecLogAt.PostM d e ∧ memOf e.dmem (reg m .rdx) = memOf m.dmem (reg m .rdx) ∧
    (tagL m e.dmem = 1 → reg m' .rax = word e.dmem (R 208 m + BitVec.ofNat 64 80) ∧
      SameOutside e.dmem m'.dmem (WinN N m) ∧ Kept e.dmem m'.dmem) ∧
    (tagL m e.dmem = 0 →
      (2 ^ 28 < Kof m e.dmem + (loW m).toNat + (lnW m).toNat → AHxInv.BoxW (withMem m e.dmem) m' (reg m' .rax) 6) ∧
      (Kof m e.dmem + (loW m).toNat + (lnW m).toNat ≤ 2 ^ 28 → ∀ i, PWit.Found (tmK m e.dmem (Kof m e.dmem)) i →
        ∀ mw, PWit.R0 (tmK m e.dmem (Kof m e.dmem)) i = some mw → reg m' .rax = 0 ∧
          MemEff e.dmem m'.dmem (reg m .rdx) (PWit.X (tmK m e.dmem (Kof m e.dmem)) i) mw ∧
          word m'.dmem (PWit.slot (tmK m e.dmem (Kof m e.dmem)) i) =
            PWit.cnt (tmK m e.dmem (Kof m e.dmem)) i + 1#64))) ∧ Regs m m'

end

end

end X86.Pilot.AHxWh
