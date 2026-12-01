module

public import X86.Pilot.AHxAlWalks
public import X86.Pilot.AHxCa
public import X86.Pilot.ExecGrowDefs

/-!
# `cpu::execute::alloc`: the contract

`alloc(m, g, next_free, fp, ptr, size)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): `cell = fp + ptr`
(a box past `MAX_CELLS`), `base = *next_free`, `nf = base + size` (a box past `MAX_CELLS`), `*next_free = nf`,
`g.grow_to(nf)` (`GPow::extend(nf)` when the powers stop at or below `nf`), `g.note(base)`, `m.ensure(nf - 1)` when
`base < nf` (`Mem::grow` when `nf - 1` is not below `used`), then `m.put(cell, (g^base, 0))` as a tail call. The
model: `mA` (the `Mem` after `ensure`), `pv` (`g^base` from the entry's powers).

`Pre`: the `Mem` (`MemAt N`, its window the stack below the return address), the `GPow` (`GPowOk`, apart from the
window, its headers and the blocks its calls may free apart from the `Mem`, the coarse map's length below `2^35`, the
index's below `2^37`), the `u32` at `next_free` data memory apart from all of these, `put` defined. `Post`: the two
boxes; else the calls in order, each over its call machine with its contract (`XC`, `NC`, `GC`), the `Mem`'s model
`mA` and `next_free = nf` at the last one's memory, and `put`'s success from there.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

/-- The `Mem`, the `GPow`, `next_free`. -/
def MOf (m : MachineData) : BitVec 64 := reg m .rdi
def gOf (m : MachineData) : BitVec 64 := reg m .rsi
def pOf (m : MachineData) : BitVec 64 := reg m .rdx
/-- The `u32` arguments `fp`, `ptr`, `size`. -/
def fpA (m : MachineData) : Nat := (reg m .rcx).toNat % 2 ^ 32
def ptA (m : MachineData) : Nat := (reg m .r8).toNat % 2 ^ 32
def szA (m : MachineData) : Nat := (reg m .r9).toNat % 2 ^ 32
/-- The cell `fp + ptr`, the base `*next_free`, the new `next_free`. -/
def clA (m : MachineData) : Nat := fpA m + ptA m
def bA (m : MachineData) : Nat := (wordN m.dmem (pOf m) 4).toNat
def nfA (m : MachineData) : Nat := bA m + szA m

/-- `g^base` from the entry's powers, the word written. -/
def pv (m : MachineData) : BitVec 64 := GPowX.powM (GPowX.pw m.dmem (gOf m)) (lenW m.dmem (gOf m)) (bA m)
def xv (m : MachineData) : W2 := (pv m, 0#64)

/-- The `Mem` after `ensure(nf - 1)` when `base < nf`. -/
def mA (m : MachineData) : MemW :=
  if bA m < nfA m then (memOf m.dmem (MOf m)).ensure (nfA m - 1) else memOf m.dmem (MOf m)

section
variable [AllocModel]

/-- The precondition: see the module doc. -/
structure Pre (m : MachineData) : Prop where
  mem : MemAt N m (MOf m)
  gp : GPowX.GPowOk m.dmem (gOf m)
  aw : GPowX.Away m.dmem (gOf m) (W N m) (stack + N + 8)
  cl : GPowX.mL m.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 35
  il : GPowX.mL m.dmem (gOf m + BitVec.ofNat 64 24) < 2 ^ 37
  sep : ∀ q, InRange (gOf m) 88 q ∨ GPowN.FrN m.dmem (gOf m) q →
    ¬InRange (MOf m) 144 q ∧ ¬InMem m.dmem (MOf m) q
  pM : Mapped m.dmem (pOf m) 4
  pN : NoWrap (pOf m) 4
  pW : Apart (pOf m) 4 (W N m) (stack + N + 8)
  pG : Apart (pOf m) 4 base size
  pH : Apart (pOf m) 4 (MOf m) 144
  pS : Apart (pOf m) 4 (gOf m) 88
  pX : ∀ i < 4, ¬InMem m.dmem (MOf m) (pOf m + BitVec.ofNat 64 i) ∧
    ¬GPowN.FrN m.dmem (gOf m) (pOf m + BitVec.ofNat 64 i)
  fit : clA m < 2 ^ 28 → nfA m ≤ 2 ^ 28 → putE (mA m) (clA m) (xv m) ≠ none

/-- A call from `alloc`'s frame (RSP `R 112 m`) with memory `e` changed since in the window only. -/
structure CallAt (m : MachineData) (e : DataMem) (d : MachineData) : Prop where
  rsp : rspOf d = R 112 m
  so : SameOutside e d.dmem (WinN N m)
  kp : Kept e d.dmem
  df : d.df = false

/-- `grow_to(nf)`: the memory at `extend`'s call, or with no call at `note`'s, `next_free = nf` written; `extend`'s call
and return when the powers stop at or below `nf`. -/
structure XC (m d e : MachineData) : Prop where
  so : SameOutside m.dmem d.dmem fun q => WinN N m q ∨ InRange (pOf m) 4 q
  kp : Kept m.dmem d.dmem
  nf : wordN d.dmem (pOf m) 4 = BitVec.ofNat 64 (nfA m)
  call : lenW m.dmem (gOf m) ≤ nfA m → rspOf d = R 112 m ∧ reg d .rdi = gOf m ∧
    reg d .rsi = BitVec.ofNat 64 (nfA m) ∧ d.df = false ∧ GPowX.Post d e
  none : nfA m < lenW m.dmem (gOf m) → e = d

/-- `note(base)`: its call from the memory `e` and its return. -/
def NC (m e d e' : MachineData) : Prop :=
  CallAt m e.dmem d ∧ reg d .rdi = gOf m ∧ reg d .rsi = BitVec.ofNat 64 (bA m) ∧ GPowN.Post d e'

/-- `ensure(nf - 1)`: `grow`'s call from the memory `e` and its return when `base < nf` and `used ≤ nf - 1`; else
nothing. -/
structure GC (m e d e' : MachineData) : Prop where
  call : bA m < nfA m → usedAt e.dmem (MOf m) ≤ nfA m - 1 → CallAt m e.dmem d ∧ reg d .rdi = MOf m ∧
    reg d .rsi = BitVec.ofNat 64 (nfA m - 1) ∧ ExecGrow.Post d e'
  none : ¬(bA m < nfA m ∧ usedAt e.dmem (MOf m) ≤ nfA m - 1) → e' = e

/-- From the calls' last memory `e`: `put`'s success. -/
def PutOk (m : MachineData) (e : DataMem) (m' : MachineData) : Prop :=
  ∀ mw, (mA m).put (clA m) (xv m) = .ok mw → reg m' .rax = 0 ∧ MemEff e m'.dmem (MOf m) (WinN N m) mw

/-- The calls in order and `put`'s success. -/
def OkA (m m' : MachineData) : Prop :=
  ∃ d1 e1 d2 e2 d3 e3 : MachineData, XC m d1 e1 ∧ NC m e1 d2 e2 ∧ GC m e2 d3 e3 ∧
    memOf e3.dmem (MOf m) = mA m ∧ wordN e3.dmem (pOf m) 4 = BitVec.ofNat 64 (nfA m) ∧ PutOk m e3.dmem m'

/-- The postcondition: see the module doc. -/
def Post (m m' : MachineData) : Prop :=
  (2 ^ 28 ≤ clA m → BoxM m m m' (reg m' .rax) 6) ∧
    (clA m < 2 ^ 28 → 2 ^ 28 < nfA m → BoxM m m m' (reg m' .rax) 6) ∧
    (clA m < 2 ^ 28 → nfA m ≤ 2 ^ 28 → OkA m m') ∧ Regs m m'

/-- The caller's words in the frame `R 112 m`: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m .rbx), (80, reg m .r12), (88, reg m .r13), (96, reg m .r14), (104, reg m .r15),
    (112, word m.dmem (rspOf m))]

section
variable [XHostV]

/-- The return with the postcondition. -/
def Ret (m : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Post m s.data

end

end

end

end X86.Pilot.AHxAl
