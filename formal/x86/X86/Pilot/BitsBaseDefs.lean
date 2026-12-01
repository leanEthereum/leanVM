module

public import X86.Pilot.BitsBaseWalks
public import X86.Pilot.BitsBaseLogM2

/-!
# `cpu::execute::bits_base`: the contract

`bits_base(m, g, fp, dest, len, what) -> Res<u32>`: for `BitsDest::Stack(base)`, `run_at(fp, base, len)`; for
`BitsDest::Heap(ptr)`, `run_at(log_at(m, g, fp, ptr, what)?, 0, len)`; `run_at(b, o, n)` is `Ok(b + o)` when
`b + o + n ≤ MAX_CELLS`, else `Err(fault(Fault::OutOfMemory))`. RDI the result's slot (`sret`, 16 bytes: the `u32`
tag, the value at 4 or the box at 8), the memory split in RSI and RDX, the `GPow` in RCX, `fp` in R8D, `dest`'s tag in
R9D (1 for `Heap`), its offset, `len` and `what` on the stack. `log_at` is called with its frame 112 below the return
address, its result slot at 80 below it, `what` pushed again (`AtLog`). The window `W 648` holds the callees' stacks,
the frame, the return address and the stack arguments.
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

/-- The result's slot. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
/-- `dest` is `BitsDest::Heap`. -/
def heap (m : MachineData) : Prop := (reg m .r9).toNat % 2 ^ 32 = 1
/-- `fp`. -/
def fpOf (m : MachineData) : Nat := (reg m .r8).toNat % 2 ^ 32
/-- `dest`'s offset, the first stack argument. -/
def offW (m : MachineData) : BitVec 64 := wordN m.dmem (rspOf m + BitVec.ofNat 64 8) 4
def offOf (m : MachineData) : Nat := (offW m).toNat
/-- `len`, the second stack argument. -/
def lenW (m : MachineData) : BitVec 64 := wordN m.dmem (rspOf m + BitVec.ofNat 64 16) 4
def lenOf (m : MachineData) : Nat := (lenW m).toNat

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(88, reg m .rbx), (96, reg m .r14), (104, reg m .rbp), (112, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The window below the return address. -/
def Wb (m : MachineData) (q : BitVec 64) : Prop := InRange (W 648 m) (stack + 648) q

/-- What the steps outside the callees change: the window below the return address, the result, the registry, bytes
that were not data memory. -/
def Y (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  Wb m q ∨ InRange (outOf m) 16 q ∨ InRange base size q ∨ d.get? q = none

/-- `log_at`'s call `d`: RDI its result slot 80 below the return address, RSI, RDX, RCX and R8 the entry's, R9 the
offset, RSP 112 below the return address, `what` at 8 and 16 above it; memory the entry's outside the 112 bytes below
the return address. -/
structure AtLog (m d : MachineData) : Prop where
  rdi : reg d .rdi = R 80 m
  rsi : reg d .rsi = reg m .rsi
  rdx : reg d .rdx = reg m .rdx
  rcx : reg d .rcx = reg m .rcx
  r8 : reg d .r8 = reg m .r8
  r9 : reg d .r9 = offW m
  rsp : rspOf d = R 112 m
  w8 : word d.dmem (R 112 m + BitVec.ofNat 64 8) = word m.dmem (rspOf m + BitVec.ofNat 64 24)
  w16 : word d.dmem (R 112 m + BitVec.ofNat 64 16) = word m.dmem (rspOf m + BitVec.ofNat 64 32)
  so : SameOutside m.dmem d.dmem (InRange (R 112 m) 112)
  kp : Kept m.dmem d.dmem
  df : d.df = m.df

section
variable [XHostV]

/-- What `log_at`'s call needs: its precondition; the `GPow`'s blocks (`log_below` may free them) apart from the
window and the result, its 96 bytes apart from the window. -/
def LogPre (m d : MachineData) : Prop :=
  ExecLogAt.Pre d ∧ Away d.dmem (reg d .rcx) (W 648 m) (stack + 688) ∧
    Apart (reg d .rcx) 96 (W 648 m) (stack + 688) ∧ Away d.dmem (reg d .rcx) (outOf m) 16

/-- The precondition: the window data memory, not wrapping, apart from the registry, RSP `8 mod 16`, DF clear; the
result data memory, not wrapping, apart from the registry and the window; for `Heap`, what `log_at`'s call needs at
any machine `AtLog` describes. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 648 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W 648 m) (stack + 688)
  wNw : NoWrap (W 648 m) (stack + 688)
  wG : Apart (W 648 m) (stack + 688) base size
  df : m.df = false
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  oG : Apart (outOf m) 16 base size
  oW : Apart (outOf m) 16 (W 648 m) (stack + 688)
  lp : heap m → ∀ d, AtLog m d → LogPre m d

end

/-- `Ok(v)` from `d`: the tag 0, `v` at 4, changes in the window below the return address and the result's first 8
bytes. -/
def OkOut (m : MachineData) (d e : DataMem) (v : Nat) : Prop :=
  wordN e (outOf m) 4 = 0 ∧ wordN e (outOf m + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 v ∧
    SameOutside d e (fun q => Wb m q ∨ InRange (outOf m) 8 q) ∧ Kept d e

/-- `Err` from `d` and a box holding `Fault::OutOfMemory` (tag 6): changes in `Y` only. -/
def OomOut (m : MachineData) (d e : DataMem) : Prop :=
  wordN e (outOf m) 4 = 1 ∧ BoxD d e (word e (outOf m + BitVec.ofNat 64 8)) 6 ∧ SameOutside d e (Y m d) ∧
    Kept d e ∧ ∀ q, (d.get? q).isSome → live e q = live d q

/-- `log_at`'s `Err` passed on from `d`: the tag 1, the box from `log_at`'s result, changes in the window below the
return address and the result. -/
def ErrOut (m : MachineData) (d e : DataMem) : Prop :=
  wordN e (outOf m) 4 = 1 ∧ word e (outOf m + BitVec.ofNat 64 8) = word d (R 80 m + BitVec.ofNat 64 8) ∧
    SameOutside d e (fun q => Wb m q ∨ InRange (outOf m) 16 q) ∧ Kept d e

/-- After `log_at` returns with memory `d`: for `Ok(k)` (its tag 0, `k` at 4), `run_at(k, 0, len)`; for `Err`, the
box passed on. -/
def HFin (m : MachineData) (d e : DataMem) : Prop :=
  (wordN d (R 80 m) 4 = 0 →
    ((wordN d (R 80 m + BitVec.ofNat 64 4) 4).toNat + lenOf m ≤ 2 ^ 28 →
      OkOut m d e (wordN d (R 80 m + BitVec.ofNat 64 4) 4).toNat) ∧
    (2 ^ 28 < (wordN d (R 80 m + BitVec.ofNat 64 4) 4).toNat + lenOf m → OomOut m d e)) ∧
  (wordN d (R 80 m) 4 = 1 → ErrOut m d e)

/-- The postcondition: for `Stack`, `run_at(fp, offset, len)`; for `Heap`, `log_at`'s call `d` and return `d'` with
its contract (its result slot still data memory, `PostM`), then `HFin`; the callee-saved registers and DF kept. -/
def Post [XHostV] (m m' : MachineData) : Prop :=
  (¬heap m → fpOf m + offOf m + lenOf m ≤ 2 ^ 28 → OkOut m m.dmem m'.dmem (fpOf m + offOf m)) ∧
  (¬heap m → 2 ^ 28 < fpOf m + offOf m + lenOf m → OomOut m m.dmem m'.dmem) ∧
  (heap m → ∃ d d' : MachineData, AtLog m d ∧ ExecLogAt.PostM d d' ∧ HFin m d'.dmem m'.dmem) ∧
  (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

end

end

end X86.Pilot.BitsBase
