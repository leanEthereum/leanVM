module

public import X86.Cfg.EndStatement
public import X86.Cfg.TsoState

/-!
# The pool's vocabulary

The definitions of `dispatch`'s contracts over task families (`DispatchKit`, `DispatchAlloc`), of tilings and of
confined contracts, gathered in one file. No end statement names them (the multithreaded one, `X86.EndMT`, is about
the concurrent machine), so they are not trusted: a wrong one makes a program theorem unusable, not a statement
false. Definitions only; their lemmas stay where they were (`X86.Cfg.SpecW`,
`X86.Cfg.SpecWX`, `X86.Cfg.ConcPool`, `X86.Pilot.DispatchKit`, `X86.Pilot.DispatchAlloc`), which import this file.
Names and namespaces are the ones those files used.

* **Confined contracts** (`SpecW`, `SpecWX`): `Spec` with every step of the run, the callees' and external calls'
  included, writing only in a set fixed at the entry (`wstep`, `wstepX`), and for `SpecWX` in the allocator's
  registry (`Alloc.Reg`) and bytes that were not data memory before the step. A `wstep` also names stores
  (`Conc.storesOf`) only in its set: the TSO discipline counts a store of a byte's own value as a write.
* **Tilings** (`Conc.Tiling`): nonempty ranges within `0..n`, each index in exactly one.
* **A dispatch's tasks** (`DispatchKit`): the family a caller describes at `dispatch`'s entry (`Family`: the task's
  stack, the inputs, a range's outputs, its result), a range's entry (`TaskIn`), writes (`TaskW`) and return
  (`TaskOut`), the join over a tiling (`Joined`), `dispatch`'s entry (`Pre`) and return (`Post`).
* **Tasks that allocate** (`DispatchAlloc`): the same over the allocator's registry: `TaskInA`, `TaskWA`, `TaskOutA`,
  the join with each range's new bytes (`TileRun`, `AJoined`), `APre`, `APost`.
-/

namespace X86

@[expose] public section

/-! ## Tilings -/

/-- Nonempty ranges within `0..n`, each index in exactly one. -/
def Conc.Tiling (n : Nat) (ts : List (Nat × Nat)) : Prop :=
  (∀ t ∈ ts, t.1 < t.2 ∧ t.2 ≤ n) ∧ ∀ i, i < n → ts.countP (fun t ↦ decide (t.1 ≤ i ∧ i < t.2)) = 1

/-! ## Contracts that confine every step's writes -/

/-- The bytes the instruction at `s` names as stored to (`storesAt` of a thread at `s`). -/
def Conc.storesOf [Host] (s : MachineState) (p : BitVec 64) : Prop := match Conc.instrAt s.pc with
  | some (i, n) => ∃ r ∈ Conc.instrStores i s.data.regs s.data.df ⟨s.pc, s.pc + Int64.ofNat n⟩, InRange r.1 r.2 p
  | none => False

section

variable [XHostV]

/-- Kraken's step, its writes in `W`: its instruction names stores only in `W`, and every outcome agrees with the
state before it outside `W`. -/
def wstep (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (∀ p, Conc.storesOf s p → W p) ∧ step1 Host.exe s fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ P s'

/-- **A contract that confines every step's writes**: as `Spec`, every step of the run writing only in `W m`. -/
def SpecW (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstep (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

/-- **The machine's step, its writes confined**: each outcome agrees with the state before it outside `W`, the
oracle's region `R`, and the bytes that were not data memory before the step. -/
def wstepX (R W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  stepX s fun s' ↦ SameOutside s.data.dmem s'.data.dmem (fun p ↦ W p ∨ R p ∨ s.data.dmem.get? p = none) ∧ P s'

/-- **A contract with external functions that confines every step's writes**: `SpecW` over `wstepX R (W m)`. -/
def SpecWX (R : BitVec 64 → Prop) (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstepX R (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

namespace Alloc

variable [AllocModel]

/-- The oracle's region: the allocator's ghost registry. -/
def Reg : BitVec 64 → Prop := InRange AllocModel.base AllocModel.size

end Alloc

end

end

end X86

namespace X86.Pilot.DispatchKit

open X86
open X86.End (stackWin)

@[expose] public section

/-! ## A dispatch's tasks -/

/-- **A dispatch's tasks**, described at `dispatch`'s entry `m` (footprints read there, where the closure at RDX
locates them). -/
structure Family where
  /-- The bytes of stack a task uses below its entry RSP. -/
  S : Nat
  /-- The inputs every range reads and none writes. -/
  ro : MachineData → BitVec 64 → Prop
  /-- Range `s..e`'s outputs. -/
  out : MachineData → Nat → Nat → BitVec 64 → Prop
  /-- Range `s..e`'s result, from the task's entry to its return. -/
  post : MachineData → Nat → Nat → MachineData → MachineData → Prop

/-- `n_tasks` (RDI) at `dispatch`'s entry. -/
def nOf (m : MachineData) : Nat := (reg m .rdi).toNat
/-- The task's function `call` (RSI) at `dispatch`'s entry. -/
def callOf (m : MachineData) : Int64 := Int64.ofBitVec (reg m .rsi)
/-- The task's data `data` (RDX) at `dispatch`'s entry. -/
def dataOf (m : MachineData) : BitVec 64 := reg m .rdx

/-- **The task over `s..e`, entered from the dispatch entry `m`** on some thread's stack: the data and the range,
`S` bytes of stack apart from the footprint, ABI-aligned, DF clear, the footprint's bytes as at the entry. -/
structure TaskIn (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) : Prop where
  data : reg m1 .rdi = dataOf m
  start : reg m1 .rsi = BitVec.ofNat 64 s
  stop : reg m1 .rdx = BitVec.ofNat 64 e
  stack : StackOk m1 F.S
  align : (rspOf m1).toNat % 16 = 8
  df : m1.df = false
  shared : ∀ p, F.ro m p ∨ F.out m s e p → m1.dmem.get? p = m.dmem.get? p
  apart : ∀ p, InRange (stackWin F.S m1) (F.S + 8) p → ¬ (F.ro m p ∨ F.out m s e p)

/-- What the task writes over `s..e` entered at `m1`: its outputs and its stack below the return address. -/
def TaskW (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) (p : BitVec 64) : Prop :=
  F.out m s e p ∨ InRange (stackWin F.S m1) F.S p

/-- **The task's return over `s..e`**: its result, only `TaskW` written, `Saved`. -/
def TaskOut (F : Family) (m : MachineData) (s e : Nat) (m1 m1' : MachineData) : Prop :=
  F.post m s e m1 m1' ∧ SameOutside m1.dmem m1'.dmem (TaskW F m s e m1) ∧ Saved m1 m1'

/-- `dispatch`'s stack window: `D` bytes of its own frames and the task's `S` below them. -/
def Win (D : Nat) (F : Family) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (stackWin (D + F.S) m) (D + F.S) p

/-- **The join of the ranges' runs**: for some tiling of `0..n_tasks`, each range has a run from an entry to a return
whose outputs `m'` holds. -/
def Joined (F : Family) (m m' : MachineData) : Prop :=
  ∃ ts, X86.Conc.Tiling (nOf m) ts ∧ ∀ t ∈ ts, ∃ m1 m1', TaskIn F m t.1 t.2 m1 ∧
    TaskOut F m t.1 t.2 m1 m1' ∧ ∀ p, F.out m t.1 t.2 p → m'.dmem.get? p = m1'.dmem.get? p

/-- **At `dispatch`'s return**: the join, nothing written but the outputs and the window, `Saved`. -/
def Post (D : Nat) (F : Family) (m m' : MachineData) : Prop :=
  Joined F m m' ∧ SameOutside m.dmem m'.dmem (fun p ↦ F.out m 0 (nOf m) p ∨ Win D F m p) ∧ Saved m m'

section

variable [XHostV]

/-- **The task's contract on every range.** -/
def Tasks (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → Spec (callOf m) (TaskIn F m s e) (TaskOut F m s e)

/-- **At `dispatch`'s entry**: `D + S` bytes of stack, ABI-aligned, DF clear, the window apart from the footprint;
outputs within the whole range's, apart from the inputs and pairwise; the task's contract on every range. -/
structure Pre (D : Nat) (F : Family) (m : MachineData) : Prop where
  stack : StackOk m (D + F.S)
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  apart : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p)
  sub : ∀ s e p, s < e → e ≤ nOf m → F.out m s e p → F.out m 0 (nOf m) p ∧ ¬ F.ro m p
  disj : ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ nOf m → F.out m s1 e1 p → ¬ F.out m s2 e2 p
  tasks : Tasks F m

end

end

end X86.Pilot.DispatchKit

namespace X86.Pilot.DispatchAlloc

open X86 X86.AllocModel X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

variable [AllocModel]

/-! ## A range's task, when tasks allocate -/

/-- The bytes a run from `m1` to `m1'` made data memory, outside the registry: its blocks. -/
def NewIn (m1 m1' : MachineData) (p : BitVec 64) : Prop :=
  m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome ∧ ¬ InRange base size p

/-- **The registry's per-run effect**: every entry at an address that was data memory at the entry kept. -/
def RegKept (m1 m1' : MachineData) : Prop :=
  ∀ q, (m1.dmem.get? q).isSome → live m1'.dmem q = live m1.dmem q

/-- **The task over `s..e`, entered from the dispatch entry `m`**: `TaskIn`, the stack apart from the registry, and the
registry's entries at the footprint's addresses as at the dispatch entry. -/
structure TaskInA (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) : Prop where
  toIn : TaskIn F m s e m1
  regApart : Apart (stackWin F.S m1) (F.S + 8) base size
  reg : ∀ q, F.ro m q ∨ F.out m s e q → live m1.dmem q = live m.dmem q

/-- What the task writes: its outputs, its stack with the return address, the registry, bytes that were not data
memory at its entry. -/
def TaskWA (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) (p : BitVec 64) : Prop :=
  F.out m s e p ∨ InRange (stackWin F.S m1) (F.S + 8) p ∨ InRange base size p ∨ m1.dmem.get? p = none

/-- **The task's return over `s..e`**: its result, only `TaskWA` written, the registry's effect `RegKept`, `Saved`. -/
def TaskOutA (F : Family) (m : MachineData) (s e : Nat) (m1 m1' : MachineData) : Prop :=
  F.post m s e m1 m1' ∧ SameOutside m1.dmem m1'.dmem (TaskWA F m s e m1) ∧ RegKept m1 m1' ∧ Saved m1 m1'

/-! ## The join, when tasks allocate -/

/-- **Range `t`'s run `r` in the join `m'`**: entered and returned; `m'` holds its outputs, its new bytes and their
registry entries; its new bytes were not data memory at the dispatch entry `m`. -/
structure TileRun (F : Family) (m m' : MachineData) (t : Nat × Nat) (r : MachineData × MachineData) : Prop where
  entry : TaskInA F m t.1 t.2 r.1
  ret : TaskOutA F m t.1 t.2 r.1 r.2
  out : ∀ p, F.out m t.1 t.2 p → m'.dmem.get? p = r.2.dmem.get? p
  new : ∀ p, NewIn r.1 r.2 p → m'.dmem.get? p = r.2.dmem.get? p
  fresh : ∀ p, NewIn r.1 r.2 p → m.dmem.get? p = none
  reg : ∀ q, NewIn r.1 r.2 q → live m'.dmem q = live r.2.dmem q

/-- **The join of the ranges' runs**: for some tiling and a run per range, each run in the join, and distinct ranges'
new bytes apart. -/
def AJoined (F : Family) (m m' : MachineData) : Prop :=
  ∃ ts, ∃ r : Nat × Nat → MachineData × MachineData, X86.Conc.Tiling (nOf m) ts ∧
    (∀ t ∈ ts, TileRun F m m' t (r t)) ∧
    ∀ t ∈ ts, ∀ t' ∈ ts, t ≠ t' → ∀ p, NewIn (r t).1 (r t).2 p → ¬ NewIn (r t').1 (r t').2 p

/-- What `dispatch` may change: the outputs, its window, the registry, bytes that were not data memory. -/
def AX (D : Nat) (F : Family) (m : MachineData) (p : BitVec 64) : Prop :=
  F.out m 0 (nOf m) p ∨ Win D F m p ∨ InRange base size p ∨ m.dmem.get? p = none

/-- **At `dispatch`'s return**: the join, nothing written outside `AX`, the dispatcher's entries kept, `Saved`. -/
def APost (D : Nat) (F : Family) (m m' : MachineData) : Prop :=
  AJoined F m m' ∧ SameOutside m.dmem m'.dmem (AX D F m) ∧ RegKept m m' ∧ Saved m m'

section

variable [XHostV]

/-- **The task's contract on every range.** -/
def TasksA (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → Spec (callOf m) (TaskInA F m s e) (TaskOutA F m s e)

/-- **At `dispatch`'s entry**: `Pre`'s fields, the window and the footprint apart from the registry, `TasksA`. -/
structure APre (D : Nat) (F : Family) (m : MachineData) : Prop where
  stack : StackOk m (D + F.S)
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  apart : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p)
  sub : ∀ s e p, s < e → e ≤ nOf m → F.out m s e p → F.out m 0 (nOf m) p ∧ ¬ F.ro m p
  disj : ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ nOf m → F.out m s1 e1 p → ¬ F.out m s2 e2 p
  winReg : Apart (stackWin (D + F.S) m) (D + F.S + 8) base size
  footReg : ∀ p, InRange base size p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p)
  tasks : TasksA F m

end

end

end X86.Pilot.DispatchAlloc
