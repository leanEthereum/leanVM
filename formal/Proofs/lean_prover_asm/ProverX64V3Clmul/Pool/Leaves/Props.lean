module

public import ProverX64V3Clmul.Pool.Leaves.Kit

/-!
# `build_leaves`' trampoline: what each cut carries

The facts of the cut proof (`At2`'s `P`), by cut: the ghosts' meanings and the memory.

- `Rt x d`: the runtime as at the entry, from `σ0` (`Tramp.RtNow` without blocks of the claim), the
  hole kept since the entry among it;
- `MemT x t d`: the output's bytes those of the claim's tasks before `t`;
- `TaskG`, `ChunkG`, `GrpG`, `BlockG`: the ghosts of the task, its chunk, its group, the block;
- `StAt x st d`: the model's state `st` in memory, its levels over the memory before the task
  (`LvAt`) and its three stages in the frame (`SlotsAt`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Bus.Leaves ProverAsm.Contract.Bus.Callees

@[expose] public section

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

section
variable [Kraken.Labels] (x : Ctx)

/-- The runtime as at the entry, and the hole kept since then. -/
abbrev Rt (d : MachineData) : Prop :=
  ProverAsm.Witness.X64.Tramp.RtNow x.rt x.T x.tbs x.off x.lines x.σ0 x.m0 [] d.dmem

/-- The memory before task `t`. -/
abbrev bef (t : Nat) : DataMem := before x.y x.start t x.m0.dmem

/-- **The output's bytes before task `t`.** -/
def MemT (t : Nat) (d : MachineData) : Prop := ∀ p, x.y.Out p → d.dmem.get? p = (bef x t).get? p

/-- The claim's ghosts: the captures and the tasks' `Vec`. -/
def BaseG (g : Nat → BitVec 64) : Prop :=
  g 20 = x.y.c ∧ g 21 = x.y.tv ∧ g 81 = off x.y.tv 8

/-- Task `t`'s ghosts: the task and its entry. -/
def TaskG (t : Nat) (g : Nat → BitVec 64) : Prop :=
  x.start ≤ t ∧ t < x.stop ∧ g 22 = BitVec.ofNat 64 t ∧ g 23 = off x.y.tp (24 * t)

/-- Chunk `ci` of task `t`'s ghosts: the group, the `Vec`s, the level pointers, the chunks left,
`z0`. -/
def ChunkG (t ci : Nat) (g : Nat → BitVec 64) : Prop :=
  g 24 = BitVec.ofNat 64 (task x.y t).1 ∧ g 25 = x.y.gv ∧ g 82 = off x.y.gv 8 ∧ g 26 = x.y.cv ∧
    g 83 = off x.y.cv 8 ∧ g 27 = x.y.pv ∧ g 86 = off x.y.tp (24 * t) ∧
    g 28 = BitVec.ofNat 64 (nchOf x.y t - ci) ∧ g 29 = BitVec.ofNat 64 (z0Of x.y t ci) ∧
    ci < nchOf x.y t

/-- The group's ghosts: its entry, `len`, the task's rows. -/
def GrpG (t : Nat) (g : Nat → BitVec 64) : Prop :=
  (task x.y t).1 < x.y.groups.length ∧ g 30 = off x.y.gp (24 * (task x.y t).1 + 8) ∧
    g 33 = BitVec.ofNat 64 (lenOf x.y t) ∧
    g 34 = BitVec.ofNat 64 ((task x.y t).2.2 - (task x.y t).2.1)

/-- Block `j`'s ghosts: the block, its fields' region, the blocks' end. -/
def BlockG (t j : Nat) (g : Nat → BitVec 64) : Prop :=
  j < (grpOf x.y t).length ∧ g 31 = off (x.y.bps (task x.y t).1) (88 * j) ∧
    g 85 = off (x.y.bps (task x.y t).1) (88 * j + 24) ∧
    g 32 = off (x.y.bps (task x.y t).1) (88 * (grpOf x.y t).length)

/-- The stages' addresses in the frame. -/
def stage : BitVec 64 := off x.fb 15552
def stage4 : BitVec 64 := off x.fb 3264
def stage16 : BitVec 64 := off x.fb 192

/-- **The model's state in memory**: its levels over the memory before task `t`, its stages' first
`len`, `len / 4`, `len / 16` slots in the frame. -/
def StAt (t : Nat) (st : Levels × Stages) (d : MachineData) : Prop :=
  LvAt x.y (bef x t) st.1 d.dmem ∧ SlotsAt d.dmem (stage x) (st.2.1.extract 0 (lenOf x.y t)) ∧
    SlotsAt d.dmem (stage4 x) (st.2.2.1.extract 0 (lenOf x.y t / 4)) ∧
    SlotsAt d.dmem (stage16 x) (st.2.2.2.extract 0 (lenOf x.y t / 16))

/-! ## Each cut's facts -/

/-- After the captures' address. -/
def P21 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 20 = x.y.c ∧ Rt x d ∧ MemT x x.start d ∧ d.df = false

/-- Before the task loop. -/
def P24 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ Rt x d ∧ MemT x x.start d ∧ d.df = false

/-- The task loop's head, at task `(g 22).toNat`. -/
def Ph (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x (g 22).toNat g ∧ Rt x d ∧ MemT x (g 22).toNat d ∧ d.df = false

/-- A task's end, of task `(g 22).toNat`. -/
def Pt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ x.start ≤ (g 22).toNat ∧ (g 22).toNat < x.stop ∧ Rt x d ∧
    MemT x ((g 22).toNat + 1) d ∧ d.df = false

/-- A chunk's head. -/
def Pc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ ∃ ci, TaskG x (g 22).toNat g ∧ ChunkG x (g 22).toNat ci g ∧
    (task x.y (g 22).toNat).2.1 < (task x.y (g 22).toNat).2.2 ∧
    Rt x d ∧ StAt x (g 22).toNat (stC x.y (g 22).toNat ci) d ∧ d.df = false

/-- The group's entry. -/
def Pg (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ ∃ ci, TaskG x (g 22).toNat g ∧ ChunkG x (g 22).toNat ci g ∧
    (task x.y (g 22).toNat).2.1 < (task x.y (g 22).toNat).2.2 ∧ GrpG x (g 22).toNat g ∧
    Rt x d ∧ StAt x (g 22).toNat (stC x.y (g 22).toNat ci) d ∧ d.df = false

/-- A block's facts but its state: the ghosts up to block `j`'s. -/
def BlockCtx (g : Nat → BitVec 64) (ci j : Nat) : Prop :=
  BaseG x g ∧ TaskG x (g 22).toNat g ∧ ChunkG x (g 22).toNat ci g ∧
    (task x.y (g 22).toNat).2.1 < (task x.y (g 22).toNat).2.2 ∧ GrpG x (g 22).toNat g ∧
    BlockG x (g 22).toNat j g

/-- A block's head. -/
def Pb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ ci j, BlockCtx x g ci j ∧ Rt x d ∧ StAt x (g 22).toNat (stB x.y (g 22).toNat ci j) d ∧
    d.df = false


end

/-- **The claim's end**: the `ret`, data memory kept but for the runtime's own, the frame's (below the return address)
and the outer memory's bytes the only ones changed,
the runtime as at the entry, the output its tasks'; or a stop entry. -/
def ClaimEnd [Host] (x : Ctx) (st : MachineState) : Prop :=
  (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ SavedOff x.σ0.own x.m0 st.data ∧
    SameOutside x.m0.dmem st.data.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out q ∨ Unm x.m0 q) ∧
    Rt x st.data ∧ MemT x x.stop st.data ∧ st.data.df = false) ∨ AtStop st

end

end ProverX64V3Clmul.Pool.Leaves
