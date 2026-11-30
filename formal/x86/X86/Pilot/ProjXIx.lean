module

public import X86.Pilot.ProjXC

/-!
# `Terms::project`'s task semantics from `New_call_35` (`X`)

`X`: the task's stack (`New_call_35`'s `stack + 8192`); its inputs, the far objects' bytes of the canonical task entry
`mC m`; its requirement, `BP`'s facts on `mC m` that the closure does not give (`BR`: the nonempty far objects not
wrapping, apart from the registry and pairwise, and the Rust's invariants), `s` 1 or 2, `n_blocks` below `2 ^ 57`,
`q`'s bound; task `t`'s word `i`, `V35` at `mC m`.
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

variable [AllocModel] [XHost]

/-- **What the task needs of `Terms` and `Sequences`** at an entry `c`: `BP`'s facts on the nonempty far objects and
its invariants. -/
structure BR (c : MachineData) : Prop where
  nw : ∀ o, Ob.ok c o → far o = true → 0 < (oAt c o).2 → NoWrap (oAt c o).1 (oAt c o).2
  rg : ∀ o, Ob.ok c o → far o = true → 0 < (oAt c o).2 → Apart (oAt c o).1 (oAt c o).2 base size
  ap : ∀ o o', Ob.ok c o → Ob.ok c o' → far o = true → far o' = true → 0 < (oAt c o).2 → 0 < (oAt c o').2 →
    o ≠ o' → Apart (oAt c o).1 (oAt c o).2 (oAt c o').1 (oAt c o').2
  tag : sqT c = 0 ∨ sqT c = 1 ∨ sqT c = 2
  xr : (sqT c = 1 → sqA c 24 = 0 → sqA c 8 ≠ 0) ∧ (sqT c = 2 → ew c (fdP c) 16 = 0 → ew c (fdP c) 32 ≠ 0)
  nt16 : 16 * (clN c + 128 * rgN c) ≤ 9223372036854775800
  rg63 : rgN c ≤ 2941126287262364
  pcl : ∀ p < paN c, ∀ i < pcN c p, pcl c p i < clN c
  gam : ∀ cl < clN c, cE c cl ≤ gamN c cl
  tb8 : ∀ b < rgN c, tbN c b = 8
  eh : ∀ b < rgN c, (nbW c).toNat ≤ ehN c b
  fst : ∀ b < rgN c, fst c b ≤ clN c + 128 * rgN c
  xcLo : 16 ≤ XmulXAt.T.toNat
  ftAl : FieldMul.tableAddr.toNat % 16 = 0
  gs0 : word c.dmem AccReduce.T = BitVec.ofNat 64 VecLanes.G0
  gs1 : word c.dmem (AccReduce.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1
  k4 : bytesOf c.dmem (Labels.label k4L).toBitVec 16 = k4B
  k5 : bytesOf c.dmem (Labels.label k5L).toBitVec 16 = k5B
  k6 : bytesOf c.dmem (Labels.label k6L).toBitVec 8 = k6B
  k7 : bytesOf c.dmem (Labels.label k7L).toBitVec 8 = k7B

/-- The task's inputs: the far objects' bytes. -/
def roF (m : MachineData) (a : BitVec 64) : Prop :=
  ∃ o, Ob.ok (mC m) o ∧ far o = true ∧ InRange (oAt (mC m) o).1 (oAt (mC m) o).2 a

/-- The task's requirement. -/
def reqF (m : MachineData) : Prop :=
  BR (mC m) ∧ (reg m .rcx = 1 ∨ reg m .rcx = 2) ∧ Proj.nB m < 2 ^ 57 ∧
    16 * (paN (mC m) * Proj.nB m) ≤ 9223372036854775800

/-- **`Terms::project`'s task semantics**: `New_call_35`'s at the canonical entry. -/
def X : Proj.PIx where
  S := stack + 8192
  ro := roF
  req := reqF
  val := fun m t i => V35 (mC m) t i

end

end X86.Pilot.ProjX
