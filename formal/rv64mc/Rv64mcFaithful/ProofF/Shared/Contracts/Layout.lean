/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Layout

  **The frozen cross-track contract of track L** (`waves.md` 2.3): `AddScaledC`, `Form::add_scaled`, which track B's
  `verify_bus_balance` calls. Owner: wave L1 (`Layout.AddScaled.total_image`).

  `self.add_scaled(other, weight)` (`a0` the `&mut Form`, `a1` the `&Form`, `a2`, `a3` the weight's limbs) adds
  `weight · other` into `self` term by term, keeping `self`'s terms sorted by monomial: core's `partition_point`, then
  either the coefficient there updated or `(monomial.clone(), weight · c)` inserted (`grow_one` when full, `memmove`
  to shift). Its value is the Model's `addScaledRust`, which never fails; the Rust stops only on the allocator (an
  allocation failing, or `grow_one`'s capacity overflow), so the stop is `HeapStop` at the peak.

  **Heap.** `self` is owned (`own` is exactly its blocks, `FormAtH`'s list): the call may free its terms' buffer (a
  regrowth) and returns a `Form` whose blocks `bufs` are fresh or recycled (`b ∉ live ∨ b ∈ own`), the live set
  `bufs ++ live.diff own` up to order. `other`'s blocks are in use and not owned (they survive by `PostRel`). The
  peak and drift are what the call allocates at most: each regrowth along `grow_one`'s geometric chain to the
  largest length the result can have (`growsP`), and one clone per term of `other` (`monoCost`), each charged
  `alignSize`; the old buffers it frees are not credited.

  ## Main definitions

  * `HdrH`: where a header the callee reads or writes may lie
  * `growsP`, `bufCost`, `monoCost`, `addScaledP`
  * `AddScaledPre`, `AddScaledPost`, `AddScaledC`
-/

import Rv64mcFaithful.ProofF.Shared.Repr.Layout
import Rv64mc.CoreH.Contract

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared

/-- **Where `n` bytes of a header at `a` may lie**: 8-aligned, on the caller's stack (at or above `sp`) or inside a
block in use that the call does not own. -/
def HdrH (live own : List Hole) (sp : Word) (a n : Nat) : Prop :=
  a % 8 = 0 ∧ ((sp.toNat ≤ a ∧ a + n ≤ 0xc0000000) ∨ ∃ b ∈ live, b ∉ own ∧ b.addr ≤ a ∧ a + n ≤ b.stop)

/-- **The allocations of `grow_one`'s chain** for elements of `sz` bytes, from capacity `c` until it holds `n`: each
step `max (2 c) 4`, charged `alignSize`. -/
def growsP (sz c n : Nat) : Nat :=
  if n ≤ c then 0 else alignSize (sz * max (2 * c) 4) + growsP sz (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

/-- **The capacity `grow_one`'s chain reaches from `c` for `n` elements**: `c` if it holds them, else the chain's
next, `max (2 c) 4`. -/
def capTo (c n : Nat) : Nat := if n ≤ c then c else capTo (max (2 * c) 4) n
termination_by n - c
decreasing_by omega

/-- **A buffer of `n` elements of `sz` bytes**: none when `n = 0`, else `alignSize (sz n)`. -/
def bufCost (sz n : Nat) : Nat := if n = 0 then 0 else alignSize (sz * n)

/-- **The monomials `add_scaled` may clone**: one per term of `other`. -/
def monoCost (g : Form) : Nat := (g.terms.map fun t => bufCost 8 t.1.length).sum

/-- **`add_scaled`'s peak and drift**: the regrowths from capacity `cap` to `f`'s and `g`'s lengths together, and
the clones. -/
def addScaledP (f g : Form) (cap : Nat) : Nat :=
  growsP GenF.Layouts.VecUsizeE.byteSize cap (f.terms.length + g.terms.length) + monoCost g

/-- **`add_scaled`'s precondition**: `self` the `Form` `f` at `a0`, owning exactly `own`, its header where `HdrH`
says, its blocks distinct; `other` the `Form` `g` at `a1`, its header where `HdrH` says, its blocks in use, not
owned, and apart from `self`'s header. -/
def AddScaledPre (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize ∧ FormAtH m (regs .x10) f own ∧ own.Nodup ∧
    HdrH live own (regs .x2) (regs .x11).toNat GenF.Layouts.Form.byteSize ∧
    ∃ gbs, FormAtH m (regs .x11) g gbs ∧ ∀ b ∈ gbs, b ∈ live ∧ b ∉ own ∧
      ((regs .x10).toNat + GenF.Layouts.Form.byteSize ≤ b.addr ∨ b.stop ≤ (regs .x10).toNat)

/-- **`add_scaled`'s postcondition, exact**: `self` is `addScaledRust f g w` (`w` the weight, `a2`, `a3`), owning
`bufs`, fresh or recycled; the live set is `bufs` and the entry's without `own`, up to order; the capacity is
`capTo`'s from the entry's for the result's length. -/
def AddScaledPost (f g : Form) (live own : List Hole) (_τ : Nat) (regs : Reg → Word) (m : MachineState)
    (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ∃ bufs, FormAtH m' (regs .x10) (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))) bufs ∧
    live'.Perm (bufs ++ live.diff own) ∧ (∀ b ∈ bufs, b ∉ live ∨ b ∈ own) ∧
    memNat m' (regs .x10).toNat = capTo (memNat m (regs .x10).toNat)
      (Model.addScaledRust f g (Model.ofLimbsW (regs .x12, regs .x13))).terms.length

/-- **The frozen contract of `Form::add_scaled`** (track L, wave L1), function `i` of `p` with `need` bytes of
stack: for every `f`, `g`, the total contract with `AddScaledPre`, `AddScaledPost`, `self`'s header (`a0`, 24
bytes) as `Out`, and peak and drift `addScaledP f g cap`, `cap` `self`'s capacity at entry. Owner's theorem:
`Layout.AddScaled.total_image : AddScaledC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Form.AddScaled need`
for `need ≥ GenF.Needs.Verifier.Layout.Form.AddScaled`. -/
def AddScaledC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f g : Form, ContractTH env p i need (AddScaledPre f g) (AddScaledPost f g)
    (fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Form.byteSize)
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))
    (fun regs m => addScaledP f g (memNat m (regs .x10).toNat))

end Rv64mc.ProofF.Shared.Contracts
