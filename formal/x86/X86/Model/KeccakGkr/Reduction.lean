module

public import X86.Pilot.WitPHeadModel

/-!
# `prove`'s Keccak callee: `keccak_output_claim`, then `Witness::prove`

`Callees.keccak w cl` (`Prove2Model`) is, in `cpu::prove` (`crates/stable_prover/lean_vm_core/src/cpu/mod.rs`),
`w.keccak_reduction.prove(&mut ps, &w.q[offset..][..1 << n_vars], &keccak_output_claim(&table_claims, &taus))`:
`Witness::prove` (`WitPModel.proveM`) with its head fixed by its callees' contracts (`WitPHead.headC`: the first
claim, the word weights, the output words, the tables) on

* the reduction's witness and shape (`wk`, `sh`: `w.keccak_reduction`),
* the committed block (`cm`: `q_keccak`'s words of `w.q`),
* the output claim's instance point (`inst`: `claims.chi[..taus[OP_KECCAK]]`; `Witness::prove` reads no lane).

The layer (`layer::prove_layer`) and the openings (`open_outputs`, `open_inputs`) stay parameters, fixed by their
own contracts. `KecIs C K`: `C.keccak` is this program.
-/

namespace X86.Model.KeccakGkr.Reduction

open X86.Model
open X86.Pilot.StackOpenModel (Mv)
open X86.Pilot.WitPModel (Shape proveM)
open X86.Pilot.Prove2Model (Openings)

@[expose] public section

/-- **The Keccak callee's parts** (see the module docstring). -/
structure KecDeps (C : X86.Pilot.Prove2Model.Callees) where
  /-- `keccak_gkr::Witness`'s blocks and `written`. -/
  Wk : Type
  wk : C.Wt → Wk
  /-- `w.keccak_reduction.shape`. -/
  sh : C.Wt → Shape
  /-- `&w.q[offset..][..1 << n_vars]`, `q_keccak`'s placement. -/
  cm : C.Wt → List (BitVec 64)
  /-- `keccak_output_claim(..).instance`. -/
  inst : C.Cl → List V
  /-- `layer::prove_layer`. -/
  layer : Wk → Shape → Nat → X86.Pilot.WitPHead.Claim → X86.Pilot.WitPHead.Tables →
    Mv (X86.Pilot.WitPHead.Claim × X86.Pilot.WitPHead.Tables)
  /-- `open::open_outputs`. -/
  oo : List V → List V → List V → Mv (List V)
  /-- `open::open_inputs`. -/
  oi : Shape → List (BitVec 64) → X86.Pilot.WitPHead.Claim → Mv (List V)

variable {C : X86.Pilot.Prove2Model.Callees}

/-- `Witness::prove`'s callees. -/
def KecDeps.callees (K : KecDeps C) : X86.Pilot.WitPModel.Callees := X86.Pilot.WitPHead.headC K.Wk K.layer K.oo K.oi

/-- **The Keccak callee**: `Witness::prove` on the witness's reduction and block, at the output claim's instance. -/
def KecDeps.prove (K : KecDeps C) (w : C.Wt) (cl : C.Cl) : Mv Openings :=
  proveM K.callees (K.wk w) (K.sh w) (K.cm w) (K.inst cl)

/-- `C.keccak` is the Keccak callee of `K`. -/
def KecIs (C : X86.Pilot.Prove2Model.Callees) (K : KecDeps C) : Prop := ∀ w cl, C.keccak w cl = K.prove w cl

end

end X86.Model.KeccakGkr.Reduction
