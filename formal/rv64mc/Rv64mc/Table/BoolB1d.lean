/-
  Rv64mc.Table.BoolB1d

  `MainSpecB`'s second contracts of wave 8's track B1d (the bytecode) at the image (`liftProg Gen.fns`), each over
  every `env` with environment facts that do not read the heap's end, with its `within` corollary (`HoldsT.within`),
  what a caller's heap accounting reads:

  * `isValidEncodingB`, `isValidEncodingW`: `is_valid_encoding_of_a_leanisa_program` with no abort under its total
    precondition; it does not allocate (budget `0`).
  * `countingSortPairsB`, `countingSortPairsW`: `counting_sort::<(u64, u16), _>` with no abort under `Fits` of
    `16 n + 2070`, the result's slot in a caller's frame; every sorted element one of the items.
  * `countingSortUsizeB`, `countingSortUsizeW`: `counting_sort::<usize, _>` with no abort under `Fits` of
    `8 keys + 8 n + 22`, every item a member's index whose key is below `keys`.
  * `eSumU16B`: `Bytecode::evaluate`'s inner `E::sum` (26) with no abort on indices below the weights' length. No
    `within` corollary: its one caller, the block value, allocates nothing after it.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.RuntimeT
import Rv64mc.Table.BoolB1a
import Rv64mc.Table.VecT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Bytecode.IsValidEncodingB
import Rv64mc.Proof.Bytecode.CountingSortPairsB
import Rv64mc.Proof.Bytecode.CountingSortUsizeB
import Rv64mc.Table.BoolB1a2
import Rv64mc.Proof.Field.ESumU16B
import Rv64mc.Gen.Link.Verifier.Field.E
import Rv64mc.Gen.Link.Verifier.Bytecode

namespace Rv64mc.Table.BoolB1d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Bytecode

variable (env : Env)

theorem isValidEncodingB :
    IsValidEncodingB.specB env (liftProg fns) Idx.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram
      Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram :=
  IsValidEncodingB.total env _ _ _ Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.tmpl_eq
    Verifier.Bytecode.IsValidEncodingOfALeanisaProgram.wf (needP := Needs.Core.Panicking.PanicBoundsCheck)
    (by decide) (Table.RuntimeT.panicBoundsCheck env)

theorem isValidEncodingW (ws : List Word) :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram
      Needs.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram (IsValidEncodingT.PreT env ws)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) :=
  HoldsT.within (Pre := fun e => IsValidEncodingT.PreT e ws) (B := fun _ _ => 0) (isValidEncodingB env ws)
    (fun hE => isValidEncodingB (env.lowerHeap hE) ws) fun _ _ _ _ _ ⟨⟨_, _, _, _, h, _⟩, _⟩ _ =>
      IsValidEncodingB.preB_lower h

theorem eSumU16B :
    Proof.Field.ESumU16B.SumSafeB env (liftProg fns) Idx.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9
      Needs.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9 :=
  Proof.Field.ESumU16B.total env _ _ _ Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9.tmpl_eq
    Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9.wf (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide))

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem countingSortPairsB :
    CountingSortPairsB.SpecB env (liftProg fns) Idx.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2
      Needs.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2 :=
  CountingSortPairsB.total env _ _ Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.link
    Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.tmpl_eq
    Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (BoolB1a.allocW env hnext) (Table.VecT.memset env) (Table.CopyUseT.memcpy env)
    (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

theorem countingSortPairsW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2
      Needs.Verifier.Bytecode.CountingSortTU64U16EGroupByWordClosure2 (CountingSortPairsB.PreB env)
      (fun r m r' m' => CountingSortPairsB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortPairsB.csBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := CountingSortPairsB.PreB) (countingSortPairsB env hnext)
    (fun hE => countingSortPairsB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => CountingSortPairsB.preB_lower h hE

theorem countingSortUsizeB :
    CountingSortUsizeB.SpecB env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 :=
  CountingSortUsizeB.total env _ _ Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.link
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.tmpl_eq
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (BoolB1a2.tryAllocateInW env hnext) (BoolB1a.allocW env hnext) (Table.CopyUseT.memcpy env)
    (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

theorem countingSortUsizeW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 (CountingSortUsizeB.PreB env)
      (fun r m r' m' => Proof.Runtime.CloneT.ClonePostT env 8 r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortUsizeB.csuBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := CountingSortUsizeB.PreB) (countingSortUsizeB env hnext)
    (fun hE => countingSortUsizeB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => CountingSortUsizeB.preB_lower h hE

end

end Rv64mc.Table.BoolB1d

/-- info: 'Rv64mc.Table.BoolB1d.isValidEncodingB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.isValidEncodingB

/-- info: 'Rv64mc.Table.BoolB1d.isValidEncodingW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.isValidEncodingW

/-- info: 'Rv64mc.Table.BoolB1d.countingSortPairsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.countingSortPairsB

/-- info: 'Rv64mc.Table.BoolB1d.countingSortPairsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.countingSortPairsW

/-- info: 'Rv64mc.Table.BoolB1d.countingSortUsizeB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.countingSortUsizeB

/-- info: 'Rv64mc.Table.BoolB1d.countingSortUsizeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.countingSortUsizeW

/-- info: 'Rv64mc.Table.BoolB1d.eSumU16B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d.eSumU16B
