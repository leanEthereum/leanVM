/-
  Rv64mc.Table.BoolB1d4

  `MainSpecB`'s second contracts of wave 8's track B1d, fourth batch, at the image (`liftProg Gen.fns`), each over
  every `env` with `NEXT`'s data reference (`hnext`), with its heap use (`HoldsT.within`, `...W`):

  * `countingSortUsizeE`, `countingSortUsizeEW`: `counting_sort::<usize, _>` with no abort, its sorted words below
    the members' count (`CountingSortUsizeB.SpecE`);
  * `groupByWordF`, `groupByWordFW`: `group_by_word` with no abort, the groups at most `N`, each nonempty with its
    positions fresh since the entry and apart from the groups' words (`GroupByWordB.SpecF`);
  * `blockMembersB`, `blockMembersW`: `block_members` with no abort under `Fits` of `2100 N + 25200` and a block of
    at most `2^14` words, every position below `N` and the positions fresh since the entry (`BlockMembersB.SpecB`).

  ## Main results

  * `countingSortUsizeE`, `countingSortUsizeEW`, `groupByWordF`, `groupByWordFW`, `blockMembersB`, `blockMembersW`
-/

import Rv64mc.Table.BoolB1d3
import Rv64mc.Proof.Bytecode.CountingSortUsizeE
import Rv64mc.Proof.Bytecode.GroupByWordFreshB
import Rv64mc.Proof.Bytecode.BlockMembersB

namespace Rv64mc.Table.BoolB1d4

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Bytecode

variable (env : Env)

section
variable (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
include hnext

theorem countingSortUsizeE :
    CountingSortUsizeB.SpecE env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 :=
  CountingSortUsizeB.totalE env _ _ Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.link
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.tmpl_eq
    Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (BoolB1a2.tryAllocateInW env hnext) (BoolB1a.allocW env hnext) (Table.CopyUseT.memcpy env)
    (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

theorem countingSortUsizeEW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0
      Needs.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 (CountingSortUsizeB.PreB env)
      (fun r m r' m' => CountingSortUsizeB.PostE env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountingSortUsizeB.csuBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := CountingSortUsizeB.PreB) (countingSortUsizeE env hnext)
    (fun hE => countingSortUsizeE (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => CountingSortUsizeB.preB_lower h hE

theorem groupByWordF :
    GroupByWordB.SpecF env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord :=
  GroupByWordB.totalF env _ _ Verifier.Bytecode.GroupByWord.link Verifier.Bytecode.GroupByWord.tmpl_eq
    Verifier.Bytecode.GroupByWord.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (BoolB1a.allocW env hnext) (BoolB1d3.doReserveDW env hnext)
    (BoolB1d.countingSortPairsW env hnext) (BoolB1d3.growOneU16DW env hnext) (BoolB1d3.growOneKVecU16DW env hnext)
    (Table.RuntimeT.panicNounwindFmt env) (Table.RuntimeT.handleError env)

theorem groupByWordFW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.GroupByWord Needs.Verifier.Bytecode.GroupByWord
      (GroupByWordB.PreB env)
      (fun r m r' m' => GroupByWordB.PostF env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + GroupByWordB.gbBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := GroupByWordB.PreB) (groupByWordF env hnext)
    (fun hE => groupByWordF (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => GroupByWordB.preB_lower h hE

theorem blockMembersB :
    BlockMembersB.SpecB env (liftProg fns) Idx.Verifier.Bytecode.BlockMembers Needs.Verifier.Bytecode.BlockMembers :=
  BlockMembersB.total env _ _ Verifier.Bytecode.BlockMembers.link Verifier.Bytecode.BlockMembers.tmpl_eq
    Verifier.Bytecode.BlockMembers.wf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (groupByWordFW env hnext) (BoolB1a.allocW env hnext) (BoolB1a.reserveUsizeW env hnext)
    (countingSortUsizeEW env hnext) (Table.RuntimeT.panicBoundsCheck env) (Table.RuntimeT.handleError env)

theorem blockMembersW :
    HoldsT env (liftProg fns) Idx.Verifier.Bytecode.BlockMembers Needs.Verifier.Bytecode.BlockMembers
      (BlockMembersB.PreB env)
      (fun r m r' m' => BlockMembersB.PostB env r m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BlockMembersB.bmBudget r m) Spec.Runtime.SretVecOut :=
  HoldsT.within (Pre := BlockMembersB.PreB) (blockMembersB env hnext)
    (fun hE => blockMembersB (env.lowerHeap hE) hnext) fun _ _ _ _ _ h hE => BlockMembersB.preB_lower h hE

end

end Rv64mc.Table.BoolB1d4

/-- info: 'Rv64mc.Table.BoolB1d4.countingSortUsizeE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.countingSortUsizeE

/-- info: 'Rv64mc.Table.BoolB1d4.countingSortUsizeEW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.countingSortUsizeEW

/-- info: 'Rv64mc.Table.BoolB1d4.groupByWordF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.groupByWordF

/-- info: 'Rv64mc.Table.BoolB1d4.groupByWordFW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.groupByWordFW

/-- info: 'Rv64mc.Table.BoolB1d4.blockMembersB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.blockMembersB

/-- info: 'Rv64mc.Table.BoolB1d4.blockMembersW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1d4.blockMembersW
