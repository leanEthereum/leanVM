/-
  Rv64mc.Table.BoolB0

  `MainSpecB`'s second contracts of wave 8's track B0 at the image (`liftProg Gen.fns`), each over every `env` with
  environment facts that do not read the heap's end, so that `HoldsT.within` applies at the lower heap ends:

  * `allocB`: `alloc` under `Fits` (`AllocB.AllocSpecB`), from `NEXT`'s data reference alone; `AllocSpecT` also
    takes `heapEnd = 0x78000000`.
  * `foldRowB`: `fold_row` with no abort on a row of `2^rounds` values (`FoldRowB.specB`), and `foldRowW` the same
    with `NEXT` kept (`HoldsT.within`, budget `0`), what a caller's heap accounting reads.
  * `boxNewUninitB`: `Box::<T>::new_uninit` (80 bytes) under `Fits` of `87` bytes; `boxNewUninitW` with `NEXT` at
    most `87` bytes higher; `boxNewUninitBudget` with no precondition, aborting only on a heap that cannot hold `87`
    bytes (`BudgetStop`, from `Table.AllocT.boxNewUninit` too, which takes `heapEnd = 0x78000000`).

  * `memcpyW`: `memcpy` keeps `NEXT` (`HoldsT.within` on its total contract, which has no stop, the destination
    `Placed`): the shape a caller's `hcp` takes (`NovelBasisB.total`).

  ## Main results

  * `allocB`, `foldRowB`, `foldRowW`, `boxNewUninitB`, `boxNewUninitW`, `boxNewUninitBudget`, `memcpyW`
-/

import Rv64mc.Table.FieldT
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.AllocT
import Rv64mc.Table.CopyUseT
import Rv64mc.Proof.Runtime.BoxNewUninitB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Whir.FoldRowB
import Rv64mc.Gen.Link.Verifier.Whir

namespace Rv64mc.Table.BoolB0

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Runtime Rv64mc.Proof.Whir

variable (env : Env)

theorem allocB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    AllocB.AllocSpecB env (liftProg fns) Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc
      Needs.VerifierRv64.Bump.AsGlobalAlloc.Alloc :=
  AllocB.total _ Idx.VerifierRv64.Bump.AsGlobalAlloc.Alloc VerifierRv64.Bump.AsGlobalAlloc.Alloc.link
    VerifierRv64.Bump.AsGlobalAlloc.Alloc.tmpl_eq VerifierRv64.Bump.AsGlobalAlloc.Alloc.wf hnext (RuntimeT.halt env)

theorem foldRowB (hd : FieldT.ClmulTable env) :
    FoldRowB.specB env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow :=
  FoldRowB.total env _ _ _ Verifier.Whir.FoldRow.tmpl_eq Verifier.Whir.FoldRow.wf (by decide) (by decide) (by decide)
    (by decide) (FieldT.eMul env hd) (RuntimeT.panicBoundsCheck env) (FieldT.baseMul env hd)
    (RuntimeT.assertFailedUsizeUsize env)

theorem foldRowW (hd : FieldT.ClmulTable env) :
    HoldsT env (liftProg fns) Idx.Verifier.Whir.FoldRow Needs.Verifier.Whir.FoldRow (FoldRowB.PreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Whir.FoldRow.Out :=
  HoldsT.within (Pre := FoldRowB.PreB) (foldRowB env hd) (fun hE => foldRowB (env.lowerHeap hE) hd)
    fun _ _ _ _ _ h hE => FoldRowB.preB_lower h (by omega)

theorem boxNewUninitB (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    BoxNewUninitB.BoxNewUninitSpecB env (liftProg fns) Idx.Alloc.Boxed.BoxNewUninit Needs.Alloc.Boxed.BoxNewUninit :=
  BoxNewUninitB.total env _ _ Alloc.Boxed.BoxNewUninit.link Alloc.Boxed.BoxNewUninit.tmpl_eq
    Alloc.Boxed.BoxNewUninit.wf (by decide) (allocB env hnext) (RuntimeT.panicNounwindFmt env)

theorem boxNewUninitW (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr) :
    HoldsT env (liftProg fns) Idx.Alloc.Boxed.BoxNewUninit Needs.Alloc.Boxed.BoxNewUninit
      (Fits env BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87) :=
  HoldsT.within (Pre := fun e => Fits e BoxNewUninitB.boxBudget) (B := BoxNewUninitB.boxBudget)
    (boxNewUninitB env hnext) (fun hE => boxNewUninitB (env.lowerHeap hE) hnext)
    fun _ _ _ _ _ ⟨⟨_, _, _, _, hf, _⟩, _⟩ hE => by
      unfold Fits at hf ⊢
      rw [Env.lowerHeap_heapEnd (by omega)]
      exact Nat.le_of_eq hE

theorem boxNewUninitBudget (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64) :
    HoldsT env (liftProg fns) Idx.Alloc.Boxed.BoxNewUninit Needs.Alloc.Boxed.BoxNewUninit (fun _ _ => True)
      (fun _ m r' m' => (r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80)
      (Stop := BudgetStop env BoxNewUninitB.boxBudget) :=
  BoxNewUninitB.budgetT (Table.AllocT.boxNewUninit env hnext hend) (boxNewUninitB env hnext)

theorem memcpyW :
    HoldsT env (liftProg fns) Idx.Memcpy Needs.Memcpy
      (fun regs m => Spec.Runtime.CopyPreT false env regs m ∧
        ((regs .x12).toNat = 0 ∨ WinB.Placed env m (regs .x10) (regs .x12).toNat))
      (fun regs m r' m' => Spec.Runtime.CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Spec.Runtime.CopyOut :=
  HoldsT.within (B := fun _ _ => 0)
    (Pre := fun e regs m => Spec.Runtime.CopyPreT false e regs m ∧
      ((regs .x12).toNat = 0 ∨ WinB.Placed e m (regs .x10) (regs .x12).toNat))
    ((Table.CopyUseT.memcpy env).contract.mono (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hp, _⟩, h5⟩, hw⟩ =>
      ⟨⟨h1, h2, h3, h4, hp, h5⟩, hw⟩) (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h)
    (fun hE => ((Table.CopyUseT.memcpy (env.lowerHeap hE)).contract.mono
      (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hp, _⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, hp, h5⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h))
    fun _ _ _ _ _ ⟨⟨_, _, _, hn, ⟨hc, hpl⟩, _⟩, _⟩ hE =>
      ⟨WinB.CopyPreT.lower hc hpl hn (by omega), hpl⟩

end Rv64mc.Table.BoolB0

/-- info: 'Rv64mc.Table.BoolB0.allocB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.allocB

/-- info: 'Rv64mc.Table.BoolB0.foldRowB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.foldRowB

/-- info: 'Rv64mc.Table.BoolB0.foldRowW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.foldRowW

/-- info: 'Rv64mc.Table.BoolB0.boxNewUninitW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.boxNewUninitW

/-- info: 'Rv64mc.Table.BoolB0.boxNewUninitBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.boxNewUninitBudget

/-- info: 'Rv64mc.Table.BoolB0.boxNewUninitB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.boxNewUninitB

/-- info: 'Rv64mc.Table.BoolB0.memcpyW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB0.memcpyW
