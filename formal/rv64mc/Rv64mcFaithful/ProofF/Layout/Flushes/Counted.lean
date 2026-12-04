/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted

  **`Flushes::counted` is total** (`CountedC`, `Layout/Flushes/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Flushes.Counted`, 183 instructions), from `concat`'s contract (`ConcatFormC`),
  `deallocate`'s (`DeallocSpecTC`), `col`'s (`ColC`) and `grow_one`'s for `Vec<Vec<Form>>`.

  `counted` concatenates `prefix ++ [counter] ++ suffix` into a new `Vec<Form>` (a clone of each `Form`), drops
  `counter`, concatenates `prefix ++ [col(count, 0)] ++ suffix` likewise and drops the column, then pushes the two
  onto `push` and `pull` (`grow_one` where full).

  **The proof**: the run's fixed facts (`Ok`) at the entry, then the cuts of `Counted/`, from `at0` forward to the
  return (`at149`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Front

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.StateDerived (Ent)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

/-- **`Flushes::counted` is total** (`CountedC`) over the image's allocator, from its callees' contracts, for a
stack `need` covering its frame and each callee's. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needK needD needC needG : Nat} {L : Link}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hnK : 0xd0 + needK ≤ need) (hnD : 0xd0 + needD ≤ need)
    (hnC : 0xd0 + needC ≤ need) (hnG : 0xd0 + needG ≤ need) (hK : ConcatFormC env p L.concat.idx needK)
    (hDe : DeallocSpecTC env p L.deallocate.idx needD) (hC : ColC env p L.col.idx needC)
    (hG : GrowOneSpecT env 8 24 p L.growOne.idx needG) :
    CountedC env p i need := by
  intro f pre counter suffix ebs pbs cbs sbs live own τ Qc ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hpre', hheap⟩, hal⟩, hw⟩ := hpre
  let V : Ent := ⟨env, p, i, Qc, ret, top, rest, regs, m, live, own, τ⟩
  exact at0 (V := V) (L := L) (nK := needK) (nD := needD) (nC := needC) (nG := needG)
    (A := ⟨f, pre, counter, suffix, ebs, pbs, cbs, sbs⟩)
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hK, hDe, hC, hG,
      (show env.stackLimit.toNat + 0xd0 + needK ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xd0 + needD ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xd0 + needC ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xd0 + needG ≤ top.toNat by omega), hal, hw, hsp, hra, hst, hpre', hheap, hk,
      hstop⟩

/-- info: 'Rv64mc.ProofF.Layout.Counted.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total

end Rv64mc.ProofF.Layout.Counted
