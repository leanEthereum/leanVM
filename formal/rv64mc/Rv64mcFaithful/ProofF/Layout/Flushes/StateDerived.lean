/-
  Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived

  **`Flushes::state_derived` is total** (`StateDerivedC`, `Layout/Flushes/Defs.lean`) over any program holding its
  template (`Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived`, 168 instructions), from `allocate_first_fit`'s
  contract (`AffSpecT`), `col`'s (`ColC`), `grow_one`'s for `Vec<Vec<Form>>` and `halt`'s.

  `state_derived` builds the push's elements `[constant(1), npc, nfp]` (two allocations: the `Vec<Form>`'s buffer and
  the constant's term), the pull's `[constant(1), col(0, 0), col(1, 0)]` (two allocations, two `col` calls), and
  pushes the two onto `push` and `pull` (`grow_one` where full). Every allocation failing halts within the peak.

  **The proof**: the run's fixed facts (`Ok`) at the entry, then the cuts of `StateDerived/`, from `at0` forward to
  the return (`exit138`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.StateDerived.Alloc1

namespace Rv64mc.ProofF.Layout.StateDerived

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.StateDerived (Link tmpl)

/-- **`Flushes::state_derived` is total** (`StateDerivedC`) over the image's allocator, from its callees'
contracts, for a stack `need` covering its frame and each callee's. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC needG : Nat} {L : Link}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hnC : 0x70 + needC ≤ need) (hnG : 0x70 + needG ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : ColC env p L.col.idx needC)
    (hG : GrowOneSpecT env 8 24 p L.growOne.idx needG) (hH : HaltH env p L.halt.idx) :
    StateDerivedC env p i need := by
  intro f npc nfp ebs nbs fbs live own τ Qc ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hpre', hheap⟩, hal⟩, hw⟩ := hpre
  let V : Ent := ⟨env, p, i, Qc, ret, top, rest, regs, m, live, own, τ⟩
  exact at0 (V := V) (L := L) (needC := needC) (needG := needG)
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hF, hC, hG, hH,
      (show env.stackLimit.toNat + 0x70 + needC ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0x70 + needG ≤ top.toNat by omega), hal, hw, hsp, hra, hst, hpre', hheap, hk, hstop⟩

/-- info: 'Rv64mc.ProofF.Layout.StateDerived.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total

end Rv64mc.ProofF.Layout.StateDerived
