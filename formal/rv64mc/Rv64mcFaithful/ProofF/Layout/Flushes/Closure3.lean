/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3

  **`flushes_keccak`'s closure 3 is total** (`Closure3C`, `Layout/Flushes/Defs.lean`) over any program holding its
  template (`Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3`, 322 instructions), from `col`'s contract
  (`ColC`), `prod`'s (`ProdC`), `add_scaled`'s (`AddScaledC`), `deallocate`'s (`DeallocSpecTC`),
  `allocate_first_fit`'s (`AffSpecT`) and `halt`'s.

  The closure computes `layout_limb(lane(e), lane(o), flag, missing)`: where the two lanes are equal, `col(a, 0)` (a
  tail call) or `constant(ZERO)`; else the sum of `col(a, 0)`, `prod(flag, a, 0)` and `prod(flag, b, 0)` over the
  lanes present.

  **The proof**: the run's fixed facts (`Ok`) at the entry, then the cuts of `Closure3/`, from `at0` forward.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Front

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.StateDerived (Ent)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

/-- **`flushes_keccak`'s closure 3 is total** (`Closure3C`) over the image's allocator, from its callees' contracts,
for a stack `need` covering its frame and each callee's. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC needP needS needD : Nat} {L : Link}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hD1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64)
    (hnC : 0xb0 + needC ≤ need) (hnP : 0xb0 + needP ≤ need) (hnS : 0xb0 + needS ≤ need)
    (hnD : 0xb0 + needD ≤ need) (hC : ColC env p L.col.idx needC) (hP : ProdC env p L.prod.idx needP)
    (hS : AddScaledC env p L.addScaled.idx needS) (hDe : DeallocSpecTC env p L.deallocate.idx needD)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) :
    Closure3C env p i need := by
  intro lanes flag missing e o live own τ Qc ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hpre', hheap⟩, hal⟩, hw⟩ := hpre
  let V : Ent := ⟨env, p, i, Qc, ret, top, rest, regs, m, live, own, τ⟩
  exact at0 (V := V) (L := L) (nC := needC) (nP := needP) (nS := needS) (nD := needD)
    (A := ⟨lanes, flag, missing, e, o⟩)
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hL.d_ALLOCATOR_1.trans hD1, hC, hP, hS, hDe, hF, hH,
      (show env.stackLimit.toNat + 0xb0 + needC ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xb0 + needP ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xb0 + needS ≤ top.toNat by omega),
      (show env.stackLimit.toNat + 0xb0 + needD ≤ top.toNat by omega), hal, hw, hsp, hra, hst, hpre', hheap, hk,
      hstop⟩

/-- info: 'Rv64mc.ProofF.Layout.Closure3.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms total

end Rv64mc.ProofF.Layout.Closure3
