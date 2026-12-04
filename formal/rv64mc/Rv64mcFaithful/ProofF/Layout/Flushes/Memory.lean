/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Memory

  **`Flushes::memory` is total** (`MemoryC`, `Layout/Flushes/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Flushes.Memory`, 129 instructions), from the contracts of `allocate_first_fit`
  (`AffSpecT`), `col` (`ColC`), `Flushes::counted` (`CountedC`), `deallocate` (`DeallocSpecTC`) and `halt`.

  `memory(f, address, count, values)` builds the constant `Form` in a one-term buffer `q` (the inlined
  `allocate_first_fit`, halting on `Err`), moves `address` into its frame, builds the column `col(count, 1)`, calls
  `counted` on the four, and drops the constant and `address`.

  **The proof**: the run's fixed facts (`Memory/Defs.lean`'s `Fx`) from the contract's precondition, then
  `Memory/Entry.lean`'s `entry` (the prologue, the allocation, the stores), `Memory/Col.lean`'s `col_call`,
  `Memory/Counted.lean`'s `counted_step`, `Memory/Drop.lean`'s `drop_q` and `inner_loop`, and `Memory/Exit.lean`'s
  `tail_buf` and `exit_ok`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Memory.Exit

namespace Rv64mc.ProofF.Layout.Flushes.Memory

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Memory (Link tmpl)

/-- **`memory` is total** (`MemoryC`), with `col`'s, `counted`'s and `deallocate`'s contracts at `needC`, `needK`
and `needD` bytes of stack below its own 144. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC needK needD : Nat}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hnC : 144 + needC ≤ need) (hnK : 144 + needK ≤ need)
    (hnD : 144 + needD ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : ColC env p L.col.idx needC)
    (hK : CountedC env p L.counted.idx needK) (hDe : DeallocSpecTC env p L.deallocate.idx needD)
    (hH : HaltH env p L.halt.idx) :
    MemoryC env p i need := by
  rintro f address values ebs abs vbs live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, hpre, hal⟩, hw⟩ hstop
    hk
  obtain ⟨hpre, hheap⟩ := hpre
  have F : Fx env p i L needC needK needD top m regs live own τ f address values ebs abs vbs :=
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hF, hC, hK, hDe, hH, by omega, by omega, by omega, hal, hw, he2, hpre,
      hheap⟩
  exact entry F hstop he1 hst fun _ _ _ _ hS1 => col_call F hstop hS1 fun _ _ _ _ _ hS2 =>
    counted_step F hstop hS2 fun _ _ _ _ hS3 => drop_q F hS3
      (fun _ _ _ hH3 => inner_loop F _ _ _ _ hH3 fun _ _ hX => tail_buf F hS3 hX fun _ _ hX' => exit_ok F hS3 hX' hk)
      fun _ _ hX => tail_buf F hS3 hX fun _ _ hX' => exit_ok F hS3 hX' hk

end Rv64mc.ProofF.Layout.Flushes.Memory

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Memory.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Memory.total
