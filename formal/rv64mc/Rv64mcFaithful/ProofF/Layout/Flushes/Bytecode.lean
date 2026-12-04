/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode

  **`Flushes::bytecode` is total** (`BytecodeFC`, `Layout/Flushes/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode`), from the contracts of `allocate_first_fit` (`AffSpecT`),
  `E::pow` (`EPowC`), `spec_extend` (`SpecExtendFormC`), `col` (`ColC`), `Flushes::counted` (`CountedC`),
  `deallocate` (`DeallocSpecTC`) and `halt`, given the static word that bounds the concatenation's length, which
  makes its capacity overflow unreachable.

  `bytecode(f, count, opcode, operands)` builds the head `vec![constant(gpow(opcode))]`, concatenates it with
  `operands` (two `spec_extend`s), drops the head and `operands`, builds the separator constant and the columns
  `col(0, 0)` and `col(count, 1)`, calls `counted`, and drops the separator, the first column and the concatenation.

  **The proof**: the run's fixed facts (`Bytecode/Defs.lean`'s `Fx`) from the contract's precondition, then
  `Bytecode/Entry.lean`'s `entry`, `Bytecode/Head.lean`'s `alloc2`, `Bytecode/C2.lean`'s `c2a`, `c2b`, `c2c`,
  `Bytecode/D1.lean`'s `d1a`, `d1b`, `Bytecode/Calls.lean`'s `mid` (through `D2`, `Sep`) into the cut `SC` after
  `counted`, and `Bytecode/Exit.lean`'s `tail` (through `Post`, `PostCol`, `PostConcat`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Calls
import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Exit

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- **`bytecode` is total** (`BytecodeFC`), with `E::pow`'s, `spec_extend`'s, `col`'s, `counted`'s and
`deallocate`'s contracts at `needP`, `needS`, `needC`, `needK` and `needD` bytes of stack below its own 208. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needP needS needC needK needD : Nat}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hd : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data)
    (hnP : 208 + needP ≤ need) (hnS : 208 + needS ≤ need) (hnC : 208 + needC ≤ need) (hnK : 208 + needK ≤ need)
    (hnD : 208 + needD ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hS : SpecExtendFormC env p L.specExtend.idx needS) (hC : ColC env p L.col.idx needC)
    (hK : CountedC env p L.counted.idx needK) (hDe : DeallocSpecTC env p L.deallocate.idx needD)
    (hH : HaltH env p L.halt.idx) :
    BytecodeFC env p i need := by
  rintro f operands ebs obs live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, hpre, hal⟩, hw⟩ hstop hk
  obtain ⟨hpre, hheap⟩ := hpre
  have F : Fx env p i L needP needS needC needK needD top m regs live own τ f operands ebs obs :=
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, by rw [hL.d_c8_d6dfd6bc]; exact hd, hF, hP, hS, hC, hK, hDe, hH,
      by omega, by omega, by omega, by omega, by omega, hal, hw, he2, hpre, hheap⟩
  exact entry F hstop he1 hst fun _ _ _ _ _ hS1 => alloc2 F hstop hS1 fun _ _ _ _ _ hS3 =>
    c2a F hstop hS3 fun _ _ _ _ hS4 => c2b F hstop hS4 fun _ _ _ _ hE1 hR1 =>
    c2c F hstop hE1 hR1 fun _ _ _ _ hE2 hR2 => d1a F hE2 hR2 fun _ _ _ _ hDS hX h22 h25 h26 h27 =>
    d1b F hDS.q0b.2.1 hX h22 h25 h26 h27 fun _ _ _ hpc hX' h25' h26' h27' =>
    mid F hstop hDS hpc hX' h25' h26' h27' fun _ _ _ _ _ _ _ hSC => tail F hSC hk

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.total
