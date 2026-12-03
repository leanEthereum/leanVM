/-
  Rv64mcFaithful.ProofF.Multilinear.StackOffsets

  **`verifier::multilinear::stack_offsets` meets `StackOffsetsC`** over any program holding its template, on the
  image's allocator, from `allocate_first_fit`'s, `memset`'s and `halt`'s contracts. The parts: `entry` (the prologue
  and the empty result), `entryT` (the allocation and the zeroing), `maxLoop` (the largest size), `outer` with
  `inner` (a pass per size from the largest down), `log58` (the log of the cursor) and `fin108` (the result stored).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Entry
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.EntryT
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Max
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Loops
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Log
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Fin

namespace Rv64mc.ProofF.Multilinear.StackOffsets

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (StackOffsetsC)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.GenF.Verifier.Multilinear.StackOffsets (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM : Nat}

/-- **`stack_offsets` meets `StackOffsetsC`**, with its 80 bytes of frame above `memset`'s need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hM : MemsetH env p L.memset.idx needM) (hH : HaltH env p L.halt.idx) :
    StackOffsetsC env p i (80 + needM) := by
  intro ns live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hHP⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L needM top m := ⟨hp, hL, hA, hae, hF, hM, hH, by omega, hal, hW⟩
  have hAr := Ar.of_pre hP
  have hfin := fin108 F hra hsp hP hk
  have hstop' : ∀ fr st r' m', HeapStop env.alloc τ (Contracts.stackOffsetsP (wsOf ns).length) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ := by
    simp only [wsOf, List.length_map]; exact hstop
  have h116 := fun P R M hI => log58 (P := P) F hAr hfin R M hI
  exact entry F hsp hAr hAg hτ hst (fun R hn0 h2 h8 h9 h11 h12 hsv => entryT F hsp hAr hAg hτ hst hstop'
    (fun P R M hI => maxLoop F hAr (fun R M hI => outer F hsp hAr (h116 P) _ R M hI) (ns.length - 2) R M
      ⟨1, by have := hI.2.1; simp only [wsOf, List.length_map] at this ⊢; omega, hI⟩)
    (fun P R M hI => outer F hsp hAr (h116 P) _ R M hI) R hn0 h2 h8 h9 h11 h12 hsv) hfin

end Rv64mc.ProofF.Multilinear.StackOffsets

/-- info: 'Rv64mc.ProofF.Multilinear.StackOffsets.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.StackOffsets.total
