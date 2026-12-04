/-
  Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSlice

  **`<[&[E]] as Concat<E>>::concat` meets `ConcatSliceEC`** over any program holding its template
  (`Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat`, 97 instructions), from `allocate_first_fit`'s contract
  (`AffSpecT`), `memcpy`'s (`MemcpyGH`) and `halt`'s.

  `concat(out, slices, n)` sums the slices' lengths, allocates the result's buffer of `16 S` bytes (none for `S = 0`;
  the inlined `allocate_first_fit`, halting on `Err`), stores the vector's header in its frame, copies each nonempty
  slice after the previous ones with `memcpy` (the capacity is the total, so the reserve is never taken), and moves
  the vector to `out`.

  **The proof**: the run's fixed facts (`Fx`) from the contract's precondition, then `Entry.lean`'s `entry`: the
  prologue, the sum (`loop1`), the allocation (`alloc_ok`), the copy loop (`Loop.lean`'s `loop2`, one slice by
  `Next.lean`'s `Stg.next`) and the exit (`Exit.lean`'s `exit_ok`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Runtime.ConcatSlice.Entry

namespace Rv64mc.ProofF.Runtime.ConcatSlice

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- **`concat` meets `ConcatSliceEC`**, with `memcpy`'s contract at `needC` bytes of stack below its own 96. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needC : Nat}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 96 + needC ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : MemcpyGH env p L.memcpy.idx needC) (hH : HaltH env p L.halt.idx) :
    ConcatSliceEC env p i need := by
  rintro ss live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, h, hA, -, hτ⟩, hal⟩, hw⟩ hstop hk
  obtain rfl := hpre.1
  exact entry ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hF, hC, hH, by omega, hal, hw, he2, hpre.2, h, hA, hτ⟩ hk
    hstop he1 hst

end Rv64mc.ProofF.Runtime.ConcatSlice

/-- info: 'Rv64mc.ProofF.Runtime.ConcatSlice.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.ConcatSlice.total
