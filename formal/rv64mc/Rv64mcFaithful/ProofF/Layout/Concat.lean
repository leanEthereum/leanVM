/-
  Rv64mcFaithful.ProofF.Layout.Concat

  **`<[&[Form]] as Concat<Form>>::concat` is total** (`ConcatFormC`, `Layout/Defs.lean`) over any program holding its
  template (`Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat`, 87 instructions), from
  `allocate_first_fit`'s contract (`AffSpecT`), `spec_extend`'s (`SpecExtendFormC`) and `halt`'s.

  `concat(out, slices)` on three slices sums their lengths, allocates the result's buffer of `24 * total` bytes (none
  for an empty result; the inlined `allocate_first_fit`, halting on `Err`), stores the vector's header in its frame,
  calls `spec_extend` once per slice (the capacity is the total, so no call grows the buffer), and moves the vector to
  `out`.

  **The proof**: the run's fixed facts (`Concat/Defs.lean`'s `Fx`) from the contract's precondition, then
  `Concat/Entry.lean`'s `entryA`: the prologue, the allocation (`AffSpecT.site`), and the three calls
  (`Concat/Call.lean`'s `call_ok`, the one `ContractTH.call` site) through `Concat/Tail.lean` to the exit
  (`Concat/Exit.lean`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Concat.Entry

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)

/-- **`concat` is total** (`ConcatFormC`), with `spec_extend`'s contract at `needS` bytes of stack below its own 96. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needS : Nat}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hd : (L.d_c8_d6dfd6bc.addr, 0x0555555555555555#64) ∈ env.data)
    (hn : 96 + needS ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hS : SpecExtendFormC env p L.specExtend.idx needS) (hH : HaltH env p L.halt.idx) :
    ConcatFormC env p i need := by
  rintro ss live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, h, hA, -, hτ⟩, hal⟩, hw⟩ hstop hk
  obtain rfl := hpre.1
  exact entryA ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, by rw [hL.d_c8_d6dfd6bc]; exact hd, hF, hS, hH,
    by omega, hal, hw, he2, hpre, h, hA, hτ⟩ hk hstop he1 hst

end Rv64mc.ProofF.Layout.Concat

/--
info: 'Rv64mc.ProofF.Layout.Concat.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Concat.total
