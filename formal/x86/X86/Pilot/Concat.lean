module

public import X86.Pilot.ConcatExit

/-!
# Pilot: `<[&[F128]] as Concat<F128>>::concat`

`concat(out, slices, n)` (`alloc::slice`): the sum of the lengths (`ConcatSum`, `ConcatSumTurn`), the capacity check
and `malloc` (`ConcatAlloc`), then each slice's `extend_from_slice` (`ConcatLoop`, `ConcatCopy`, `ConcatCopyLeaf`,
`ConcatTurn`) and `out = Vec { cap: size, ptr, len: size }` (`ConcatExit`). The contract and its precondition are in
`ConcatDefs`; the walks in `ConcatWalks`.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`concat`'s contract**, given a `malloc` that succeeds and `memcpy`'s contract. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toB hp hmal hpre) fun st ⟨b, hB⟩ => Eventually.bind (fromB hp hpre hB) fun st hL => ?_
  refine Sym.loop (fun μ st => ∃ j, j + μ = nOf m ∧ AtL k m b j st) (fun μ st ⟨j, hj, hL⟩ => ?_)
    (n := nOf m) ⟨0, by omega, hL⟩
  refine Eventually.bind (mainTurn hp hmc hpre hL) fun st hT => Eventually.mono (tTurn hp hpre hT) fun st' h => ?_
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨μ - 1, by have := hL.jl; omega, j + 1, by have := h.jl; omega, h⟩

end

end X86.Pilot.Concat
