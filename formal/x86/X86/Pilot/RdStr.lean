module

public import X86.Pilot.RdStrStore3

/-!
# Pilot: `isa::bytes::Reader::string`

`entry`: `None`'s return (the slice shorter than `n`), the empty string's (`n = 0`), or the loop's head (`H 0`). A turn
(`turn`): the head's walk (`headStep`: a byte at least `0x80`, `None` with the block freed by the tail call to
`free`; the vector full, `grow_amortized`) to the store, the store's walk (`storeStep`) to the next head or `Some`'s
return. `spec`: the turns by `Sym.loop` on the bytes left.
-/

namespace X86.Pilot.RdStr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.RdStrWalks X86.Code.F.String_078c388f

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A turn**: from the head after `i` bytes, the head after `i + 1` or the return. -/
theorem turn {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hfree : Spec (Labels.label freeL) FreePre FreePost) {m : MachineData} (hpre : Pre m) {i : Nat}
    {st : MachineState} (hH : H k m i st) : Eventually stepX (fun st' => Ret m st' ∨ H k m (i + 1) st') st :=
  Eventually.bind (headStep hp hgr hfree hpre hH) fun _ h => h.elim (fun hr => .done _ (.inl hr))
    fun hS => storeStep hp hpre hS

/-- **The contract**: placed anywhere, given `grow_amortized`'s from allocators that succeed and `free`'s,
`Reader::string` returns the `n` bytes as a `String` when the slice holds them all ASCII, else `None`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN)
    (hfree : Spec (Labels.label freeL) FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  rcases h with hr | hH
  · exact .done _ hr
  · exact Sym.loop (Q := Ret m)
      (fun n st => ∃ j, n = nOf m - j ∧ H k m j st)
      (fun _ st ⟨j, hn, hH⟩ => Eventually.mono (turn hp hgr hfree hpre hH) fun _ h => h.elim .inl
        fun hH' => .inr ⟨nOf m - (j + 1), by have := hH.lp.lt; omega, j + 1, rfl, hH'⟩)
      ⟨0, rfl, hH⟩

end

end X86.Pilot.RdStr
