module

public import X86.Auto.TransportHost
public import X86.Pilot.GrowNNReserveH
public import X86.Pilot.GrowNNProgram
public import X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c
public import X86.Code.Placed

/-!
# `do_reserve_and_handle` for 16-byte elements, `stable_primitives`' copy, by transport

`Reserve_do_reserve_and_handle_8ac1bc1c` is `_75e774ef` (`stable_keccak_gkr`'s) with its symbol and its one local
label renamed, calling the same `finish_grow`. `_75e774ef`'s contract (`GrowNNReserveH.spec`) gives it with no walk
run: the renaming is decided over the two codes, and the callee's contract is the same label's.
-/

namespace X86.Auto.TransportReserve

open X86.Auto.Transport X86.Pilot X86.Pilot.GrowNNInline X86.Pilot.GrowNNReserveH

@[expose] public section

/-- `_8ac1bc1c`'s labels to `_75e774ef`'s. -/
def ρ : Ren := Ren.ofSwaps
  [(X86.Code.F.Reserve_do_reserve_and_handle_75e774ef.sym, X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.sym),
   (".LReserve_do_reserve_and_handle_75e774ef_2", ".LReserve_do_reserve_and_handle_8ac1bc1c_2")]

theorem code_ren : X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.code.map (rD ρ.f) =
    X86.Code.F.Reserve_do_reserve_and_handle_75e774ef.code := by decide +kernel

theorem fg_fixed : ρ.g X86.Code.F.Finish_grow_52237265.sym = X86.Code.F.Finish_grow_52237265.sym := by
  decide +kernel

variable [XHostV] [AllocModel]

/-- **The contract**, `GrowNNReserveH.spec`'s, of the copy, placed anywhere. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.code k)
    (hfg : Spec (Labels.label X86.Code.F.Finish_grow_52237265.sym) (FinishGrow1.Pre 16) (FinishGrow1.Post 16 8)) :
    Spec (Host.addrOf k) PreR (Post 16 8 nc) :=
  spec_transport ρ code_ren hp fun hp' =>
    @GrowNNReserveH.spec (renHostV ρ (by decide +kernel)) _ k hp' (callee_ren ρ (by rw [fg_fixed]; exact hfg))

/-- **`do_reserve_and_handle` for 16-byte elements (`stable_primitives`' copy) in the program**: the statement of
`GrowNN.reserveHandle_8`, by transport. -/
theorem reserveHandle_8 (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.offset) PreR (Post 16 8 nc) :=
  spec (X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c.placed h)
    (Spec.at_entry (X86.Code.F.Finish_grow_52237265.placed h) X86.Code.F.Finish_grow_52237265.entry_at
      (GrowNN.finishGrow3 h hlibc))

end

end X86.Auto.TransportReserve
