module

public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of_b7fbef7d
public meta import X86.Code.F.Layout_layout_of_b7fbef7d
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the walks of `col_kappas` (block 42 to block 56)

To `col_kappa_sources` (`k306`), to `__rust_alloc` (`k318`), to the map's head (`k327`), a column's head
(`k333`, a `None` entry; `k333b`, a source known below 8), past the loop to `free` (`k352`). Region 0 is the
frame from 16 below RSP (960 bytes, to the return address's end), so frame offset `o` is region offset `o + 16`.
In the loop region 1 is the source entry (24 bytes, RCX 16 into it), region 2 the kappa entry (RAX 8 into it).
-/

namespace X86.Pilot.LayoutOfKappaWalks

open X86.Sym X86.Code.F.Layout_layout_of_b7fbef7d

@[expose] public section

/-- The cuts: past each call, the loop's head, past the bound, past the loop, `.LLayout_layout_of_b7fbef7d_6` (empty sources),
the end. -/
def kc : List Nat := [318, 327, 333, 339, 352, 353, 362]

/-- The frame. -/
def SF : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- The frame, RBX the sources' `Vec` (frame 144). -/
def SB : SState := (init [960] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 160)]).withAlign 0 4
/-- The loop: the source entry and the kappa entry. -/
def SL : SState := (((init [960, 24, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rcx) 1 16).withAlias
  (.reg .rax) 2 8

/-- The cuts of a column whose source is known below 8: past the bound in one walk. -/
def kcb : List Nat := [318, 327, 333, 352, 353, 362]
/-- The loop, the source below 8. -/
def SLb : SState := SL.withBound (.load 1 8 8) 8
/-- The registers a state leaves as they were. -/
def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The kappa: the adjustment plus `values[source]`. -/
def kv : Sym := .bin .add .W64 (.load 1 16 8) (.loadx 0 520 (.bin .mul .W64 (.load 1 8 8) (.lit 8)) 8)

end

end X86.Pilot.LayoutOfKappaWalks
