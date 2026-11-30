module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Copy
public import X86.Sym.Div
public import X86.Pilot.BtcKit
public import X86.Code.F.Map_err_1de1bc5b
public meta import X86.Code.F.Map_err_1de1bc5b
public meta import X86.Sym
public meta import X86.Sym.Div
public meta import X86.Pilot.BtcKit

/-!
# The walks of `Result::map_err` (a prover's error into `AggregateError::ProvingFailed`)

Region 0 is the frame: 120 bytes up to the return address's end (the pushed RBX at 104, the error copied to 8..96,
the call slot at 0); region 1 the source `Result` (RSI), region 2 the destination (RDI) at the entry. `wE`: the entry
to the `BTC` (an error) or the return (a copy of `Ok`); `wB`: past the `BTC`, to directive 34 (the name's buffer to
free), 37 (the fault's test), 68 (the error written) or a call to `free`; `w34`, `w37`: from 34 and 37, region 1 the
destination's first 16 bytes; `w68`: the return.
-/

namespace X86.Pilot.MapErrWalks

open X86 X86.Sym X86.Pilot.BtcKit X86.Code.F.Map_err_1de1bc5b

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def SE : SState := init [120, 120, 120] [(.rsp, .ptr 0 112), (.rsi, .ptr 1 0), (.rdi, .ptr 2 0)]
def S37 : SState := init [120, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

sym_walk wE := run code jumps [24] 0 SE
sym_walk wB := run code jumps [34, 37, 68] 25 ((btcState .rdx 63 (leafState (run code jumps [24] 0 SE) 0 SE)).getD SE)
sym_walk w34 := run code jumps [] 34 S37
sym_walk w37 := run code jumps [68] 37 S37
sym_walk w68 := run code jumps [] 68 S37

theorem lE0 : leafState (run code jumps [24] 0 SE) 0 SE = wE.S0 := by rw [wE]; rfl

theorem wE_bt : (btcState .rdx 63 wE.S0).isSome = true := by decide +kernel

/-- What a point of `wB` keeps: the destination in RBX, the pushed RBX, the callee-saved registers, the error's bytes
copied to 8..96, the writes within the frame's copy, the push and the call slot. -/
def bOk (S : SState) (sp : Int) : Bool :=
  S.reg .rbx == some (.ptr 2 0) && S.reg .rsp == some (.ptr 0 sp) && keeps S [.rbp, .r12, .r13, .r14, .r15] &&
    loadSym S.mem 0 104 8 == .reg .rbx && copyOk S.mem 0 8 1 8 88 && writesWithin S [(0, 0, 96), (0, 104, 112)] &&
    S.regions == [120, 120, 120]

theorem wE_ok : (keeps wE.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wE.S1.reg .rsp == some (.ptr 0 120) &&
    copyOk wE.S1.mem 2 0 1 0 120 && writesWithin wE.S1 [(0, 104, 112), (2, 0, 120)] &&
    wE.S1.regions == [120, 120, 120]) = true := by
  decide +kernel

theorem wB_ok : (bOk wB.S0 8 && bOk wB.S1 0 && wB.S1.reg .rdi == some (.load 1 24 8) &&
    loadSym wB.S1.mem 0 0 8 == .retAddr && bOk wB.S2 8 && bOk wB.S3 8) = true := by
  decide +kernel

/-- A point of `w37`: the destination in RBX, the callee-saved registers, RSP, nothing written. -/
def cOk (S : SState) : Bool :=
  S.reg .rbx == some (.ptr 1 0) && S.reg .rsp == some (.ptr 0 8) && keeps S [.rbp, .r12, .r13, .r14, .r15] &&
    S.mem == [] && S.regions == [120, 16]

/-- A call of `w37`: as `cOk`, RSP at the call slot, the return address its only write. -/
def kOk (S : SState) : Bool :=
  S.reg .rbx == some (.ptr 1 0) && S.reg .rsp == some (.ptr 0 0) && keeps S [.rbp, .r12, .r13, .r14, .r15] &&
    loadSym S.mem 0 0 8 == .retAddr && writesWithin S [(0, 0, 8)] && S.regions == [120, 16]

theorem w34_ok : (kOk w34.S0 && w34.S0.reg .rdi == some (.load 0 16 8)) = true := by
  decide +kernel

theorem w37_ok : (cOk w37.S0 && cOk w37.S1 && kOk w37.S2 && w37.S2.reg .rdi == some (.load 0 56 8) &&
    cOk w37.S3 && kOk w37.S4 && w37.S4.reg .rdi == some (.load 0 48 8)) = true := by
  decide +kernel

theorem w68_ok : (popsOk w68.S0 0 [(.rbx, 104)] && w68.S0.reg .rsp == some (.ptr 0 120) &&
    loadSym w68.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w68.S0.mem 1 8 8 == .lit 3 &&
    writesWithin w68.S0 [(1, 0, 16)] && w68.S0.regions == [120, 16]) = true := by
  decide +kernel

end

end X86.Pilot.MapErrWalks
