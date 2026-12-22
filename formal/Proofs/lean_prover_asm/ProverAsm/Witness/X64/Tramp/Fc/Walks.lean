module

public import ProverAsm.Witness.X64.Tramp.Fc.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverAsm.Witness.X64.Tramp.Fc.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0

/-!
# `from_committed`'s trampoline: the walks between its cuts

Each walk from a cut (`ProverAsm.Witness.X64.Tramp.Fc.Cuts`) to the next cuts, calls and stops,
checked by the kernel. The pieces proved by their contracts (the gather, the slice, the stream
copies, `linear`, χ and ι) have no walk. The two divisions of a round's end (`div`, which the
executor does not follow) are continued from the state `step_div` leaves (`wDiv64`, `wDiv32`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w10 := run code (jumpTable code) cuts c10.i c10.S

/-! The prologue's edges: the entry to `c10`, `c10` to the head (`head0`). -/

theorem wEntry_within : writesWithin wEntry.S0 [(0, 0, 48)] = true := by decide +kernel
theorem wEntry_edge : edgeOkF 18 σ10 entry c10 4 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel
theorem wEntry_cov : (entry.dirty ++ [(0, 0, 48)]).all (covered σ10 [] entry c10) = true := by
  decide +kernel

theorem w10_within : writesWithin w10.S1 [(4, 0, 1416)] = true := by decide +kernel
theorem w10_edge : edgeOkF 18 σH c10 head0 6 w10.S1 [(4, 0, 1416)] = true := by decide +kernel
theorem w10_cov : (c10.dirty ++ [(4, 0, 1416)]).all (covered σH [] c10 head0) = true := by
  decide +kernel
sym_walk wHead := run code (jumpTable code) cuts head.i head.S

/-! The inputs' allocation: the head's walk to the call of `calloc`. -/

theorem wHead_regs : wHead.S0.reg .rsp = some (.ptr 4 0) ∧ wHead.S0.reg .rdi = some (.lit 102400) ∧
    wHead.S0.reg .rsi = some (.lit 1) := by decide +kernel
theorem wHead_within : writesWithin wHead.S0 [(4, 0, 8)] = true := by decide +kernel
theorem wHead_call : callOk2 [] [(.rax, 32)] [] head c49 9 wHead.S0 [(4, 0, 8)] [] [] = true := by
  decide +kernel
theorem wHead_cov :
    (head.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [(.rax, 32)] []) head c49) = true := by
  decide +kernel

sym_walk w49 := run code (jumpTable code) cuts c49.i c49.S

/-! The inputs' allocation's check: the walk from `c49` to the gather (`c52`), or to
`handle_error`. -/

theorem w49_within : writesWithin w49.S1 [(4, 40, 48)] = true := by decide +kernel
theorem w49_edge : edgeOkF 18 σ52 c49 c52 9 w49.S1 [(4, 40, 48)] = true := by decide +kernel
theorem w49_cov : (c49.dirty ++ [(4, 40, 48)]).all (covered σ52 [] c49 c52) = true := by
  decide +kernel
theorem w49_rsp : w49.S0.reg .rsp = some (.ptr 4 8) := by decide +kernel

sym_walk w120 := run code (jumpTable code) cuts c120.i c120.S
sym_walk w141 := run code (jumpTable code) cuts c141.i c141.S
sym_walk w147 := run code (jumpTable code) cuts c147.i c147.S
sym_walk w653 := run code (jumpTable code) cuts c653.i c653.S
sym_walk w694 := run code (jumpTable code) cuts c694.i c694.S
sym_walk w696 := run code (jumpTable code) cuts c696.i c696.S
sym_walk w853 := run code (jumpTable code) cuts c853.i c853.S
sym_walk w879 := run code (jumpTable code) cuts c879.i c879.S
sym_walk w27 := run code (jumpTable code) cuts c27.i c27.S
sym_walk w35 := run code (jumpTable code) cuts c35.i c35.S
sym_walk w37 := run code (jumpTable code) cuts c37.i c37.S
sym_walk w39 := run code (jumpTable code) cuts c39.i c39.S
sym_walk w880 := run code (jumpTable code) cuts c880.i c880.S

/-- The state after a division of a round's end: RAX and RDX ghosts `47` and `48`. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 47))).setReg .rdx (some (.var 48))).setFlags unknownFlags

sym_walk wDiv64 := run code (jumpTable code) cuts 864 (afterDiv w853.S2)
sym_walk wDiv32 := run code (jumpTable code) cuts 871 (afterDiv w853.S1)

end

end ProverAsm.Witness.X64.Tramp.Fc
