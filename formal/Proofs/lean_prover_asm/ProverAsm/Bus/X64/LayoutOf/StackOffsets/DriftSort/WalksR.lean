module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure05

/-!
# `drift::sort`'s walks: the entry and the runs' creation

From each cut to the next: the entry through `c0` to `c1`, which stops at a division (32 or 64
bits). The 32-bit one is never taken (its dividend is at least `2^62`); after the 64-bit one (`wD64`,
from the state `step_div` leaves) to the loop's head `hd`; its paths to the push, for an empty slice,
are refuted by `0 < len`. From `hd` the run's creation: eager `quicksort`, an unsorted run, or
`find_existing_run` (`f`, its scans and the reverse) to the run's depth (`dp`). Every edge check is its
own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wC0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk wC1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk wD64 := run code (jumpTable code) cuts 21 (afterDiv 21 22 wC1.S0)

sym_walk wHd := run code (jumpTable code) cuts hd.i hd.S

sym_walk wQ1r := run code (jumpTable code) cuts q1r.i q1r.S

sym_walk wF := run code (jumpTable code) cuts f.i f.S

sym_walk wF1 := run code (jumpTable code) cuts f1.i f1.S

sym_walk wA0 := run code (jumpTable code) cuts a0.i a0.S

sym_walk wA1 := run code (jumpTable code) cuts a1.i a1.S

sym_walk wDs0 := run code (jumpTable code) cuts d0.i d0.S

sym_walk wDs1 := run code (jumpTable code) cuts d1.i d1.S

sym_walk wRn := run code (jumpTable code) cuts rn.i rn.S

sym_walk wSw := run code (jumpTable code) cuts sw.i sw.S

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

sym_walk wDp := run code (jumpTable code) cuts dp.i dp.S

/-! ## The division -/

/-- The 64-bit division: `divq %rsi`. -/
theorem code20 : code[20]? = some (divDir .W64 .rsi) := by decide +kernel

/-- At either division (the walk's two leaves, one state): RAX `2^62 - 1 + len`, RDX zero, RSI
`len`. -/
theorem wC1_div : wC1.S0.reg .rax = some (add64 (.var 4) (.lit 4611686018427387903)) ∧
    wC1.S0.reg .rdx = some (.lit 0) ∧ wC1.S0.reg .rsi = some (.var 4) := by
  decide +kernel

/-- `c1` does not mention the division's ghosts. -/
theorem c1_free : stFree (some 21) c1.S = true ∧ stFree (some 22) c1.S = true := by decide +kernel

/-! ## The edges' checks -/

theorem okEC0 : edgeOkF 18 σC0 entry c0 2 wEntry.S0 (writable entry) = true := by
  decide +kernel

theorem okC0C1 : edgeOkF 18 σC1 c0 c1 3 wC0.S0 (writable c0) = true := by
  decide +kernel

theorem okD64Hd : edgeOkF 18 (σHd0 mgBig) c1 hd 4 wD64.S1 (writable c1) = true := by
  decide +kernel

theorem okD64Hd2 : edgeOkF 18 (σHd0 mgSmall) c1 hd 4 wD64.S3 (writable c1) = true := by
  decide +kernel

theorem okHdF : edgeOkF 18 σF hd f 4 wHd.S0 (writable hd) = true := by
  decide +kernel

theorem okHdDp1 : edgeOkF 18 (σSorted (.var 24)) hd dp 4 wHd.S1 (writable hd) = true := by
  decide +kernel

theorem okHdDp2 : edgeOkF 18 σLazy hd dp 4 wHd.S2 (writable hd) = true := by
  decide +kernel

theorem okHdQ : callOk2 σQ1 [] [] hd q1r 4 wHd.S3 (writable hd) [] [] = true := by
  decide +kernel

theorem okQ1rDp : edgeOkF 18 σQ1r q1r dp 4 wQ1r.S0 (writable q1r) = true := by
  decide +kernel

theorem okFF1 : edgeOkF 18 σF1 f f1 5 wF.S1 (writable f) = true := by
  decide +kernel

theorem okF1Dp : edgeOkF 18 [(33, .lit 5)] f1 dp 4 wF1.S0 (writable f1) = true := by
  decide +kernel

theorem okF1A0 : edgeOkF 18 σScan0 f1 a0 4 wF1.S1 (writable f1) = true := by
  decide +kernel

theorem okF1D0 : edgeOkF 18 σScan0 f1 d0 4 wF1.S1 (writable f1) = true := by
  decide +kernel

theorem okF1Sw : edgeOkF 18 σSw2 f1 sw 4 wF1.S2 (writable f1) = true := by
  decide +kernel

theorem okA0A1 : edgeOkF 18 σScanC a0 a1 5 wA0.S1 (writable a0) = true := by
  decide +kernel

theorem okA1Rn : edgeOkF 18 [] a1 rn 4 wA1.S0 (writable a1) = true := by
  decide +kernel

theorem okA1A0 : edgeOkF 18 σScanN a1 a0 4 wA1.S1 (writable a1) = true := by
  decide +kernel

theorem okA1Rn2 : edgeOkF 18 σRnEnd a1 rn 4 wA1.S2 (writable a1) = true := by
  decide +kernel

theorem okD0D1 : edgeOkF 18 σScanC d0 d1 5 wDs0.S1 (writable d0) = true := by
  decide +kernel

theorem okD1Rn : edgeOkF 18 [] d1 rn 4 wDs1.S0 (writable d1) = true := by
  decide +kernel

theorem okD1D0 : edgeOkF 18 σScanN d1 d0 4 wDs1.S1 (writable d1) = true := by
  decide +kernel

theorem okD1Rn2 : edgeOkF 18 σRnEnd d1 rn 4 wDs1.S2 (writable d1) = true := by
  decide +kernel

theorem okRnDp : edgeOkF 18 σLazy rn dp 4 wRn.S0 (writable rn) = true := by
  decide +kernel

theorem okRnQ : callOk2 σQ1 [] [] rn q1r 4 wRn.S1 (writable rn) [] [] = true := by
  decide +kernel

theorem okRnDp2 : edgeOkF 18 (σSorted (.var 35)) rn dp 4 wRn.S2 (writable rn) = true := by
  decide +kernel

theorem okRnDp3 : edgeOkF 18 (σSorted (.var 35)) rn dp 4 wRn.S3 (writable rn) = true := by
  decide +kernel

theorem okRnSw : edgeOkF 18 σSw rn sw 4 wRn.S4 (writable rn) = true := by
  decide +kernel

theorem okRnRv : edgeOkF 18 σRv rn rv 4 wRn.S5 (writable rn) = true := by
  decide +kernel

theorem okSwSw : edgeOkF 18 σSwN sw sw 4 wSw.S0 (writable sw) = true := by
  decide +kernel

theorem okSwDp : edgeOkF 18 (σSorted (.var 40)) sw dp 4 wSw.S1 (writable sw) = true := by
  decide +kernel

theorem okRvRv : edgeOkF 18 σRvN rv rv 4 wRv.S0 (writable rv) = true := by
  decide +kernel

theorem okRvSw : edgeOkF 18 σRvSw rv sw 4 wRv.S1 (writable rv) = true := by
  decide +kernel

theorem okRvDp : edgeOkF 18 (σSorted (.var 40)) rv dp 4 wRv.S2 (writable rv) = true := by
  decide +kernel

theorem okDpPs : edgeOkF 18 σDp dp ps 4 wDp.S0 (writable dp) = true := by
  decide +kernel

theorem okDpMh : edgeOkF 18 σDp dp mh 4 wDp.S1 (writable dp) = true := by
  decide +kernel

/-- The depth's walk keeps the run stack. -/
theorem wDp_stack : StackKept wDp.S0 = true ∧ StackKept wDp.S1 = true := by
  decide +kernel


/-- The run's creation from `hd` and after the eager `quicksort` keeps the run stack. -/
theorem wHd_stack : StackKept wHd.S0 = true ∧ StackKept wHd.S1 = true ∧ StackKept wHd.S2 = true ∧
    StackKept wHd.S3 = true ∧ StackKept wQ1r.S0 = true := by
  decide +kernel

/-- The eager `quicksort`'s call from `hd`: the closure `e` (R9 at the entry) in the frame's word 8,
the stack argument; RSP the frame's base; the rest's first `min rest 32` words; the scratch; the limit
`0`, no ancestor. -/
theorem wHd_call : (∀ t < 8, findWrite 0 (8 + t) wHd.S3.mem = some (.var 9, t)) ∧
    wHd.S3.reg .rsp = some (.ptr 0 0) ∧ wHd.S3.reg .rdi = some (add64 (.var 5) (mul8 (.var 23))) ∧
    wHd.S3.reg .rsi = some min32 ∧ wHd.S3.reg .rdx = some (.var 3) ∧ wHd.S3.reg .rcx = some (.var 2) ∧
    wHd.S3.reg .r8 = some (.lit 0) ∧ wHd.S3.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- `find_existing_run`'s walks keep the run stack. -/
theorem wRun_stack : StackKept wF.S1 = true ∧ StackKept wF1.S0 = true ∧ StackKept wF1.S1 = true ∧
    StackKept wF1.S2 = true ∧ StackKept wA0.S1 = true ∧ StackKept wA1.S0 = true ∧ StackKept wA1.S1 = true ∧
    StackKept wA1.S2 = true ∧ StackKept wDs0.S1 = true ∧ StackKept wDs1.S0 = true ∧ StackKept wDs1.S1 = true ∧
    StackKept wDs1.S2 = true ∧ StackKept wRn.S0 = true ∧ StackKept wRn.S1 = true ∧ StackKept wRn.S2 = true ∧
    StackKept wRn.S3 = true ∧ StackKept wRn.S4 = true ∧ StackKept wRn.S5 = true ∧ StackKept wSw.S0 = true ∧
    StackKept wSw.S1 = true ∧ StackKept wRv.S0 = true ∧ StackKept wRv.S1 = true ∧ StackKept wRv.S2 = true := by
  decide +kernel

/-- The eager `quicksort`'s call from the run's end, as from `hd` (`wHd_call`), the run's start in
RDI. -/
theorem wRn_call : (∀ t < 8, findWrite 0 (8 + t) wRn.S1.mem = some (.var 9, t)) ∧
    wRn.S1.reg .rsp = some (.ptr 0 0) ∧ wRn.S1.reg .rdi = some (.var 28) ∧
    wRn.S1.reg .rsi = some min32 ∧ wRn.S1.reg .rdx = some (.var 3) ∧ wRn.S1.reg .rcx = some (.var 2) ∧
    wRn.S1.reg .r8 = some (.lit 0) ∧ wRn.S1.reg .r9 = some (.lit 0) := by
  decide +kernel

/-- A swap: the word `j` (region 4) and its mirror (region 5) exchanged. -/
def SwapW (Sy : SState) : Prop :=
  (∀ t < 8, findWrite 4 t Sy.mem = some (.load 5 0 8, t)) ∧ (∀ t < 8, findWrite 5 t Sy.mem = some (.load 4 0 8, t))

instance (Sy : SState) : Decidable (SwapW Sy) := inferInstanceAs (Decidable (_ ∧ _))

theorem wSw_mem : SwapW wSw.S0 ∧ SwapW wSw.S1 := by decide +kernel

/-- Eight swaps: the front's eight words (region 4) and the back's (region 5), each reversed. -/
def Swap8W (Sy : SState) : Prop :=
  ∀ w < 8, ∀ u < 8, findWrite 4 (8 * w + u) Sy.mem = some (.load 5 (56 - 8 * w) 8, u) ∧
    findWrite 5 (8 * w + u) Sy.mem = some (.load 4 (56 - 8 * w) 8, u)

instance (Sy : SState) : Decidable (Swap8W Sy) := inferInstanceAs (Decidable (∀ w < 8, _))

theorem wRv_mem : Swap8W wRv.S0 ∧ Swap8W wRv.S1 ∧ Swap8W wRv.S2 := by decide +kernel

/-- `find_existing_run`'s scans write only the frame. -/
theorem wRun_frame : writesWithin wF.S1 [(0, 0, 816)] = true ∧ writesWithin wF1.S0 [(0, 0, 816)] = true ∧
    writesWithin wF1.S1 [(0, 0, 816)] = true ∧ writesWithin wF1.S2 [(0, 0, 816)] = true ∧
    writesWithin wA0.S1 [(0, 0, 816)] = true ∧ writesWithin wA1.S0 [(0, 0, 816)] = true ∧
    writesWithin wA1.S1 [(0, 0, 816)] = true ∧ writesWithin wA1.S2 [(0, 0, 816)] = true ∧
    writesWithin wDs0.S1 [(0, 0, 816)] = true ∧ writesWithin wDs1.S0 [(0, 0, 816)] = true ∧
    writesWithin wDs1.S1 [(0, 0, 816)] = true ∧ writesWithin wDs1.S2 [(0, 0, 816)] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
