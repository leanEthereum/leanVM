module

public import ProverX64V3Clmul.Ntt.Transpose.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Ntt.Transpose.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0

/-!
# `transpose_lane_major`'s task closure: the walks between its cuts

Each walk from a cut (`ProverX64V3Clmul.Ntt.Transpose.Cuts`) to the next cuts, calls and stops,
checked by the kernel, and each leaf's edge to the cut it reaches (`edgeOk2`, a call's `callOk2`,
the return's `exitOk`). The two divisions of the task's head (`div`, which the executor does not
follow) are continued from the state `step_div` leaves (`wD64`, `wD32`, ghosts `50` and `51` the
quotient and the remainder). The leaves that no run reaches have no edge: a tile past the output's
chunks (`t` at least their count, a tile of length `0`), `row_words` or `tile_rows` zero (`.L…_47`
from `.L…_13` or `.L…_18` straight, `.L…_38`). The calls of stop entries are walks of their own
from a stack of one word (`stT`, `wS411` to `wS426`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The state after a division of the task's head: RAX and RDX ghosts `50` and `51`. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 50))).setReg .rdx (some (.var 51))).setFlags unknownFlags

/-- `with_scratch`'s thread-local `SCRATCH` (`Contract.scratchSym`). -/
def scratchLbl : Label :=
  "_RNvNCNKNvNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt7scratch12with_scratch7SCRATCH0023___RUST_STD_INTERNAL_VAL"

/-- `SCRATCH`'s `@DTPOFF`. -/
def dtpS : Sym := .label (scratchLbl ++ "@DTPOFF")

/-- A ghost's value at an edge. -/
def v41S : Sym :=
  .bin .add .W64 (.var 42) (.bin .add .W64 (dtpS) (.lit 8))

/-- A ghost's value at an edge. -/
def v43S : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 6 16 8) (.bin .mul .W64 (.load 6 8 8)
    (.var 30))) (.load 6 8 8))) (.load 6 8 8) (.bin .sub .W64 (.load 6 16 8) (.bin .mul .W64
    (.load 6 8 8) (.var 30)))

/-- A ghost's value at an edge. -/
def v44S : Sym :=
  .bin .add .W64 (.load 6 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 6 8 8) (.var 30)) (.lit 3))

/-- A ghost's value at an edge. -/
def v49S : Sym :=
  .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.var 43) (.lit 8))

/-- A ghost's value at an edge. -/
def v52S : Sym :=
  .bin .add .W64 (.load 8 16 8) (.bin .mul .W64 (.load 10 0 8) (.lit 8))

/-- A ghost's value at an edge. -/
def v53S : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.var 43) (.lit 8)))
    (.bin .mul .W64 (.load 10 0 8) (.lit 8))

/-- A ghost's value at an edge. -/
def v70S : Sym :=
  .bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 (.var 43) (.lit 7)) (.lit 3)) (.load 8 24 8)

/-- A ghost's value at an edge. -/
def v45S : Sym :=
  .bin .add .W64 (.load 8 16 8) (.bin .shl .W64 (.var 73) (.lit 6))

/-- A ghost's value at an edge. -/
def v45S2 : Sym :=
  .bin .add .W64 (.lit 18446744073709551552) (.bin .add .W64 (.var 72) (.bin .shl .W64
    (.bin .add .W64 (.var 73) (.var 70)) (.lit 6)))

/-- A ghost's value at an edge. -/
def v46S : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.var 70) (.var 73)) (.lit 1)

/-- A ghost's value at an edge. -/
def v49S2 : Sym :=
  .bin .add .W64 (.lit 18446744073709551608) (.var 49)

/-- A ghost's value at an edge. -/
def v53S2 : Sym :=
  .bin .add .W64 (.lit 18446744073709551608) (.var 53)

/-- A ghost's value at an edge. -/
def v58S : Sym :=
  .bin .add .W64 (.var 34) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 36) (.var 30))
    (.bin .mul .W64 (.bin .add .W64 (.var 37) (.un .not .W64 (.var 47))) (.load 12 0 8))) (.lit 8))

/-- A ghost's value at an edge. -/
def v59S : Sym :=
  .bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.var 36) (.lit 8))

/-- A ghost's value at an edge. -/
def v56S : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 37) (.lit 8)) (.ptr 15 0)

/-- A ghost's value at an edge. -/
def v56S' : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 37) (.lit 8)) (.ptr 14 0)

/-- A ghost's value at an edge. -/
def v57S : Sym :=
  .bin .sub .W64 (.var 57) (.bin .mul .W64 (.var 37) (.lit 8))

/-- A ghost's value at an edge. -/
def v59S2 : Sym :=
  .bin .add .W64 (.var 59) (.lit 18446744073709551608)

/-- A ghost's value at an edge. -/
def v60S : Sym :=
  .ite (.cmp .ult .W64 (.bin .shl .W64 (.var 43) (.lit 3)) (.bin .sub .W64 (.bin .and .W64
    (.bin .add .W64 (.var 44) (.lit 56)) (.lit 18446744073709551552)) (.var 44))) (.bin .shl .W64
    (.var 43) (.lit 3)) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 44) (.lit 56))
    (.lit 18446744073709551552)) (.var 44))

/-- A ghost's value at an edge. -/
def v61S : Sym :=
  .bin .sub .W64 (.bin .shl .W64 (.var 43) (.lit 3)) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.var 43)
    (.lit 3)) (.bin .sub .W64 (.bin .and .W64 (.bin .add .W64 (.var 44) (.lit 56))
    (.lit 18446744073709551552)) (.var 44))) (.bin .shl .W64 (.var 43) (.lit 3)) (.bin .sub .W64
    (.bin .and .W64 (.bin .add .W64 (.var 44) (.lit 56)) (.lit 18446744073709551552)) (.var 44)))

/-- A ghost's value at an edge. -/
def v66S : Sym :=
  .bin .and .W64 (.var 61) (.lit 18446744073709551552)

/-- A ghost's value at an edge. -/
def v63S : Sym :=
  .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 60) (.var 54))

/-- A ghost's value at an edge. -/
def v64S : Sym :=
  .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 60) (.var 44))

/-- A stop site's state: RSP at the base of a one-word region (where the call pushes its return
address). -/
def stT : SState := init [8] [(.rsp, .ptr 0 8)]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
theorem wEntry_1 :
    callOk2 ([(20, .load 1 0 8)])
      [(.rax, 42)] [] entry c15 4 wEntry.S1 [(0, 0, 176)] [] [] = true := by
  decide +kernel
theorem wEntry_1_cov :
    (entry.dirty ++ [(0, 0, 176)] ++ []).all
      (covered [(20, .load 1 0 8)] (exOf [(.rax, 42)] []) entry c15) = true := by
  decide +kernel
/-- At `__tls_get_addr`'s call: RSP the frame's base, RDI `SCRATCH`'s `tls_index`. -/
theorem wEntry_1_regs : wEntry.S1.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S1.reg .rdi = some (.label (scratchLbl ++ "@TLSLD")) := by
  decide +kernel
theorem wEntry_0 : exitOk 176 entry.toCut wEntry.S0 (.var 16) [(0, 0, 176)] = true := by
  decide +kernel

sym_walk w15 := run code (jumpTable code) cuts c15.i c15.S
theorem w15_0 :
    edgeOk2 ([(29, .bin .add .W64 (.var 42) (dtpS))]) c15 c16 4 w15.S0 [] = true := by
  decide +kernel
theorem w15_cov :
    (c15.dirty ++ []).all (covered [(29, .bin .add .W64 (.var 42) (dtpS))] [] c15 c16) = true := by
  decide +kernel

sym_walk w16 := run code (jumpTable code) cuts c16.i c16.S
theorem w16_0 :
    edgeOk2 ([(21, .load 4 0 8), (22, .load 4 8 8), (41, v41S)]) c16 c17 5 w16.S0 [] = true := by
  decide +kernel
theorem w16_cov :
    (c16.dirty ++ []).all
      (covered [(21, .load 4 0 8), (22, .load 4 8 8), (41, v41S)] [] c16 c17) = true := by
  decide +kernel

sym_walk w17 := run code (jumpTable code) cuts c17.i c17.S
theorem w17_0 :
    edgeOk2 ([(23, .load 5 0 8), (30, .var 4)]) c17 head 7 w17.S0 [(0, 8, 88)] = true := by
  decide +kernel
theorem w17_cov :
    (c17.dirty ++ [(0, 8, 88)]).all (covered [(23, .load 5 0 8), (30, .var 4)] [] c17 head) = true := by
  decide +kernel

sym_walk wHead := run code (jumpTable code) cuts head.i head.S
/-- The head's divisions: RAX the output's length (its low half for `divl`), RDI the chunk, RDX `0`. -/
theorem wHead_regs : wHead.S1.reg .rax = some (.un .trunc .W32 (.load 6 16 8)) ∧
    wHead.S1.reg .rdi = some (.load 6 8 8) ∧ wHead.S1.reg .rdx = some (.lit 0) ∧
    wHead.S2.reg .rax = some (.load 6 16 8) ∧ wHead.S2.reg .rdi = some (.load 6 8 8) ∧
    wHead.S2.reg .rdx = some (.lit 0) := by
  decide +kernel

sym_walk wD64 := run code (jumpTable code) cuts 53 (afterDiv wHead.S2)
theorem wD64_5 :
    callOk2 ([(25, .load 7 8 8), (24, .load 7 0 8), (28, .load 7 48 8), (43, v43S),
      (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
      [] [] head c365 9 wD64.S5 [(0, 0, 120)] [] [] = true := by
  decide +kernel
/-- At `register`'s call: RSP the frame's base. -/
theorem wD64_5_rsp : wD64.S5.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
theorem wD64_7 :
    edgeOk2 ([(28, .load 7 48 8), (25, .load 7 8 8), (24, .load 7 0 8), (43, v43S),
      (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
      head c98 9 wD64.S7 [(0, 24, 120)] = true := by
  decide +kernel

sym_walk wD32 := run code (jumpTable code) cuts 59 (afterDiv wHead.S1)
theorem wD32_5 :
    callOk2 ([(25, .load 7 8 8), (24, .load 7 0 8), (28, .load 7 48 8), (43, v43S),
      (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
      [] [] head c365 9 wD32.S5 [(0, 0, 120)] [] [] = true := by
  decide +kernel
theorem wD32_5_rsp : wD32.S5.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
/-- The head's frame writes before `register`'s call, in `c365`'s dirty ranges. -/
theorem headReg_cov :
    (head.dirty ++ [(0, 0, 120)] ++ []).all
      (covered ([(25, .load 7 8 8), (24, .load 7 0 8), (28, .load 7 48 8), (43, v43S),
        (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
        (exOf [] []) head c365) = true := by
  decide +kernel
theorem wD32_7 :
    edgeOk2 ([(28, .load 7 48 8), (25, .load 7 8 8), (24, .load 7 0 8), (43, v43S),
      (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
      head c98 9 wD32.S7 [(0, 24, 120)] = true := by
  decide +kernel
/-- The head's frame writes, in `.L…_13`'s dirty ranges. -/
theorem head98_cov :
    (head.dirty ++ [(0, 24, 120)]).all
      (covered ([(28, .load 7 48 8), (25, .load 7 8 8), (24, .load 7 0 8), (43, v43S),
        (26, .load 7 16 8), (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)])
        [] head c98) = true := by
  decide +kernel

sym_walk w365 := run code (jumpTable code) cuts c365.i c365.S
theorem w365_0 :
    edgeOk2 ([]) c365 c98 9 w365.S0 [(8, 32, 33)] = true := by
  decide +kernel
theorem w365_cov : (c365.dirty ++ [(8, 32, 33)]).all (covered [] [] c365 c98) = true := by
  decide +kernel
/-- The state byte's write: `0`, alive. -/
theorem w365_state : findWrite 8 32 w365.S0.mem = some (.lit 0, 0) := by
  decide +kernel

sym_walk w98 := run code (jumpTable code) cuts c98.i c98.S
theorem w98_3 :
    edgeOk2 ([(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S),
      (53, v53S), (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)])
      c98 c192 14 w98.S3 [(0, 16, 128), (8, 0, 8)] = true := by
  decide +kernel
/-- The frame's and the borrow flag's writes, in `c192`'s dirty ranges. -/
theorem w98_3_cov :
    (c98.dirty ++ [(0, 16, 128), (8, 0, 8)]).all
      (covered [(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S),
        (53, v53S), (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)] [] c98 c192) = true := by
  decide +kernel
/-- The borrow flag's write: `-1`. -/
theorem w98_3_flag : (List.range 8).all (fun i ↦ findWrite 8 i w98.S3.mem == some (.lit m1, i)) = true := by
  decide +kernel
theorem w98_7 :
    edgeOk2 ([(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S),
      (53, v53S), (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)])
      c98 c192 14 w98.S7 [(0, 16, 128), (8, 0, 32)] = true := by
  decide +kernel
theorem w98_8 :
    callOk2 ([(69, .load 8 24 8), (70, v70S)])
      [] [] c98 c379 14 w98.S8 [(0, 0, 104), (8, 0, 8)] [(8, 8, 24)] [] = true := by
  decide +kernel
/-- At `do_reserve_and_handle`'s call: RSP the frame's base, RDI the cell's `RawVecInner`, RSI the
length, RDX the lines to add, RCX and R8 a line's alignment and size. -/
theorem w98_8_regs : w98.S8.reg .rsp = some (.ptr 0 0) ∧ w98.S8.reg .rdi = some (.var 41) ∧
    w98.S8.reg .rsi = some (.load 8 24 8) ∧ w98.S8.reg .rdx = some (.bin .sub .W64 needS (.load 8 24 8)) ∧
    w98.S8.reg .rcx = some (.lit 64) ∧ w98.S8.reg .r8 = some (.lit 64) := by
  decide +kernel
theorem w98_8_flag : (List.range 8).all (fun i ↦ findWrite 8 i w98.S8.mem == some (.lit m1, i)) = true := by
  decide +kernel
/-- The frame's, the borrow flag's and the callee's writes, in `c379`'s dirty ranges. -/
theorem w98_8_cov :
    (c98.dirty ++ [(0, 0, 104), (8, 0, 8)] ++ [(8, 8, 24)]).all
      (covered [(69, .load 8 24 8), (70, v70S)] (exOf [] []) c98 c379) = true := by
  decide +kernel
theorem w98_9 :
    edgeOk2 ([(69, .load 8 24 8), (73, .load 8 24 8), (70, v70S)])
      c98 c117 14 w98.S9 [(0, 16, 104), (8, 0, 8)] = true := by
  decide +kernel
theorem w98_9_flag : (List.range 8).all (fun i ↦ findWrite 8 i w98.S9.mem == some (.lit m1, i)) = true := by
  decide +kernel
/-- The frame's and the borrow flag's writes, in `c117`'s dirty ranges. -/
theorem w98_9_cov :
    (c98.dirty ++ [(0, 16, 104), (8, 0, 8)]).all
      (covered [(69, .load 8 24 8), (73, .load 8 24 8), (70, v70S)] [] c98 c117) = true := by
  decide +kernel

sym_walk w379 := run code (jumpTable code) cuts c379.i c379.S
theorem w379_0 :
    edgeOk2 ([(73, .load 8 24 8)]) c379 c117 14 w379.S0 [] = true := by
  decide +kernel
theorem w379_cov : (c379.dirty ++ []).all (covered [(73, .load 8 24 8)] [] c379 c117) = true := by
  decide +kernel

sym_walk w117 := run code (jumpTable code) cuts c117.i c117.S
theorem w117_0 :
    edgeOk2 ([(45, v45S), (46, .var 73)]) c117 c138 14 w117.S0 [] = true := by
  decide +kernel
theorem w117_0_cov : (c117.dirty ++ []).all (covered [(45, v45S), (46, .var 73)] [] c117 c138) = true := by
  decide +kernel
theorem w117_1 :
    callOk2 ([(72, .load 8 16 8)]) [] [] c117 c132 14 w117.S1 [(0, 0, 8)] [] [] = true := by
  decide +kernel
/-- At `memset`'s call: RSP the frame's base, RDI the first new line, RSI `0`, RDX the bytes of the
new lines but the last. -/
theorem w117_1_regs : w117.S1.reg .rsp = some (.ptr 0 0) ∧
    w117.S1.reg .rdi = some (.bin .add .W64 (.load 8 16 8) (.bin .shl .W64 (.var 73) (.lit 6))) ∧
    w117.S1.reg .rsi = some (.lit 0) ∧
    w117.S1.reg .rdx = some (.bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.var 69)) needS) (.lit 6)) := by
  decide +kernel
theorem w117_1_cov :
    (c117.dirty ++ [(0, 0, 8)] ++ []).all (covered [(72, .load 8 16 8)] (exOf [] []) c117 c132) = true := by
  decide +kernel

sym_walk w132 := run code (jumpTable code) cuts c132.i c132.S
theorem w132_0 :
    edgeOk2 ([(45, v45S2), (46, v46S)]) c132 c138 14 w132.S0 [] = true := by
  decide +kernel
theorem w132_cov : (c132.dirty ++ []).all (covered [(45, v45S2), (46, v46S)] [] c132 c138) = true := by
  decide +kernel

sym_walk w138 := run code (jumpTable code) cuts c138.i c138.S
theorem w138_3 :
    edgeOk2 ([(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S),
      (53, v53S), (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)])
      c138 c192 14 w138.S3 [(0, 16, 128), (8, 24, 32), (14, 0, 64)] = true := by
  decide +kernel
/-- The frame's and the length's writes, in `c192`'s dirty ranges (the line's, region `14`, are
the lines'). -/
theorem w138_3_cov :
    (c138.dirty ++ [(0, 16, 128), (8, 24, 32)]).all
      (covered [(55, .load 8 16 8), (47, .lit 0), (48, .load 8 16 8), (49, v49S), (52, v52S),
        (53, v53S), (37, .load 10 0 8), (36, .load 9 0 8), (54, .load 8 16 8)] [] c138 c192) = true := by
  decide +kernel
/-- The length's write: the last new line's index plus one. -/
theorem w138_3_len : (List.range 8).all (fun i ↦
    findWrite 8 (24 + i) w138.S3.mem == some (.bin .add .W64 (.var 46) (.lit 1), i)) = true := by
  decide +kernel

/-- The ghosts of the lane loop's next lane. -/
def σNext : List (Nat × Sym) :=
  [(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
    (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2), (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)]

/-- The ghosts of a message lane's first row. -/
def σ240 : List (Nat × Sym) := [(58, v58S), (56, .var 48), (57, .var 49), (59, v59S)]

/-- The ghosts of a padding lane's second row. -/
def σ210 : List (Nat × Sym) := [(56, .var 52), (57, .var 53)]

/-- The ghosts of a padding lane's next row. -/
def σ210n : List (Nat × Sym) := [(56, v56S), (57, v57S)]

/-- The ghosts of a message lane's next row. -/
def σ240n : List (Nat × Sym) := [(58, .ptr 15 8), (56, v56S'), (57, v57S), (59, v59S2)]

sym_walk w192 := run code (jumpTable code) cuts c192.i c192.S
theorem w192_3 :
    edgeOk2 ([]) c192 c306 14 w192.S3 [] = true := by
  decide +kernel
theorem w192_4 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)]) c192 c192 14 w192.S3 [] = true := by
  decide +kernel
theorem w192_5 :
    edgeOk2 ([(58, v58S), (56, .var 48), (57, .var 49), (59, v59S)])
      c192 c240 14 w192.S4 [] = true := by
  decide +kernel
theorem w192_6 :
    edgeOk2 ([]) c192 c306 14 w192.S5 [] = true := by
  decide +kernel
theorem w192_7 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)]) c192 c192 14 w192.S5 [] = true := by
  decide +kernel
theorem w192_8 :
    edgeOk2 ([]) c192 c306 14 w192.S6 [(14, 0, 8)] = true := by
  decide +kernel
theorem w192_9 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)])
      c192 c192 14 w192.S6 [(14, 0, 8)] = true := by
  decide +kernel
theorem w192_10 :
    edgeOk2 ([(56, .var 52), (57, .var 53)]) c192 c210 15 w192.S7 [(14, 0, 8)] = true := by
  decide +kernel

/-- A padding lane's first word: `0`. -/
theorem w192_zero : (List.range 8).all (fun i ↦ findWrite 14 i w192.S6.mem == some (.lit 0, i) &&
    findWrite 14 i w192.S7.mem == some (.lit 0, i)) = true := by
  decide +kernel

sym_walk w210 := run code (jumpTable code) cuts c210.i c210.S
theorem w210_0 :
    edgeOk2 ([(56, v56S), (57, v57S)]) c210 c210 15 w210.S0 [(15, 0, 8)] = true := by
  decide +kernel
theorem w210_1 :
    edgeOk2 ([]) c210 c306 14 w210.S1 [(15, 0, 8)] = true := by
  decide +kernel
theorem w210_2 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)])
      c210 c192 14 w210.S1 [(15, 0, 8)] = true := by
  decide +kernel

/-- A padding lane's word: `0`. -/
theorem w210_zero : (List.range 8).all (fun i ↦ findWrite 15 i w210.S0.mem == some (.lit 0, i) &&
    findWrite 15 i w210.S1.mem == some (.lit 0, i)) = true := by
  decide +kernel

sym_walk w240 := run code (jumpTable code) cuts c240.i c240.S
theorem w240_0 :
    edgeOk2 ([]) c240 c306 14 w240.S0 [(14, 0, 8)] = true := by
  decide +kernel
theorem w240_1 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)])
      c240 c192 14 w240.S0 [(14, 0, 8)] = true := by
  decide +kernel
theorem w240_2 :
    edgeOk2 ([(58, .ptr 15 8), (56, v56S'), (57, v57S), (59, v59S2)])
      c240 c240 14 w240.S1 [(14, 0, 8)] = true := by
  decide +kernel
theorem w240_3 :
    edgeOk2 ([]) c240 c306 14 w240.S2 [(14, 0, 8)] = true := by
  decide +kernel
theorem w240_4 :
    edgeOk2 ([(55, .bin .add .W64 (.var 55) (.lit 8)), (47, .bin .add .W64 (.var 47) (.lit 1)),
      (48, .bin .add .W64 (.lit 8) (.var 48)), (49, v49S2),
      (52, .bin .add .W64 (.lit 8) (.var 52)), (53, v53S2)])
      c240 c192 14 w240.S2 [(14, 0, 8)] = true := by
  decide +kernel

/-- A message lane's word: the message's. -/
theorem w240_copy : (List.range 8).all (fun i ↦
    findWrite 14 i w240.S0.mem == some (.load 15 0 8, i) &&
    findWrite 14 i w240.S1.mem == some (.load 15 0 8, i) &&
    findWrite 14 i w240.S2.mem == some (.load 15 0 8, i)) = true := by
  decide +kernel

sym_walk w306 := run code (jumpTable code) cuts c306.i c306.S
theorem w306_0 :
    edgeOk2 ([]) c306 c23 14 w306.S0 [] = true := by
  decide +kernel
theorem w306_1 :
    callOk2 ([(60, v60S), (61, v61S)]) [] [] c306 c322 14 w306.S1 [(0, 0, 8)] [] [] = true := by
  decide +kernel

sym_walk w23 := run code (jumpTable code) cuts c23.i c23.S
theorem w23_0 :
    callOk2 ([]) [] [] c23 c30 14 w23.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel
/-- At `memcpy`'s call: RSP the frame's base, RDI the tile in the output, RSI the buffer, RDX the
tile's bytes. -/
theorem w23_regs : w23.S0.reg .rsp = some (.ptr 0 0) ∧ w23.S0.reg .rdi = some (.var 44) ∧
    w23.S0.reg .rsi = some (.var 54) ∧ w23.S0.reg .rdx = some (.bin .shl .W64 (.var 43) (.lit 3)) := by
  decide +kernel
theorem w23_cov :
    (c23.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c23 c30) = true := by
  decide +kernel
theorem w306_0_cov : (c306.dirty ++ []).all (covered [] [] c306 c23) = true := by
  decide +kernel

/-- At the stream copy's first `memcpy`: RDI the tile in the output, RSI the buffer, RDX the bytes to
the output's next 64-byte boundary or the tile's. -/
theorem w306_1_regs : w306.S1.reg .rsp = some (.ptr 0 0) ∧ w306.S1.reg .rdi = some (.var 44) ∧
    w306.S1.reg .rsi = some (.var 54) ∧ w306.S1.reg .rdx = some v60S := by
  decide +kernel
theorem w306_1_cov :
    (c306.dirty ++ [(0, 0, 8)] ++ []).all (covered [(60, v60S), (61, v61S)] (exOf [] []) c306 c322) = true := by
  decide +kernel

sym_walk w322 := run code (jumpTable code) cuts c322.i c322.S
theorem w322_0 :
    callOk2 ([]) [] [] c322 c354 14 w322.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel
theorem w322_1 :
    edgeOk2 ([(67, .bin .add .W64 (.var 44) (.var 60)), (68, .bin .add .W64 (.var 60) (.var 54)),
      (66, v66S), (62, .bin .add .W64 (.var 44) (.var 60)), (63, v63S), (64, v64S), (65, .lit 0)])
      c322 c334 14 w322.S1 [] = true := by
  decide +kernel

/-- The stream copy's last `memcpy`: from the bytes the first and the blocks copied, the rest. -/
def vLastS (v : Sym) (base : Nat) : Sym := .bin .add .W64 (.bin .or .W64 v (.var 60)) (.var base)
/-- The rest's bytes past its 64-byte blocks. -/
def vTailS : Sym := .bin .and .W32 (.var 61) (.lit 56)
theorem w322_0_regs : w322.S0.reg .rsp = some (.ptr 0 0) ∧
    w322.S0.reg .rdi = some (vLastS (.bin .and .W64 (.var 61) (.lit 18446744073709551552)) 44) ∧
    w322.S0.reg .rsi = some (vLastS (.bin .and .W64 (.var 61) (.lit 18446744073709551552)) 54) ∧
    w322.S0.reg .rdx = some vTailS := by
  decide +kernel
theorem w322_0_cov : (c322.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c322 c354) = true := by
  decide +kernel
theorem w322_1_cov : (c322.dirty ++ []).all (covered [(67, .bin .add .W64 (.var 44) (.var 60)),
    (68, .bin .add .W64 (.var 60) (.var 54)), (66, v66S), (62, .bin .add .W64 (.var 44) (.var 60)), (63, v63S),
    (64, v64S), (65, .lit 0)] [] c322 c334) = true := by
  decide +kernel

sym_walk w334 := run code (jumpTable code) cuts c334.i c334.S
theorem w334_0 :
    edgeOk2 ([(67, .bin .add .W64 (.var 67) (.lit 64)), (68, .bin .add .W64 (.var 68) (.lit 64)),
      (65, .bin .add .W64 (.lit 64) (.var 65))]) c334 c334 14 w334.S0 [(14, 0, 64)] = true := by
  decide +kernel
theorem w334_1 :
    callOk2 ([]) [] [] c334 c354 14 w334.S1 [(0, 0, 8), (14, 0, 64)] [] [] = true := by
  decide +kernel

theorem w334_0_cov : c334.dirty.all (covered [(67, .bin .add .W64 (.var 67) (.lit 64)),
    (68, .bin .add .W64 (.var 68) (.lit 64)), (65, .bin .add .W64 (.lit 64) (.var 65))] [] c334 c334) = true := by
  decide +kernel
/-- A block's 64 bytes, copied from region `15` to region `14` word by word. -/
theorem w334_copy : (List.range 64).all (fun i ↦
    findWrite 14 i w334.S0.mem == some (.load 15 (8 * (i / 8)) 8, i % 8) &&
    findWrite 14 i w334.S1.mem == some (.load 15 (8 * (i / 8)) 8, i % 8)) = true := by
  decide +kernel
theorem w334_1_regs : w334.S1.reg .rsp = some (.ptr 0 0) ∧ w334.S1.reg .rdi = some (vLastS (.var 66) 44) ∧
    w334.S1.reg .rsi = some (vLastS (.var 66) 54) ∧ w334.S1.reg .rdx = some vTailS := by
  decide +kernel
theorem w334_1_cov : (c334.dirty ++ [(0, 0, 8)]).all
    (covered [] (exOf [] []) c334 c354) = true := by
  decide +kernel

sym_walk w354 := run code (jumpTable code) cuts c354.i c354.S
theorem w354_0 :
    edgeOk2 ([]) c354 c30 14 w354.S0 [] = true := by
  decide +kernel

theorem w354_0_cov : (c354.dirty ++ []).all (covered [] [] c354 c30) = true := by
  decide +kernel

sym_walk w30 := run code (jumpTable code) cuts c30.i c30.S
theorem w30_1 :
    edgeOk2 ([(30, .bin .add .W64 (.var 30) (.lit 1))]) c30 head 9 w30.S1 [(8, 0, 8)] = true := by
  decide +kernel
theorem w30_0 : exitOk 176 c30.toCut w30.S0 (.var 16) [(8, 0, 8)] = true := by
  decide +kernel
theorem w30_cov : (c30.dirty ++ [(8, 0, 8)]).all
    (covered [(30, .bin .add .W64 (.var 30) (.lit 1))] [] c30 head) = true := by
  decide +kernel
/-- The borrow flag's write: the flag plus one. -/
theorem w30_flag : (List.range 8).all (fun i ↦ findWrite 8 i w30.S0.mem ==
    some (.bin .add .W64 (.load 8 0 8) (.lit 1), i) && findWrite 8 i w30.S1.mem ==
    some (.bin .add .W64 (.load 8 0 8) (.lit 1), i)) = true := by
  decide +kernel

/-- The lane loop's edges keep the frame's and the cell's dirty ranges. -/
theorem lane_cov : (c192.dirty.all (covered σNext [] c192 c192) && c192.dirty.all (covered σ240 [] c192 c240) &&
    c192.dirty.all (covered σ210 [] c192 c210) && c192.dirty.all (covered [] [] c192 c306) &&
    c210.dirty.all (covered σ210n [] c210 c210) && c210.dirty.all (covered [] [] c210 c306) &&
    c210.dirty.all (covered σNext [] c210 c192) && c240.dirty.all (covered [] [] c240 c306) &&
    c240.dirty.all (covered σNext [] c240 c192) && c240.dirty.all (covered σ240n [] c240 c240)) = true := by
  decide +kernel

-- The calls of `slice_index_fail`, `panic_already_borrowed`, `panic_access_error` and
-- `panic_const_div_by_zero`.
sym_walk wS411 := run code (jumpTable code) [] 411 stT
sym_walk wS420 := run code (jumpTable code) [] 420 stT
sym_walk wS423 := run code (jumpTable code) [] 423 stT
sym_walk wS426 := run code (jumpTable code) [] 426 stT

end

end ProverX64V3Clmul.Ntt.Transpose
