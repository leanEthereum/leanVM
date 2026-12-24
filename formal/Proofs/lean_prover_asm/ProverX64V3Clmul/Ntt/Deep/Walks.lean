module

public import ProverX64V3Clmul.Ntt.Deep.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Ntt.Deep.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0

/-!
# `DeepPass::in_place`'s closure: the walks between its cuts

Each walk from a cut (`ProverX64V3Clmul.Ntt.Deep.Cuts`) to the next cuts, calls and stops, checked by the
kernel, and each leaf's edge to the cut it reaches (`edgeOk2` under the ghosts' values `σ…`, a call's
`callOk2`, a return's `exitOk`), with the frame's growth (`…_cov`). The two divisions of the task's head
(`div`, which the executor does not follow) are continued from the state `afterDiv` leaves (`wD64`, `wD32`,
ghosts `50` and `51` the quotient and the remainder). The leaves that no run reaches have no edge: a task
past the view's chunks (`wD64`'s first, `wD32`'s second), the lines' length set without growth (`w99`'s
second: the lines are short there). The facts the proof reads of a leaf (a call's arguments, a write) are
stated here, where the kernel checks them on the walk's own state. The calls of stop entries are walks of
their own from a stack of one word (`stopS`, `wS258` to `wS267`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The lines a task needs, `⌈words / 8⌉`, as the code computes it. -/
def needS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.var 47) (.lit 3)) (.lit m1))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.var 47) (.lit 7)) (.lit 1)) (.lit 1) (.lit 0))

/-- The task's words' address: the view's words plus `8 · chunk · t`. -/
def v37 : Sym :=
  .bin .add .W64 (.load 5 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 5 8 8) (.var 35)) (.lit 3))

/-- The task's words' count: the chunk, or what is left of the view. -/
def v38 : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 5 16 8) (.bin .mul .W64 (.load 5 8 8) (.var 35)))
    (.load 5 8 8))) (.load 5 8 8) (.bin .sub .W64 (.load 5 16 8) (.bin .mul .W64 (.load 5 8 8) (.var 35)))

/-- The task's index in the domain: `*a0 + t`. -/
def v39 : Sym := .bin .add .W64 (.var 35) (.load 8 0 8)

/-- The sink's first row: the task's index shifted by `log_task`. -/
def firstS : Sym := .bin .shl .W64 (.var 39) (.un (.zext .W8) .W32 (.load 16 0 1))

/-- The ghosts at the prologue's steps. -/
def σ17 : List (Nat × Sym) := [(24, .bin .add .W64 (.var 36) dtpS)]
def σ18 : List (Nat × Sym) := [(21, .load 3 0 8), (22, .load 3 8 8)]
def σ19 : List (Nat × Sym) := [(23, .load 4 0 8), (41, .bin .add .W64 (.var 36) (.bin .add .W64 dtpS (.lit 8)))]
def σ20 : List (Nat × Sym) :=
  [(25, .load 6 0 8), (26, .bin .add .W64 (.load 6 8 8) (.lit 80)), (27, .load 6 16 8), (29, .load 6 32 8),
    (30, .load 6 40 8), (31, .load 6 48 8), (32, .load 6 56 8), (33, .load 6 64 8), (34, .load 6 72 8)]

/-- The ghosts at the task's view. -/
def σ69 : List (Nat × Sym) := [(60, .load 3 0 8), (37, v37), (38, v38)]

/-- The ghosts of a non-deferred task. -/
def σ194 : List (Nat × Sym) := [(61, .load 4 0 8), (62, .load 6 56 8), (39, v39)]

/-- The ghosts of a deferred task: its words, the addresses the frame keeps. -/
def σD : List (Nat × Sym) :=
  [(62, .load 6 56 8), (39, v39), (47, .load 10 0 8), (63, .load 6 72 8), (64, .load 6 32 8),
    (65, .load 6 24 8), (66, .load 6 48 8), (67, .load 6 40 8), (68, .load 6 64 8)]

/-- And the state byte. -/
def σ223 : List (Nat × Sym) := (54, .un (.zext .W8) .W32 (.load 7 32 1)) :: σD

/-- The sink's ghosts: `a8` and its region, the sink's environment. -/
def σ215 : List (Nat × Sym) :=
  [(69, .load 6 64 8), (70, .bin .add .W64 (.load 6 64 8) (.lit 8)), (44, .load 15 0 8)]
def σ185 : List (Nat × Sym) := [(69, .var 68), (70, .bin .add .W64 (.var 68) (.lit 8)), (44, .load 15 0 8)]

/-- The vtable and its `call` slot. -/
def σ216 : List (Nat × Sym) := [(45, .load 17 0 8), (46, .bin .add .W64 (.load 17 0 8) (.lit 40))]

/-- The loop's next task. -/
def σ29 : List (Nat × Sym) := [(35, .bin .add .W64 (.var 35) (.lit 1))]

/-- The lines' growth: the old length, the lines needed, the first new line. -/
def σ233 : List (Nat × Sym) := [(48, .load 7 24 8), (53, needS)]
def σ122 : List (Nat × Sym) := [(48, .load 7 24 8), (53, needS), (58, .load 7 24 8)]

/-- The lines' words at the deferred `run_layers`' call. -/
def σ157 : List (Nat × Sym) := [(56, .bin .mul .W64 (.load 7 24 8) (.lit 8))]

/-- The last new line: from `memset`'s return, and with one line to add. -/
def σ146 : List (Nat × Sym) :=
  [(57, .bin .add .W64 (.lit 18446744073709551552) (.bin .add .W64 (.var 52)
      (.bin .shl .W64 (.bin .add .W64 (.var 58) (.bin .sub .W64 (.var 53) (.var 48))) (.lit 6)))),
    (55, .bin .sub .W64 (.bin .add .W64 (.var 58) (.bin .sub .W64 (.var 53) (.var 48))) (.lit 1))]
def σ146' : List (Nat × Sym) := [(57, .bin .add .W64 (.load 7 16 8) (.bin .shl .W64 (.var 58) (.lit 6))), (55, .var 58)]


sym_walk wEntry := run code jt cuts entry.i entry.S
theorem wEntry_0 : exitOk 208 entry.toCut wEntry.S0 (.var 16) [(0, 152, 208)] = true := by
  decide +kernel
theorem wEntry_1 : callOk2 [(20, .load 1 0 8)] [(.rax, 36)] [] entry c16 3 wEntry.S1 [(0, 48, 208)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem wEntry_1_cov : (entry.dirty ++ [(0, 48, 208)] ++ [(0, 0, 48)]).all (covered [(20, .load 1 0 8)] (exOf [(.rax, 36)] []) entry c16) = true := by
  decide +kernel
/-- At `__tls_get_addr`'s call: RSP the frame's offset `48`, RDI `SCRATCH`'s `tls_index`. -/
theorem wEntry_1_regs : wEntry.S1.reg .rsp = some (.ptr 0 48) ∧
    wEntry.S1.reg .rdi = some (.label (scratchLbl ++ "@TLSLD")) := by
  decide +kernel
sym_walk w16 := run code jt cuts c16.i c16.S
theorem w16_0 : edgeOk2 σ17 c16 c17 3 w16.S0 [] = true := by
  decide +kernel
theorem w16_0_cov : (c16.dirty ++ []).all (covered σ17 [] c16 c17) = true := by
  decide +kernel
sym_walk w17 := run code jt cuts c17.i c17.S
theorem w17_0 : edgeOk2 σ18 c17 c18 4 w17.S0 [(0, 56, 64)] = true := by
  decide +kernel
theorem w17_0_cov : (c17.dirty ++ [(0, 56, 64)]).all (covered σ18 [] c17 c18) = true := by
  decide +kernel
sym_walk w18 := run code jt cuts c18.i c18.S
theorem w18_0 : edgeOk2 σ19 c18 c19 6 w18.S0 [] = true := by
  decide +kernel
theorem w18_0_cov : (c18.dirty ++ []).all (covered σ19 [] c18 c19) = true := by
  decide +kernel
sym_walk w19 := run code jt cuts c19.i c19.S
theorem w19_0 : edgeOk2 σ20 c19 c20 8 w19.S0 [(0, 80, 88)] = true := by
  decide +kernel
theorem w19_0_cov : (c19.dirty ++ [(0, 80, 88)]).all (covered σ20 [] c19 c20) = true := by
  decide +kernel
sym_walk w20 := run code jt cuts c20.i c20.S
theorem w20_0 : edgeOk2 [(35, .var 4)] c20 c29 17 w20.S0 [] = true := by
  decide +kernel
theorem w20_0_cov : (c20.dirty ++ []).all (covered [(35, .var 4)] [] c20 c29) = true := by
  decide +kernel
sym_walk wHead := run code jt cuts c29.i c29.S
/-- The head's divisions: RAX the view's length (its low half for `divl`), RDI the chunk, RDX `0`; the
first leaf at `panic_const_div_by_zero`'s site with the chunk `0`. -/
theorem wHead_regs : wHead.S1.reg .rax = some (.un .trunc .W32 (.load 5 16 8)) ∧
    wHead.S1.reg .rdi = some (.load 5 8 8) ∧ wHead.S1.reg .rdx = some (.lit 0) ∧
    wHead.S2.reg .rax = some (.load 5 16 8) ∧ wHead.S2.reg .rdi = some (.load 5 8 8) ∧
    wHead.S2.reg .rdx = some (.lit 0) ∧ wHead.S0.reg .rsp = some (.ptr 0 56) := by
  decide +kernel
sym_walk wD64 := run code jt cuts 44 (afterDiv 50 51 wHead.S2)
theorem wD64_1 : edgeOk2 σ69 c29 c69 17 wD64.S1 [] = true := by
  decide +kernel
theorem wD64_1_cov : (c29.dirty ++ []).all (covered σ69 [] c29 c69) = true := by
  decide +kernel
sym_walk wD32 := run code jt cuts 62 (afterDiv 50 51 wHead.S1)
theorem wD32_0 : edgeOk2 σ69 c29 c69 17 wD32.S0 [] = true := by
  decide +kernel
theorem wD32_0_cov : (c29.dirty ++ []).all (covered σ69 [] c29 c69) = true := by
  decide +kernel
sym_walk w69 := run code jt cuts c69.i c69.S
theorem w69_0 : edgeOk2 σ194 c69 c194 17 w69.S0 [] = true := by
  decide +kernel
theorem w69_0_cov : (c69.dirty ++ []).all (covered σ194 [] c69 c194) = true := by
  decide +kernel
theorem w69_1 : edgeOk2 σ223 c69 c223 17 w69.S1 [(0, 72, 144)] = true := by
  decide +kernel
theorem w69_1_cov : (c69.dirty ++ [(0, 72, 144)]).all (covered σ223 [] c69 c223) = true := by
  decide +kernel
theorem w69_3 : edgeOk2 σD c69 c99 17 w69.S2 [(0, 72, 144)] = true := by
  decide +kernel
theorem w69_3_cov : (c69.dirty ++ [(0, 72, 144)]).all (covered σD [] c69 c99) = true := by
  decide +kernel
theorem w69_2_rsp : w69.S2.reg .rsp = some (.ptr 0 56) := by
  decide +kernel
sym_walk w194 := run code jt cuts c194.i c194.S
theorem w194_0 : callOk2 [] [] [] c194 c210 17 w194.S0 [(0, 0, 48)] [] [] = true := by
  decide +kernel
theorem w194_0_cov : (c194.dirty ++ [(0, 0, 48)] ++ []).all (covered [] (exOf [] []) c194 c210) = true := by
  decide +kernel
/-- At the non-deferred `run_layers`' call: the table, the task's words and their count, no source, `log_d`,
and on the stack `num_ntts`, `deep_start`, `outer`, the task's index, no live rows. -/
theorem w194_0_regs : w194.S0.reg .rsp = some (.ptr 0 0) ∧ w194.S0.reg .rdi = some (.load 6 24 8) ∧
    w194.S0.reg .rsi = some (.var 37) ∧ w194.S0.reg .rdx = some (.var 38) ∧ w194.S0.reg .rcx = some (.lit 0) ∧
    w194.S0.reg .r9 = some (.load 11 0 8) ∧
    w194.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .load 12 0 8⟩, ⟨0, 16, 8, .load 13 0 8⟩, ⟨0, 24, 8, .load 14 0 8⟩,
      ⟨0, 32, 8, .var 39⟩, ⟨0, 40, 8, .lit 0⟩] := by
  decide +kernel
sym_walk w210 := run code jt cuts c210.i c210.S
theorem w210_0 : edgeOk2 [] c210 c25 17 w210.S0 [] = true := by
  decide +kernel
theorem w210_0_cov : (c210.dirty ++ []).all (covered [] [] c210 c25) = true := by
  decide +kernel
theorem w210_1 : edgeOk2 σ215 c210 c215 17 w210.S0 [] = true := by
  decide +kernel
theorem w210_1_cov : (c210.dirty ++ []).all (covered σ215 [] c210 c215) = true := by
  decide +kernel
/-- The sink's data word: `0` exactly when there is no sink. -/
theorem w210_rdi : w210.S0.reg .rdi = some (.load 15 0 8) := by
  decide +kernel
sym_walk w215 := run code jt cuts c215.i c215.S
theorem w215_0 : edgeOk2 σ216 c215 c216 18 w215.S0 [] = true := by
  decide +kernel
theorem w215_0_cov : (c215.dirty ++ []).all (covered σ216 [] c215 c216) = true := by
  decide +kernel
sym_walk w216 := run code jt cuts c216.i c216.S
theorem w216_0 : callOk2 [] [] [] c216 c222 17 w216.S0 [(0, 48, 56)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w216_0_cov : (c216.dirty ++ [(0, 48, 56)] ++ [(0, 0, 48)]).all (covered [] (exOf [] []) c216 c222) = true := by
  decide +kernel
/-- At the non-deferred sink's call: its environment, the first row, the task's words and their count. -/
theorem w216_0_regs : w216.S0.reg .rsp = some (.ptr 0 48) ∧ w216.S0.reg .rdi = some (.var 44) ∧
    w216.S0.reg .rsi = some firstS ∧ w216.S0.reg .rdx = some (.var 37) ∧ w216.S0.reg .rcx = some (.var 38) ∧
    w216.S0.reg .rax = some (.var 45) := by
  decide +kernel
sym_walk w222 := run code jt cuts c222.i c222.S
theorem w222_0 : edgeOk2 [] c222 c25 17 w222.S0 [] = true := by
  decide +kernel
theorem w222_0_cov : (c222.dirty ++ []).all (covered [] [] c222 c25) = true := by
  decide +kernel
sym_walk w25 := run code jt cuts c25.i c25.S
theorem w25_0 : exitOk 208 c25.toCut w25.S0 (.var 16) [] = true := by
  decide +kernel
theorem w25_1 : edgeOk2 σ29 c25 c29 17 w25.S1 [] = true := by
  decide +kernel
theorem w25_1_cov : (c25.dirty ++ []).all (covered σ29 [] c25 c29) = true := by
  decide +kernel
sym_walk w223 := run code jt cuts c223.i c223.S
theorem w223_1 : callOk2 [] [] [] c223 c229 17 w223.S1 [(0, 48, 56)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w223_1_cov : (c223.dirty ++ [(0, 48, 56)] ++ [(0, 0, 48)]).all (covered [] (exOf [] []) c223 c229) = true := by
  decide +kernel
/-- At `register`'s call: RDI the cell. -/
theorem w223_1_regs : w223.S1.reg .rsp = some (.ptr 0 48) ∧ w223.S1.reg .rdi = some (.var 24) := by
  decide +kernel
theorem w223_0_rsp : w223.S0.reg .rsp = some (.ptr 0 56) := by
  decide +kernel
sym_walk w229 := run code jt cuts c229.i c229.S
theorem w229_0 : edgeOk2 [] c229 c99 17 w229.S0 [(7, 32, 33)] = true := by
  decide +kernel
theorem w229_0_cov : (c229.dirty ++ [(7, 32, 33)]).all (covered [] [] c229 c99) = true := by
  decide +kernel
/-- The state byte's write: `0`, alive. -/
theorem w229_state : findWrite 7 32 w229.S0.mem = some (.lit 0, 0) ∧ w229.S0.reg .rsp = some (.ptr 0 56) := by
  decide +kernel
sym_walk w99 := run code jt cuts c99.i c99.S
theorem w99_0 : edgeOk2 σ157 c99 c157 17 w99.S0 [(0, 96, 104), (7, 0, 8)] = true := by
  decide +kernel
theorem w99_0_cov : (c99.dirty ++ [(0, 96, 104), (7, 0, 8)]).all (covered σ157 [] c99 c157) = true := by
  decide +kernel
theorem w99_2 : edgeOk2 σ233 c99 c233 17 w99.S2 [(0, 96, 104), (7, 0, 8)] = true := by
  decide +kernel
theorem w99_2_cov : (c99.dirty ++ [(0, 96, 104), (7, 0, 8)]).all (covered σ233 [] c99 c233) = true := by
  decide +kernel
theorem w99_3 : edgeOk2 σ122 c99 c122 17 w99.S2 [(0, 96, 104), (7, 0, 8)] = true := by
  decide +kernel
theorem w99_3_cov : (c99.dirty ++ [(0, 96, 104), (7, 0, 8)]).all (covered σ122 [] c99 c122) = true := by
  decide +kernel
/-- The borrow flag's write: `-1`. -/
theorem w99_flag : (List.range 8).all (fun i ↦ findWrite 7 i w99.S0.mem == some (.lit m1, i) &&
    findWrite 7 i w99.S2.mem == some (.lit m1, i)) = true := by
  decide +kernel
sym_walk w233 := run code jt cuts c233.i c233.S
theorem w233_0 : callOk2 [] [] [] c233 c240 17 w233.S0 [(0, 48, 72)] [(0, 0, 48), (7, 8, 24)] [] = true := by
  decide +kernel
theorem w233_0_cov : (c233.dirty ++ [(0, 48, 72)] ++ [(0, 0, 48), (7, 8, 24)]).all (covered [] (exOf [] []) c233 c240) = true := by
  decide +kernel
/-- At `do_reserve_and_handle`'s call: RDI the cell's `RawVecInner`, RSI the length, RDX the lines to add,
RCX and R8 a line's alignment and size. -/
theorem w233_0_regs : w233.S0.reg .rsp = some (.ptr 0 48) ∧ w233.S0.reg .rdi = some (.var 41) ∧
    w233.S0.reg .rsi = some (.var 48) ∧ w233.S0.reg .rdx = some (.bin .sub .W64 (.var 53) (.var 48)) ∧
    w233.S0.reg .rcx = some (.lit 64) ∧ w233.S0.reg .r8 = some (.lit 64) := by
  decide +kernel
sym_walk w240 := run code jt cuts c240.i c240.S
theorem w240_0 : edgeOk2 [(58, .load 7 24 8)] c240 c122 17 w240.S0 [] = true := by
  decide +kernel
theorem w240_0_cov : (c240.dirty ++ []).all (covered [(58, .load 7 24 8)] [] c240 c122) = true := by
  decide +kernel
sym_walk w122 := run code jt cuts c122.i c122.S
theorem w122_0 : edgeOk2 σ146' c122 c146 17 w122.S0 [] = true := by
  decide +kernel
theorem w122_0_cov : (c122.dirty ++ []).all (covered σ146' [] c122 c146) = true := by
  decide +kernel
theorem w122_1 : callOk2 [(52, .load 7 16 8)] [] [] c122 c139 17 w122.S1 [(0, 48, 72)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w122_1_cov : (c122.dirty ++ [(0, 48, 72)] ++ [(0, 0, 48)]).all (covered [(52, .load 7 16 8)] (exOf [] []) c122 c139) = true := by
  decide +kernel
/-- At `memset`'s call: RDI the first new line, RSI `0`, RDX the bytes of the new lines but the last. -/
theorem w122_1_regs : w122.S1.reg .rsp = some (.ptr 0 48) ∧
    w122.S1.reg .rdi = some (.bin .add .W64 (.load 7 16 8) (.bin .shl .W64 (.var 58) (.lit 6))) ∧
    w122.S1.reg .rsi = some (.lit 0) ∧
    w122.S1.reg .rdx = some (.bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.var 48)) (.var 53)) (.lit 6)) := by
  decide +kernel
sym_walk w139 := run code jt cuts c139.i c139.S
theorem w139_0 : edgeOk2 σ146 c139 c146 17 w139.S0 [] = true := by
  decide +kernel
theorem w139_0_cov : (c139.dirty ++ []).all (covered σ146 [] c139 c146) = true := by
  decide +kernel
sym_walk w146 := run code jt cuts c146.i c146.S
theorem w146_0 : edgeOk2 [(53, .bin .add .W64 (.var 55) (.lit 1))] c146 c152 17 w146.S0 [(17, 0, 64)] = true := by
  decide +kernel
theorem w146_0_cov : (c146.dirty ++ []).all (covered [(53, .bin .add .W64 (.var 55) (.lit 1))] [] c146 c152) = true := by
  decide +kernel
/-- The last new line's 64 bytes: `0`. -/
theorem w146_zero : (List.range 64).all (fun i ↦ findWrite 17 i w146.S0.mem == some (.lit 0, i % 8)) = true := by
  decide +kernel
sym_walk w152 := run code jt cuts c152.i c152.S
theorem w152_0 : edgeOk2 [(56, .bin .shl .W64 (.var 53) (.lit 3))] c152 c157 17 w152.S0 [(7, 24, 32)] = true := by
  decide +kernel
theorem w152_0_cov : (c152.dirty ++ [(7, 24, 32)]).all (covered [(56, .bin .shl .W64 (.var 53) (.lit 3))] [] c152 c157) = true := by
  decide +kernel
/-- The length's write: the new length. -/
theorem w152_len : (List.range 8).all (fun i ↦ findWrite 7 (24 + i) w152.S0.mem == some (.var 53, i)) = true := by
  decide +kernel
sym_walk w157 := run code jt cuts c157.i c157.S
theorem w157_1 : callOk2 [(52, .load 7 16 8)] [] [] c157 c180 17 w157.S1 [(0, 0, 48)] [] [] = true := by
  decide +kernel
theorem w157_1_cov : (c157.dirty ++ [(0, 0, 48)] ++ []).all (covered [(52, .load 7 16 8)] (exOf [] []) c157 c180) = true := by
  decide +kernel
/-- At the deferred `run_layers`' call: the table, the lines' buffer, the task's words as its length, the
task's words as the source, `log_d`, and on the stack `num_ntts`, `deep_start`, `outer`, the task's index,
no live rows; the first leaf at `slice_index_fail`'s site. -/
theorem w157_1_regs : w157.S1.reg .rsp = some (.ptr 0 0) ∧ w157.S1.reg .rdi = some (.var 65) ∧
    w157.S1.reg .rsi = some (.load 7 16 8) ∧ w157.S1.reg .rdx = some (.var 47) ∧
    w157.S1.reg .rcx = some (.var 37) ∧ w157.S1.reg .r8 = some (.var 38) ∧ w157.S1.reg .r9 = some (.load 11 0 8) ∧
    w157.S1.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .load 12 0 8⟩, ⟨0, 16, 8, .load 13 0 8⟩, ⟨0, 24, 8, .load 14 0 8⟩,
      ⟨0, 32, 8, .var 39⟩, ⟨0, 40, 8, .lit 0⟩] ∧ w157.S0.reg .rsp = some (.ptr 0 56) := by
  decide +kernel
sym_walk w180 := run code jt cuts c180.i c180.S
theorem w180_0 : edgeOk2 [] c180 c22 17 w180.S0 [] = true := by
  decide +kernel
theorem w180_0_cov : (c180.dirty ++ []).all (covered [] [] c180 c22) = true := by
  decide +kernel
theorem w180_1 : edgeOk2 σ185 c180 c185 17 w180.S0 [] = true := by
  decide +kernel
theorem w180_1_cov : (c180.dirty ++ []).all (covered σ185 [] c180 c185) = true := by
  decide +kernel
theorem w180_rdi : w180.S0.reg .rdi = some (.load 15 0 8) := by
  decide +kernel
sym_walk w185 := run code jt cuts c185.i c185.S
theorem w185_0 : edgeOk2 σ216 c185 c186 18 w185.S0 [] = true := by
  decide +kernel
theorem w185_0_cov : (c185.dirty ++ []).all (covered σ216 [] c185 c186) = true := by
  decide +kernel
sym_walk w186 := run code jt cuts c186.i c186.S
theorem w186_0 : callOk2 [] [] [] c186 c192 17 w186.S0 [(0, 48, 56)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w186_0_cov : (c186.dirty ++ [(0, 48, 56)] ++ [(0, 0, 48)]).all (covered [] (exOf [] []) c186 c192) = true := by
  decide +kernel
/-- At the deferred sink's call: its environment, the first row, the lines' buffer, the task's words' count. -/
theorem w186_0_regs : w186.S0.reg .rsp = some (.ptr 0 48) ∧ w186.S0.reg .rdi = some (.var 44) ∧
    w186.S0.reg .rsi = some firstS ∧ w186.S0.reg .rdx = some (.var 52) ∧ w186.S0.reg .rcx = some (.var 47) ∧
    w186.S0.reg .rax = some (.var 45) := by
  decide +kernel
sym_walk w192 := run code jt cuts c192.i c192.S
theorem w192_0 : edgeOk2 [] c192 c22 17 w192.S0 [] = true := by
  decide +kernel
theorem w192_0_cov : (c192.dirty ++ []).all (covered [] [] c192 c22) = true := by
  decide +kernel
sym_walk w22 := run code jt cuts c22.i c22.S
theorem w22_0 : edgeOk2 [] c22 c25 17 w22.S0 [(7, 0, 8)] = true := by
  decide +kernel
theorem w22_0_cov : (c22.dirty ++ [(7, 0, 8)]).all (covered [] [] c22 c25) = true := by
  decide +kernel
/-- The borrow flag's write: the flag plus one. -/
theorem w22_flag : (List.range 8).all (fun i ↦ findWrite 7 i w22.S0.mem ==
    some (.bin .add .W64 (.load 7 0 8) (.lit 1), i)) = true := by
  decide +kernel
-- The calls of `slice_index_fail`, `panic_already_borrowed`, `panic_access_error` and
-- `panic_const_div_by_zero`.
sym_walk wS258 := run code jt [] 258 stopS
sym_walk wS261 := run code jt [] 261 stopS
sym_walk wS264 := run code jt [] 264 stopS
sym_walk wS267 := run code jt [] 267 stopS

end

end ProverX64V3Clmul.Ntt.Deep
