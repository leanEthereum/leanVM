module

public import ProverX64V3Clmul.Ntt.Transform.Walks
public meta import ProverX64V3Clmul.Ntt.Transform.Walks

/-!
# `transform`'s passes: the walks between its cuts from `c196` on

Each walk from a cut of `Ntt.Transform.Cuts` (directive 196 on) to the next cuts, the calls and the
stops, checked by the kernel, and each leaf's edge (`edgeOk2`), call (`callOk2`, `__tls_get_addr`'s
result RAX the ghost `30`; `replicate`'s, none) or return (`exitOk`). The segments between
`c291` and `c427`, `c439` and `c816` (the gathered passes' loop, `Ntt.Transform.Walks3`), `c926` and `c1158`, `c1022` and `c1158`, `c1231` and `c1417` are
not walked (`Ntt.Transform.Segs`). The divisions continued from `step_div`'s or `step_divw`'s state
(`afterDiv`):

| directive | form | ghosts | from | continued by |
| --- | --- | --- | --- | --- |
| 233 | `divw %di` | 56, 57 | `w196` | `w234` |
| 278 | `divl %r10d` | 58, 59 | `w234` | `w279` to `c291` |
| 272 | `divq %r10` | 60, 61 | `w234` | `w273` to `c291` |
| 1009, 974 | `divl %ecx`, `divq %rcx` | 70 to 77 | `w842` | `w1010a`, `w975a`, `w1010b`, `w975b` to `c1022` |
| 1218, 1213 | `divl %ecx`, `divq %rcx` | 70 to 73 | `w1160` | `w1219`, `w1214` to `c1231` |

`replicate`'s call clobbers XMM0, whose two words the code then stores in the source (the `Replicas`
source's unused words): the walk from `c841` starts with XMM0's eight lanes the machine's (`c841v`,
`Sym.vreg`), which the edge to `c842` names as the ghosts `37`, `38` and `87` to `92`. The leaves at the
calls of stop entries are stops.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

set_option Elab.async false

@[expose] public section

/-- Lane `i` of the vector register `r` in the state `S` (`0` if unknown). -/
def vregV (S : SState) (r : RegMm) (i : Nat) : Sym := ((S.vreg r).bind (·[i]?)).getD (.lit 0)

/-- Where a walk that writes the source writes: the frame and the source's 32 bytes. -/
def limS : List (Nat × Nat × Nat) := limF ++ [(3, 0, 32)]

/-- Where the return writes: the frame and the result's 48 bytes. -/
def limR : List (Nat × Nat × Nat) := limF ++ [(4, 0, 48)]

/-! ## `.L…_36` (`c196`) to the transpose's head (`c291`) -/

sym_walk w196 := run code jt cuts c196.i c196.S

sym_walk w234 := run code jt cuts 234 (afterDiv 56 57 w196.S6)

sym_walk w279 := run code jt cuts 279 (afterDiv 58 59 w234.S1)

sym_walk w273 := run code jt cuts 273 (afterDiv 60 61 w234.S2)

/-- The ghosts `__tls_get_addr`'s call into `c291` names: R14 the task count, the closure's values
(`tlmWords`). -/
def σ291 (S : SState) : List (Nat × Sym) :=
  [(31, regV S .r14), (62, memV S 0 128), (63, memV S 0 152), (64, memV S 0 192), (65, memV S 0 208),
    (66, memV S 0 216), (67, memV S 0 224), (68, memV S 0 232), (69, memV S 0 352), (78, memV S 0 360),
    (79, memV S 0 200)]

/-- `__tls_get_addr`'s call into `c291`. -/
theorem w279_0 : callOk2 (σ291 w279.S0) [(.rax, 30)] [] c196 c291 7 w279.S0 limF [] [] = true := by
  decide +kernel

theorem w273_0 : callOk2 (σ291 w273.S0) [(.rax, 30)] [] c196 c291 7 w273.S0 limF [] [] = true := by
  decide +kernel

/-- `w196`'s and `w234`'s leaves: RSP 8 into the frame at the panics and the divisions; `4096` by
`num_ntts` in the window (233 `divw %di`), the window's rows by the tasks' rows (278 `divl %r10d`, 272
`divq %r10`), RDX zero. -/
theorem w196_regs : w196.S0.reg .rsp = some (.ptr 0 8) ∧ w196.S1.reg .rsp = some (.ptr 0 8) ∧
    w196.S2.reg .rsp = some (.ptr 0 8) ∧ w196.S3.reg .rsp = some (.ptr 0 8) ∧
    w196.S4.reg .rsp = some (.ptr 0 8) ∧ w196.S5.reg .rsp = some (.ptr 0 8) ∧
    w196.S6.reg .rsp = some (.ptr 0 8) ∧ w196.S6.reg .rdx = some (.lit 0) ∧
    w196.S6.reg .rdi = some (.load 1 16 8) ∧ w234.S0.reg .rsp = some (.ptr 0 8) ∧
    w234.S1.reg .rsp = some (.ptr 0 8) ∧ w234.S1.reg .rdx = some (.lit 0) ∧
    w234.S2.reg .rsp = some (.ptr 0 8) ∧ w234.S2.reg .rdx = some (.lit 0) ∧
    w234.S1.reg .r10 = w234.S2.reg .r10 := by
  decide +kernel

/-- `log_d - start`, the shift count of the walks from `c196`. -/
def mS : Sym := .bin .and .W32 (.bin .sub .W64 (.var 21) (.var 2)) (.lit 63)

/-- The message's rows, `1 << (log_d - start)`. -/
def rowsS : Sym := .bin .shl .W64 (.lit 1) mS

/-- `4096 / num_ntts` (the low 16 bits of ghost `56`, 233's quotient) rounded down to a power of two. -/
def ppS : Sym := .bin .shr .W64 (.lit 9223372036854775808) (.un .clz .W64 (.un (.zext .W16) .W32 (.var 56)))

/-- A tile's rows: the message's rows, at most `ppS`. -/
def tileS : Sym := .ite (.cmp .ult .W64 rowsS ppS) rowsS ppS

/-- The ghosts of `__tls_get_addr`'s call into `c291`, R14 the task count `r14`. -/
def σ291v (r14 : Sym) : List (Nat × Sym) :=
  [(31, r14), (62, .bin .sub .W64 (.load 1 16 8) (.load 3 24 8)), (63, tileS),
    (64, .ite (.not (.cmp .ult .W64 (.bin .shl .W64 (.load 1 16 8) mS) (.lit 8388608))) (.lit 1) (.lit 0)),
    (65, rowsS), (66, .load 1 0 8), (67, .bin .mul .W64 tileS (.load 1 16 8)), (68, .bin .shl .W64 (.load 1 16 8) mS),
    (69, .load 3 8 8), (78, .load 3 16 8), (79, .load 1 16 8)]

/-- The task count from a division's quotient `q` and remainder `r`: `q + 1 - (r < 1)`. -/
def r14S (q r : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 q (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 r (.lit 1)) (.lit 1) (.lit 0))

/-- The walks' registers at the divisions from `c196`: 233's AX `4096` over the lanes' rows, 278's and 272's
dividend `num_ntts << (log_d - start)` and divisor a tile's words; the ghosts of the calls into `c291`. -/
theorem w196_div : w196.S6.reg .rax = some (.bin .merge .W16 (.bin .shl .W64 (.load 3 24 8) mS) (.lit 4096)) ∧
    w234.S1.reg .rax = some (.un .trunc .W32 (.bin .shl .W64 (.load 1 16 8) mS)) ∧
    w234.S2.reg .rax = some (.bin .shl .W64 (.load 1 16 8) mS) ∧
    w234.S1.reg .r10 = some (.bin .mul .W64 tileS (.load 1 16 8)) ∧
    σ291 w279.S0 = σ291v (r14S (.un .trunc .W32 (.var 58)) (.var 59)) ∧
    σ291 w273.S0 = σ291v (r14S (.var 60) (.var 61)) := by
  decide +kernel

/-- The divisions from `c196`: 233 (`divw %di`), 278 (`divl %r10d`), 272 (`divq %r10`). -/
theorem code_div196 : code[233]? = some (divwDir .rdi) ∧ code[278]? = some (divDir .W32 .r10) ∧
    code[272]? = some (divDir .W64 .r10) := by
  decide +kernel

/-- `c196`'s state reads none of its divisions' ghosts, 56 to 61. -/
theorem c196_free : stFree (some 56) c196.S = true ∧ stFree (some 57) c196.S = true ∧
    stFree (some 58) c196.S = true ∧ stFree (some 59) c196.S = true ∧ stFree (some 60) c196.S = true ∧
    stFree (some 61) c196.S = true := by
  decide +kernel

/-! ## The transpose's end (`c427`) to the gathered passes (`c430`) -/

sym_walk w427 := run code jt cuts c427.i c427.S

/-- The source's tag `1` (`InPlace`), written at 428. -/
theorem w427_0 : edgeOk2 [(32, .lit 1)] c427 c430 7 w427.S0 limS = true := by
  decide +kernel

/-! ## `.L…_75` (`c430`) to the passes' dispatch (`c439`) or `.L…_137` (`c820`) -/

sym_walk w430 := run code jt cuts c430.i c430.S

theorem w430_0 : edgeOk2 [(33, .var 32)] c430 c820 7 w430.S0 limF = true := by
  decide +kernel

theorem w430_1 : callOk2 [] [(.rax, 30)] [] c430 c439 7 w430.S1 limF [] [] = true := by
  decide +kernel

/-- `w430`'s leaves' conditions: to `c820` when `max(par_log, log_d - deep)` (ghost `25`) is at most `start`, else
`__tls_get_addr`'s call. -/
def cond430 : SBool := .or (.cmp .ult .W64 (.var 25) (.var 2)) (.cmp .eq .W64 (.var 25) (.var 2))

theorem w430_leaves : run code jt cuts c430.i c430.S =
    some [⟨[(cond430, true)], w430.S0, .at 820⟩, ⟨[(cond430, false)], w430.S1, .call "__tls_get_addr@PLT" 439⟩] := by
  rw [w430]
  decide +kernel

sym_walk w816 := run code jt cuts c816.i c816.S

theorem w816_0 : edgeOk2 [] c816 c820 7 w816.S0 limF = true := by
  decide +kernel

/-! ## `.L…_137` (`c820`): `replicate` (`c841`) or `.L…_142` (`c842`) -/

sym_walk w820 := run code jt cuts c820.i c820.S

/-- XMM0's lanes at a leaf into `c842`: the ghosts `37`, `38` and `87` to `92`. -/
def σmm0 (S : SState) : List (Nat × Sym) :=
  [(37, vregV S .mm0 0), (38, vregV S .mm0 1)] ++ (List.range 6).map fun i ↦ (87 + i, vregV S .mm0 (2 + i))

/-- The edge into `c842`: the source's new tag (R14), its words `8` (RBX) and `16`, `24` (XMM0, `σmm0`). -/
def σ842 (S : SState) : List (Nat × Sym) :=
  [(34, regV S .r14), (35, regV S .rbx), (36, .var 33)] ++ σmm0 S

theorem w820_0 : callOk2 [(35, regV w820.S0 .rbx), (36, .var 33)] [] [] c820 c841 7 w820.S0 limF [] [] =
    true := by
  decide +kernel

theorem w820_1 : edgeOk2 (σ842 w820.S1) c820 c842 7 w820.S1 limF = true := by
  decide +kernel

theorem w820_2 : callOk2 [(35, regV w820.S2 .rbx), (36, .var 33)] [] [] c820 c841 7 w820.S2 limF [] [] =
    true := by
  decide +kernel

theorem w820_3 : edgeOk2 (σ842 w820.S3) c820 c842 7 w820.S3 limF = true := by
  decide +kernel

/-- `replicate`'s symbol. -/
def replicateLabel : String := "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6source9replicate"

/-- `w820`'s leaves: the source's tag `1` (`InPlace`), `replicate` on the window; the tag neither `1` nor `2`, to
`c842`; the tag `2` (`Message`), `replicate` with the message or to `c842`. -/
theorem w820_leaves : run code jt cuts c820.i c820.S = some
    [⟨[(.cmp .eq .W64 (.var 33) (.lit 1), true)], w820.S0, .call replicateLabel 841⟩,
     ⟨[(.not (.cmp .eq .W64 (.var 33) (.lit 2)), true), (.cmp .eq .W64 (.var 33) (.lit 1), false)], w820.S1,
       .at 842⟩,
     ⟨[(.or (.cmp .ult .W64 (.var 21) (.var 26)) (.cmp .eq .W64 (.var 21) (.var 26)), true),
       (.not (.cmp .eq .W64 (.var 33) (.lit 2)), false), (.cmp .eq .W64 (.var 33) (.lit 1), false)], w820.S2,
       .call replicateLabel 841⟩,
     ⟨[(.or (.cmp .ult .W64 (.var 21) (.var 26)) (.cmp .eq .W64 (.var 21) (.var 26)), false),
       (.not (.cmp .eq .W64 (.var 33) (.lit 2)), false), (.cmp .eq .W64 (.var 33) (.lit 1), false)], w820.S3,
       .at 842⟩] := by
  rw [w820]
  decide +kernel

/-- `replicate`'s call on the window: RDI the window's words, RSI their count, RCX that count `>> start`, RDX `0`
(no message), RSP the callee's return address's slot; R14 the tag at the edge to `c842`. -/
theorem w820_regs : w820.S0.reg .rdi = some (.load 1 0 8) ∧ w820.S0.reg .rsi = some (.load 1 8 8) ∧
    w820.S0.reg .rcx = some (.bin .shr .W64 (.load 1 8 8) (.var 2)) ∧ w820.S0.reg .rdx = some (.lit 0) ∧
    w820.S0.reg .rsp = some (.ptr 0 0) ∧ regV w820.S1 .r14 = .var 33 := by
  decide +kernel

/-- XMM0's eight lanes, the machine's. -/
def mm0V : List Sym := (List.range 8).map (.vreg .mm0 ·)

/-- `c841` with XMM0 the machine's (`mm0V`): a call's target names no vector register (`callOk2`). -/
def c841v : Cut2 := { c841 with vregs := [(.mm0, mm0V)] }

sym_walk w841 := run code jt cuts c841v.i c841v.S

/-- The edge into `c842`: the new tag `0` (R14), XMM0's lanes. -/
def σ841 (S : SState) : List (Nat × Sym) := (34, regV S .r14) :: σmm0 S

theorem w841_0 : edgeOk2 (σ841 w841.S0) c841v c842 7 w841.S0 limF = true := by
  decide +kernel

theorem w841_r14 : regV w841.S0 .r14 = .lit 0 := by
  decide +kernel

/-! ## `.L…_142` (`c842`): `with_message` (`c926`), the deep pass (`c1022`) or `.L…_190` (`c1160`) -/

sym_walk w842 := run code jt cuts c842.i c842.S

/-- The edge out of `c842`: the source's tag the new one, the defer flag (RBP), the sink's vtable (R13). -/
def σ926 (S : SState) : List (Nat × Sym) := [(36, .var 34), (40, regV S .rbp), (41, regV S .r13)]

theorem w842_0 : edgeOk2 (σ926 w842.S0) c842 c1160 7 w842.S0 limS = true := by
  decide +kernel

theorem w842_3 : edgeOk2 (σ926 w842.S3) c842 c926 7 w842.S3 limS = true := by
  decide +kernel

theorem w842_7 : edgeOk2 (σ926 w842.S7) c842 c926 7 w842.S7 limS = true := by
  decide +kernel

sym_walk w1010a := run code jt cuts 1010 (afterDiv 70 71 w842.S2)

sym_walk w975a := run code jt cuts 975 (afterDiv 72 73 w842.S2)

sym_walk w1010b := run code jt cuts 1010 (afterDiv 74 75 w842.S6)

sym_walk w975b := run code jt cuts 975 (afterDiv 76 77 w842.S6)

/-- `__tls_get_addr`'s call into `c1022`: R14 the task count. -/
def σ1022 (S : SState) : List (Nat × Sym) :=
  (31, regV S .r14) :: (150, memV S 0 40) :: (151, memV S 0 48) :: (152, memV S 0 56) :: (153, memV S 0 208) ::
    (154, memV S 0 568) :: (155, memV S 0 192) :: (156, memV S 0 200) :: (157, memV S 0 296) ::
    (158, memV S 0 304) :: (159, memV S 0 408) :: σ926 S

theorem w1010a_0 : callOk2 (σ1022 w1010a.S0) [(.rax, 30)] [] c842 c1022 7 w1010a.S0 limS [] [] = true := by
  decide +kernel

theorem w975a_0 : callOk2 (σ1022 w975a.S0) [(.rax, 30)] [] c842 c1022 7 w975a.S0 limS [] [] = true := by
  decide +kernel

theorem w1010b_0 : callOk2 (σ1022 w1010b.S0) [(.rax, 30)] [] c842 c1022 7 w1010b.S0 limS [] [] = true := by
  decide +kernel

theorem w975b_0 : callOk2 (σ1022 w975b.S0) [(.rax, 30)] [] c842 c1022 7 w975b.S0 limS [] [] = true := by
  decide +kernel

/-- `min(a, max_g)` (ghost `27`, `cmovae`). -/
def dkMinS (a : Sym) : Sym := .ite (.not (.cmp .ult .W64 a (.var 27))) (.var 27) a

/-- The deep pass's layers a task, `max(dkMinS a, log_d - deep_start)` (`cmovbe`). -/
def dkMaxS (a : Sym) : Sym :=
  .ite (.or (.cmp .ult .W64 (dkMinS a) (.bin .sub .W64 (.var 21) (.var 26)))
      (.cmp .eq .W64 (dkMinS a) (.bin .sub .W64 (.var 21) (.var 26))))
    (.bin .sub .W64 (.var 21) (.var 26)) (dkMinS a)

/-- The deep pass's chunk, `num_ntts << dkMaxS a` words. -/
def dkChunkS (a : Sym) : Sym := .bin .shl .W64 (.var 29) (.bin .and .W32 (.un .trunc .W32 (dkMaxS a)) (.lit 63))

/-- `log_d - par_log`, the deep pass's bound from `2^12` rows on. -/
def dkA2S : Sym := .bin .sub .W64 (.var 21) parS

/-- `log_d ≤ deep_start`: no deep pass. -/
def le26B : SBool := .or (.cmp .ult .W64 (.var 21) (.var 26)) (.cmp .eq .W64 (.var 21) (.var 26))

/-- The source's new tag is not `2` (`Message`). -/
def tag2B : SBool := .not (.cmp .eq .W64 (.var 34) (.lit 2))

/-- `log_d < 12`. -/
def lt12B : SBool := .cmp .ult .W64 (.var 21) (.lit 12)

/-- `x` is zero (`test`). -/
def chunkZB (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- The window's length and `x` are below `2^32` (`or; shr $32`). -/
def chunk32B (x : Sym) : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) x) (.lit 32)) (.lit 0)

/-- The deep pass's shift, `dkMaxS a` masked to `6` bits. -/
def dkShiftS (a : Sym) : Sym := .bin .and .W32 (.un .trunc .W32 (dkMaxS a)) (.lit 63)

/-- The sink's environment if the deep pass hands rows over itself (`0 < deep_start < log_d`, `test` of the two
flags' bytes), else `0`. -/
def dkSinkS : Sym :=
  .ite (.not (.cmp .eq .W8 (.bin .and .W8 (setS (.reg .rcx) nz26B) (setS (.reg .rax) lt26B)) (.lit 0))) (.var 9)
    (.lit 0)

/-- The deep pass's job's values at `__tls_get_addr`'s call into `c1022` (`σ1022`'s ghosts `150` to `159`), with
`a` the task's layers' bound (`log_d` or `log_d - par_log`): the window's header's words `0` and `8`, the chunk,
the first task (`first_row >> shift`), `outer` (`log_d - log_task`), `log_task`, the sink's environment and vtable,
the defer flag's byte. -/
def dpJobS (a : Sym) : List (Nat × Sym) :=
  [(150, .load 1 0 8), (151, dkChunkS a), (152, .load 1 8 8), (153, .bin .shr .W64 (.load 1 24 8) (dkShiftS a)),
    (154, dkChunkS a), (155, .bin .sub .W64 (.var 21) (dkMaxS a)), (156, dkMaxS a), (157, dkSinkS),
    (158, .load 6 0 8), (159, .un .trunc .W8 rbpS)]

/-- `w842`'s leaves: no deep pass (to `c1160`); below `2^12` rows, the panic at 1559 (the chunk zero), the
divisions of the window's length by the chunk (1009 `divl %ecx`, 974 `divq %rcx`), `with_message` (`c926`, the tag
`2`); from `2^12` rows, the panic at 1538 (`next_power_of_two` overflows) and the same with `par_log` in the
chunk. -/
theorem w842_leaves : run code jt cuts c842.i c842.S = some
    [⟨[(le26B, true)], w842.S0, .at 1160⟩,
     ⟨[(chunkZB (dkChunkS (.var 21)), true), (tag2B, true), (lt12B, true), (le26B, false)], w842.S1, .at 1559⟩,
     ⟨[(chunk32B (dkChunkS (.var 21)), true), (chunkZB (dkChunkS (.var 21)), false), (tag2B, true), (lt12B, true),
       (le26B, false)], w842.S2, .stuck 1009⟩,
     ⟨[(chunk32B (dkChunkS (.var 21)), false), (chunkZB (dkChunkS (.var 21)), false), (tag2B, true),
       (lt12B, true), (le26B, false)], w842.S2, .stuck 974⟩,
     ⟨[(tag2B, false), (lt12B, true), (le26B, false)], w842.S3, .at 926⟩,
     ⟨[(chunkZB npoS, true), (lt12B, false), (le26B, false)], w842.S4, .at 1538⟩,
     ⟨[(chunkZB (dkChunkS dkA2S), true), (tag2B, true), (chunkZB npoS, false), (lt12B, false), (le26B, false)],
       w842.S5, .at 1559⟩,
     ⟨[(chunk32B (dkChunkS dkA2S), true), (chunkZB (dkChunkS dkA2S), false), (tag2B, true),
       (chunkZB npoS, false), (lt12B, false), (le26B, false)], w842.S6, .stuck 1009⟩,
     ⟨[(chunk32B (dkChunkS dkA2S), false), (chunkZB (dkChunkS dkA2S), false), (tag2B, true),
       (chunkZB npoS, false), (lt12B, false), (le26B, false)], w842.S6, .stuck 974⟩,
     ⟨[(tag2B, false), (chunkZB npoS, false), (lt12B, false), (le26B, false)], w842.S7, .at 926⟩] := by
  rw [w842]
  decide +kernel

/-- The divisions from `c842`: RDX zero, RAX the window's length, RCX the chunk. -/
theorem w842_div : w842.S2.reg .rdx = some (.lit 0) ∧ w842.S2.reg .rax = some (.load 1 8 8) ∧
    w842.S2.reg .rcx = some (dkChunkS (.var 21)) ∧ w842.S6.reg .rdx = some (.lit 0) ∧
    w842.S6.reg .rax = some (.load 1 8 8) ∧ w842.S6.reg .rcx = some (dkChunkS dkA2S) := by
  decide +kernel

/-- The divisions from `c842`: 1009 (`divl %ecx`), 974 (`divq %rcx`). -/
theorem code_div842 : code[1009]? = some (divDir .W32 .rcx) ∧ code[974]? = some (divDir .W64 .rcx) := by
  decide +kernel

/-- `c842`'s state reads none of its divisions' ghosts, 70 to 77. -/
theorem c842_free : stFree (some 70) c842.S = true ∧ stFree (some 71) c842.S = true ∧
    stFree (some 72) c842.S = true ∧ stFree (some 73) c842.S = true ∧ stFree (some 74) c842.S = true ∧
    stFree (some 75) c842.S = true ∧ stFree (some 76) c842.S = true ∧ stFree (some 77) c842.S = true := by
  decide +kernel

/-! ## The deep pass's end (`c1158`) to the hand-over (`c1231`) and the return -/

sym_walk w1158 := run code jt cuts c1158.i c1158.S

theorem w1158_0 : edgeOk2 [] c1158 c1160 7 w1158.S0 limF = true := by
  decide +kernel

sym_walk w1160 := run code jt cuts c1160.i c1160.S

/-- No hand-over (`deep_start` at `log_d`): the result written, the return. -/
theorem w1160_ret : exitOk fsz c1160.toCut w1160.S3 (.var 16) limR = true := by
  decide +kernel

sym_walk w1219 := run code jt cuts 1219 (afterDiv 70 71 w1160.S2)

sym_walk w1214 := run code jt cuts 1214 (afterDiv 72 73 w1160.S2)

/-- The ghosts bound at `__tls_get_addr`'s call into `c1231`: the task count (R14) and the hand-over's job's
values in the frame (`hoEnvW`). -/
def hoσ (S : SState) : List (Nat × Sym) :=
  [(31, regV S .r14), (140, memV S 0 216), (141, memV S 0 224), (142, memV S 0 232), (143, memV S 0 328),
    (144, memV S 0 336), (145, memV S 0 128), (146, memV S 0 152)]

theorem w1219_0 : callOk2 (hoσ w1219.S0) [(.rax, 30)] [] c1160 c1231 7 w1219.S0 limF [] [] = true := by
  decide +kernel

theorem w1214_0 : callOk2 (hoσ w1214.S0) [(.rax, 30)] [] c1160 c1231 7 w1214.S0 limF [] [] = true := by
  decide +kernel

sym_walk w1417 := run code jt cuts c1417.i c1417.S

/-- The hand-over's end: the result written, the return. -/
theorem w1417_ret : exitOk fsz c1417.toCut w1417.S0 (.var 16) limR = true := by
  decide +kernel

/-- `__tls_get_addr`'s calls: RDI `IN_TASK`'s `tls_index`, RSP the callee's return address's slot. -/
theorem tls_regs : w279.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    w279.S0.reg .rsp = some (.ptr 0 0) ∧
    w273.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w273.S0.reg .rsp = some (.ptr 0 0) ∧
    w430.S1.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w430.S1.reg .rsp = some (.ptr 0 0) ∧
    w1010a.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    w1010a.S0.reg .rsp = some (.ptr 0 0) ∧
    w975a.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w975a.S0.reg .rsp = some (.ptr 0 0) ∧
    w1010b.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧
    w1010b.S0.reg .rsp = some (.ptr 0 0) ∧
    w975b.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w975b.S0.reg .rsp = some (.ptr 0 0) ∧
    w1219.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w1219.S0.reg .rsp = some (.ptr 0 0) ∧
    w1214.S0.reg .rdi = some (.label ProverAsm.Runtime.inTaskTlsIndexLabel) ∧ w1214.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel


/-- The defer flag (RBP) at the edges out of `c842`, as `ValPlan` names it. -/
theorem rbp_842 : regV w842.S0 .rbp = rbpS ∧ regV w1010a.S0 .rbp = rbpS ∧ regV w975a.S0 .rbp = rbpS ∧
    regV w1010b.S0 .rbp = rbpS ∧ regV w975b.S0 .rbp = rbpS := by
  decide +kernel

/-- R13 on `c842`'s edges out: the stack argument's word (`σ926`'s ghost `41`, the sink's vtable). -/
theorem r13_842 : regV w842.S0 .r13 = .load 6 0 8 ∧ regV w1010a.S0 .r13 = .load 6 0 8 ∧
    regV w975a.S0 .r13 = .load 6 0 8 ∧ regV w1010b.S0 .r13 = .load 6 0 8 ∧ regV w975b.S0 .r13 = .load 6 0 8 := by
  decide +kernel

/-- The deep pass's job's values at the four calls into `c1022`: with `a = log_d` below `2^12` rows, with
`a = log_d - par_log` from `2^12` rows. -/
theorem σ1022_job :
    σ1022 w1010a.S0 = (31, regV w1010a.S0 .r14) :: (dpJobS (.var 21) ++ σ926 w1010a.S0) ∧
    σ1022 w975a.S0 = (31, regV w975a.S0 .r14) :: (dpJobS (.var 21) ++ σ926 w975a.S0) ∧
    σ1022 w1010b.S0 = (31, regV w1010b.S0 .r14) :: (dpJobS dkA2S ++ σ926 w1010b.S0) ∧
    σ1022 w975b.S0 = (31, regV w975b.S0 .r14) :: (dpJobS dkA2S ++ σ926 w975b.S0) := by
  decide +kernel

/-! ## The returns' result words -/

/-- **The result's words a return writes** (region `4`): `log_d` (ghost `21`), `num_ntts` (`29`), `start`
(`2`), `deep_start` (`26`), `max_g` (`27`) at `0` to `32`, the defer flag's byte (`40`'s low byte) at `40`. -/
def ResW (S : SState) : Prop :=
  (∀ t < 8, findWrite 4 (0 + t) S.mem = some (.var 21, t)) ∧
    (∀ t < 8, findWrite 4 (8 + t) S.mem = some (.var 29, t)) ∧
    (∀ t < 8, findWrite 4 (16 + t) S.mem = some (.var 2, t)) ∧
    (∀ t < 8, findWrite 4 (24 + t) S.mem = some (.var 26, t)) ∧
    (∀ t < 8, findWrite 4 (32 + t) S.mem = some (.var 27, t)) ∧
    findWrite 4 40 S.mem = some (.un .trunc .W8 (.var 40), 0)

theorem w1160_resW : ResW w1160.S3 := by
  unfold ResW
  decide +kernel

theorem w1417_resW : ResW w1417.S0 := by
  unfold ResW
  decide +kernel

/-- The branch to `c1160`'s return: `deep_start` (ghost `26`) below `log_d` (`21`) and nonzero. -/
def cond1160 : List (SBool × Bool) :=
  [(.and (.not (.cmp .ult .W64 (.var 21) (.var 26))) (.not (.cmp .eq .W64 (.var 21) (.var 26))), true),
    (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0), false)]

/-- `c1160`'s return leaf. -/
def ret1160 : Leaf := ⟨cond1160, w1160.S3, .ret (.var 16)⟩

theorem w1160_retLeaf : ret1160 ∈ (run code jt cuts c1160.i c1160.S).getD [] := by
  rw [w1160]
  decide +kernel

/-- The hand-over's task count, `(4 · num_threads()).next_power_of_two()`: `1` below `1`, else
`(!0 >> lzcnt(4T - 1)) + 1`, `T` `TOPOLOGY`'s thread count (region `5`). -/
def npo4S : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .shl .W64 (.bin .add .W64 (.load 5 8 8) (.load 5 0 8)) (.lit 2)) (.lit 1)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615)
      (.un .clz .W64 (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.load 5 8 8) (.load 5 0 8)) (.lit 2))
        (.lit 18446744073709551615)))) (.lit 1))
    (.bin .add .W64 (.lit 0) (.lit 1))

/-- The hand-over's tasks' log, `bsr` of `npo4S` (or `0` when it is `0`). -/
def hoLogS : Sym := .ite (.cmp .eq .W64 npo4S (.lit 0)) npo4S (.un .bsr .W64 npo4S)

/-- The hand-over's rows a task, as a shift: `log_d ∸ hoLogS`. -/
def hoShiftS : Sym := .ite (.not (.cmp .ult .W64 (.var 21) hoLogS)) (.bin .sub .W64 (.var 21) hoLogS) (.lit 0)

/-- The hand-over's chunk, `num_ntts << hoShiftS` words. -/
def hoChunkS : Sym := .bin .shl .W64 (.var 29) hoShiftS

/-- The hand-over's job's values at `__tls_get_addr`'s call into `c1231` (`hoσ`'s ghosts `140` to `146`): the
window's header's words `0`, `8` and `24` (region `1`), the chunk, the sink's words (ghosts `9`, `41`), the shift. -/
def hoJobS : List (Nat × Sym) :=
  [(140, .load 1 0 8), (141, hoChunkS), (142, .load 1 8 8), (143, .var 9), (144, .var 41), (145, .load 1 24 8),
    (146, hoShiftS)]

theorem hoσ_job : (hoσ w1219.S0).tail = hoJobS ∧ (hoσ w1214.S0).tail = hoJobS := by
  decide +kernel

/-- R14 at the calls into `c1231`: the task count from the division's quotient and remainder (`r14S`). -/
theorem r14_1231 : regV w1219.S0 .r14 = r14S (.un .trunc .W32 (.var 70)) (.var 71) ∧
    regV w1214.S0 .r14 = r14S (.var 72) (.var 73) := by
  decide +kernel

/-- `w1160`'s leaves: the panics at 1569 (`npo4S` zero, as `next_power_of_two` overflows) and 1559 (the chunk
zero, `chunks_exact_mut`'s assert), the divisions of the window's length by the chunk (1218 `divl %ecx` when both
are below `2^32`, 1213 `divq %rcx`), the return; the state at the divisions. -/
theorem w1160_leaves : run code jt cuts c1160.i c1160.S = some
    [⟨[(.cmp .eq .W64 npo4S (.lit 0), true), (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0), true)],
      w1160.S0, .at 1569⟩,
     ⟨[(.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), true), (.cmp .eq .W64 npo4S (.lit 0), false),
       (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0), true)], w1160.S1, .at 1559⟩,
     ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) hoChunkS) (.lit 32)) (.lit 0), true),
       (.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), false), (.cmp .eq .W64 npo4S (.lit 0), false),
       (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0), true)], w1160.S2, .stuck 1218⟩,
     ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) hoChunkS) (.lit 32)) (.lit 0), false),
       (.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), false), (.cmp .eq .W64 npo4S (.lit 0), false),
       (.cmp .eq .W64 (.bin .and .W64 (.var 26) (.var 26)) (.lit 0), true)], w1160.S2, .stuck 1213⟩,
     ret1160,
     ⟨[(.cmp .eq .W64 npo4S (.lit 0), true)] ++ cond1160.map fun q => (q.1, false), w1160.S0, .at 1569⟩,
     ⟨[(.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), true), (.cmp .eq .W64 npo4S (.lit 0), false)] ++
       cond1160.map fun q => (q.1, false), w1160.S1, .at 1559⟩,
     ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) hoChunkS) (.lit 32)) (.lit 0), true),
       (.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), false), (.cmp .eq .W64 npo4S (.lit 0), false)] ++
       cond1160.map fun q => (q.1, false), w1160.S2, .stuck 1218⟩,
     ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 1 8 8) hoChunkS) (.lit 32)) (.lit 0), false),
       (.cmp .eq .W64 (.bin .and .W64 hoChunkS hoChunkS) (.lit 0), false), (.cmp .eq .W64 npo4S (.lit 0), false)] ++
       cond1160.map fun q => (q.1, false), w1160.S2, .stuck 1213⟩] := by
  rw [w1160]
  decide +kernel

/-- The divisions from `c1160`: RDX zero, RAX the window's length, RCX the chunk. -/
theorem w1160_div : w1160.S2.reg .rdx = some (.lit 0) ∧ w1160.S2.reg .rax = some (.load 1 8 8) ∧
    w1160.S2.reg .rcx = some hoChunkS := by
  decide +kernel

/-- The divisions from `c1160`: 1218 (`divl %ecx`), 1213 (`divq %rcx`). -/
theorem code_div1160 : code[1218]? = some (divDir .W32 .rcx) ∧ code[1213]? = some (divDir .W64 .rcx) := by
  decide +kernel

/-- `c1160`'s state reads none of its divisions' ghosts, 70 to 73. -/
theorem c1160_free : stFree (some 70) c1160.S = true ∧ stFree (some 71) c1160.S = true ∧
    stFree (some 72) c1160.S = true ∧ stFree (some 73) c1160.S = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
