module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `transform`'s inline dispatches: the kit's site records

`transform` inlines four pool dispatches, each after a `callq __tls_get_addr` (directives 290, 438,
1021, 1230). The kit's frame (`DispSite.fsz`) is `transform`'s: from `base`, RSP `- 16` in the body,
`640` bytes up to and with the return address (the six pushes and `subq $568`: `616` bytes, the
return address at RSP `+ 616`), so the code's `o(%rsp)` is the kit's offset `o + 16`.

| site | head | inline path | `drain` returns to | clear | end | job's environment | vtable |
| --- | --- | --- | --- | --- | --- | --- | --- |
| transpose (`tpK`) | 291 | 418 (trampoline 424) | 347 | 425 | 427 | `168(%rsp)` | `transposeLaneMajorVtableLabel` |
| deep pass (`dpK`) | 1022 | 1149 (trampoline 1155) | 1078 | 1156 | 1158 | `120(%rsp)` | `deepInPlaceVtableLabel` |
| hand-over (`hoK`) | 1231 | 1356 (the sink's calls, 1356 to 1413) | 1287 | 1414 | 1417 | `168(%rsp)` | `handOverVtableLabel` |

The gathered passes' dispatch (438) has no head of the kit's shape: it runs inside the passes' loop
from `.L…_80` (461) on, with `IN_TASK`'s address stored once at 440.

The transpose's and the deep pass's dispatches keep `IN_TASK`'s address in RBX from the head to the
clear and store it to `(%rsp)` only on the pool's path, after `POOL`'s test (309, 1040): a slot of the
lock's walk, not of the head's (`hslots` empty), which the kit's `itOk` admits; their inline paths
name it by RBX alone. The hand-over stores it in its head (1240).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.DispKit
open ProverAsm.Statement.Commit.X64 (transposeLaneMajorVtableLabel deepInPlaceVtableLabel handOverVtableLabel
  transformVtables)

@[expose] public section

/-- The kit's frame: `640` bytes from RSP `- 16`. -/
def kfsz : Nat := 640

/-- `IN_TASK`'s address after `__tls_get_addr`: RAX plus `IN_TASK@DTPOFF`. -/
def itS : Sym := .bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)

/-- The trampoline a vtable of `transformVtables` holds. -/
def trampOf (v : Label) : Label := (transformVtables.lookup v).getD ""

/-- **The transpose's dispatch** (`transpose_lane_major`, from directive 291): `IN_TASK`'s address at
`(%rsp)` (offset `16`), the dispatch lock's at `96(%rsp)` (`112`), the panic flag at `8(%rsp)` (`24`),
RBP and R12 for the gathered passes: RBP kept, R12 `start` (`128(%rsp)`, offset `144`), which the
wake loop takes for `syscall`'s address and the join reloads (371). -/
def tpK : DispSite where
  head := 291
  inl := 418
  back := 347
  tback := 425
  clear := 425
  done := 427
  fsz := kfsz
  itS := itS
  nS := .reg .r14
  data := 184
  vt := transposeLaneMajorVtableLabel
  tramp := trampOf transposeLaneMajorVtableLabel
  slots := [(16, 8, .it), (112, 8, .lock), (24, 4, .zero)]
  hslots := []
  callRegs := [(.rbp, .kept .rbp)]
  outRegs := [(.rbp, .kept .rbp), (.r12, .word 144)]
  headRegs := [(.r12, .word 144)]
  itO := 16

/-- **The deep pass's dispatch** (`DeepPass::in_place`, from directive 1022): `IN_TASK`'s address at
`(%rsp)` (`16`), the dispatch lock's at `8(%rsp)` (`24`), the panic flag at `96(%rsp)` (`112`), RBP
(its low byte the defer flag) and R13 (the sink's vtable) kept for the hand-over. -/
def dpK : DispSite where
  head := 1022
  inl := 1149
  back := 1078
  tback := 1156
  clear := 1156
  done := 1158
  fsz := kfsz
  itS := itS
  nS := .reg .r14
  data := 136
  vt := deepInPlaceVtableLabel
  tramp := trampOf deepInPlaceVtableLabel
  slots := [(16, 8, .it), (24, 8, .lock), (112, 4, .zero)]
  hslots := []
  callRegs := [(.rbp, .kept .rbp), (.r13, .kept .r13)]
  outRegs := [(.rbp, .kept .rbp), (.r13, .kept .r13)]
  headRegs := []
  itO := 16

/-- **The hand-over's dispatch** (`hand_over`, from directive 1231): `IN_TASK`'s address at `(%rsp)`
(`16`, stored by the head), the dispatch lock's at `96(%rsp)` (`112`), the panic flag at `16(%rsp)`
(`32`), RBP (the defer flag) kept for the result. Its inline path calls the sink itself
(`DispSpecPoolK`): no trampoline's call, `tback` the clear. -/
def hoK : DispSite where
  head := 1231
  inl := 1356
  back := 1287
  tback := 1414
  clear := 1414
  done := 1417
  fsz := kfsz
  itS := itS
  nS := .reg .r14
  data := 184
  vt := handOverVtableLabel
  tramp := trampOf handOverVtableLabel
  slots := [(16, 8, .it), (112, 8, .lock), (32, 4, .zero)]
  hslots := [(16, 8, .it)]
  callRegs := [(.rbp, .kept .rbp)]
  outRegs := [(.rbp, .kept .rbp)]
  headRegs := []
  itO := 16

/-- The records' numbers pass the kit's checks on them. -/
theorem sites_ok : (dataOk tpK && slotsOk tpK && hslotsOk tpK && itOk tpK []) = true ∧
    (dataOk dpK && slotsOk dpK && hslotsOk dpK && itOk dpK []) = true ∧
    (dataOk hoK && slotsOk hoK && hslotsOk hoK && itOk hoK []) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Transform
