module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `ood_sample` inlined into `cpu::prove_execution`: the fragment's cuts

The fragment of `ProverAsm.Statement.Commit.X64.proveOodLoc`, from directive 3677 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (`leaq 320(%rsp), %rdi`, pinned assembly line 104009) to directive
3748 (`movq 1912(%rsp), %rbx`, line 104083). Its calls, each with the directive it returns to:

| directive | callee | back at |
| --- | --- | --- |
| 3680 | `ProverState::sample_vec(320(%rsp), 960(%rsp), log_n)` | 3681 |
| 3689 | `mle_eval_par(1344(%rsp), stack, len, point, log_n)` | 3690 |
| 3700 | `FiatShamirState::duplex(480(%rsp), 960(%rsp))`, four scalars waiting | 3701 |
| 7230 | `do_reserve_and_handle(1200(%rsp), len, 24)`, fewer than 24 bytes free (`.LBB325_1142`) | 7231 |

`add_scalar` is inlined: the value is stored at lane `4 c` of the state (`c` scalars waiting) and appended to the
proof. The stop calls: `panic_fmt` at 7225 (`.LBB325_1141`, a grind's challenge waiting) and `slice_index_fail`
at 7038 (`.LBB325_1117`, a lane past the state).

The cuts: `c0` the start; `cS` after `sample_vec`; `cM` after `mle_eval_par`; `cD` after `duplex`; `cJ` the store's
join (`.LBB325_570`, 3702), RDI the count; `cR` after `do_reserve_and_handle`; `cW` the append (`.LBB325_572`,
3716); `cE` the stop (3748). The walk from `cJ` stops at the state's store, whose lane is RDI's: one walk per count
(`storeS`).

Region 0 is the enclosing frame, from the callees' return slot 8 bytes below RSP to `2888` above it (`fsz = 8`:
ghost 17 is RSP − 8), so frame slot `o(%rsp)` is offset `o + 8`. From `cW` on, region 1 is the 24 bytes after the
proof's bytes (ghost 28, the buffer plus the length). Ghosts from 18: the frame words `120` (`log_n`, 18) and
`160` (the stack's buffer, 19); the value's limbs (20, 21, 22); the count (23); the proof's length (24); RBP and
R13 at `cW` (25, 26).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jumps the fragment's walks take (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) := [(3691, 7221), (3697, 3702), (3705, 7034), (3715, 7227), (7234, 3716)]

/-- The calls of stop entries: `panic_fmt` (7225), `slice_index_fail` (7038). -/
def stopSites : List Nat := [7225, 7038]

/-- The cuts' directives. -/
def cuts : List Nat := [3681, 3690, 3701, 3702, 7231, 3716, 3748] ++ stopSites

/-- The frame region. -/
def rsF : List (Nat × Nat) := [(17, 2896)]

/-- The live-in frame words: `log_n` (`120`), the stack's buffer (`160`). -/
def inW : List Write := [⟨0, 128, 8, .var 18⟩, ⟨0, 168, 8, .var 19⟩]

/-- The registers the fragment keeps: RSP, RBP, R13, R14 (the stack's length). -/
def keepR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx)]

/-- **The start**; `sample_vec` returns to 3681. -/
def c0 : Cut2 where
  i := 3677
  rs := rsF
  regs := keepR
  words := inW
  ret := 3681

/-- What `sample_vec` changes of the frame: the return slot, the point's `Vec` (`320`), the `ProverState`
(`960`, 288 bytes). -/
def dirtyS : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 328, 352), (0, 968, 1256)]

/-- **After `sample_vec`**; `mle_eval_par` returns to 3690. -/
def cS : Cut2 where
  i := 3681
  rs := rsF
  regs := keepR
  words := inW
  dirty := dirtyS
  ret := 3690

/-- What the fragment changes up to the append: `dirtyS`, the words at `480` and `512` and `duplex`'s challenge
(`480..520`), the value (`1344..1368`). -/
def dirtyM : List (Nat × Nat × Nat) := dirtyS ++ [(0, 488, 528), (0, 1352, 1376)]

/-- The value's limbs in R14, R15, R12 (ghosts 20 to 22), and in the frame at `1344`. -/
def valR : List (Reg64 × Sym) := [(.r14, .var 20), (.r15, .var 21), (.r12, .var 22)]

def valW : List Write := [⟨0, 1352, 8, .var 20⟩, ⟨0, 1360, 8, .var 21⟩, ⟨0, 1368, 8, .var 22⟩]

/-- **After `mle_eval_par`**, the value's limbs in the frame (`mle_eval_par`'s memory results); `duplex` returns
to 3701. -/
def cM : Cut2 where
  i := 3690
  rs := rsF
  regs := keepR
  words := inW ++ valW
  dirty := dirtyM
  ret := 3701

/-- **After `duplex`**. -/
def cD : Cut2 where
  i := 3701
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx)] ++ valR
  words := inW ++ valW
  dirty := dirtyM
  ret := 7231

/-- **The store's join** (`.LBB325_570`), RDI the count (ghost 23); `do_reserve_and_handle` returns to 7231. -/
def cJ : Cut2 where
  i := 3702
  rs := rsF
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.r13, .var Reg64.r13.idx), (.rdi, .var 23)] ++ valR
  words := inW ++ valW
  dirty := dirtyM
  ret := 7231

/-- **After `do_reserve_and_handle`**. -/
def cR : Cut2 where
  i := 7231
  rs := rsF
  regs := [(.rsp, .ptr 0 8)] ++ valR
  words := inW ++ valW
  dirty := dirtyM
  ret := 0

/-- **The append** (`.LBB325_572`): RSI the proof's length (ghost 24), RBP and R13 (25, 26); region 1 the 24 bytes
after the proof's (ghost 27, the buffer at `1208` plus the length), born: in the proof's old block or in one
`do_reserve_and_handle` handed out, which the fragment's outer memory holds. -/
def cW : Cut2 where
  i := 3716
  rs := rsF ++ [(27, 24)]
  born := [1]
  regs := [(.rsp, .ptr 0 8), (.rsi, .var 24), (.rbp, .var 25), (.r13, .var 26)] ++ valR
  words := inW ++ valW
  dirty := dirtyM
  aliases := [(.bin .add .W64 (.load 0 1216 8) (.var 24), 1, 0)]

end

end ProverAsm.Commit.X64.Ood
