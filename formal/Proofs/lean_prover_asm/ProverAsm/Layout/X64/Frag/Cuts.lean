module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `layout_of` and the `mu` check inlined into `cpu::prove_execution`: the fragment's cuts

The fragment of `ProverAsm.Contract.Layout.proveLayoutOfLoc`, from directive 69 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (`.LBB325_13`, pinned assembly line 100307) to directive 118
(`.LBB325_19`, line 100361, the `Ok` exit) or directive 112 (the call of `drop_glue::<Layout>`, line 100354,
the `Err` exit). Its one call is `layout_of` at 103, back at 104. A length that is not a power of two jumps to
`.LBB325_205` (directive 1257), whose call of `panic_fmt` (1266) is a stop entry.

The cuts: `c0` the start (69); `cL` after `layout_of` (104). The exits 112 and 118 and the stop call 1266
end the walks.

The regions: 0 the enclosing frame, from the callees' return slot 8 bytes below RSP to `2888` above it, so that
frame slot `o(%rsp)` is offset `o + 8` of region 0 (`fsz = 8`: ghost 17 is RSP − 8); 1 the program's word at
`16(%rsi)` (ghost 18, RSI `ptr 1 (-16)`); 2 the execution's bytes `24` to `248` (`Contract.Layout.execReads`,
ghost 19, the frame word `192(%rsp)` `ptr 2 (-24)`); 3 the result's 16 bytes (ghost 20, R14). Ghosts from 21:
`log2` of the program's length (21, RBP after the walk), that of the memory's (22).
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The fragment's jumps and those of its panic block (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) := [(75, 1257), (82, 1257), (106, 118), (116, 25), (117, 28), (1267, 8023)]

/-- The call of a stop entry: `panic_fmt` (1266), after a length that is not a power of two. -/
def stopSites : List Nat := [1266]

/-- The cuts' directives: `layout_of`'s return, the two exits and the stop call. -/
def cuts : List Nat := [104, 112, 118] ++ stopSites

/-- The regions: the frame, the program's word, the execution's bytes `24` to `248`, the result. -/
def rsL : List (Nat × Nat) := [(17, 2896), (18, 8), (19, 224), (20, 16)]

/-- **The start**: RSP 8 into the frame, RSI 16 below region 1, R14 the result; RCX (`keccak_blocks`), R8
(`&public_input`), R9 (`log_inv_rate`) and R15 the start's; the frame word `192` the execution, 24 below region
2; `layout_of` returns to 104. -/
def c0 : Cut2 where
  i := 69
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rsi, .ptr 1 (-16)), (.r14, .ptr 3 0), (.rcx, .var Reg64.rcx.idx),
    (.r8, .var Reg64.r8.idx), (.r9, .var Reg64.r9.idx), (.r15, .var Reg64.r15.idx)]
  words := [⟨0, 200, 8, .ptr 2 (-24)⟩]
  ro := [1, 2]
  ret := 104

/-- The frame's ranges `(0, lo, hi)` the walk to `layout_of` and the call change: the callees' return slot,
`112`, `472`, the row counts `480` to `528`, `1344` and the `Layout` `2432` to `2640` (each `+ 8`). -/
def dirtyL : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 120, 128), (0, 480, 488), (0, 488, 536), (0, 1352, 1360), (0, 2440, 2648)]

/-- **After `layout_of`**: RBX `keccak_blocks`, RBP `log2` of the program's length (ghost 21), R12 the program,
R13 `log_inv_rate`, R14 the result, R15 the start's; the frame words `112` (the program's length, ghost 23),
`192` (the execution) and `472` (`&public_input`). -/
def cL : Cut2 where
  i := 104
  rs := rsL
  regs := [(.rsp, .ptr 0 8), (.rbx, .var Reg64.rcx.idx), (.rbp, .var 21), (.r12, .ptr 1 (-16)),
    (.r13, .var Reg64.r9.idx), (.r14, .ptr 3 0), (.r15, .var Reg64.r15.idx)]
  words := [⟨0, 200, 8, .ptr 2 (-24)⟩, ⟨0, 120, 8, .var 23⟩, ⟨0, 480, 8, .var Reg64.r8.idx⟩]
  dirty := dirtyL
  ro := [1, 2]

end

end ProverAsm.Layout.X64.Frag
