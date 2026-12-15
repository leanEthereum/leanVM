module

public import Elf.X64.Sym
public import NativeRustcX64.SphincsVerify.Frame
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import Elf.X64.Sym
public meta import NativeRustcX64.SphincsVerify.Frame
public meta import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# One FORS tree's blocks on x86-64, run by the symbolic executor

The symbolic states the tree's proof starts blocks from and the executor's results (`run_*`).
Most blocks run in the frame (`frameS k`: region 0 the frame with the return address, RSP its
base, region 1 the 16 bytes below it, regions 2 and 3 the loader's `memcpy` and `memset` slots,
and the registers `k` known). Where the proof knows a hasher's `buf_len`, the start state holds
it as a literal write (`litS`), so the executor folds the update loops' branches. A level's first
block (`b40`) is run in two parts: its address computation (`b40` up to the second `lea`), then the rest from
the node's address `rax`, a pointer into the signature's image plus the index variable `0`
(`raxS`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustcX64.Sym NativeRustcX64.Sphincs.SphincsVerify

@[expose] public section

/-- The frame's symbolic state: RSP its base, the registers `k` known, the bounds `b`. -/
def frameS (k : List (Reg64 × Sym)) (b : List (Sym × Nat) := []) : SState :=
  Run.frameState k [] b

/-- The frame's symbolic state with the literal 64-bit word `v` at `off`. -/
def litS (k : List (Reg64 × Sym)) (off v : Nat) : SState :=
  { frameS k with mem := [⟨0, off, 8, .lit v⟩] }

/-- A level's node address in the signature's image: `2188` plus the variable `0`, the offset
of the node in the openings. -/
def raxS : Sym := .bin .add .W64 (.ptr 0 2188) (.var 0)

/-- The tree counter, R13. -/
def cntS : Sym := .reg .r13

/-- The address of the root's slot at `8344 + 20 c` (R13 the tree counter): RSP plus four times
five times the counter. -/
def rootSym : Sym := .bin .add .W64 (.ptr 0 0)
  (.bin .mul .W64 (.bin .add .W64 cntS (.bin .mul .W64 cntS (.lit 4))) (.lit 4))

/-- The root's store (`b69` from the `leaq` to the counter's increment) runs with the frame's
first `8344` bytes, the slots below it and the root's slot (region 2, at offset `-8344` from
`rootSym`). -/
def sRoot : SState :=
  Sym.init [8344, 16, 20] [(.rsp, .ptr 0 0)] [] [(cntS, 17)]
    (Run.frameAliases ++ [(rootSym, 2, -8344)])

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-! ### The leaf -/

sym_block run_b34 := exec b34 (frameS [(.rbp, .label "memset")] [(.reg .r13, 17)])
sym_block run_b35 := exec b35 (frameS [(.rbx, .ptr 0 40)])
sym_block run_b36 := exec b36 (frameS [])
sym_block run_b37 := exec b37 (frameS [])
sym_block run_b38 := exec b38 (frameS [])
sym_block run_b39 := exec b39 (frameS [])

/-! ### A level -/

sym_block run_b40a := exec (b40.take 4) (frameS [])
sym_block run_b40b := exec (b40.drop 4) (frameS [(.rax, raxS), (.rbp, .label "memset")]
  [(.var 0, 3740), (.reg .r9, 10)])
sym_block run_b41 := exec b41 (litS [(.rbx, .ptr 0 10144)] 10280 0)
sym_block run_b44 := exec b44 (frameS [])
sym_block run_b47 := exec b47 (frameS [(.r13, .lit 20), (.r14, .lit 22)])
sym_block run_b48 := exec b48 (frameS [(.rsi, .lit 42)])
sym_block run_b49 := exec b49 (frameS [(.r13, .lit 20), (.rbx, .ptr 0 168), (.rbp, .lit 22),
  (.r15, .label "memcpy")])
sym_block run_b50 := exec b50 (litS [(.rbp, .lit 22)] 10280 20)
sym_block run_b46 := exec b46 (frameS [(.r14, .lit 22), (.rbp, .lit 22)])
sym_block run_b54 := exec b54 (frameS [])
sym_block run_b56 := exec b56 (frameS [(.r13, .lit 42), (.r14, .lit 40)])
sym_block run_b57 := exec b57 (frameS [(.rsi, .lit 82)])
sym_block run_b58 := exec b58 (frameS [(.r13, .lit 42), (.rbx, .ptr 0 14488), (.rbp, .lit 40),
  (.r15, .label "memcpy")])
sym_block run_b59 := exec b59 (litS [(.rbp, .lit 40)] 10280 42)
sym_block run_b55 := exec b55 (frameS [(.r14, .lit 40), (.rbp, .lit 40)])
sym_block run_b63 := exec b63 (frameS [(.r15, .label "memcpy")])
sym_block run_b64 := exec b64 (frameS [(.r13, .lit 82)])
sym_block run_b65 := exec b65 (frameS [])
sym_block run_b66 := exec b66 (frameS [(.rbx, .ptr 0 9144), (.r13, .lit 82), (.r15, .label "memcpy")])
sym_block run_b67 := exec b67 (frameS [(.r14, .ptr 0 768), (.r13, .lit 82)])
sym_block run_b68 := exec b68 (frameS [])

/-! ### The root -/

sym_block run_b69a := exec (b69.take 5) (frameS [])
sym_block run_b69b := exec ((b69.drop 5).take 5) sRoot
sym_block run_b69c := exec (b69.drop 10) (frameS [])

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
