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
block (`b38`) is run in two parts: its address computation (`b38` up to the second `lea`), then the rest from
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

/-- A level's node address in the signature's image: `8696` plus the variable `0`, the offset
of the node in the openings. -/
def raxS : Sym := .bin .add .W64 (.ptr 0 8696) (.var 0)

/-- The tree counter at `784`. -/
def cntS : Sym := .load 0 784 8

/-- The address of the root's slot at `6464 + 18 c` (the tree counter loaded from `784`): RSP plus
twice nine times the counter. -/
def rootSym : Sym := .bin .add .W64 (.ptr 0 0)
  (.bin .mul .W64 (.bin .add .W64 cntS (.bin .mul .W64 cntS (.lit 8))) (.lit 2))

/-- The root's store (`b67` up to the counter's increment) runs with the frame's first `6464`
bytes, the slots below it and the root's slot (region 2, at offset `-6464` from `rootSym`). -/
def sRoot : SState :=
  Sym.init [6464, 16, 18] [(.rsp, .ptr 0 0)] [] [(cntS, 16)]
    (Run.frameAliases ++ [(rootSym, 2, -6464)])

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-! ### The leaf -/

sym_block run_b32 := exec b32 (frameS [(.r14, .label "memset")] [(.reg .rdi, 16)])
sym_block run_b33 := exec b33 (frameS [])
sym_block run_b34 := exec b34 (frameS [])
sym_block run_b35 := exec b35 (frameS [])
sym_block run_b36 := exec b36 (frameS [])
sym_block run_b37 := exec b37 (frameS [])

/-! ### A level -/

sym_block run_b38a := exec (b38.take 4) (frameS [])
sym_block run_b38b := exec (b38.drop 4) (frameS [(.rax, raxS), (.r14, .label "memset")]
  [(.var 0, 3168), (.reg .r9, 10)])
sym_block run_b39 := exec b39 (litS [(.r15, .ptr 0 2200)] 2336 0)
sym_block run_b42 := exec b42 (frameS [])
sym_block run_b45 := exec b45 (frameS [(.rbx, .lit 18), (.r14, .lit 22)])
sym_block run_b46 := exec b46 (frameS [(.rsi, .lit 40)])
sym_block run_b47 := exec b47 (frameS [(.rbx, .lit 18), (.r15, .ptr 0 5816), (.rbp, .lit 22),
  (.r12, .label "memcpy")])
sym_block run_b48 := exec b48 (litS [(.rbp, .lit 22)] 2336 18)
sym_block run_b44 := exec b44 (frameS [(.r14, .lit 22), (.rbp, .lit 22)])
sym_block run_b52 := exec b52 (frameS [])
sym_block run_b54 := exec b54 (frameS [(.rbx, .lit 40), (.r14, .lit 36)])
sym_block run_b55 := exec b55 (frameS [(.rsi, .lit 76)])
sym_block run_b56 := exec b56 (frameS [(.rbx, .lit 40), (.r15, .ptr 0 6752), (.rbp, .lit 36),
  (.r12, .label "memcpy")])
sym_block run_b57 := exec b57 (litS [(.rbp, .lit 36)] 2336 40)
sym_block run_b53 := exec b53 (frameS [(.r14, .lit 36), (.rbp, .lit 36)])
sym_block run_b61 := exec b61 (frameS [(.r12, .label "memcpy")])
sym_block run_b62 := exec b62 (frameS [(.rbx, .lit 76)])
sym_block run_b63 := exec b63 (frameS [])
sym_block run_b64 := exec b64 (frameS [(.r15, .ptr 0 1352), (.rbx, .lit 76), (.r12, .label "memcpy")])
sym_block run_b65 := exec b65 (frameS [(.rbp, .ptr 0 120), (.rbx, .lit 76)])
sym_block run_b66 := exec b66 (frameS [])

/-! ### The root -/

sym_block run_b67a := exec (b67.take 11) sRoot
sym_block run_b67b := exec (b67.drop 11) (frameS [])

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
