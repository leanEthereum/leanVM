module

public import Elf.X64.Sym
public import NativeRustcX64.SphincsVerify.Frame
public import NativeRustcX64.Code.Sphincs.SphincsVerify
public meta import Elf.X64.Sym
public meta import NativeRustcX64.SphincsVerify.Frame
public meta import NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# One FORS tree's blocks on x86-64, run by the symbolic executor

The symbolic states the tree's proof starts blocks from and the executor's results (`run_*`).
Most blocks run in the frame (`frameS k`: region 0 the frame with the return address, RSP its
base, region 1 the 16 bytes below it, regions 2 and 3 the loader's `memcpy` and `memset` slots,
and the registers `k` known). Where the proof knows a hasher's `buf_len`, the start state holds
it as a literal write (`litS`), so the executor folds the update loops' branches. A level's first
block (`b50`) is run in two parts: its address computation (`b50` up to `lea`), then the rest from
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

/-- A level's node address in the signature's image: `14508` plus the variable `0`, the offset
of the node in the openings. -/
def raxS : Sym := .bin .add .W64 (.ptr 0 14508) (.var 0)

/-- The registers a level's blocks keep. -/
def hk : List (Reg64 × Sym) := [(.r15, .ptr 0 3272), (.rbx, .ptr 0 3472), (.r14, .label "memcpy")]

/-- The address of the root's slot at `11408 + 18 c` (the tree counter in R13): RSP plus twice
nine times the counter. -/
def rootSym : Sym := .bin .add .W64 (.ptr 0 0)
  (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 8))) (.lit 2))

/-- The root's store (`b80` up to the counter's increment) runs with the frame's first `11408`
bytes, the slots below it and the root's slot (region 2, at offset `-11408` from `rootSym`). -/
def sRoot : SState :=
  Sym.init [11408, 16, 18] [(.rsp, .ptr 0 0)] [] [(.reg .r13, 28)]
    (Run.frameAliases ++ [(rootSym, 2, -11408)])

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-! ### The leaf -/

sym_block run_b44 := exec b44 (frameS [(.rcx, .label "memset"), (.r15, .ptr 0 3272)] [(.reg .r13, 28)])
sym_block run_b45 := exec b45 (frameS [(.rbx, .ptr 0 16), (.r15, .ptr 0 3272)])
sym_block run_b46 := exec b46 (frameS [(.r15, .ptr 0 3272)])
sym_block run_b47 := exec b47 (frameS [(.r15, .ptr 0 3272)])
sym_block run_b48 := exec b48 (frameS [(.r15, .ptr 0 3272)])
sym_block run_b49 := exec b49 (frameS [])

/-! ### A level -/

sym_block run_b50a := exec (b50.take 4) (frameS [])
sym_block run_b50b := exec (b50.drop 4) (frameS [(.rax, raxS), (.r15, .ptr 0 3272), (.rbx, .ptr 0 3472),
  (.r14, .label "memcpy")] [(.var 0, 5544), (.reg .r9, 10)])
sym_block run_b51 := exec b51 (litS hk 3608 0)
sym_block run_b54 := exec b54 (frameS [])
sym_block run_b57 := exec b57 (litS [(.r13, .lit 18), (.rbx, .lit 22), (.rbp, .ptr 0 11912), (.r15, .ptr 0 3272),
  (.r14, .label "memcpy")] 3608 18)
sym_block run_b58 := exec b58 (frameS [(.rsi, .lit 40)])
sym_block run_b59 := exec b59 (frameS [(.r13, .lit 18), (.r12, .lit 22), (.rbp, .ptr 0 11912), (.r14, .label "memcpy")])
sym_block run_b60 := exec b60 (litS [(.r12, .lit 22), (.rbx, .lit 22), (.rbp, .ptr 0 11912), (.r14, .label "memcpy"),
  (.r15, .ptr 0 3272)] 3608 18)
sym_block run_b56 := exec b56 (frameS [(.r12, .lit 22), (.rbx, .lit 22), (.rbp, .ptr 0 11912)])
sym_block run_b64 := exec b64 (frameS [])
sym_block run_b67 := exec b67 (litS [(.r13, .lit 40), (.rbx, .lit 36), (.rbp, .ptr 0 13208), (.r15, .ptr 0 3272),
  (.r14, .label "memcpy")] 3608 40)
sym_block run_b68 := exec b68 (frameS [(.rsi, .lit 76)])
sym_block run_b69 := exec b69 (frameS [(.r13, .lit 40), (.r12, .lit 36), (.rbp, .ptr 0 13208), (.r14, .label "memcpy")])
sym_block run_b70 := exec b70 (litS [(.r12, .lit 36), (.rbx, .lit 36), (.rbp, .ptr 0 13208), (.r14, .label "memcpy"),
  (.r15, .ptr 0 3272)] 3608 40)
sym_block run_b66 := exec b66 (frameS [(.r12, .lit 36), (.rbx, .lit 36), (.rbp, .ptr 0 13208)])
sym_block run_b74 := exec b74 (frameS [(.r15, .ptr 0 3272), (.r14, .label "memcpy")])
sym_block run_b75 := exec b75 (frameS [(.r13, .lit 76)])
sym_block run_b76 := exec b76 (frameS [])
sym_block run_b77 := exec b77 (frameS [(.rbx, .ptr 0 1976), (.r13, .lit 76), (.r14, .label "memcpy")])
sym_block run_b78 := exec b78 (frameS [(.r13, .lit 76), (.r12, .ptr 0 680)])
sym_block run_b79 := exec b79 (frameS [])

/-! ### The root -/

sym_block run_b80a := exec (b80.take 10) sRoot
sym_block run_b80b := exec (b80.drop 10) (frameS [])

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
