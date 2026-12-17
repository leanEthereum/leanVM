module

public import NativeRustcX64.XmssVerify.Blocks
public meta import Bridge.NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The chains' blocks on x86-64, run by the symbolic executor

The symbolic states the chains' proof starts blocks from and the executor's results
(`run_b<k>`). A block that follows another in the same environment runs from the state the first
ends in (`after`). The blocks of a step run in the frame (`Run.frameState`); where the proof knows
the hasher's `buf_len` or a count, the start state holds it as a literal, so the executor folds the
inlined absorbs' loops to one turn and their branches: the dead `keccak_f` calls (`b16`, `b25`,
`b34`) and `slice_index_fail` (`b44`) are never taken.

- `b12` reads chain `i`'s digit at `72 + i` and its value at `4976 + 20 i`: the frame with the
  bounds `i < 80` and `5 i < 400` on RAX and on `5 i` (`five`), so the executor reads them by index.
- `b11` stores the chain's end at `2736 + 20 i` (`256(%rsp)` holds `5 i`): region 0 the frame's
  first 2736 bytes, region 1 the end (the alias of RSP plus `20 i`, less 2736).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem exec_after {ds ds' : List Directive} {S S₁ : SState} {x : Exit}
    (h : exec ds S = some (S₁, x)) {r : Option (SState × Exit)} (h' : exec ds' (after ds S) = r) :
    exec ds' S₁ = r := by
  rw [after, h] at h'
  exact h'

/-- A literal 64-bit word in the frame. -/
def litW (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

/-- `5 i`, as `b12` computes it from RAX (`lea (%rax,%rax,4)`). -/
def five : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 4))

/-- At `b12` (a chain's head): RAX the chain `i < 80`, `5 i < 400`. -/
def sHead : SState := Run.frameState [] (bounds := [(.reg .rax, 80), (five, 400)])

/-- At `b14` (a step's head): RBP `memset`. -/
def sStep : SState := Run.frameState [(.rbp, .label "memset")]

/-- After the hasher's `memset`: R15 `P`'s address, R13 the hasher's buffer, R12 `memcpy`,
`buf_len` zero. -/
def sP : SState :=
  { Run.frameState [(.r15, .ptr 0 172), (.r13, .ptr 0 1336), (.r12, .label "memcpy")]
      with mem := [litW 1472 0] }

/-- After the address's `memcpy`: the loop's registers, `buf_len` 20 before its count. -/
def sA : SState :=
  { Run.frameState [(.rbp, .lit 22), (.r15, .lit 22), (.r13, .ptr 0 1336),
      (.r12, .label "memcpy")] with mem := [litW 1472 20] }

/-- After the value's `memcpy`: the loop's registers, `buf_len` 42 before its count. -/
def sB : SState :=
  { Run.frameState [(.rbp, .lit 20), (.r15, .lit 20), (.r13, .ptr 0 1336),
      (.r12, .label "memcpy")] with mem := [litW 1472 42] }

/-- After the state's copy: RBX the copy, R14 `buf_len`, 62, R13 the buffer, R12 `memcpy`. -/
def sC : SState :=
  Run.frameState [(.rbx, .ptr 0 432), (.r13, .ptr 0 1336), (.r14, .lit 62),
    (.r12, .label "memcpy")]

/-- After the block's `memset`: R15 the block, R13 the buffer, R14 62, R12 `memcpy`. -/
def sD : SState :=
  Run.frameState [(.r15, .ptr 0 296), (.r13, .ptr 0 1336), (.r14, .lit 62),
    (.r12, .label "memcpy")]

/-- After the block's `memcpy`: R14 62, RBX the state's copy. -/
def sE : SState := Run.frameState [(.r14, .lit 62), (.rbx, .ptr 0 432)]

/-- After `keccak_f`, and at `b13` and `b43`. -/
def sG : SState := Run.frameState []

/-- The address `b11` stores the chain's end at, less 2736: RSP plus `4 * 256(%rsp)`. -/
def endAddr : Sym := .bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.load 0 256 8) (.lit 4))

/-- At `b11`: the frame's first 2736 bytes, the chain's end. -/
def s11 : SState := init [2736, 20] [(.rsp, .ptr 0 0)] [] [] [(endAddr, 1, -2736)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b11 := exec b11 s11
sym_block run_b12 := exec b12 sHead
sym_block run_b13 := exec b13 sG
sym_block run_b14 := exec b14 sStep
sym_block run_b15 := exec b15 sP
sym_block run_b18 := exec b18 (after b15 sP)
sym_block run_b21 := exec b21 (after b18 (after b15 sP))
sym_block run_b22 := exec b22 (after b21 (after b18 (after b15 sP)))
sym_block run_b23 := exec b23 (after b22 (after b21 (after b18 (after b15 sP))))
sym_block run_b24 := exec b24 sA
sym_block run_b20 := exec b20 (after b24 sA)
sym_block run_b28 := exec b28 (after b20 (after b24 sA))
sym_block run_b30 := exec b30 (after b28 (after b20 (after b24 sA)))
sym_block run_b31 := exec b31 (after b30 (after b28 (after b20 (after b24 sA))))
sym_block run_b32 := exec b32 (after b31 (after b30 (after b28 (after b20 (after b24 sA)))))
sym_block run_b33 := exec b33 sB
sym_block run_b29 := exec b29 (after b33 sB)
sym_block run_b37 := exec b37 (after b29 (after b33 sB))
sym_block run_b38 := exec b38 sC
sym_block run_b39 := exec b39 (after b38 sC)
sym_block run_b40 := exec b40 sD
sym_block run_b41 := exec b41 sE
sym_block run_b42 := exec b42 sG
sym_block run_b43 := exec b43 sG

end NativeRustcX64.XmssVerifyProof.Chains
