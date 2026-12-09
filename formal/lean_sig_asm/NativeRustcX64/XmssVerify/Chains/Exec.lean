module

public import NativeRustcX64.XmssVerify.Blocks
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The chains' blocks on x86-64, run by the symbolic executor

The symbolic states the chains' proof starts blocks from and the executor's results
(`run_b<k>`). A block that follows another in the same environment runs from the state the first
ends in (`after`). The blocks of a step run in the frame (`Run.frameState`); where the proof knows
a hasher's `buf_len` or a count, the start state holds it as a literal, so the executor folds the
inlined absorbs' loops to one turn and their branches: the dead `keccak_f` calls (`b16`, `b25`,
`b36`) and `slice_index_fail` (`b46`, `b47`, `b84`) are never taken.

- `b12` reads chain `i`'s digit at `2032 + i` and its value at `3976 + 18 i`: the frame with the
  bounds `i < 72` and `9 i < 640` on RAX and on `9 i` (`nine`), so the executor reads them by index.
- `b11` stores the chain's end at `2104 + 18 i` (`216(%rsp)` holds `9 i`): region 0 the frame's
  first 2104 bytes, region 1 the end (the alias of RSP plus `18 i`, less 2104).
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

/-- `9 i`, as `b12` computes it from RAX (`lea (%rax,%rax,8)`). -/
def nine : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- At `b12` (a chain's head): RAX the chain `i < 72`, `9 i < 640`. -/
def sHead : SState := Run.frameState [] (bounds := [(.reg .rax, 72), (nine, 640)])

/-- At `b14` (a step's head): R12 the hasher, R14 `memset`. -/
def sStep : SState := Run.frameState [(.r12, .ptr 0 704), (.r14, .label "memset")]

/-- After the hasher's `memset`: R15 `P`'s address, R13 `memcpy`, the hasher's `buf_len` zero. -/
def sP : SState :=
  { Run.frameState [(.r15, .ptr 0 90), (.r13, .label "memcpy")] with mem := [litW 1040 0] }

/-- After the address's `memcpy`: the loop's registers, `buf_len` 18 before its count. -/
def sA : SState :=
  { Run.frameState [(.rbx, .lit 22), (.r15, .lit 22), (.r12, .ptr 0 704),
      (.r13, .label "memcpy")] with mem := [litW 1040 18] }

/-- After the clone: the clone's `buf_len` 40. -/
def sB : SState := { Run.frameState [(.r13, .label "memcpy")] with mem := [litW 696 40] }

/-- After the value's `memcpy`: the loop's registers, the clone's `buf_len` 40 before its count. -/
def sC : SState :=
  { Run.frameState [(.r12, .lit 18), (.r15, .lit 18), (.r13, .label "memcpy")]
      with mem := [litW 696 40] }

/-- After the state's copy: RBX the clone's `buf_len`, 58. -/
def sD : SState := Run.frameState [(.rbx, .lit 58)]

/-- After the block's `memset`: R15 the block, RBX 58, R13 `memcpy`. -/
def sE : SState := Run.frameState [(.r15, .ptr 0 224), (.rbx, .lit 58), (.r13, .label "memcpy")]

/-- After the block's `memcpy`: RBX 58, R12 the hasher. -/
def sF : SState := Run.frameState [(.rbx, .lit 58), (.r12, .ptr 0 704)]

/-- After `keccak_f`, and at `b13` and `b45`. -/
def sG : SState := Run.frameState []

/-- The address `b11` stores the chain's end at, less 2104: RSP plus `2 * 216(%rsp)`. -/
def endAddr : Sym := .bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.load 0 216 8) (.lit 2))

/-- At `b11`: the frame's first 2104 bytes, the chain's end. -/
def s11 : SState := init [2104, 18] [(.rsp, .ptr 0 0)] [] [] [(endAddr, 1, -2104)]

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
sym_block run_b29 := exec b29 sB
sym_block run_b32 := exec b32 (after b29 sB)
sym_block run_b33 := exec b33 (after b32 (after b29 sB))
sym_block run_b34 := exec b34 (after b33 (after b32 (after b29 sB)))
sym_block run_b35 := exec b35 sC
sym_block run_b31 := exec b31 (after b35 sC)
sym_block run_b39 := exec b39 (after b31 (after b35 sC))
sym_block run_b40 := exec b40 sD
sym_block run_b41 := exec b41 (after b40 sD)
sym_block run_b42 := exec b42 sE
sym_block run_b43 := exec b43 sF
sym_block run_b44 := exec b44 sG
sym_block run_b45 := exec b45 sG

end NativeRustcX64.XmssVerifyProof.Chains
