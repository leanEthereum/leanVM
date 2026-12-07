module

public import NativeRustcX64.XmssVerify.Blocks
public meta import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.XmssVerify.Frame

/-!
# The chains' blocks on x86-64, run by the symbolic executor

The symbolic states the chains' proof starts blocks from and the executor's results
(`run_b<k>`). Most blocks run in the frame's regions (`Run.frameState`). Where the proof knows
a value in memory (a hasher's `buf_len`), the start state holds it as a literal write, so the
executor folds the branches: the three dead `keccak_f` calls (`b21`, `b30`, `b41`) and the
`slice_index_fail` branches (`b53`, `b54`, `b70`) are never taken. Two blocks index the frame by
the chain `i` (RDX):
- `b17` (`.LXmssVerify_6`) reads chain `i`'s digit at `1680 + i` (RDX bounded by 64) and its
  value at `2812 + 16 i`: region 0 the frame's first 2812 bytes, region 1 the value (the alias
  of RSP plus `16 i`, less 2812);
- `b16` (`.LXmssVerify_24`) stores the chain's end at `1776 + 16 i` (`120(%rsp)` holds `16 i`):
  region 0 the frame's first 1776 bytes, region 1 the end (the alias of RSP plus `120(%rsp)`,
  less 1776).

`after ds S` is the state `exec ds S` ends in.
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

/-- At `b19` (a step's head): R15 hasher B, RBX `memset`. -/
def s19 : SState := Run.frameState [(.r15, .ptr 0 280), (.rbx, .label "memset")]

/-- After `memset` of hasher B: RBP `P`, R12 `memcpy`, B's `buf_len` zero. -/
def s20 : SState :=
  { Run.frameState [(.rbp, .ptr 0 96), (.r12, .label "memcpy")] with mem := [litW 616 0] }

/-- After the address's `memcpy`: the loop's registers, B's `buf_len` 16. -/
def s29 : SState :=
  { Run.frameState [(.r14, .lit 16), (.rbx, .lit 16), (.r13, .ptr 0 144), (.r15, .ptr 0 280),
      (.r12, .label "memcpy")] with mem := [litW 616 16] }

/-- After the clone: the clone's `buf_len` 32. -/
def s34 : SState :=
  { Run.frameState [(.r12, .label "memcpy")] with mem := [litW 1672 32] }

/-- After the payload's `memcpy`: the loop's registers, the clone's `buf_len` 32. -/
def s40 : SState :=
  { Run.frameState [(.rbx, .lit 32), (.r15, .lit 32), (.r12, .label "memcpy")]
      with mem := [litW 1672 32] }

/-- After the state's copy: R14 the clone's `buf_len`, 64. -/
def s45 : SState := Run.frameState [(.r14, .lit 64)]

/-- After the block's `memset`: R13 the block, R14 64, R12 `memcpy`. -/
def s47 : SState :=
  Run.frameState [(.r13, .ptr 0 144), (.r14, .lit 64), (.r12, .label "memcpy")]

/-- After the block's `memcpy`: R14 64, R15 hasher B. -/
def s48 : SState := Run.frameState [(.r14, .lit 64), (.r15, .ptr 0 280)]

/-- After `keccak_f`, and at `b50`. -/
def s49 : SState := Run.frameState []

/-- At `b16`: the frame's first 1776 bytes, the chain's end. -/
def s16 : SState :=
  init [1776, 16] [(.rsp, .ptr 0 0)] [] []
    [(.bin .add .W64 (.ptr 0 0) (.load 0 120 8), 1, -1776)]

/-- At `b17`: the frame's first 2812 bytes, the chain's value; RDX the chain. -/
def s17 : SState :=
  init [2812, 16] [(.rsp, .ptr 0 0)] [] [(.reg .rdx, 64)]
    [(.bin .add .W64 (.ptr 0 0) (.bin .shl .W64 (.reg .rdx) (.lit 4)), 1, -2812)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b16 := exec b16 s16
sym_block run_b17 := exec b17 s17
sym_block run_b18 := exec b18 s49
sym_block run_b19 := exec b19 s19
sym_block run_b20 := exec b20 s20
sym_block run_b23 := exec b23 (after b20 s20)
sym_block run_b26 := exec b26 (after b23 (after b20 s20))
sym_block run_b27 := exec b27 (after b26 (after b23 (after b20 s20)))
sym_block run_b28 := exec b28 (after b27 (after b26 (after b23 (after b20 s20))))
sym_block run_b29 := exec b29 s29
sym_block run_b25 := exec b25 (after b29 s29)
sym_block run_b33 := exec b33 (after b25 (after b29 s29))
sym_block run_b34 := exec b34 s34
sym_block run_b37 := exec b37 (after b34 s34)
sym_block run_b38 := exec b38 (after b37 (after b34 s34))
sym_block run_b39 := exec b39 (after b38 (after b37 (after b34 s34)))
sym_block run_b40 := exec b40 s40
sym_block run_b36 := exec b36 (after b40 s40)
sym_block run_b44 := exec b44 (after b36 (after b40 s40))
sym_block run_b45 := exec b45 s45
sym_block run_b46 := exec b46 (after b45 s45)
sym_block run_b47 := exec b47 s47
sym_block run_b48 := exec b48 s48
sym_block run_b49 := exec b49 s49
sym_block run_b50 := exec b50 s49

end NativeRustcX64.XmssVerifyProof.Chains
