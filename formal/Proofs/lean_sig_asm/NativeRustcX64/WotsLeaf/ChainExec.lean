module

public import Elf.X64.Sym
public import NativeRustcX64.WotsLeaf.Frame
public meta import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame

/-!
# `wots_leaf`'s chain blocks, run by the symbolic executor (x86-64)

The symbolic states the chain's proof starts blocks from and the executor's results (`run_*`).
The step's blocks (`b9` to `b37`) run in the frame's regions and region 4, `PK.seed`'s 20 bytes
(RSP the base, `192(%rsp)` its address). RBX holds `memset`, R12 `memcpy` and R14 the hasher's
buffer at chain boundaries; the hasher's `buf_len` (`864`) is a literal word where the proof knows
it, so the executor folds the absorb loops' branches (the full-block paths are not taken).
`b7` runs in the frame's first 360 bytes and region 1, the chain's value; `b6` in the first 1560
bytes and region 1, the chain's end slot.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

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

/-- The frame's regions and region 4, `PK.seed`, RSP the base, the registers `k`. -/
def frameStateS (k : List (Reg64 × Sym)) : SState :=
  ((Sym.init [frameRegion, 16, 8, 8, 20] ((.rsp, .ptr 0 0) :: k) [] []
    (Run.frameAliases ++ [(.label "memcpy@GOTPCREL", 2, 0), (.label "memset@GOTPCREL", 3, 0),
      (.load 0 192 8, 4, 0)])).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
        (.label "memset")

/-- A step's registers at a chain boundary. -/
def stepRegs : List (Reg64 × Sym) :=
  [(.rbx, .label "memset"), (.r12, .label "memcpy"), (.r14, .ptr 0 728)]

/-- At `b9`. -/
def s8 : SState := frameStateS stepRegs

/-- After `memset` of the hasher: `buf_len` zero. -/
def s9 : SState := { frameStateS stepRegs with mem := [litW 864 0] }

/-- After the address's `memcpy`: RBX and R13 the 22 bytes, RBP the address's end, `buf_len` 20. -/
def s18 : SState :=
  { frameStateS [(.rbx, .lit 22), (.r12, .label "memcpy"), (.r14, .ptr 0 728), (.r13, .lit 22),
      (.rbp, .ptr 0 202)] with mem := [litW 864 20] }

/-- After the value's `memcpy`: RBX and R13 the 20 bytes, `buf_len` 42. -/
def s28 : SState :=
  { frameStateS [(.rbx, .lit 20), (.r12, .label "memcpy"), (.r14, .ptr 0 728), (.r13, .lit 20),
      (.rbp, .ptr 0 496)] with mem := [litW 864 42] }

/-- After the state's copy: R13 the state, `buf_len` 62. -/
def s33 : SState :=
  { frameStateS [(.rbx, .lit 20), (.r12, .label "memcpy"), (.r14, .ptr 0 728), (.r13, .ptr 0 1328),
      (.r15, .lit 62)] with mem := [litW 864 62] }

/-- After the block's `memset`. -/
def s35 : SState :=
  { frameStateS [(.rbx, .label "memset"), (.r12, .label "memcpy"), (.r14, .ptr 0 728),
      (.r13, .ptr 0 1328), (.r15, .lit 62), (.rbp, .ptr 0 360)] with mem := [litW 864 62] }

/-- After the block's `memcpy`. -/
def s36 : SState := s35

/-- After `keccak_f`. -/
def s37 : SState := s35

/-- At `b38`. -/
def s38 : SState := frameStateS stepRegs

/-- At `b8`. -/
def s7 : SState := Run.frameState []

/-- At `b7`: the frame's first 360 bytes, the chain's value; RAX the chain. -/
def s6 : SState :=
  Sym.init [360, 20] [(.rsp, .ptr 0 0)] [] [(.reg .rax, 40)]
    [(.bin .add .W64 (.load 0 352 8)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 4))) (.lit 4)),
      1, 0)]

/-- At `b6`: the frame's first 1560 bytes, the chain's end slot. -/
def s5 : SState :=
  Sym.init [1560, 20] [(.rsp, .ptr 0 0)] [] []
    [(.bin .add .W64 (.ptr 0 0) (.bin .mul .W64 (.load 0 136 8) (.lit 4)), 1, -1560)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_block run_b6 := exec b6 s5
sym_block run_b7 := exec b7 s6
sym_block run_b8 := exec b8 s7
sym_block run_b9 := exec b9 s8
sym_block run_b10 := exec b10 s9
sym_block run_b13 := exec b13 (after b10 s9)
sym_block run_b16 := exec b16 (after b13 (after b10 s9))
sym_block run_b17 := exec b17 (after b16 (after b13 (after b10 s9)))
sym_block run_b18 := exec b18 (after b17 (after b16 (after b13 (after b10 s9))))
sym_block run_b19 := exec b19 s18
sym_block run_b15 := exec b15 (after b19 s18)
sym_block run_b23 := exec b23 (after b15 (after b19 s18))
sym_block run_b25 := exec b25 (after b23 (after b15 (after b19 s18)))
sym_block run_b26 := exec b26 (after b25 (after b23 (after b15 (after b19 s18))))
sym_block run_b27 := exec b27 (after b26 (after b25 (after b23 (after b15 (after b19 s18)))))
sym_block run_b28 := exec b28 s28
sym_block run_b24 := exec b24 (after b28 s28)
sym_block run_b32 := exec b32 (after b24 (after b28 s28))
sym_block run_b33 := exec b33 s33
sym_block run_b34 := exec b34 (after b33 s33)
sym_block run_b35 := exec b35 s35
sym_block run_b36 := exec b36 s36
sym_block run_b37 := exec b37 s37
sym_block run_b38 := exec b38 s38

end NativeRustcX64.WotsLeafProof
