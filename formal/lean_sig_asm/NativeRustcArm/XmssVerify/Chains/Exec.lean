module

public import NativeRustcArm.XmssVerify.Blocks
public meta import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# The chains' blocks on AArch64, run by the symbolic executor

The symbolic states the chains' proof starts blocks from and the executor's results
(`run_b<k>`). A step's blocks run in the frame (region 0, SP its base, `frameS`) with X29, X19,
X23, X25, X28 known (`keptK`); where the proof knows a hasher's `buf_len`, the start state holds it
as a literal write, so the executor folds the branches: the full-buffer blocks `b19`, `b27`, `b36`
and the `slice_index_fail` branches are never reached. Two blocks index the frame by the chain
`i` in X27:
- `b16` (`.LXmssVerify_7`) reads the digit at `2640 + i` and the chain value at `60 + 16 i` into
  `3752`: region 0 the 64 digits (SP `ptr 0 (-2640)`, X27 below 64), region 1 the chain value
  (the alias of `SP + 60 + (X27 << 4)`), region 2 the 16 bytes at `3752`;
- `b15` (`.LXmssVerify_6`) stores the chain's end, the 16 bytes at `3752`, at `2704 + 16 i`:
  region 0 the bytes `3744 .. 3776` (SP `ptr 0 (-3744)`), region 1 the end (the alias of
  `SP + 2704 + (X27 << 4)`).

`after ds S` is the state `exec ds S` ends in.
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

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

/-- The registers the chains keep: X29 the saved registers, hasher B's buffer X28, its clone's
X19, `136` in X23, the step's address X25. -/
def keptK : List (XReg × Sym) :=
  [(.X29, .ptr 0 4688), (.X19, .ptr 0 4000), (.X23, .lit 136), (.X25, .ptr 0 4528),
    (.X28, .ptr 0 1816)]

/-- The frame (region 0), SP its base, the registers `k` and `keptK`. -/
def frameS (k : List (XReg × Sym)) : SState := init [(4784, true)] (.ptr 0 0) (k ++ keptK)

/-- A literal 64-bit word in the frame. -/
def litW (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

/-- `s << 4`. -/
def sh4Sym (s : Sym) : Sym := .un (.shift .LSL 4) .W64 s

/-- At `b15`: the bytes `3744 .. 3776`, the chain's end. -/
def s15 : SState :=
  init [(32, true), (16, false)] (.ptr 0 (-3744)) [] [] []
    [(.bin .add .W64 (.ptr 0 (-1040)) (sh4Sym (.reg .X27)), 1, 0)]

/-- At `b16`: the digits, the chain value, the 16 bytes at `3752`; X10 the digits, X27 below 64. -/
def s16 : SState :=
  init [(64, true), (16, false), (16, false)] (.ptr 0 (-2640)) [(.X10, .ptr 0 0)] []
    [(.reg .X27, 64)]
    [(.bin .add .W64 (.ptr 0 (-2580)) (sh4Sym (.reg .X27)), 1, 0), (.ptr 0 1112, 2, 0),
      (.ptr 0 1120, 2, 8)]

/-- At `b18`, after `memset` of hasher B: X26 the key, B's `buf_len` zero. -/
def s18 : SState := { frameS [(.X26, .ptr 0 16)] with mem := [litW 1952 0] }

/-- After the address's `memcpy`: X20, X21, X22 the loop's, B's `buf_len` 16. -/
def s26 : SState :=
  { frameS [(.X20, .ptr 0 4528), (.X21, .lit 16), (.X22, .lit 16)] with mem := [litW 1952 16] }

/-- After the clone: the clone's `buf_len` 32. -/
def s30 : SState := { frameS [] with mem := [litW 4136 32] }

/-- After the payload's `memcpy`: X20, X21, X22, X26 the loop's, the clone's `buf_len` 32. -/
def s35 : SState :=
  { frameS [(.X20, .ptr 0 3768), (.X21, .lit 32), (.X22, .lit 32), (.X26, .lit 32)] with
    mem := [litW 4136 32] }

/-- From the state's copy back on: X22 the clone's `buf_len`, 64. -/
def s39 : SState := frameS [(.X22, .lit 64)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b15 := exec b15 s15
sym_block run_b16 := exec b16 s16
sym_block run_b17 := exec b17 (frameS [])
sym_block run_b18 := exec b18 s18
sym_block run_b21 := exec b21 (after b18 s18)
sym_block run_b23 := exec b23 (after b21 (after b18 s18))
sym_block run_b24 := exec b24 (after b23 (after b21 (after b18 s18)))
sym_block run_b25 := exec b25 (after b24 (after b23 (after b21 (after b18 s18))))
sym_block run_b26 := exec b26 s26
sym_block run_b22 := exec b22 (after b26 s26)
sym_block run_b29 := exec b29 (after b22 (after b26 s26))
sym_block run_b30 := exec b30 s30
sym_block run_b32 := exec b32 (after b30 s30)
sym_block run_b33 := exec b33 (after b32 (after b30 s30))
sym_block run_b34 := exec b34 (after b33 (after b32 (after b30 s30)))
sym_block run_b35 := exec b35 s35
sym_block run_b31 := exec b31 (after b35 s35)
sym_block run_b38 := exec b38 (after b31 (after b35 s35))
sym_block run_b39 := exec b39 s39
sym_block run_b40 := exec b40 (after b39 s39)
sym_block run_b41 := exec b41 s39
sym_block run_b42 := exec b42 (frameS [])
sym_block run_b43 := exec b43 (frameS [])

end NativeRustcArm.XmssVerifyProof.Chains
