module

public import NativeRustcArm.XmssVerify.Blocks
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify

/-!
# The chains' blocks on AArch64, run by the symbolic executor

The symbolic states the chains' proof starts blocks from and the executor's results
(`run_b<k>`). A step's blocks run in the frame (region 0, SP its base, `frameS`) with X29, X19,
X23, X26 known (`keptK`); where the proof knows hasher A's `buf_len`, the start state holds it as a
literal write, so the executor folds the branches: the full-buffer blocks `b14`, `b22`, `b30` and
the `slice_index_fail` blocks `b38`, `b73` are never reached. Two blocks index the frame by the
chain `i` in X27, `X27 * 18` plus a pointer (`maddSym`):
- `b10` (`.LXmssVerify_7`) reads the digit at `3264 + i` and the chain value at `648 + 18 i` into
  `4664`: region 0 the bytes `4656 .. 4688` (SP `ptr 0 (-4656)`), region 1 the chain values'
  address at `16`, region 2 the 72 digits (X10, X27 below 72), region 3 the chain value (the alias
  of `X27 * 18` plus the address at `16`);
- `b9` (`.LXmssVerify_6`) stores the chain's end, the 18 bytes at `4664`, at `3336 + 18 i` and at
  `1968`: region 0 the bytes `4656 .. 4688`, region 1 the bytes `1968 .. 1986`, region 2 the end
  (the alias of `X27 * 18` plus `SP + 3336`).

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

/-- The registers the chains keep: X29 the saved registers, hasher A's buffer X19, the step's
address X23, `136` in X26. -/
def keptK : List (XReg × Sym) :=
  [(.X29, .ptr 0 5088), (.X19, .ptr 0 2168), (.X23, .ptr 0 4720), (.X26, .lit 136)]

/-- The frame (region 0), SP its base, the registers `k` and `keptK`. -/
def frameS (k : List (XReg × Sym)) : SState := init [(5184, true)] (.ptr 0 0) (k ++ keptK)

/-- A literal 64-bit word in the frame. -/
def litW (off v : Nat) : Write := ⟨0, off, 8, .lit v⟩

/-- `X27 * 18 + p`, chain `i`'s 18 bytes from `p`. -/
def maddSym (p : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .X27) (.lit 18)) p

/-- At `b10`: the bytes `4656 .. 4688`, the chain values' address, the digits, the chain value;
X10 the digits, X12 `18`, X27 below 72. -/
def s10 : SState :=
  init [(32, true), (8, false), (72, false), (18, false)] (.ptr 0 (-4656))
    [(.X10, .ptr 2 0), (.X12, .lit 18)] [] [(.reg .X27, 72)]
    [(.ptr 0 (-4640), 1, 0), (maddSym (.load 1 0 8), 3, 0)]

/-- At `b9`: the bytes `4656 .. 4688`, the bytes `1968 .. 1986`, the chain's end. -/
def s9 : SState :=
  init [(32, true), (18, false), (18, false)] (.ptr 0 (-4656)) [] [] []
    [(.ptr 0 (-2688), 1, 0), (.ptr 0 (-2680), 1, 8), (.ptr 0 (-2672), 1, 16),
      (maddSym (.ptr 0 (-1320)), 2, 0)]

/-- At `b12`: X28 the digits. -/
def s12 : SState := frameS [(.X28, .ptr 0 3264)]

/-- After `memset` of hasher A: its `buf_len` zero. -/
def s13 : SState := { frameS [] with mem := [litW 2304 0] }

/-- After the address's `memcpy`: X21, X28 the loop's, A's `buf_len` 18. -/
def s21 : SState := { frameS [(.X21, .lit 22), (.X28, .lit 22)] with mem := [litW 2304 18] }

/-- After the value's `memcpy`: X21, X28 the loop's, A's `buf_len` 40. -/
def s29 : SState := { frameS [(.X21, .lit 18), (.X28, .lit 18)] with mem := [litW 2304 40] }

/-- From the state's copy on: X22 A's `buf_len`, 58. -/
def s33 : SState := frameS [(.X22, .lit 58)]

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b10 := exec b10 s10
sym_block run_b9 := exec b9 s9
sym_block run_b11 := exec b11 (frameS [])
sym_block run_b12 := exec b12 s12
sym_block run_b13 := exec b13 s13
sym_block run_b16 := exec b16 (after b13 s13)
sym_block run_b18 := exec b18 (after b16 (after b13 s13))
sym_block run_b19 := exec b19 (after b18 (after b16 (after b13 s13)))
sym_block run_b20 := exec b20 (after b19 (after b18 (after b16 (after b13 s13))))
sym_block run_b21 := exec b21 s21
sym_block run_b17 := exec b17 (after b21 s21)
sym_block run_b24 := exec b24 (after b17 (after b21 s21))
sym_block run_b26 := exec b26 (after b24 (after b17 (after b21 s21)))
sym_block run_b27 := exec b27 (after b26 (after b24 (after b17 (after b21 s21))))
sym_block run_b28 := exec b28 (after b27 (after b26 (after b24 (after b17 (after b21 s21)))))
sym_block run_b29 := exec b29 s29
sym_block run_b25 := exec b25 (after b29 s29)
sym_block run_b32 := exec b32 (after b25 (after b29 s29))
sym_block run_b33 := exec b33 s33
sym_block run_b34 := exec b34 (after b33 s33)
sym_block run_b35 := exec b35 s33
sym_block run_b36 := exec b36 (frameS [])
sym_block run_b37 := exec b37 (frameS [])

end NativeRustcArm.XmssVerifyProof.Chains
