module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym

/-!
# The codeword's blocks, run by the symbolic executor

With the digest at `6168` (X19) and the digits' buffer `4456` (X23), the codeword is four blocks:
`b5` zeroes X8; the loop `b6` (`.LXmssVerify_3`) runs 20 turns, turn `j` (X8 `4 j`, X19 the digest's
byte `6168 + j`) writing the four digits of the digest's byte `j`, its most significant first, at
`4456 + 4 j ..` (`loopWrites`, `digitSym`); `b7` loads the 80 digits, spilling each to a slot of
`16 .. 448` and `456 .. 464`, sums them and branches to `b73` (`return 0`) unless the sum is 160; `b8` copies the
digits to `2776 .. 2856` from the registers and the spilled slots, sets the chains' registers and
jumps to `b10`. What each block does is checked by the kernel on the executor's literal result
(`ok5_true`, `loopOk_all`, `ok7_true`, `ok8_true`); the sum's leaves (`leaves`) are the 80 digits'
loads in some order.
-/

namespace NativeRustcArm.XmssVerifyProof.Codeword

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- The digits' buffer: 80 bytes at `4456`, where the digest's input was. -/
def digitsAt : Nat := 4456

/-- The digest: 32 bytes at `6168`. -/
def digestAt : Nat := 6168

/-- The digits' copy the chains read: 80 bytes at `2776`. -/
def copyAt : Nat := 2776

/-- The registers the codeword keeps: X29 the saved registers' address, X23 the digits' buffer, X27
`2856`, X24 `6144`. -/
def keptRegs : List (XReg × Sym) :=
  [(.X29, .ptr 0 6512), (.X23, .ptr 0 digitsAt), (.X27, .ptr 0 2856), (.X24, .ptr 0 6144)]

/-- The frame's state at the codeword: the registers `extra` and `keptRegs`. -/
def frameS (extra : List (XReg × Sym)) : SState := init [(6608, true)] (.ptr 0 0) (extra ++ keptRegs)

/-- **The writes of a state are in the `WriteArea`**: the frame's slots `16 .. 448` and `456 .. 464`, the digits' copy
and the digits' buffer. -/
def inArea (S : SState) : Bool :=
  S.mem.all fun w ↦ w.r == 0 && ((16 ≤ w.off && w.off + w.n ≤ 448) ||
    (456 ≤ w.off && w.off + w.n ≤ 464) || (copyAt ≤ w.off && w.off + w.n ≤ copyAt + 80) || (digitsAt ≤ w.off && w.off + w.n ≤ digitsAt + 80))

/-! ## `b5`: the loop's start -/

/-- `b5`: X8 `0`, no write, the registers kept. -/
def ok5 : Bool :=
  match exec b5 (frameS [(.X19, .ptr 0 digestAt)]) with
  | some (S, x) => x == .fall && S.mem.isEmpty && S.sp == .ptr 0 0 && S.reg .X8 == some (.lit 0) &&
      S.reg .X19 == some (.ptr 0 digestAt) &&
      keptRegs.all (fun p ↦ S.reg p.1 == some p.2)
  | none => false

theorem ok5_true : ok5 = true := by decide +kernel

/-! ## `b6`: the digits' loop -/

/-- Digit `t` of the byte `b`, its most significant first, as the loop computes it. -/
def digitSym (t : Nat) (b : Sym) : Sym :=
  match t with
  | 0 => .un (.ubfm 6 31) .W32 b
  | 1 => .un (.ubfm 4 5) .W32 b
  | 2 => .un (.ubfm 2 3) .W32 b
  | _ => .bin .and .W32 b (.lit 3)

/-- Turn `j`'s writes: the digits `4 j + 3`, `4 j + 2`, `4 j + 1`, `4 j` of the digest's byte `j`. -/
def loopWrites (j : Nat) : List Write :=
  (List.range 4).reverse.map fun t ↦
    ⟨0, digitsAt + 4 * j + t, 1, digitSym t (.load 0 (digestAt + j) 1)⟩

/-- Turn `j`'s symbolic state. -/
def loopInit (j : Nat) : SState :=
  frameS [(.X8, .lit (4 * j)), (.X19, .ptr 0 ((digestAt + j : Nat) : Int))]

/-- Turn `j` as the executor runs it: back to the loop's head unless last, X8 and X19 on, the
registers kept, the four digits written. -/
def loopOk (j : Nat) : Bool :=
  match exec b6 (loopInit j) with
  | some (S, x) => x == .cond (.lit (j + 1 != 20)) label_3 &&
      S.reg .X8 == some (.lit (4 * j + 4)) &&
      S.reg .X19 == some (.ptr 0 ((digestAt + j + 1 : Nat) : Int)) &&
      keptRegs.all (fun p ↦ S.reg p.1 == some p.2) && S.sp == .ptr 0 0 && S.mem == loopWrites j &&
      Run.noWriteIn S 0 (digitsAt + 4 * j) && Run.noWriteIn S (digitsAt + 4 * j + 4) (2152 - 4 * j) &&
      inArea S && Run.frameWrites S
  | none => false

theorem loopOk_all : ∀ j < 20, loopOk j = true := by decide +kernel

/-! ## `b7`: the sum of the digits -/

/-- The leaves of a sum of 64-bit additions. -/
def leaves : Sym → List Sym
  | .bin .add .W64 a b => leaves a ++ leaves b
  | s => [s]

/-- The loads of the 80 digits. -/
def digitLoads : List Sym := (List.range 80).map fun i ↦ .load 0 (digitsAt + i) 1

/-- `b7`: the sum of the 80 digits' loads, in some order, against `160`, to `b73`; the writes
the 80 digits' spills, in `16 .. 448` and `456 .. 464`. -/
def ok7 : Bool :=
  match exec b7 (frameS []) with
  | some (S, .cond (.not (.cmp .eq .W64 t (.lit 160))) l) =>
      l == label_49 && (leaves t).isPerm digitLoads && S.sp == .ptr 0 0 &&
      S.reg .X29 == some (.ptr 0 6512) && inArea S && Run.frameWrites S
  | _ => false

theorem ok7_true : ok7 = true := by decide +kernel

/-- **What `ok7_true` says**: the sum `t` of the 80 digits' loads, a branch on its being `160`. -/
theorem ok7_spec : ∃ (S : SState) (t : Sym),
    exec b7 (frameS []) = some (S, .cond (.not (.cmp .eq .W64 t (.lit 160))) label_49) ∧
      (leaves t).isPerm digitLoads = true ∧ S.sp = .ptr 0 0 ∧ S.reg .X29 = some (.ptr 0 6512) ∧
      inArea S = true ∧ Run.frameWrites S = true := by
  have h := ok7_true
  unfold ok7 at h
  split at h
  · rename_i S t l hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hl, hp⟩, hsp⟩, h29⟩, ha⟩, hf⟩ := h
    subst hl
    exact ⟨S, t, hx, hp, hsp, h29, ha, hf⟩
  · exact absurd h (by simp)

/-! ## `b8`: the digits' copy, the chains' registers -/

/-- The state after `b7` from `frameS`. -/
def s7 : SState :=
  match exec b7 (frameS []) with
  | some (S, _) => S
  | none => frameS []

/-- `b8` from `b7`'s state: the 80 digits at `2776` (`copyAt`) the loads of the digits' buffer, the
other writes in `16 .. 448` and `456 .. 464`; X10 the copy, X12 `20`, X20 `3056`, X21 `472`, X25 `136`, X27 `2856`,
X28 `0`, X24 `6144`, X29 the saved registers; the jump to `b10`. -/
def ok8 : Bool :=
  match exec b8 s7 with
  | some (S, x) => x == .jump label_7 && S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 6512) &&
      S.reg .X10 == some (.ptr 0 copyAt) && S.reg .X12 == some (.lit 20) &&
      S.reg .X20 == some (.ptr 0 3056) && S.reg .X21 == some (.ptr 0 472) &&
      S.reg .X25 == some (.lit 136) && S.reg .X27 == some (.ptr 0 2856) &&
      S.reg .X28 == some (.lit 0) && S.reg .X24 == some (.ptr 0 6144) && inArea S &&
      (List.range 80).all (fun i ↦
        findWrite 0 (copyAt + i) S.mem == some (.load 0 (digitsAt + i) 1, 0)) &&
      Run.frameWrites S
  | none => false

theorem ok8_true : ok8 = true := by decide +kernel

end

end NativeRustcArm.XmssVerifyProof.Codeword
