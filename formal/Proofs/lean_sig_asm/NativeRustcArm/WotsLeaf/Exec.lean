module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.SumDef
public import NativeRustcArm.WotsLeaf.Bytes
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import NativeRustcArm.WotsLeaf.Bytes
public meta import NativeRustcArm.WotsLeaf.SumDef

/-!
# The entry, the digit sum and the loop's entry, run by the executor

`entryS`: the state at the entry; `s1`: the state after the encoding's hash call. The blocks `b0`
(the prologue and the hash call), `b1` (the digits' sum) and `b2` (the digits, the key's cells
and the jump to the chains' loop) run by the executor, with what the proofs read of the results:
the registers, the writes (`okW`: the frame's bytes `16 .. 96`, `116 .. 136` and `144 .. 184`) and
the digits' cells (`digitsOk`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

/-- The saved registers' slots in the frame. -/
def slotList : List (Nat × XReg) :=
  [(2240, .X29), (2248, .X30), (2256, .X28), (2264, .X27), (2272, .X26), (2280, .X25), (2288, .X24),
    (2296, .X23), (2304, .X22), (2312, .X21), (2320, .X20), (2328, .X19)]

/-- At the entry: the frame (region 0), seed (1), key (2), message (3). -/
def entryS : SState :=
  init [(2336, true), (20, false), (24, false), (20, false)] (.ptr 0 2336)
    [(.X1, .ptr 1 0), (.X2, .ptr 2 0), (.X3, .ptr 3 0)]

/-- After the hash call, at `b1`: the frame and the key (region 1, through the pointer in the
frame at 136), the frame's top in `X29`. -/
def s1 : SState :=
  init [(2336, true), (24, false)] (.ptr 0 0) [(.X29, .ptr 0 2240)] [] [] [(.load 0 136 8, 1, 0)]

/-- The nibbles of the digest bytes at `F + 184`, the 40 digits in order. -/
def canon : List Nib := (List.range 40).map fun i ↦ (0, 184 + i / 2, i % 2 == 0)

/-- A write of `b1` or `b2`: in the frame's bytes `16 .. 96`, `116 .. 136` or `144 .. 184`. -/
def okW (w : Write) : Bool :=
  w.r == 0 && 16 ≤ w.off && w.off + w.n ≤ 184 &&
    (w.off + w.n ≤ 96 || (116 ≤ w.off && w.off + w.n ≤ 136) || 144 ≤ w.off)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 (after b1 s1)

/-- The branch after `b1`: on a sum of the 40 nibbles of the digest against 375, to the exit. -/
@[expose] public def b1Shape : Bool :=
  match exec b1 s1 with
  | some (_, .cond (.not (.cmp .eq .W64 e (.lit 375))) l) =>
      (match sumNib e with | some L => decide (L.Perm canon) | none => false) && l == label_21
  | _ => false

public theorem b1_shape : b1Shape = true := by native_decide

public theorem b1_mem : ∀ w ∈ (after b1 s1).mem, okW w = true := by native_decide

public theorem b2_mem : ∀ w ∈ (after b2 (after b1 s1)).mem, okW w = true := by native_decide

public theorem b1_sp : (after b1 s1).sp = .ptr 0 0 := by native_decide

public theorem b2_regs : (after b2 (after b1 s1)).reg .X8 = some (.load 0 104 8) ∧
    (after b2 (after b1 s1)).reg .X10 = some (.ptr 0 144) ∧
    (after b2 (after b1 s1)).reg .X12 = some (.lit 0) ∧
    (after b2 (after b1 s1)).reg .X13 = some (.lit 20) ∧
    (after b2 (after b1 s1)).reg .X20 = some (.reg .X20) ∧
    (after b2 (after b1 s1)).reg .X22 = some (.ptr 0 384) ∧
    (after b2 (after b1 s1)).reg .X26 = some (.ptr 0 1872) ∧
    (after b2 (after b1 s1)).reg .X27 = some (.lit 136) ∧
    (after b2 (after b1 s1)).reg .X29 = some (.ptr 0 2240) ∧
    (after b2 (after b1 s1)).sp = .ptr 0 0 := by
  native_decide

/-- Each digit's cell holds the nibble of the digest it is. -/
@[expose] public def digitsOk (S : SState) : Bool :=
  (List.range 40).all fun i ↦ match findWrite 0 (144 + i) S.mem with
    | some (v, 0) => sumNib v == some [(0, 184 + i / 2, i % 2 == 0)]
    | _ => false

public theorem b2_digits : digitsOk (after b2 (after b1 s1)) = true := by native_decide

public theorem b2_cells : covers (after b2 (after b1 s1)).mem 0 132 4 (.load 1 0 1) = true ∧
    covers (after b2 (after b1 s1)).mem 0 120 8 (.un .rev .W64 (.load 1 8 8)) = true ∧
    covers (after b2 (after b1 s1)).mem 0 116 4 (.un .rev .W32 (.load 1 16 4)) = true := by
  native_decide

end NativeRustcArm.WotsLeaf
