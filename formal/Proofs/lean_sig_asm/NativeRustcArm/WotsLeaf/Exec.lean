module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.SumDef
public import NativeRustcArm.WotsLeaf.Bytes
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The entry, the digit sum and the loop's entry, run by the executor

`entryS`: the state at the entry; `s1`: the state after the encoding's hash call. The blocks `b0`
(the prologue and the hash call), `b1` (the digits' sum) and `b2` (the digits, the key's cells
and the jump to the chains' loop) run by the executor, with what the proofs read of the results:
the registers, the writes (`okW`: the frame's bytes `24 .. 80`, `96 .. 128` and `148 .. 184`) and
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
  [(1936, .X29), (1944, .X30), (1952, .X28), (1960, .X27), (1968, .X26), (1976, .X25), (1984, .X24),
    (1992, .X23), (2000, .X22), (2008, .X21), (2016, .X20), (2024, .X19)]

/-- At the entry: the frame (region 0), seed (1), key (2), message (3). -/
def entryS : SState :=
  init [(2032, true), (18, false), (24, false), (18, false)] (.ptr 0 2032)
    [(.X1, .ptr 1 0), (.X2, .ptr 2 0), (.X3, .ptr 3 0)]

/-- After the hash call, at `b1`: the frame and the key (region 1, through the pointer in the
frame at 128), the registers the prologue set. -/
def s1 : SState :=
  init [(2032, true), (24, false)] (.ptr 0 0) [(.X29, .ptr 0 1936), (.X27, .ptr 0 184),
    (.X26, .ptr 0 832)] [] [] [(.load 0 128 8, 1, 0)]

/-- The nibbles of the digest bytes at `F + 184`, the 36 digits in order. -/
def canon : List Nib := (List.range 36).map fun i ↦ (0, 184 + i / 2, i % 2 == 0)

/-- A write of `b1` or `b2`: in the frame's bytes `24 .. 80`, `96 .. 128` or `148 .. 184`. -/
def okW (w : Write) : Bool :=
  w.r == 0 && 24 ≤ w.off && w.off + w.n ≤ 184 &&
    (w.off + w.n ≤ 80 || (96 ≤ w.off && w.off + w.n ≤ 128) || 148 ≤ w.off)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s1
sym_block run_b2 := exec b2 (after b1 s1)

/-- The branch after `b1`: on a sum of the 36 nibbles of the digest against 340, to the exit. -/
@[expose] public def b1Shape : Bool :=
  match exec b1 s1 with
  | some (_, .cond (.not (.cmp .eq .W64 e (.lit 340))) l) =>
      (match sumNib e with | some L => decide (L.Perm canon) | none => false) && l == label_21
  | _ => false

public theorem b1_shape : b1Shape = true := by decide +kernel

public theorem b1_mem : ∀ w ∈ (after b1 s1).mem, okW w = true := by decide +kernel

public theorem b2_mem : ∀ w ∈ (after b2 (after b1 s1)).mem, okW w = true := by decide +kernel

public theorem b1_sp : (after b1 s1).sp = .ptr 0 0 := by decide +kernel

public theorem b2_regs : (after b2 (after b1 s1)).reg .X10 = some (.ptr 0 148) ∧
    (after b2 (after b1 s1)).reg .X12 = some (.lit 0) ∧
    (after b2 (after b1 s1)).reg .X13 = some (.lit 18) ∧
    (after b2 (after b1 s1)).reg .X21 = some (.lit 136) ∧
    (after b2 (after b1 s1)).reg .X22 = some (.ptr 0 384) ∧
    (after b2 (after b1 s1)).reg .X26 = some (.ptr 0 832) ∧
    (after b2 (after b1 s1)).reg .X27 = some (.ptr 0 184) ∧
    (after b2 (after b1 s1)).reg .X28 = some (.ptr 0 1568) ∧
    (after b2 (after b1 s1)).reg .X29 = some (.ptr 0 1936) ∧
    (after b2 (after b1 s1)).sp = .ptr 0 0 := by
  decide +kernel

/-- Each digit's cell holds the nibble of the digest it is. -/
@[expose] public def digitsOk (S : SState) : Bool :=
  (List.range 36).all fun i ↦ match findWrite 0 (148 + i) S.mem with
    | some (v, 0) => sumNib v == some [(0, 184 + i / 2, i % 2 == 0)]
    | _ => false

public theorem b2_digits : digitsOk (after b2 (after b1 s1)) = true := by decide +kernel

public theorem b2_cells : covers (after b2 (after b1 s1)).mem 0 124 4 (.load 1 0 1) = true ∧
    covers (after b2 (after b1 s1)).mem 0 112 8 (.un .rev .W64 (.load 1 8 8)) = true ∧
    covers (after b2 (after b1 s1)).mem 0 108 4 (.un .rev .W32 (.load 1 16 4)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
