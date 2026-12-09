module

public import Elf.Arm.Sym
public import NativeRustcArm.WotsLeaf.SumDef
public import NativeRustcArm.WotsLeaf.Bytes
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import NativeRustcArm.Code.Sphincs.WotsLeaf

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
  [(3552, .X29), (3560, .X30), (3568, .X28), (3576, .X27), (3584, .X26), (3592, .X25), (3600, .X24),
    (3608, .X23), (3616, .X22), (3624, .X21), (3632, .X20), (3640, .X19)]

/-- At the entry: the frame (region 0), seed (1), key (2), message (3). -/
def entryS : SState :=
  init [(3648, true), (18, false), (24, false), (18, false)] (.ptr 0 3648)
    [(.X1, .ptr 1 0), (.X2, .ptr 2 0), (.X3, .ptr 3 0)]


/-- After the digit loop, at `b3`: the frame and the key (region 1, through the pointer in the
frame at 424). -/
def s3 : SState :=
  init [(3648, true), (24, false)] (.ptr 0 0) [(.X29, .ptr 0 3552), (.X21, .ptr 0 1800)] []
    [] [(.load 0 424 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b3 := exec b3 s3
sym_block run_b4 := exec b4 (after b3 s3)


/-- The region the sums' and copies' writes stay in: the frame's bytes `32 .. 384` and `400 .. 504`. -/
public theorem b3_mem : ∀ w ∈ (after b3 s3).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 504 ∧
    (w.off + w.n ≤ 384 ∨ 400 ≤ w.off) := by
  decide +kernel

public theorem b4_mem : ∀ w ∈ (after b4 (after b3 s3)).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 504 ∧
    (w.off + w.n ≤ 384 ∨ 400 ≤ w.off) := by
  decide +kernel

public theorem b3_sp : (after b3 s3).sp = .ptr 0 0 := by decide +kernel

/-- The branch after `b3`: on a sum of the 72 digit bytes against 142, to the exit. -/
@[expose] public def b3Shape : Bool :=
  match exec b3 s3 with
  | some (_, .cond (.not (.cmp .eq .W64 e (.lit 142))) l) =>
      sumLoads e == some ((List.range 72).map fun i ↦ (0, 1800 + i)) && l == label_23
  | _ => false

public theorem b3_shape : b3Shape = true := by decide +kernel

public theorem b4_regs : (after b4 (after b3 s3)).reg .X7 = some (.lit 0) ∧
    (after b4 (after b3 s3)).reg .X8 = some (.load 0 392 8) ∧
    (after b4 (after b3 s3)).reg .X10 = some (.ptr 0 432) ∧
    (after b4 (after b3 s3)).reg .X12 = some (.lit 18) ∧
    (after b4 (after b3 s3)).reg .X20 = some (.reg .X20) ∧
    (after b4 (after b3 s3)).reg .X22 = some (.ptr 0 704) ∧
    (after b4 (after b3 s3)).reg .X26 = some (.ptr 0 3184) ∧
    (after b4 (after b3 s3)).reg .X27 = some (.lit 136) ∧
    (after b4 (after b3 s3)).reg .X29 = some (.ptr 0 3552) ∧
    (after b4 (after b3 s3)).sp = .ptr 0 0 := by
  decide +kernel

public theorem b4_digits : ∀ i < 72, findWrite 0 (432 + i) (after b4 (after b3 s3)).mem =
    some (.load 0 (1800 + i) 1, 0) := by
  decide +kernel

public theorem b4_cells : covers (after b4 (after b3 s3)).mem 0 416 4 (.load 1 0 1) = true ∧
    covers (after b4 (after b3 s3)).mem 0 408 8 (.un .rev .W64 (.load 1 8 8)) = true ∧
    covers (after b4 (after b3 s3)).mem 0 400 4 (.un .rev .W32 (.load 1 16 4)) = true := by
  decide +kernel

end NativeRustcArm.WotsLeaf
