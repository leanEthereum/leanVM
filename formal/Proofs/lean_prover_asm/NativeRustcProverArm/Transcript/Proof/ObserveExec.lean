module

public import Elf.Arm.Sym
public import Bridge.NativeRustcProverArm.Transcript.Code.Observe
public meta import Bridge.NativeRustcProverArm.Transcript.Code.Observe

/-!
# `transcript_observe`'s blocks, run by the symbolic executor

The symbolic states its proof starts blocks from and the executor's results (`run_b<k>`):
- `entryS`, at the entry (`b0`), then the count's test (`b1`), the call of `keccak_f` on a full
  queue (`b2`) and the bound of the write (`b4`): region 0 the 48-byte frame below SP, region 1
  the state (X0), region 2 the scalar (X1). Their writes are the prologue's (`frameMem`);
- `zeroS`, after `keccak_f` (`b3`, which zeroes the rate and the count, `zeroMem`): region 0 the
  state (X19);
- `tailS c`, at `.LObserve_4` (`b5`) with `c` scalars waiting: region 0 the frame (SP), region 1
  the state (X19), X0 the lane `4 c` of the write. It ends in `tailEnd c`, its writes `tailMem c`.

`after ds S` is the state `exec ds S` ends in; `exec_after` reads a run from it as one from the
literal state. `b6` and `b7` trap, and no state of a transcript reaches them.
-/

namespace NativeRustcProverArm.Transcript.Observe

open NativeRustcArm NativeRustcArm.Sym

@[expose] public section

/-- The state `exec ds S` ends in (`S` where it fails). -/
def after (ds : List Directive) (S : SState) : SState :=
  match exec ds S with
  | some (S', _) => S'
  | none => S

theorem after_eq {ds : List Directive} {S S₁ : SState} {x : Exit} (h : exec ds S = some (S₁, x)) :
    after ds S = S₁ := by
  rw [after, h]

theorem exec_after {ds ds' : List Directive} {S S₁ : SState} {x : Exit}
    (h : exec ds S = some (S₁, x)) {r : Option (SState × Exit)} (h' : exec ds' (after ds S) = r) :
    exec ds' S₁ = r := by
  rw [after, h] at h'
  exact h'

/-- At the entry: the frame (region 0), the state (region 1, X0) and the scalar (region 2, X1). -/
def entryS : SState :=
  init [(48, true), (240, false), (24, false)] (.ptr 0 48) [(.X0, .ptr 1 0), (.X1, .ptr 2 0)]

/-- After `keccak_f`: the state (region 0, X19). -/
def zeroS : SState := init [(240, false)] .sp [(.X19, .ptr 0 0)]

/-- At `.LObserve_4` with `c` scalars waiting: the frame (region 0, SP), the state (region 1, X19)
and the lane of the write (X0). -/
def tailS (c : Nat) : SState :=
  init [(48, true), (240, false)] (.ptr 0 0) [(.X19, .ptr 1 0), (.X0, .lit (4 * c))]

/-- The prologue's slots in the frame: the callee-saved registers it uses, X29 and X30. -/
def slots : List (Nat × XReg) :=
  [(40, .X19), (32, .X20), (24, .X21), (16, .X22), (8, .X30), (0, .X29)]

/-- The prologue's writes, newest first. -/
def frameMem : List Write := slots.map fun p => ⟨0, p.1, 8, .reg p.2⟩

/-- The writes after `keccak_f`, newest first: the count, then the 16 lanes of the rate. -/
def zeroMem : List Write :=
  ⟨0, 232, 8, .lit 0⟩ ::
    (List.range 8).flatMap fun i => [⟨0, 40 + 16 * i, 8, .lit 0⟩, ⟨0, 32 + 16 * i, 8, .lit 0⟩]

/-- The registers that hold the scalar's limbs, with each limb's byte offset. -/
def limbRegs : List (Nat × XReg) := [(0, .X21), (8, .X22), (16, .X20)]

/-- The count `transcript_observe` stores: the one it loads, plus one. -/
def countS : Sym := .bin .add .W64 (.load 1 232 8) (.lit 1)

/-- The tail's writes with `c` scalars waiting, newest first: the count, the tag and the three
limbs at lane `4 c`. -/
def tailMem (c : Nat) : List Write :=
  [⟨1, 232, 8, countS⟩, ⟨1, 32 * c + 56, 8, .lit 1⟩, ⟨1, 32 * c + 48, 8, .reg .X20⟩,
    ⟨1, 32 * c + 40, 8, .reg .X22⟩, ⟨1, 32 * c + 32, 8, .reg .X21⟩]

/-- The state the tail ends in: the callee-saved registers, X29 and X30 loaded from the frame, SP
above it. -/
def tailEnd (c : Nat) : SState :=
  { init [(48, true), (240, false)] (.ptr 0 48)
      [(.X0, .lit (4 * c)), (.X8, countS), (.X9, .load 1 232 8), (.X10, .lit 1),
        (.X19, .load 0 40 8), (.X20, .load 0 32 8), (.X21, .load 0 24 8), (.X22, .load 0 16 8),
        (.X29, .load 0 0 8), (.X30, .load 0 8 8)] with
    mem := tailMem c }

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 (after b1 (after b0 entryS))
sym_block run_b4 := exec b4 (after b1 (after b0 entryS))
sym_block run_b3 := exec b3 zeroS

public theorem b0_mem : (after b0 entryS).mem = frameMem := by decide +kernel
public theorem b1_mem : (after b1 (after b0 entryS)).mem = frameMem := by decide +kernel
public theorem b2_mem : (after b2 (after b1 (after b0 entryS))).mem = frameMem := by decide +kernel
public theorem b4_mem : (after b4 (after b1 (after b0 entryS))).mem = frameMem := by decide +kernel
public theorem b3_mem : (after b3 zeroS).mem = zeroMem := by decide +kernel

/-- The prologue writes in the frame. -/
public theorem frameMem_in : ∀ w ∈ frameMem, w.r = 0 ∧ w.off + w.n ≤ 48 := by decide +kernel

/-- The writes after `keccak_f` are in the state. -/
public theorem zeroMem_in : ∀ w ∈ zeroMem, w.r = 0 ∧ w.off + w.n ≤ 240 := by decide +kernel

/-- The tail writes in the state. -/
public theorem tailMem_in : ∀ c < 4, ∀ w ∈ tailMem c, w.r = 1 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

/-- The lane of the write: the count, shifted left by two. -/
public theorem ubfm_count : ∀ c < 4,
    UnOp.apply (.ubfm 62 61) .W64 (BitVec.ofNat 64 c) = BitVec.ofNat 64 (4 * c) := by
  decide +kernel

/-- The write covering byte `i` of a slot of the frame. -/
public theorem findWrite_frame : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) frameMem = some (.reg p.2, i) := by
  decide +kernel

/-- The write covering byte `j` of the state after `keccak_f`: zero over the rate and the count. -/
public theorem findWrite_zero : ∀ j < 240, findWrite 0 j zeroMem =
    if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then some (.lit 0, j % 8) else none := by
  decide +kernel

/-- **The tail**, with `c` scalars waiting. -/
public theorem run_b5 : ∀ c < 4, exec b5 (tailS c) = some (tailEnd c, .ret) := by decide +kernel

/-- The write covering byte `j` of the state after the tail: the limbs and the tag over lanes
`4 c` to `4 c + 3`, and the count. -/
public theorem findWrite_tail : ∀ c < 4, ∀ j < 240, findWrite 1 j (tailMem c) =
    if 232 ≤ j then some (countS, j - 232)
    else if 32 * c + 56 ≤ j ∧ j < 32 * c + 64 then some (.lit 1, j - (32 * c + 56))
    else if 32 * c + 32 ≤ j ∧ j < 32 * c + 56 then
      some (.reg (if j < 32 * c + 40 then .X21 else if j < 32 * c + 48 then .X22 else .X20),
        (j - 32 * c) % 8)
    else none := by
  decide +kernel

end NativeRustcProverArm.Transcript.Observe
