module

public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names
public import Bridge.NativeRustcProverX64.Transcript.Code.AbsorbNonce
public meta import Bridge.NativeRustcProverX64.Transcript.Code.AbsorbNonce

/-!
# `transcript_absorb_nonce`'s blocks, run by the symbolic executor (x86-64)

The frame: the 40 bytes from 32 below the entry's RSP (`frm`): the return-address slot of its
calls (offset 0), the pushed RAX, RBX and R14 (8 to 31) and its return address (32). After the
prologue RSP is the frame's offset 8.

The symbolic states its proof starts blocks from and the executor's results (`run_b<k>`):
- `entryS`, at the entry (`b0`, then `b1`): region 0 the frame (RSP at 32), region 1 the state
  (RDI);
- `headS`, after the prologue: at the permutation of four waiting scalars (`b2`, ending in
  `callq keccak_f`), after it (`b3`), at `.LAbsorbNonce_3` (`b4`) and after the nonce's
  permutation (`b6`): region 0 the state (RBX), region 1 the frame (RSP at 8);
- `midS c`, at `.LAbsorbNonce_4` (`b5`, ending in `callq keccak_f`) with `c` scalars waiting:
  `headS` with RDI the literal `4 c`, the lane the nonce is stored at.
-/

namespace NativeRustcProverX64.Transcript.AbsorbNonce

open NativeRustcX64 NativeRustcX64.Sym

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

/-- At the entry. -/
def entryS : SState := init [40, 240] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]

/-- After the prologue. -/
def headS : SState := init [240, 40] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

/-- At `.LAbsorbNonce_4` with `c` scalars waiting. -/
def midS (c : Nat) : SState :=
  init [240, 40] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8), (.rdi, .lit (4 * c))]

end

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)

/-- The prologue writes the pushed registers into the frame's bytes 8 to 31. -/
public theorem b1_mem : ∀ w ∈ (after b1 (after b0 entryS)).mem,
    w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 32 := by
  decide +kernel

sym_block run_b2 := exec b2 headS

/-- `b2` writes only the return address, at the frame's offset 0. -/
public theorem b2_mem : ∀ w ∈ (after b2 headS).mem, w.r = 1 ∧ w.off + w.n ≤ 8 := by
  decide +kernel

sym_block run_b3 := exec b3 headS

/-- The newest write over lane `j` of the state after `b3`: zero in the rate. -/
public theorem b3_lanes : ∀ j < 25, firstOverlap 0 (32 + 8 * j) 8 (after b3 headS).mem =
    if j < 16 then some ⟨0, 32 + 8 * j, 8, .lit 0⟩ else none := by
  decide +kernel

/-- `b3` writes the state's lanes and count. -/
public theorem b3_mem : ∀ w ∈ (after b3 headS).mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 240 := by
  decide +kernel

sym_block run_b4 := exec b4 headS

/-- `b5` from each count of waiting scalars: it ends in the call of `keccak_f`. -/
public theorem run_b5 : ∀ c < 4, exec b5 (midS c) =
    some (after b5 (midS c), .call NativeRustcX64.Common.KeccakF.entryLabel) := by
  decide +kernel

/-- The newest write over lane `j` of the state after `b5`: the nonce, two zero limbs and the tag
over lanes `4 c` to `4 c + 3`. -/
public theorem b5_lanes : ∀ c < 4, ∀ j < 25,
    firstOverlap 0 (32 + 8 * j) 8 (after b5 (midS c)).mem =
      if j = 4 * c then some ⟨0, 32 + 8 * j, 8, .reg .r14⟩
      else if j = 4 * c + 1 then some ⟨0, 32 + 8 * j, 8, .lit 0⟩
      else if j = 4 * c + 2 then some ⟨0, 32 + 8 * j, 8, .lit 0⟩
      else if j = 4 * c + 3 then some ⟨0, 32 + 8 * j, 8, .lit 4⟩
      else none := by
  decide +kernel

/-- `b5` writes the state's lanes and count, and the return address at the frame's offset 0. -/
public theorem b5_mem : ∀ c < 4, ∀ w ∈ (after b5 (midS c)).mem,
    (w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 240) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

/-- The registers after `b5`: RSP at the frame's base, RDI at the lanes, the callee-saved ones
kept. -/
public theorem b5_regs : ∀ c < 4, (after b5 (midS c)).reg .rsp = some (.ptr 1 0) ∧
    (after b5 (midS c)).reg .rdi = some (.ptr 0 32) ∧
    keeps (midS c) (after b5 (midS c)) = true := by
  decide +kernel

sym_block run_b6 := exec b6 headS

/-- The newest write over lane `j` of the state after `b6`: zero in the rate. -/
public theorem b6_lanes : ∀ j < 25, firstOverlap 0 (32 + 8 * j) 8 (after b6 headS).mem =
    if j < 16 then some ⟨0, 32 + 8 * j, 8, .lit 0⟩ else none := by
  decide +kernel

/-- `b6` writes the state only. -/
public theorem b6_mem : ∀ w ∈ (after b6 headS).mem, w.r = 0 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

end NativeRustcProverX64.Transcript.AbsorbNonce
