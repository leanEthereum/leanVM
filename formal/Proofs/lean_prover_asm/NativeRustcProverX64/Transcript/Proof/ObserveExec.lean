module

public import Elf.X64.Sym
public import Bridge.NativeRustcProverX64.Transcript.Code.Observe
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Observe

/-!
# `transcript_observe`'s blocks, run by the symbolic executor (x86-64)

The frame: the 56 bytes from 48 below the entry's RSP (`frm`): the return-address slot of its call
(offset 0), the pushed registers (8 to 47) and its return address (48). After the prologue RSP is
the frame's offset 8.

The symbolic states its proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`, then `b1`, which reads the scalar's limbs and the count, then
  either `b2`, ending in `callq keccak_f`, or `b4`, the bound check): region 0 the frame (RSP at
  48), region 1 the state (RDI), region 2 the scalar (RSI);
- `roomS c`, at `.LObserve_4` with `c < 4` scalars waiting (`b5`: the limbs and the tag stored at
  lanes `4 c`, the count, the epilogue, `retq`): the state `b4` leaves, RDI the lane index `4 c`;
- `postS`, after `keccak_f` (`b3`: the rate and the count zeroed, then `b5` at lane 0): region 0
  the frame (RSP at 8), region 1 the state (RBX).
-/

namespace NativeRustcProverX64.Transcript.Observe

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

/-- A block's run, from its exit alone. -/
theorem exec_of_exit {ds : List Directive} {S : SState} {x : Exit}
    (h : (exec ds S).map (·.2) = some x) : exec ds S = some (after ds S, x) := by
  unfold after
  cases hx : exec ds S with
  | none => rw [hx] at h; cases h
  | some r =>
    rw [hx] at h
    cases h
    rfl

/-- At the entry. -/
def entryS : SState := init [56, 240, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]

/-- After the count is read (`b1`). -/
def countS : SState := after b1 (after b0 entryS)

/-- At `.LObserve_4` with `c` scalars waiting: RDI the lane index. -/
def roomS (c : Nat) : SState := (after b4 countS).setReg .rdi (some (.lit (4 * c)))

/-- After `keccak_f`. -/
def postS : SState := init [56, 240] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The write covering byte `j` of the state after the scalar is stored at lanes `4 i`: the count,
the three limbs `x0`, `x1`, `x2`, the tag. -/
def stored (count x0 x1 x2 : Sym) (i j : Nat) : Option (Sym × Nat) :=
  if 232 ≤ j then some (count, j - 232)
  else if j < 32 + 32 * i ∨ 64 + 32 * i ≤ j then none
  else if j < 40 + 32 * i then some (x0, j - (32 + 32 * i))
  else if j < 48 + 32 * i then some (x1, j - (40 + 32 * i))
  else if j < 56 + 32 * i then some (x2, j - (48 + 32 * i))
  else some (.lit 1, j - (56 + 32 * i))

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 countS
sym_block run_b4 := exec b4 countS

/-- The blocks before `keccak_f` write the pushed registers and the call's return address into the
frame's bytes 0 to 47. -/
public theorem b2_mem : ∀ w ∈ (after b2 countS).mem, w.r = 0 ∧ w.off + w.n ≤ 48 := by
  decide +kernel

/-- `b5` returns from `.LObserve_4`, whatever the lane index. -/
public theorem b5_exit : ∀ c < 4, (exec b5 (roomS c)).map (·.2) = some (.ret (.load 0 48 8)) := by
  decide +kernel

/-- `b5` leaves RSP above the return address. -/
public theorem b5_rsp : ∀ c < 4, (after b5 (roomS c)).reg .rsp = some (.ptr 0 56) := by
  decide +kernel

/-- `b5` pops the registers the prologue pushed. -/
public theorem b5_keeps : ∀ c < 4, keeps entryS (after b5 (roomS c)) = true := by
  decide +kernel

/-- With room, the function writes the pushed registers into the frame's bytes 8 to 47, and the
state. -/
public theorem b5_mem : ∀ c < 4, ∀ w ∈ (after b5 (roomS c)).mem,
    (w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 48) ∨ (w.r = 1 ∧ w.off + w.n ≤ 240) := by
  decide +kernel

/-- The write covering byte `j` of the state after `b5` with room. -/
public theorem findWrite_b5 : ∀ c < 4, ∀ j < 240, findWrite 1 j (after b5 (roomS c)).mem =
    stored (.bin .add .W64 (.load 1 232 8) (.lit 1)) (.load 2 0 8) (.load 2 8 8) (.load 2 16 8)
      c j := by
  decide +kernel

sym_block run_b3 := exec b3 postS
sym_block run_b5 := exec b5 (after b3 postS)

/-- After `keccak_f` the function writes the state only. -/
public theorem post_mem : ∀ w ∈ (after b5 (after b3 postS)).mem, w.r = 1 ∧ w.off + w.n ≤ 240 := by
  decide +kernel

/-- The write covering byte `j` of the state after `b3` and `b5`: the scalar at lane 0, then the
zeroed rate. -/
public theorem findWrite_post : ∀ j < 240, findWrite 1 j (after b5 (after b3 postS)).mem =
    if 64 ≤ j ∧ j < 160 then some (.lit 0, j % 8)
    else stored (.lit 1) (.reg .r14) (.reg .r15) (.reg .r12) 0 j := by
  decide +kernel

end NativeRustcProverX64.Transcript.Observe
