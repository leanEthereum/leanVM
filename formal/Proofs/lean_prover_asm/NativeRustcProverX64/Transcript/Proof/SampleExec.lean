module

public import Elf.X64.Sym
public import Bridge.NativeRustcProverX64.Transcript.Code.Sample
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Sample

/-!
# `transcript_sample`'s blocks, run by the symbolic executor (x86-64)

The frame: the 40 bytes from 32 below the entry's RSP: the return-address slot of its call
(offset 0), the pushed RAX, RBX and R14 (8 to 31) and its return address (32).

The symbolic states its proof starts blocks from and the executor's results (`run_*`):
- `entryS`, at the entry (`b0`, ending in the branch on the tag of `ground`): region 0 the frame
  (RSP at 32), region 1 the state (RDI), region 2 the output (RSI). With a challenge waiting `b1`
  and `b4` follow from `b0`'s state (`groundS` where they return), else `b2`, ending in
  `callq keccak_f` (`callS`);
- `outS`, after `keccak_f` (`b3`, `b4`: the challenge read, the rate and the count zeroed, the
  challenge stored, the epilogue, `retq`; `freshS` where they return): region 0 the frame (RSP at
  8), region 1 the state (R14), region 2 the output (RBX).
-/

namespace NativeRustcProverX64.Transcript.Sample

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
def entryS : SState := init [40, 240, 24] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]

/-- After `keccak_f`. -/
def outS : SState := init [40, 240, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbx, .ptr 2 0)]

/-- Where the function returns a waiting challenge. -/
def groundS : SState := after b4 (after b1 (after b0 entryS))

/-- At `callq keccak_f`. -/
def callS : SState := after b2 (after b0 entryS)

/-- Where the function returns a challenge of its own permutation. -/
def freshS : SState := after b4 (after b3 outS)

/-- The prologue's slots in the frame that the epilogue pops. -/
def slots : List (Nat × Reg64) := [(16, .rbx), (24, .r14)]

/-- The challenge's words at the output, as `b3` reads them from the permuted lanes: lane 0 XOR
lane 3, lane 3 XOR lane 1, lane 2. -/
def outWords : List (Nat × Sym) :=
  [(0, .bin .xor .W64 (.load 1 32 8) (.load 1 56 8)),
    (8, .bin .xor .W64 (.load 1 56 8) (.load 1 40 8)), (16, .load 1 48 8)]

/-- Each region's bytes a write of `ws` may cover: its first `lims[r]`. -/
def writesIn (ws : List Write) (lims : List Nat) : Bool :=
  ws.all fun w => w.off + w.n ≤ lims.getD w.r 0

end

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b4g := exec b4 (after b1 (after b0 entryS))
sym_block run_b2 := exec b2 (after b0 entryS)
sym_block run_b3 := exec b3 outS
sym_block run_b4 := exec b4 (after b3 outS)

/-! ## A waiting challenge -/

/-- The writes are the pushes, the tag and the output. -/
public theorem groundS_mem : writesIn groundS.mem [32, 8, 24] = true := by decide +kernel

/-- The state's tag is zeroed, and nothing else of it written. -/
public theorem groundS_state : ∀ j < 240, findWrite 1 j groundS.mem =
    if j < 8 then some (.lit 0, j) else none := by
  decide +kernel

/-- The output is the three words after the tag. -/
public theorem groundS_out : ∀ j < 24, findWrite 2 j groundS.mem =
    some (.load 1 (8 + 8 * (j / 8)) 8, j % 8) := by
  decide +kernel

public theorem groundS_keeps : keeps entryS groundS = true := by decide +kernel

/-! ## A challenge of its own permutation -/

/-- The writes before `keccak_f` are the pushes, the return address and the tag. -/
public theorem callS_mem : writesIn callS.mem [32, 8] = true := by decide +kernel

public theorem callS_slots : ∀ p ∈ slots, ∀ i < 8,
    findWrite 0 (p.1 + i) callS.mem = some (.reg p.2, i) := by
  decide +kernel

/-- The state's tag is zeroed, and nothing else of it written. -/
public theorem callS_state : ∀ j < 240, findWrite 1 j callS.mem =
    if j < 8 then some (.lit 0, j) else none := by
  decide +kernel

/-- The writes after `keccak_f` are in the state and the output. -/
public theorem freshS_mem : writesIn freshS.mem [0, 240, 24] = true := by decide +kernel

/-- The rate and the count are zeroed, and nothing else of the state written. -/
public theorem freshS_state : ∀ j < 240, findWrite 1 j freshS.mem =
    if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then some (.lit 0, j % 8) else none := by
  decide +kernel

public theorem freshS_out : ∀ p ∈ outWords, ∀ i < 8,
    findWrite 2 (p.1 + i) freshS.mem = some (p.2, i) := by
  decide +kernel

end NativeRustcProverX64.Transcript.Sample
