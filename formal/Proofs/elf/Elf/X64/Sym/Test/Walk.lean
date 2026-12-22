module

public import Elf.X64.Sym.WalkCmd
public import Bridge.NativeRustcProverX64.Transcript.Code.Observe
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
public meta import Bridge.NativeRustcProverX64.Transcript.Code.Observe
public meta import Elf.X64.Sym.WalkCmd

/-!
# The whole-function walk on a pinned function

`transcript_observe` of the pinned x86-64 assembly (57 directives, four branches): entry, the count
check, either the `keccak_f` call or the bound check and the store. The walk from the entry, no
cuts, gives four leaves, each by its conditions:
- the scalar's tag is nonzero: `panic_fmt` (a call leaf);
- count `≠ 4` and `4 * count ≥ 22`: `slice_index_fail` (a call leaf);
- count `≠ 4` and `4 * count < 22`: directive 41, the lane store at the symbolic lane `4 * count`,
  which the executor cannot place (`stuck`; the function's proof starts from `roomS c` there);
- count `= 4`: the `keccak_f` call, returning to directive 17.
-/

namespace NativeRustcX64.Sym.Test.Walk

open NativeRustcProverX64.Transcript.Observe

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- At the entry: region 0 the frame (RSP at 48), region 1 the state (RDI), region 2 the scalar
(RSI). -/
def entryS : SState := init [56, 240, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]

sym_walk w := run code (jumpTable code) [] 0 entryS

/-- The branches and their targets' labels, as the walk's hint. -/
example : jumpTable code = [(7, 55), (14, 36), (35, 40), (39, 52)] := by decide +kernel

/-- An ingested prover function's written-out table (`Ingest.jumpTargetsSrc`) is `jumpTable` of its code. -/
example : ProverX64V3Clmul.Verifier.FieldClmul.jumpTargets =
    jumpTable ProverX64V3Clmul.Verifier.FieldClmul.code := by decide +kernel

/-- Where the four paths stop. -/
example : (run code (jumpTable code) [] 0 entryS).map (·.map (·.stop)) =
    some [.call "_RNvNtCs1gUZZmupoa8_4core9panicking9panic_fmt" 57,
      .call "_RNvNtNtCs1gUZZmupoa8_4core5slice5index16slice_index_fail" 55, .stuck 41,
      .call "_RNvCsndc0WgnAaH_9keccak2568keccak_f" 17] := by
  rw [w]
  rfl

/-- The `keccak_f` path took two branches: the count is 4 and the tag is zero. -/
example : ((run code (jumpTable code) [] 0 entryS).bind (·.getLast?)).map (·.conds) =
    some [((SBool.cmp .eq .W64 (.load 1 232 8) (.lit 4)).not, false),
      ((SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).not, false)] := by
  rw [w]
  rfl

/-- The bound-check path's conditions, newest first: `4 * count < 22` fails. -/
example : ((run code (jumpTable code) [] 0 entryS).bind (·[1]?)).map (·.conds) =
    some [((SBool.cmp .ult .W64 (.bin .shl .W64 (.load 1 232 8) (.lit 2)) (.lit 22)).not, true),
      ((SBool.cmp .eq .W64 (.load 1 232 8) (.lit 4)).not, true),
      ((SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).not, false)] := by
  rw [w]
  rfl

/-- info: 'NativeRustcX64.Sym.walk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_ok

/-- info: 'NativeRustcX64.Sym.walk_then' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms walk_then

end NativeRustcX64.Sym.Test.Walk
