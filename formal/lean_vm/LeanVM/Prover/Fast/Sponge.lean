import Statement.Verifier.Lib

open EthLib.Cryptography.Hash.Keccak (State keccakF)

/-!
# The sponge's permutation input, compiled once per permutation

`duplexInput` reads each of the sixteen rate lanes from the list of the waiting scalars' lanes,
rebuilt for each; `duplexInput.fast` builds it once, as an array.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Semantics

/-- `duplexInput`, the waiting scalars' lanes built once. -/
def duplexInput.fast (sp : Sponge) : State :=
  let lanes := (pendingLanes sp.pending).toArray
  State.ofFn fun i ↦ if i.val < 16 then lanes.getD i 0 else State.getD sp.state i

/-- **`duplexInput` compiles with the lanes built once.** -/
@[csimp] theorem duplexInput.fast_eq : @duplexInput = @duplexInput.fast := by
  funext sp
  simp only [duplexInput, duplexInput.fast, State.overwrite]
  congr 1
  funext i
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, State.get]

end LeanVM.Protocol.Compile
