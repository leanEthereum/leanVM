module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState
public import NativeRustcVm.KeccakGkr.Open

/-! Decompose the model's layer fold at the boundaries of its unrolled machine calls. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeVm.Model LeanVM.Protocol.Verifier

@[expose] public section

abbrev Result := Array EW × Array EW

def layersFrom (logSteps j : Nat) (c : KeccakClaimW) : VM KeccakClaimW :=
  (List.range' j (keccakDepth - j)).foldlM (fun c step ↦ verifyKeccakLayer logSteps step c) c

def afterLayers (logSteps j : Nat) (inst : Array EW) (first c : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) : VM Result := do
  let claim ← layersFrom logSteps j c
  keccakOpen logSteps inst first claim committed inputs

end

public section

theorem afterLayers_start (logSteps : Nat) (inst : Array EW) (first : KeccakClaimW) (committed : EW)
    (inputs : Array EW × EW) :
    afterFirst logSteps inst first committed inputs = afterLayers logSteps 0 inst first first committed inputs := by
  unfold afterFirst afterLayers NativeVm.Model.keccakLayers layersFrom
  rw [List.range_eq_range']
  rfl

private theorem layersFrom_succ (logSteps : Nat) {j : Nat} (hj : j < keccakDepth) (c : KeccakClaimW) :
    layersFrom logSteps j c = (verifyKeccakLayer logSteps j c >>= layersFrom logSteps (j + 1)) := by
  rw [layersFrom, show keccakDepth - j = (keccakDepth - (j + 1)) + 1 by omega, List.range'_succ,
    List.foldlM_cons]
  rfl

theorem afterLayers_some {logSteps j : Nat} (hj : j < keccakDepth) {inst : Array EW}
    {first c c' : KeccakClaimW} {committed : EW} {inputs : Array EW × EW} {s s' : TState}
    (h : (verifyKeccakLayer logSteps j c).run s = some (c', s')) :
    (afterLayers logSteps j inst first c committed inputs).run s =
      (afterLayers logSteps (j + 1) inst first c' committed inputs).run s' := by
  unfold afterLayers
  rw [layersFrom_succ logSteps hj, bind_assoc, StateT.run_bind, h]
  rfl

theorem afterLayers_none {logSteps j : Nat} (hj : j < keccakDepth) {inst : Array EW}
    {first c : KeccakClaimW} {committed : EW} {inputs : Array EW × EW} {s : TState}
    (h : (verifyKeccakLayer logSteps j c).run s = none) :
    (afterLayers logSteps j inst first c committed inputs).run s = none := by
  unfold afterLayers
  rw [layersFrom_succ logSteps hj, bind_assoc, StateT.run_bind, h]
  rfl

theorem afterLayers_end (logSteps : Nat) (inst : Array EW) (first c : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) :
    afterLayers logSteps keccakDepth inst first c committed inputs = keccakOpen logSteps inst first c committed inputs := by
  unfold afterLayers layersFrom
  rw [Nat.sub_self]
  exact pure_bind _ _

end

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
