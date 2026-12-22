module

public import NativeRustcVmArm.Spec.KeccakGkr

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeVm.Model NativeRustcVm.KeccakGkr LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

abbrev runOpen (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) (m : MachineData) :=
  (keccakOpen inst.size inst first claim (openCommitted m) (iw, openInputValue m)).run s

abbrev startClaim (gamma : EW) (claim : KeccakClaimW) (m : MachineData) : EW :=
  claim.value + gamma * (openCommitted m + gamma * openInputValue m)

abbrev challenge (t : TState) : EW := t.sponge.squeeze.1

def squeezed (t : TState) : TState := { t with sponge := t.sponge.squeeze.2 }

abbrev slotKernel (n : Nat) (p : Array EW) : Array EW := eqKernel (p.extract n p.size)

abbrev inputRow (n : Nat) (claim : KeccakClaimW) (p : Array EW) : Array EW :=
  keccakSlotRow n claim 0 keccakSegments (slotKernel n p)

abbrev committedRow (n : Nat) (first : KeccakClaimW) (p : Array EW) : Array EW :=
  keccakSlotRow n first 1 (keccakSegments - 1) (slotKernel n p)

/-- The arithmetic the final check compares with the reduced sumcheck claim. -/
def checkValue (inst : Array EW) (first claim : KeccakClaimW) (iw : Array EW)
    (gamma : EW) (p sl : Array EW) : EW :=
  let n := inst.size
  let step := p.extract 0 n
  (multilinearEval claim.mu (step.extract 0 4) *
      eqEval (claim.point.extract 0 (n - 4)) (step.extract 4 step.size)) *
      dot (inputRow n claim p) sl +
    eqEval inst step * gamma *
      dot (addInputWindows gamma iw (slotKernel n p) (committedRow n first p)) sl

end

public section

variable {s t : TState} {m0 : MachineData} {inst iw : Array EW} {first claim : KeccakClaimW}

/-- The opening run, separated at the native calls that can reject and at the final comparison. -/
theorem runOpen_eq : runOpen s inst first claim iw m0 =
    let gamma := challenge s
    ((sumcheckPlain (startClaim gamma claim m0) 3 (inst.size + qkeccakSlotBits)).run
      (squeezed s)).bind fun r ↦
      ((readScalars 64).run r.2).bind fun sl ↦
        if checkValue inst first claim iw gamma r.1.1 sl.1 == r.1.2 then
          some ((r.1.1, sl.1), sl.2) else none := by
  rw [runOpen, keccakOpen_factored, StateT.run_bind]
  simp only [Option.bind_eq_bind, Option.bind_some, StateT.run_bind,
    show sampleChallenge.run s = some (challenge s, squeezed s) from rfl,
    show kBits = 64 from rfl]
  change ((sumcheckPlain (startClaim (challenge s) claim m0) 3
    (inst.size + qkeccakSlotBits)).run (squeezed s)).bind _ = _
  cases hs : (sumcheckPlain (startClaim (challenge s) claim m0) 3
      (inst.size + qkeccakSlotBits)).run (squeezed s) with
  | none => rfl
  | some r =>
    obtain ⟨⟨p, value⟩, t'⟩ := r
    simp only [Option.bind_some]
    cases hr : (readScalars 64).run t' with
    | none => rfl
    | some sl =>
      obtain ⟨sl, t''⟩ := sl
      simp only [Option.bind_some]
      change ((require (checkValue inst first claim iw (challenge s) p sl == value)).run t'').bind _ = _
      cases hc : checkValue inst first claim iw (challenge s) p sl == value <;> rfl

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
