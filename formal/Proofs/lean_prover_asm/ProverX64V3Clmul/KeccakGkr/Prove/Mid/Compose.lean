module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `slot_weights`' return to the segment's `eq_table` (x86-64)

`mid_267_1658`: from `c267` (`At267`) to `c1658` (`At1658`) or a stop, through the seams of
`Mid.Seams` and `add_scalar`:

| step | statement |
| --- | --- |
| `267 → 702`, the slot scans and the groups | `Scan702Stmt` |
| `702 → 883`, the `BitFold`s' dispatch | `Folds883Stmt` |
| `883 → 1239`, `step_sums`' dispatch, the frees, `AtInstance::new` | `Sums1239Stmt` |
| `1239 → 1590`, `AtInstance::value`'s dispatch, the accumulators' XOR | `Value1590Stmt` |
| `1590 → 1658`, the accumulators freed, `add_scalar(cv)` | `Add1658Stmt` |

Each step is a `SegStmt`: from a cut with its predicate to the next cut with its own, or a stop,
for every placement of the code and every call with `ProvePre` (`Entry`) and the callees'
contracts `H`. The steps are hypotheses here, so that each lands in its own module; `H` is the
conjunction of the contracts they take, which the composition of the whole function supplies.
From `c1658` on, `mid_to_return` takes over.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **A step of `prove`'s code** from cut `c₁` with `P₁` and the outer memory `O₁`, to cut `c₂`
with `P₂` and `O₂`, or a stop: for every placement and every call with `ProvePre` and the callees'
contracts `H`. -/
def SegStmt [Host] (H : Call → Prop) (O₁ O₂ : Call → BitVec 64 → Prop) (c₁ c₂ : Cut2)
    (P₁ P₂ : Call → (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ {k : Nat} {c : Call} {g : Nat → BitVec 64} {st : MachineState},
    Placed WitnessProve.code k → Entry c → H c → At2 k c.m0 2008 (O₁ c) NoH c₁ (P₁ c) g st (rtRel (RelC c)) →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (O₂ c) NoH c₂ (P₂ c) g' st' (rtRel (RelC c))) st

/-- **The slot scans and the groups** (`267 → 702`). -/
abbrev Scan702Stmt [Host] (H : Call → Prop) : Prop :=
  SegStmt H Out Out c267 c702 P267 P702

/-- **The `BitFold`s' dispatch** (`702 → 883`). -/
abbrev Folds883Stmt [Host] (H : Call → Prop) : Prop :=
  SegStmt H Out Out c702 c883 P702 P883

/-- **`step_sums`' dispatch, the frees and `AtInstance::new`** (`883 → 1239`). -/
abbrev Sums1239Stmt [Host] (H : Call → Prop) : Prop :=
  SegStmt H Out Out c883 c1239 P883 P1239

/-- **`AtInstance::value`'s dispatch and the accumulators' XOR** (`1239 → 1590`). -/
abbrev Value1590Stmt [Host] (H : Call → Prop) : Prop :=
  SegStmt H Out Out c1239 c1590 P1239 P1590

/-- **The accumulators freed and `add_scalar(cv)`** (`1590 → 1658`): the transcript's proof may
move (`OutT`), for every layer prover `pl` the state at `1658` names. -/
abbrev Add1658Stmt [Host] (H : Call → Prop) : Prop :=
  ∀ pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat →
      LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim,
    SegStmt H Out OutT c1590 c1658 P1590 fun c ↦ P1666 c pl

variable [Host] {H : Call → Prop} {O₁ O₂ O₃ : Call → BitVec 64 → Prop} {c₁ c₂ c₃ : Cut2}
  {P₁ P₂ P₃ : Call → (Nat → BitVec 64) → MachineData → Prop}

/-- Two steps, one after the other. -/
theorem SegStmt.trans (h₁ : SegStmt H O₁ O₂ c₁ c₂ P₁ P₂) (h₂ : SegStmt H O₂ O₃ c₂ c₃ P₂ P₃) :
    SegStmt H O₁ O₃ c₁ c₃ P₁ P₃ := fun hp he hH hA ↦
  (h₁ hp he hH hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ h₂ hp he hH h

/-- **From `267` to `1658`**, or a stop: the five steps. -/
theorem mid_267_1658 {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (h702 : Scan702Stmt H) (h883 : Folds883Stmt H) (h1239 : Sums1239Stmt H)
    (h1590 : Value1590Stmt H) (h1658 : Add1658Stmt H)
    (hp : Placed WitnessProve.code k) (he : Entry c) (hH : H c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', At1658 k c pl g' st') st :=
  SegStmt.trans (SegStmt.trans (SegStmt.trans (SegStmt.trans h702 h883) h1239) h1590)
    (h1658 pl) hp he hH hA

end

#guard_axioms mid_267_1658

end ProverX64V3Clmul.KeccakGkr.Prove
