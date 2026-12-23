module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Seg
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddDuplex
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `slot_weights`' return to the segment's `eq_table`: the proved steps

`mid_267_1658_of`: `mid_267_1658` with the steps proved so far in place, the callees' contracts of
those steps bundled in `MidH`:

| step | proof | contracts |
| --- | --- | --- |
| `267 → 702` | `scan_267_702` | `ScanH` |
| `702 → 883` | `folds_883` (with the dispatch's `DispSpec`) | `Folds883H` |
| `1590 → 1610` | `add_free` | `FreeSpec`, `DuplexSpec` |

The steps still open (`883 → 1239`, `1239 → 1590`, `1610 → 1651`, `1651 → 1658`) stay hypotheses,
for the contracts `Hr` they take.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The contracts the proved steps take.** -/
def MidH [Host] (c : Call) : Prop :=
  ScanH c ∧ Folds883H c ∧ FreeSpec c.rt c.S ∧ DuplexSpec

end

public section

variable [Host] {H H' : Call → Prop} {O₁ O₂ : Call → BitVec 64 → Prop} {c₁ c₂ : Cut2}
  {P₁ P₂ : Call → (Nat → BitVec 64) → MachineData → Prop}

/-- **A step under stronger contracts.** -/
theorem SegStmt.mono (h : SegStmt H O₁ O₂ c₁ c₂ P₁ P₂) (hH : ∀ c, H' c → H c) :
    SegStmt H' O₁ O₂ c₁ c₂ P₁ P₂ := fun hp he hHc hA ↦ h hp he (hH _ hHc) hA

/-- **From `267` to `1658`**, or a stop, with the proved steps (`MidH`) and the open ones under
the contracts `Hr`. -/
theorem mid_267_1658_of {Hr : Call → Prop} (D : DispCode WitnessProve.code K1)
    (hds : ∀ {k c n Sd Si Sw Bf Val PreD PreI}, DispSpec D k c n Sd Si Sw Bf Val PreD PreI)
    (h1239 : Sums1239Stmt Hr) (h1590 : Value1590Stmt Hr) (h1651 : AddSlotStmt Hr)
    (h1658 : AddPushStmt Hr) {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (hp : Placed WitnessProve.code k) (he : Entry c) (hH : MidH c ∧ Hr c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', At1658 k c pl g' st') st :=
  mid_267_1658 (H := fun c ↦ MidH c ∧ Hr c)
    (scan_267_702.mono fun _ h ↦ h.1.1)
    ((folds_883 (H := fun c ↦ MidH c ∧ Hr c) (fun _ h ↦ h.1.2.1) D hds))
    (h1239.mono fun _ h ↦ h.2) (h1590.mono fun _ h ↦ h.2)
    (add_1658 (add_free fun _ h ↦ ⟨h.1.2.2.1, h.1.2.2.2⟩) (h1651.mono fun _ h ↦ h.2)
      fun pl ↦ (h1658 pl).mono fun _ h ↦ h.2)
    hp he hH hA

end

#guard_axioms mid_267_1658_of

end ProverX64V3Clmul.KeccakGkr.Prove
