module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Seg
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddDuplex
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg883
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg1153
public import ProverAsm.Heavy

/-!
# `Witness::prove` from `slot_weights`' return to the segment's `eq_table`: the proved steps

`mid_267_1658_of`: `mid_267_1658` with the steps proved so far in place, the callees' contracts of
those steps bundled in `MidH`:

| step | proof | contracts |
| --- | --- | --- |
| `267 → 702` | `scan_267_702` | `ScanH` |
| `702 → 883` | `folds_883` | `Folds883H` |
| `883 → 1239` | `sums_1239` (`seg_883`, `seg_1153_1239`) | `Sums1153H`, `FreeSpec`, `MemcpySpec` |
| `1590 → 1610` | `add_free` | `FreeSpec`, `DuplexSpec` |

The dispatches' vtables are the entry's (`ProvePre.vt`, `ProvePre.vtS`). The steps still open
(`1239 → 1590`, `1610 → 1651`, `1651 → 1658`) stay hypotheses,
for the contracts `Hr` they take.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The contracts the proved steps take.** -/
def MidH [Host] (c : Call) : Prop :=
  ScanH c ∧ Folds883H c ∧ Sums1153H c ∧ MemcpySpec c.S ∧ FreeSpec c.rt c.S ∧ DuplexSpec

end

public section

variable [Host] {H H' : Call → Prop} {O₁ O₂ : Call → BitVec 64 → Prop} {c₁ c₂ : Cut2}
  {P₁ P₂ : Call → (Nat → BitVec 64) → MachineData → Prop}

/-- **A step under stronger contracts.** -/
theorem SegStmt.mono (h : SegStmt H O₁ O₂ c₁ c₂ P₁ P₂) (hH : ∀ c, H' c → H c) :
    SegStmt H' O₁ O₂ c₁ c₂ P₁ P₂ := fun hp he hHc hA ↦ h hp he (hH _ hHc) hA

/-- **`step_sums`' dispatch, the frees and `AtInstance::new`** (`883 → 1239`): `seg_883`, then
`seg_1153_1239`. -/
theorem sums_1239 {H : Call → Prop}
    (hH : ∀ c, H c → Sums1153H c ∧ FreeSpec c.rt c.S ∧ MemcpySpec c.S) : Sums1239Stmt H :=
    fun hp he hHc hA ↦ by
  obtain ⟨hS, hfree, hmc⟩ := hH _ hHc
  exact (seg_883 hp he hS hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h))
    fun ⟨_, h⟩ ↦ seg_1153_1239 hp he hfree hS.1 hmc h

/-- **From `267` to `1658`**, or a stop, with the proved steps (`MidH`) and the open ones under
the contracts `Hr`. -/
theorem mid_267_1658_of {Hr : Call → Prop}
    (h1590 : Value1590Stmt Hr) (h1651 : AddSlotStmt Hr)
    (h1658 : AddPushStmt Hr) {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (hp : Placed WitnessProve.code k) (he : Entry c) (hH : MidH c ∧ Hr c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', At1658 k c pl g' st') st := by
  let H : Call → Prop := fun c ↦ MidH c ∧ Hr c
  have hr : ∀ c, H c → Hr c := fun _ h ↦ h.2
  have s702 : Scan702Stmt H := SegStmt.mono scan_267_702 fun _ h ↦ h.1.1
  have s883 : Folds883Stmt H := folds_883 fun _ h ↦ h.1.2.1
  have s1239 : Sums1239Stmt H :=
    sums_1239 fun _ h ↦ ⟨h.1.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.1⟩
  have sAdd : Add1658Stmt H := add_1658 (add_free fun _ h ↦ ⟨h.1.2.2.2.2.1, h.1.2.2.2.2.2⟩)
    (SegStmt.mono h1651 hr) fun pl ↦ SegStmt.mono (h1658 pl) hr
  exact mid_267_1658 s702 s883 s1239 (SegStmt.mono h1590 hr) sAdd hp he hH hA

end

#guard_axioms sums_1239
#guard_axioms mid_267_1658_of

end ProverX64V3Clmul.KeccakGkr.Prove
