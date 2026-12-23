module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Seg
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddDuplex
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg883
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seg1153
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueSeg
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddGrow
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
| `1239 → 1590` | `value_1239_1590` | `PosixMemalignSpec`, `ValueDispH` |
| `1590 → 1610` | `add_free` | `FreeSpec`, `DuplexSpec` |
| `1610 → 1651` | `add_slot` | `ReserveSpec` |

The dispatches' vtables are the entry's (`ProvePre.vt`, `ProvePre.vtS`, `ProvePre.vtV`). The step
still open (`1651 → 1658`) stays a hypothesis, for the contracts `Hr` it takes.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The contracts the proved steps take.** -/
structure MidH [Host] (c : Call) : Prop where
  scan : ScanH c
  folds : Folds883H c
  sums : Sums1153H c
  memcpy : MemcpySpec c.S
  free : FreeSpec c.rt c.S
  duplex : DuplexSpec
  posixMemalign : PosixMemalignSpec c.rt c.S
  value : ValueDispH c
  reserve : ReserveSpec c.rt c.S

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
    (h1658 : AddPushStmt Hr) {k : Nat} {c : Call}
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (hp : Placed WitnessProve.code k) (he : Entry c) (hH : MidH c ∧ Hr c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At267 k c g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g', At1658 k c pl g' st') st := by
  let H : Call → Prop := fun c ↦ MidH c ∧ Hr c
  have hr : ∀ c, H c → Hr c := fun _ h ↦ h.2
  have s702 : Scan702Stmt H := SegStmt.mono scan_267_702 fun _ h ↦ h.1.scan
  have s883 : Folds883Stmt H := folds_883 fun _ h ↦ h.1.folds
  have s1239 : Sums1239Stmt H := sums_1239 fun _ h ↦ ⟨h.1.sums, h.1.free, h.1.memcpy⟩
  have s1590 : Value1590Stmt H := fun hp he hHc hA ↦
    value_1239_1590 hp he hHc.1.posixMemalign hHc.1.value hA
  have sAdd : Add1658Stmt H := add_1658 (add_free fun _ h ↦ ⟨h.1.free, h.1.duplex⟩)
    (add_slot fun _ h ↦ h.1.reserve) fun pl ↦ SegStmt.mono (h1658 pl) hr
  exact mid_267_1658 s702 s883 s1239 s1590 sAdd hp he hH hA

end

#guard_axioms sums_1239
#guard_axioms mid_267_1658_of

end ProverX64V3Clmul.KeccakGkr.Prove
