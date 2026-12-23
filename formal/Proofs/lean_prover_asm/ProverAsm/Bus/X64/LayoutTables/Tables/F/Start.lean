module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Named

/-!
# `tables`' phase F: `named(DEREF_COLUMNS)` and the two `cols`

Phase F's records (`rF0`): the four `Table`s done before it (XOR, MUL, SET, KECCAK), DEREF's columns at the frame's
848 once `named` has run, the `Flushes` at the frame's 408; `cols` returns `clF`. From `fE` (phase E done) `named`
writes DEREF's columns (`fE_step`), then the two `cols` their columns (`fN_step`, `fC4_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The `Table`s done before F (frame offset, index in `tablesRs`): XOR, MUL, SET, KECCAK. -/
def tsF : List (Nat × Nat) := [(1176, 0), (1032, 1), (920, 2), (1832, 5)]

/-- `flushes_deref`'s columns, as its two `cols` return them: `cnt_ptr`, `cnt_target`, `cnt_local`, `cnt_bc`, then
`v3_0`, `v3_1`, `v3_2`. -/
def clF : List Nat :=
  cols derefColumnsRs ["cnt_ptr", "cnt_target", "cnt_local", "cnt_bc", "v3_0", "v3_1", "v3_2"]

theorem clF_eq : clF = [11, 12, 13, 14, 8, 9, 10] := by decide

/-- Phase F's records before `named`: its layout, nothing built. -/
abbrev rF0 : GRecs := { ts := tsF, co := 848, cn := derefColumnsRs, fo := 408, cl := clF }

theorem colsLabel_4 : colsLabel 4 =
    "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej4_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_" := by
  simp [colsLabel]

theorem colsLabel_3 : colsLabel 3 =
    "_RINvMsm_NtCskADBYZwJmSU_4core5arrayARej3_7try_mapINtNtNtB8_3ops9try_trait17NeverShortCircuitjENCINvMBO_BL_10wrap_mut_1By_NCINvNtCs2L9M1WNSt1a_8verifier6layout4colsKBA_E0E0EB22_" := by
  simp [colsLabel]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`named(DEREF_COLUMNS)`**, from `fE` to `fN`: DEREF's columns at the frame's 848. -/
theorem fE_step (hp : Placed code k) (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fE (GFacts rt σ0 m0 0 rF0 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fN (GFacts rt σ0 m0 0 { rF0 with named := true } []) g' st')
      st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact named_call hnamed hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl (derefTab hpre)
    (by decide) (by decide) (o := 848) (by omega) (by omega) rfl rfl rfl rfl rfl hA hm hpc fE_call (by decide)
    fE_regs fE_writes (by decide) (by decide)

/-- **The first `cols`**, from `fN` to `fC4`: `cnt_ptr`, `cnt_target`, `cnt_local`, `cnt_bc`. -/
theorem fN_step (hp : Placed code k) (hcols : ColsSpec 4 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fN (GFacts rt σ0 m0 0 { rF0 with named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fC4 (GFacts rt σ0 m0 4 { rF0 with named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFN ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 0) (ns := ["cnt_ptr", "cnt_target", "cnt_local", "cnt_bc"]) (nl := names4)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hA hm (by rw [colsLabel_4]; exact hpc)
    (derefTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) fN_call
    (by decide) fN_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) fN_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **The second `cols`**, from `fC4` to `fC3`: `v3_0`, `v3_1`, `v3_2`. -/
theorem fC4_step (hp : Placed code k) (hcols : ColsSpec 3 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fC4 (GFacts rt σ0 m0 4 { rF0 with named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fC3 (GFacts rt σ0 m0 7 { rF0 with named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsF) (jt := jt) wFC4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 4) (ns := ["v3_0", "v3_1", "v3_2"]) (nl := names3)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hA hm (by rw [colsLabel_3]; exact hpc)
    (derefTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) fC4_call
    (by decide) fC4_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) fC4_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
