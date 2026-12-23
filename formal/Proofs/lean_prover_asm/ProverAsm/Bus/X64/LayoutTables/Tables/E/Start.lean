module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Named

/-!
# `tables`' phase E: `named(SET_COLUMNS)` and the two `cols`

Phase E's records (`rE0`): the three `Table`s done before it (XOR, MUL, KECCAK), SET's columns at the frame's 56
once `named` has run, the `Flushes` at the frame's 88; `cols` returns `clE`. From `eD` (phase D done) `named` writes
SET's columns (`eD_step`), then the two `cols` their columns (`eN_step`, `eC5_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The `Table`s done before E (frame offset, index in `tablesRs`): XOR, MUL, KECCAK. -/
def tsE : List (Nat × Nat) := [(1176, 0), (1032, 1), (1832, 5)]

/-- `flushes_set`'s columns, as its two `cols` return them: `pc`, `fp`, `o`, `cnt`, `cnt_bc`, then `k_0`, `k_1`,
`k_2`. -/
def clE : List Nat := cols setColumnsRs ["pc", "fp", "o", "cnt", "cnt_bc", "k_0", "k_1", "k_2"]

theorem clE_eq : clE = [0, 1, 2, 6, 7, 3, 4, 5] := by decide

/-- The `i`th column of `cols`, its ghost, as a number. -/
theorem gE_col {g : Nat → BitVec 64} (hP : GP true clE 8 g) {i : Nat} (hi : i < 8) :
    (g (31 + i)).toNat = [0, 1, 2, 6, 7, 3, 4, 5].getD i 0 := by
  rw [hP.2 i hi, clE_eq, BitVec.toNat_ofNat]
  interval_cases i <;> rfl

/-- Phase E's records before `named`: its layout, nothing built. -/
abbrev rE0 : GRecs := { ts := tsE, co := 56, cn := setColumnsRs, fo := 88, cl := clE }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`named(SET_COLUMNS)`**, from `eD` to `eN`: SET's columns at the frame's 56. -/
theorem eD_step (hp : Placed code k) (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD (GFacts rt σ0 m0 0 rE0 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eN (GFacts rt σ0 m0 0 { rE0 with named := true } []) g' st')
      st := by
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wED ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact named_call hnamed hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl (setTab hpre)
    (by decide) (by decide) (o := 56) (by omega) (by omega) rfl rfl rfl rfl rfl hA hm hpc eD_call (by decide)
    eD_regs eD_writes (by decide) (by decide)

/-- **The first `cols`**, from `eN` to `eC5`: `pc`, `fp`, `o`, `cnt`, `cnt_bc`. -/
theorem eN_step (hp : Placed code k) (hcols : ColsSpec 5 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eN (GFacts rt σ0 m0 0 { rE0 with named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 eC5 (GFacts rt σ0 m0 5 { rE0 with named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wEN ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 0) (ns := ["pc", "fp", "o", "cnt", "cnt_bc"]) (nl := namesE5)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hA hm (by rw [colsLabel_5]; exact hpc)
    (setTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) eN_call
    (by decide) eN_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) eN_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **The second `cols`**, from `eC5` to `eC3`: `k_0`, `k_1`, `k_2`. -/
theorem eC5_step (hp : Placed code k) (hcols : ColsSpec 3 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eC5 (GFacts rt σ0 m0 5 { rE0 with named := true } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 eC3 (GFacts rt σ0 m0 8 { rE0 with named := true } []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wEC5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 5) (ns := ["k_0", "k_1", "k_2"]) (nl := namesE3)
    hcols hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl hA hm (by rw [colsLabel_3]; exact hpc)
    (setTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) eC5_call
    (by decide) eC5_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) eC5_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
