module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Recs
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Start

/-!
# `tables`' phase B: the three `cols`

Phase B's records at its entry (`rB0`): no `Table` yet, KECCAK's columns (`keccak_columns`' `Vec<String>`) at the
frame's 1176; `cols` returns `clB`. From `bA` (phase A done) the three `cols(KECCAK_HEAD, [..])` write their
columns (`bA_step`, `bC1_step`, `bC2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `KECCAK_HEAD`'s names, as `cols` reads them. -/
theorem keccakHeadNames_utf8 :
    keccakHeadNames.map (·.2) = keccakHeadRs.map (·.toUTF8.toList) ∧
      keccakHeadNames.map (·.2.length) = keccakHeadRs.map (·.utf8ByteSize) := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

theorem keccakTab (hpre : TablesPreI rt S σ0 m0) : StrTab σ0 S m0 keccakHeadLabel keccakHeadNames keccakHeadRs :=
  ⟨hpre.2.2.2.2.2.2.2.2.2.2.2.1, fun t h => List.mem_append_left _ (keccakHeadNames_rodata.1 t h),
    keccakHeadNames_utf8⟩

/-- **The first `cols`**, from `bA` to `bC1`: `pc`, `fp`, `F`, `fill`. -/
theorem bA_step (hp : Placed code k) (hcols : ColsSpec 4 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bA (GFacts rt σ0 m0 0 rB0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bC1 (GFacts rt σ0 m0 4 rB0 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jt) wBA ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 0) (ns := ["pc", "fp", "F", "fill"]) (nl := namesB1)
    hcols hSr hpre (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl hA hm
    (by rw [colsLabel_4]; exact hpc)
    (keccakTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) bA_call
    (by decide) bA_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) bA_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **The second `cols`**, from `bC1` to `bC2`: `o_m0` to `o_m3`. -/
theorem bC1_step (hp : Placed code k) (hcols : ColsSpec 4 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bC1 (GFacts rt σ0 m0 4 rB0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bC2 (GFacts rt σ0 m0 8 rB0 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jt) wBC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 4) (ns := ["o_m0", "o_m1", "o_m2", "o_m3"]) (nl := namesB2)
    hcols hSr hpre (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl hA hm
    (by rw [colsLabel_4]; exact hpc)
    (keccakTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) bC1_call
    (by decide) bC1_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) bC1_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

/-- **The third `cols`**, from `bC2` to `bC3`: `o_tail`, `o_b8`, `o_cap`, `o_out`. -/
theorem bC2_step (hp : Placed code k) (hcols : ColsSpec 4 Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bC2 (GFacts rt σ0 m0 8 rB0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bC3 (GFacts rt σ0 m0 12 rB0 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jt) wBC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact cols_call (n0 := 8) (ns := ["o_tail", "o_b8", "o_cap", "o_out"]) (nl := namesB3)
    hcols hSr hpre (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl hA hm
    (by rw [colsLabel_4]; exact hpc)
    (keccakTab hpre) (by decide) (by decide) (by decide) (by decide) rfl (by decide) bC2_call
    (by decide) bC2_regs rfl (by decide +kernel) (by decide) (by decide) (by decide) bC2_writes (by decide)
    (by decide) (fun d2 j h => gC_cols_other h) (fun d2 i hi => by interval_cases i <;> rfl)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
