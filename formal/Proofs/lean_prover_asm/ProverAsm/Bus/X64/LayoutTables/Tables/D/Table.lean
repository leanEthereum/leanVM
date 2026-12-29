module

public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.D.WM
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Start

/-!
# `tables`' phase D: XOR's and MUL's `Table`s

From `arF` (XOR's `Flushes` done) the code builds XOR's `Table` at the frame's 1176 as E builds SET's (`g_tabMal`,
`g_tabNz`, `g_tabSet`, `g_tabLast`, `g_table`; the columns and the `Flushes` stay where `named` and `flushes_arith`
wrote them), reaching `arX`; then MUL's columns, `Flushes` (`flushes_arith(MUL, true)`) and `Table` at the frame's
1032, reaching E's entry `eD` at E's records `rE0`. `phaseD` runs phase D from `arC` (phase C done) to `eD`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- D's records after XOR's `Table`: KECCAK's and XOR's `Table`s, MUL's columns and `Flushes` to come. -/
abbrev rArX : GRecs := { ts := [(1832, 5), (1176, 0)], co := 920, cn := arithColumnsRs, fo := 88 }

/-- With MUL's columns. -/
abbrev rArN2 : GRecs := { rArX with named := true }

/-- With MUL's `Flushes`. -/
abbrev rArF2 : GRecs := { rArN2 with fl := some (flushesArithRs opMulRs true) }

/-- XOR's `Table`. -/
theorem tab0 : tab 0 = ⟨0, arithColumnsRs, List.replicate 15 0, flushesArithRs opXorRs false⟩ := rfl

/-- MUL's `Table`. -/
theorem tab1 : tab 1 = ⟨1, arithColumnsRs, List.replicate 15 0, flushesArithRs opMulRs true⟩ := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **XOR's `Table`**, from `arF` to `arX`: `malloc(24 · 15)` for the padding, its null test, `memset`, the last
element, the `Table` at the frame's 1176. -/
theorem arF_steps (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arF (GFacts rt σ0 m0 0 rArF []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arX (GFacts rt σ0 m0 0 rArX []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (g_tabMal (r := rArF) (co := 920) (fo := 88) hp hmal hSr hpre wArF rfl arF_call arF_cov
    arF_regs.1 arF_regs.2 rfl rfl rfl rfl rfl (by decide) (by decide) arF_moves.2.2 (by decide) arF_moves.1
    arF_moves.2.1 (by decide) (by decide) (by decide) hA keepG) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g_tabNz hp hpre hS wArTM (by simp [stopEntries]) arTM_edge arTM_within arTM_cov hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (g_tabSet hp hset hSr hpre wArTB rfl arTB_call arTB_cov arTB_regs (by decide) (by decide)
    (all_of_eq arTB_writes (by decide)) (by decide) hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g_tabLast hp hpre hS wArTS arTS_edge arTS_within arTS_cov (by decide) (by decide) hA)
    fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (g_table (i := 0) (op := 0) (ot := 1176) (r' := rArX) hp hpre hS wArTL arTL_edge arTL_within
    arTL_cov rfl rfl rfl rfl rfl (by decide) (by decide) tab0 (by decide) (by decide) (by decide) (by decide)
    (by decide) arTL_words.2.2.2.2 arTL_words.1 arTL_words.2.1 arTL_words.2.2.1 arTL_words.2.2.2.1 (by decide) rfl rfl
    rfl rfl hA) fun _ h => .inr h

/-- **MUL's `Table`**, from `arF2` to E's entry `eD`: as XOR's, at the frame's 1032. -/
theorem arF2_steps (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arF2 (GFacts rt σ0 m0 0 rArF2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eD (GFacts rt σ0 m0 0 rE0 []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (g_tabMal (r := rArF2) (co := 920) (fo := 88) hp hmal hSr hpre wArF2 rfl arF2_call arF2_cov
    arF2_regs.1 arF2_regs.2 rfl rfl rfl rfl rfl (by decide) (by decide) arF2_moves.2.2 (by decide) arF2_moves.1
    arF2_moves.2.1 (by decide) (by decide) (by decide) hA keepG) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g_tabNz hp hpre hS wArTM2 (by simp [stopEntries]) arTM2_edge arTM2_within arTM2_cov hA)
    fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (g_tabSet hp hset hSr hpre wArTB2 rfl arTB2_call arTB2_cov arTB2_regs (by decide) (by decide)
    (all_of_eq arTB2_writes (by decide)) (by decide) hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (g_tabLast hp hpre hS wArTS2 arTS2_edge arTS2_within arTS2_cov (by decide) (by decide) hA)
    fun st ⟨g, hA⟩ => ?_
  exact Eventually.mono (g_table (i := 1) (op := 1) (ot := 1032) (r' := rE0) hp hpre hS wArTL2 arTL2_edge
    arTL2_within arTL2_cov rfl rfl rfl rfl rfl (by decide) (by decide) tab1 (by decide) (by decide) (by decide)
    (by decide) (by decide) arTL2_words.2.2.2.2 arTL2_words.1 arTL2_words.2.1 arTL2_words.2.2.1 arTL2_words.2.2.2.1
    (by decide) rfl rfl rfl rfl hA) fun _ h => .inr h

/-- **`named(ARITH_COLUMNS)`**, from `arX` to `arN2`: MUL's columns at the frame's 920. -/
theorem arX_step (hp : Placed code k) (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arX (GFacts rt σ0 m0 0 rArX []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arN2 (GFacts rt σ0 m0 0 rArN2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArX ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact named_call hnamed hSn hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl (arithTab hpre)
    (by decide) (by decide) (o := 920) (by omega) (by omega) rfl rfl rfl rfl rfl hA hm hpc arX_call (by decide)
    arX_regs (all_of_eq arX_writes (by decide)) (by decide) (by decide)

/-- **`flushes_arith(MUL, true)`**, from `arN2` to `arF2`: MUL's `Flushes` at the frame's 88. -/
theorem arN2_step (hp : Placed code k) (hfa : FlushesArithSpec rt Sa) (hSa : flushesArithStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arN2 (GFacts rt σ0 m0 0 rArN2 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arF2 (GFacts rt σ0 m0 0 rArF2 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArN2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact d_flushes (op := 1) (mul := true) hfa hSa hpre rfl rfl rfl (by decide) arN2_call (by decide) (by decide)
    (by decide) arN2_regs (all_of_eq arN2_writes (by decide)) (by decide) (by decide) hA hm hpc

/-- **Phase D**, from `arC` (phase C done) to E's entry `eD`: the result's buffer, XOR's `Table` at the frame's 1176
and MUL's at 1032. -/
theorem phaseD (hp : Placed code k) (hmal : MallocSpec rt Sr) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S)
    (hnamed : NamedSpec rt Sn) (hSn : namedStack Sn + 2064 ≤ S) (hfa : FlushesArithSpec rt Sa)
    (hSa : flushesArithStack Sa + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 arC (GFacts rt σ0 m0 0 rAr0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eD (GFacts rt σ0 m0 0 rE0 []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (arC_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (arM_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (arM1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (arB_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (arR_step hp hnamed hSn hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (arN_step hp hfa hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (arF_steps hp hmal hset hSr hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (arX_step hp hnamed hSn hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  refine Eventually.bind (arN2_step hp hfa hSa hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact arF2_steps hp hmal hset hSr hpre hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
