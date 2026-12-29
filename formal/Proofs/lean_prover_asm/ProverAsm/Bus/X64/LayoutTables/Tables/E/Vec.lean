module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Ops
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W5
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# `tables`' phase E: the operands a `Vec<Form>`, and `bytecode`

From `eB12` the leaf writes `constant(E::ZERO)` into the operands' buffer, copies the four forms into it and writes
the vector's header at the frame's 920 (`eB12_step`, `GFacts.opsVec`); `bytecode(pc, cnt_bc, OP_SET, operands)`
gives SET's `Flushes` its second row (`eV_step`, `g_bytecode`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- SET's operands. -/
abbrev opsE : List FormRs := [col 2 0, col 3 0, col 4 0, col 5 0, constant 0]

/-- E's records at `eV`: SET's columns and `Flushes`, the operands at the frame's 920. -/
abbrev rVE : GRecs := { rES with vs := [(920, opsE)], hz := [920] }

/-- SET's `Flushes` after `bytecode`. -/
abbrev flBE : FlushesRs := (({} : FlushesRs).stateStep 0 1).bytecode 0 7 opSetRs opsE

/-- E's records at `eBC`. -/
abbrev rBCE : GRecs := { rEN with fl := some flBE }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The operands a record**, from `eB12` to `eV`: the constant in the buffer at 96, the four forms copied into it,
the header at the frame's 920 (`GFacts.opsVec`); the edge drops regions 10 and 11. -/
theorem eB12_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB12 (FS rt σ0 m0 rES (fsE 4) [(52, 120), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eV (GFacts rt σ0 m0 8 rVE []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wEB12 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 eB12 = true := by decide
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 8 { rES with fs := fsE 4 } [(g 52, 120), (g 49, 544)]) hA.p.1
  have h10 : (eB12.regions g)[10]? = some (g 52, 120) := rfl
  have h11 : (eB12.regions g)[11]? = some (g 49, 544) := rfl
  have hw := List.all_eq_true.mp eB12_words
  have hc5 := inline_const hA1 hm h10 (o := 96) (by omega) h11
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) eB12_len
  have h104 := usize_has hA1 hm (hw ⟨10, 104, 8, .lit 0⟩ (by simp [formWr])) h10 (by show 104 + 8 ≤ 120; omega)
  have hF2 : GFacts rt σ0 m0 8 rVE [] g st1.data := GFacts.opsVec (r0 := rES) (fs0 := []) (ops := fsE 4)
    (fl := constant 0) hpre hS hA0 hA1 hm eB12_within (fun h => cutG_lim hA1 (by decide) h)
    (all_of_eq eB12_writes rfl) (by decide) (rb := 10) h10 (padK := [])
    (by rw [constNode_blocks]; exact List.Perm.refl _) (fun _ h => nomatch h) hc5 h104 eB12_copies eB12_known
    (by decide) (oV := 920) (by omega) (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_right _ hw'))
    (by decide) (by decide)
  exact g_drop (B := eV) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA1 hA1.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc eB12_edge eB12_cov hF2

/-- **`bytecode(pc, cnt_bc, OP_SET, operands)`**, from `eV` to `eBC`: SET's `Flushes` its second row, the operands
freed (`g_bytecode`). -/
theorem eV_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eV (GFacts rt σ0 m0 8 rVE []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eBC
      (GFacts rt σ0 m0 8 rBCE []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wEV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := eV_regs
  have hA0 : Std0 eV = true := by decide
  have hw := callOk2_within eV_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq eV_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gE_col (i := 0) hA.p.1.2.1 (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 7 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    exact gE_col (i := 4) hA.p.1.2.1 (by decide)
  have hrcx : (reg st1.data .rcx).toNat = 2 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  exact g_bytecode (r0 := rES) (oV := 920) hbc hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) eV_call (by decide) hr1
    hr2 hr6 hrsi hrdx hrcx (by simp [col, constant, FormRs.term]) (by simp) (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
