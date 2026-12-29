module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.W
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Table

/-!
# `tables`' phase C: the padding's block

From B's exit `bEnd` (KECCAK's columns split, its `Flushes` at the frame's 88), the steps of G's `Table`s
(`G/Table.lean`) for a literal length: `malloc(24 · lenB)` (`g_tabMalCall`, the leaf keeping B's records), its null
test (`g_tabNz`), `memset` of all but the last element (`g_tabSetCall`) and the block as region 50
(`g_tabLastR`), reaching `cL`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(24 · lenB)`**, from `bEnd` to `cM`: the leaf keeps B's records; the length and the padding's bytes in
ghosts 53 and 54. -/
theorem bEnd_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 cM (TabM rt σ0 m0 0 rBEnd lenC) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsC) (jt := jt) wBEnd ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hF1 := GFacts.leaf hpre hS hA std0_cutG hm (callOk2_within bEnd_call) (fun h => .inl h) bEnd_writes
    (by decide)
  refine g_tabMalCall hmal hSr hpre bEnd_call bEnd_cov bEnd_regs.1 (by decide) (by decide) hA hm hpc hF1 ?_
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> first | rfl | omega) (fun _ => ⟨rfl, rfl⟩) rfl
    bEnd_labs.1 bEnd_labs.2
  rw [show reg st1.data .rdi = _ from hm.regs .rdi _ bEnd_regs.2]
  rfl

/-- **The null test**, from `cM` to `cZ`: a null block stops at `handle_error`. -/
theorem cM_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 cM (TabM rt σ0 m0 0 rBEnd lenC) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 cZ (TabB rt σ0 m0 0 rBEnd lenC) g' st')
      st :=
  g_tabNz hp hpre hS wCM (by simp [stopEntries]) cM_edge cM_within cM_cov hA rfl cM_labs

/-- **`memset` of the padding's first `lenB - 1` elements**, from `cZ` to `cS`. -/
theorem cZ_step (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 cZ (TabB rt σ0 m0 0 rBEnd lenC) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 cS (TabS rt σ0 m0 0 rBEnd lenC) g' st') st := by
  refine At2.walk hp hA (cuts := cutsC) (jt := jt) wCZ ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  refine g_tabSetCall hset hSr hpre cZ_call cZ_cov ⟨cZ_regs.1, cZ_regs.2.1, cZ_regs.2.2.1⟩ (by decide) (by decide)
    cZ_writes (by decide) hA hm hpc ?_ rfl cZ_labs
  rw [show reg st1.data .rdx = _ from hm.regs .rdx _ cZ_regs.2.2.2]
  rfl

/-- **The padding's block region 50**, from `cS` to `cL`. -/
theorem cS_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 cS (TabS rt σ0 m0 0 rBEnd lenC) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 cL (TabL rt σ0 m0 0 rBEnd lenC 48 0) g' st') st :=
  g_tabLastR hp hpre hS wCS cS_edge cS_within cS_cov (by decide) (by decide) (.inl ⟨rfl, rfl⟩) cS_labs.2.1
    cS_labs.2.2 (fun env he => by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.vars 48) _) _ = _
      rw [binSub64, binAdd64, he, BitVec.add_sub_cancel]
      exact (BitVec.add_zero _).symm) hA rfl cS_labs.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
