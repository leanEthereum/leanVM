module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Out12
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Table

/-!
# `tables`' phase B: its end

From `kX 12` (the thirteen output cells written, KECCAK's `Flushes` `flOut 13` at the frame's 1176) the walk leaves
the loop, copies the `Flushes` to the frame's 88 and drops `three`'s region, its base the ghost 120 (`kE`); the
capacity 4 at the frame's 328 is not `0`, so `free` takes `three` back (`kF`); then `bEnd`, where the `Flushes`
is `flushesKeccakRs` (`flOut_eq`) and the columns' ghosts are no longer needed.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wKX12 := run code jt cutsBOut (kX 12).i (kX 12).S

theorem KX12_ok : edgeOk2 [(120, .ptr 50 0)] (kX 12) kE 50 wKX12.S0 [(0, 0, 2064)] = true ∧
    writesWithin wKX12.S0 [(0, 0, 2064)] = true ∧
    ((kX 12).dirty ++ [(0, 0, 2064)]).all (coveredP [(120, .ptr 50 0)] [] (kX 12) kE 50) = true ∧
    limG kBl [(0, 0, 2064)] labsB.length = true ∧
    (({ rBK 13 with fl := none } : GRecs).recs.all fun q => untouched wKX12.S0 0 q.1 q.2) = true ∧
    movedW wKX12.S0 1176 88 6 = true ∧ Std0 (kX 12) = true ∧ Std0 kE = true ∧ LabsOk (kX 12) = true := by
  decide +kernel

sym_walk wKE := run code jt cutsBOut kE.i kE.S

theorem KE_ok : wKE.S0.reg .rsp = some (.ptr 0 0) ∧ wKE.S0.reg .rdi = some (.var 120) ∧
    callOk2 [] [] [] kE kF kE.rs.length wKE.S0 [(0, 0, 2064)] [] [] = true ∧
    (kE.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) kE kF kE.rs.length) = true ∧
    limG [] [(0, 0, 2064)] labsB.length = true ∧
    (({ { rBK 13 with fo := 88 } with fs := [] } : GRecs).recs.all fun q => untouched wKE.S0 0 q.1 q.2) = true ∧
    Std0 kE = true ∧ Std0 kF = true ∧ BornG kE = true ∧ LabsOk kE = true := by
  decide +kernel

sym_walk wKF := run code jt cutsBOut kF.i kF.S

theorem KF_ok : edgeOk2 [] kF bEnd 50 wKF.S0 [(0, 0, 2064)] = true ∧ writesWithin wKF.S0 [(0, 0, 2064)] = true ∧
    (kF.dirty ++ [(0, 0, 2064)]).all (coveredP [] [] kF bEnd 50) = true ∧ limG [] [(0, 0, 2064)] labsB.length = true ∧
    (({ { rBK 13 with fo := 88 } with fs := [] } : GRecs).recs.all fun q => untouched wKF.S0 0 q.1 q.2) = true ∧
    Std0 kF = true ∧ Std0 bEnd = true ∧ LabsOk kF = true := by
  decide +kernel

/-- B's records at the loop's end, the `Flushes` moved to the frame's 88, are `rBEnd`'s. -/
theorem rBK13_fo : ({ rBK 13 with fo := 88 } : GRecs) = rBEnd := by
  show ({ rBEnd with fl := some (flOut keccakStateCellsRs) } : GRecs) = rBEnd
  rw [flOut_eq]

/-! ## The steps -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **Out of the loop**, from `kX 12` to `kE`: the `Flushes` moved to the frame's 88, `three`'s region dropped. -/
theorem kX12_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 (kX 12) (fun g d => GFacts rt σ0 m0 12 (rBK 13) (blksAt kBl g) g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 kE
      (FS rt σ0 m0 { rBK 13 with fo := 88 } [] kBl (fun _ => True) 12) g' st') st := by
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := KX12_ok
  refine At2.walk hp hA (cuts := cutsBOut) (jt := jt) wKX12 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 12 (rBK 13) (blksAt kBl g)) hA.p
  have hF := GFacts.leafFl hpre hS hA1 x7 hm x2 (fun h => cutG_lim hA1 x4 h) x5 (by decide) 88 x6 (by decide)
  have hgj : gOf [(120, .ptr 50 0)] ((kX 12).envAt k g st.data) = g := funext fun j' => by
    by_cases h : j' = 120
    · subst h
      simp only [gOf, sv, List.lookup, beq_self_eq_true, Option.getD_some]
      show ((kX 12).envAt k g st.data).base 50 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show ((kX 12).regions g)[50]? = some (g 120, 32) from rfl)]
      exact BitVec.add_zero _
    · simp only [gOf, sv, List.lookup, show (j' == 120) = false from beq_false_of_ne h, Option.getD_none]
      rfl
  exact g_drop (B := kE) (p := 50) (σ := [(120, .ptr 50 0)]) hpre hS x7 x8 cutG_take10 (by decide) rfl x9 rfl rfl
    hA hA1.p (cutG_born (fun h => absurd h (by decide)) fun x hx => List.mem_append_left _ hx) hm hpc x1 x3
    ⟨hF, trivial⟩ hgj

/-- **B's end**, from `kX 12` to `bEnd`: the `Flushes` moved to the frame's 88, `three` freed, the columns' ghosts
dropped. -/
theorem kEnd_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (kX 12) (fun g d => GFacts rt σ0 m0 12 (rBK 13) (blksAt kBl g) g d) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bEnd (GFacts rt σ0 m0 0 rBEnd []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine Eventually.bind (kX12_step hp hpre hS hA) fun st ⟨g, hA⟩ => ?_
  -- `free(three)`
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := KE_ok
  refine Eventually.bind (f_freeH (jf := 120) (nf := 32) (bl := []) hp hfree hSr hpre wKE rfl (by exact e7)
    (by exact e8) rfl rfl rfl (by exact e9) e5 e3 e4 e1 e2 e6 (by decide) hA rfl (by exact e10)) fun st ⟨g, hA⟩ => ?_
  -- to `bEnd`
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := KF_ok
  refine (f_edgeL hp hpre hS wKF (by exact f6) (by exact f7) (by decide) rfl rfl rfl f4 f1 f2 f3 f5
    (by decide) hA rfl (by exact f8)).mono
    fun st' ⟨g', hB⟩ => .inr ⟨g', hB.reP ?_⟩
  have h := GFacts.reset hB.p.1 clB
  rw [← rBK13_fo]
  exact h

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
