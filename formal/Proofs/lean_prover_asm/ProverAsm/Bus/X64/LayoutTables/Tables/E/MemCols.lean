module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Addr
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W6
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.MemCols

/-!
# `tables`' phase E: `memory_cols(prod(fp, o, 0), cnt, &k)`

From `eD5` (the address a record at the frame's 408, `k` at 24) `memory_cols` gives SET's `Flushes` its last row
(`eD5_step`, `g_memCols`): `flushesSetRs`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- SET's `Flushes` done. -/
abbrev flMCE : FlushesRs := flBE.memoryCols (prod 1 2 0) 6 [3, 4, 5]

theorem flMCE_eq : flMCE = flushesSetRs := rfl

/-- E's records at `eMC`. -/
abbrev rMCE : GRecs := { rEN with fl := some flMCE }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`memory_cols(prod(fp, o, 0), cnt, &k)`**, from `eD5` to `eMC`: SET's `Flushes` done, the address freed. -/
theorem eD5_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD5 (FS rt σ0 m0 rBCE [(408, prod 1 2 0)] [] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eMC
      (GFacts rt σ0 m0 8 rMCE []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wED5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := eD5_regs
  have hA0 : Std0 eD5 = true := by decide
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 8 { rBCE with fs := [(408, prod 1 2 0)] } []) hA.p.1
  have hw := callOk2_within eD5_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq eD5_writes rfl) (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hws := List.all_eq_true.mp eD5_words
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) 416) 0 :=
    usize_has hA hm (hws ⟨0, 416, 8, .lit 0⟩ (by simp)) hb0 (by show 416 + 8 ≤ 2072; omega)
  have hP := hA.p.1.1.2.1
  have hcol : ∀ (o j v : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ colsW 24 3 36 → o + 8 ≤ 2072 → (g j).toNat = v →
      UsizeAt st1.data.dmem (off (fr0 m0) o) v := fun o j v hmem ho hv => by
    have := usize_has hA hm (hws ⟨0, o, 8, .var j⟩ (List.mem_append_right _ hmem)) hb0 ho
    exact hv ▸ this
  have h24 := hcol 24 36 3 (List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩) (by decide)
    (gE_col (i := 5) hP (by decide))
  have h32 := hcol 32 37 4 (List.mem_map.mpr ⟨1, List.mem_range.mpr (by decide), rfl⟩) (by decide)
    (gE_col (i := 6) hP (by decide))
  have h40 := hcol 40 38 5 (List.mem_map.mpr ⟨2, List.mem_range.mpr (by decide), rfl⟩) (by decide)
    (gE_col (i := 7) hP (by decide))
  have hoff : ∀ y, off (off (fr0 m0) 24) y = off (fr0 m0) (24 + y) := fun y => by
    simp only [off, BitVec.add_assoc, BitVec.ofNat_add]
  have hv : NatsAt st1.data.dmem (off (fr0 m0) 24) [3, 4, 5] := fun i hi => by
    have hi3 : i < 3 := hi
    rw [hoff]
    interval_cases i
    · exact h24
    · exact h32
    · exact h40
  have hrdx : (reg st1.data .rdx).toNat = 6 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    exact gE_col (i := 3) hP (by decide)
  have hr8 : (reg st1.data .r8).toNat = 3 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := []) (r0 := rBCE) (oa := 408) (oc := 24) (cs := [3, 4, 5]) hmc hSr hpre hA0
    (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA hm hpc hF hrod (by decide)
    (by decide) eD5_call (by decide) hr1 hr2 hr3 hr5 hrdx hr8 hv hH (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
