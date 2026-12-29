module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W2
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Store
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.SD

/-!
# `tables`' phase E: `Flushes::default()`, `col(pc, 1)`, `col(fp, 0)` and `state_derived`

From `eC3` the leaf writes `Flushes::default()` at the frame's 88, and `col(pc, 1)` writes its form at 920
(`eC3_step`); `col(fp, 0)` is built inline at 408 (`eC1_step` to `eB2_step`, `F/Store`'s lemmas); `state_derived`
gives the `Flushes` its first row, `stateStep pc fp`, the two forms moved into it (`eSD_step`, `g_stateDerived`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- E's records once `named` has run. -/
abbrev rEN : GRecs := { rE0 with named := true }

/-- E's records once the `Flushes` is one, empty, at the frame's 88. -/
abbrev rEL : GRecs := { rEN with fl := some {} }

/-- E's records at `eS`: the `Flushes` its first row. -/
abbrev rES : GRecs := { rEN with fl := some (({} : FlushesRs).stateStep 0 1) }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`Flushes::default()` and `col(pc, 1)`**, from `eC3` to `eC1`: the `Flushes` at the frame's 88, `col(pc, 1)`'s
form at 920. -/
theorem eC3_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 eC3 (GFacts rt σ0 m0 8 rEN []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eC1
      (GFacts rt σ0 m0 8 { rEL with fs := [(920, col 0 1)] } []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wEC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := eC3_regs
  have hA0 : Std0 eC3 = true := by decide
  have hw := callOk2_within eC3_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hF : GFacts rt σ0 m0 8 rEL [] g st1.data :=
    (GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq eC3_writes rfl) (by decide)).addFl rfl
      (flushes_default hm hb0 (by decide) eC3_fl)
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 920 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (eC3.envAt k g st.data).base 0 + BitVec.ofInt 64 ((920 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gE_col (i := 0) hA.p.1.2.1 (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := colLabel) (B := eC1) (σs := []) (res := [])
    (padF := fun _ => []) (r := rEL) (r' := { rEL with fs := [(920, col 0 1)] })
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc hF
    (fun s hat j hj b sz hb i hi => ?_) (o := 920) (by omega) eC3_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ =>
      colPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, _, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the born region: the result's buffer
    have hj6 : j = 6 := by simpa [eC3, cutG] using hj
    subst hj6
    rw [show (eC3.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_cons_self, inRange_add hi⟩
  · -- the result, a record
    rw [hrsi, hrdx, hrdi] at hform
    exact push_new hat (by rw [off]; exact hform)

/-- **`malloc(8)`**, from `eC1` to `eM1`: `col(fp, 0)`'s key's buffer null or a new block. -/
theorem eC1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eC1 (GFacts rt σ0 m0 8 { rEL with fs := [(920, col 0 1)] } []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM1
      (FM rt σ0 m0 rEL [(920, col 0 1)] [] 48 8 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rEL) (fs := [(920, col 0 1)]) hp hmal hSr hpre wEC1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide) (all_of_eq eC1_writes rfl) (all_of_eq (movedOk2_of eC1_moved) rfl) (by decide)
    eC1_call (by decide) eC1_regs.1 eC1_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True)
    (hA.reP ⟨hA.p, trivial⟩) keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The key's buffer**, from `eM1` to `eB1`. -/
theorem eM1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eM1 (FM rt σ0 m0 rEL [(920, col 0 1)] [] 48 8 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB1
      (FS rt σ0 m0 rEL [(920, col 0 1)] [(48, 8)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM1 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM1_edge eM1_within hA

/-- **The key `[fp]` and `malloc(544)`**, from `eB1` to `eM2`. -/
theorem eB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB1 (FS rt σ0 m0 rEL [(920, col 0 1)] [(48, 8)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM2
      (FM rt σ0 m0 rEL [(920, col 0 1)] [(48, 8)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rEL) (fs := [(920, col 0 1)]) hp hmal hSr hpre wEB1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide) (all_of_eq eB1_writes rfl) (all_of_eq (movedOk2_of eB1_moved) rfl) (by decide)
    eB1_call (by decide) eB1_regs.1 eB1_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl)
    (fun _ => rfl) fun _ => trivial

/-- **The leaf**, from `eM2` to `eB2`. -/
theorem eM2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM2 (FM rt σ0 m0 rEL [(920, col 0 1)] [(48, 8)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB2
      (FS rt σ0 m0 rEL [(920, col 0 1)] [(48, 8), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM2 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM2_edge eM2_within hA

/-- **`col(fp, 0)` a record**, from `eB2` to `eSD`, at the frame's 408. -/
theorem eB2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB2 (FS rt σ0 m0 rEL [(920, col 0 1)] [(48, 8), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eSD
      (FS rt σ0 m0 rEL [(920, col 0 1), (408, col 1 0)] [] (fun _ => True) 8) g' st') st :=
  f_rec (n := 1) (bl0 := []) (r0 := rEL) (fs := [(920, col 0 1)]) (ns := [1]) hp hpre hS wEB2 (by decide)
    (by decide) (le_refl _) rfl rfl rfl (by decide) eB2_edge eB2_within (by decide)
    (all_of_eq eB2_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    eB2_inline eB2_len (col_term 1) hA fun hP _ => by
      show [(g (31 + 1)).toNat] = [1]
      rw [gE_col (i := 1) hP (by decide)]
      rfl

/-- **`state_derived(pc, fp, col(pc, 1), col(fp, 0))`**, from `eSD` to `eS`: the `Flushes` its first row, the two
forms moved into it. -/
theorem eSD_step (hp : Placed code k) (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eSD (FS rt σ0 m0 rEL [(920, col 0 1), (408, col 1 0)] [] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eS (GFacts rt σ0 m0 8 rES []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsE) (jt := jt) wESD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := eSD_regs
  have hA0 : Std0 eSD = true := by decide
  have hw := callOk2_within eSD_call
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 8 { rEL with fs := [(920, col 0 1), (408, col 1 0)] } []) hA.p.1
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq eSD_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gE_col (i := 0) hA.p.1.1.2.1 (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    exact gE_col (i := 1) hA.p.1.1.2.1 (by decide)
  exact g_stateDerived (r0 := rEN) (fs0 := []) hsd hSr hpre hA0 (by decide) rfl rfl rfl rfl (by decide) rfl
    rfl hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) eSD_call
    (by decide) hr1 hr2 hr5 hr6 hrsi hrdx (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
