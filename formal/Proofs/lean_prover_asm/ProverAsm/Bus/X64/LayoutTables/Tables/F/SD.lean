module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Stores
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WT
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.SD

/-!
# `tables`' phase F: `Flushes::default()`, `col(pc, 1)`, `col(fp, 0)` and `state_derived`

From `s2A3` the leaf moves the three stores to the frame's 88, 112 and 136 and writes `Flushes::default()` at 408,
and `col(pc, 1)` writes its form at 280 (`fA3_step`); `col(fp, 0)` is built inline at 200 (`fC1_step` to
`fB10_step`, `Store`'s lemmas); `state_derived` gives the `Flushes` its first row, `stateStep pc fp`, the two forms
moved into it (`fSD_step`, `g_stateDerived`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The three stores at the frame's 88, 112 and 136, the `[Form; 3]` `memory` reads. -/
abbrev storeR : List (Nat × FormRs) := [(88, sumF 5), (112, sumS 9 3), (136, sumS 10 3)]

/-- The stores' offsets: their forms of height `0`, as `memory` needs. -/
abbrev hzF : List Nat := [88, 112, 136]

/-- F's records once the `Flushes` is one, empty, at the frame's 408. -/
abbrev rFL : GRecs := { rFN with fl := some {}, hz := hzF }

/-- F's records at `fC1`: the stores, `col(pc, 1)` at 280. -/
abbrev fsC1 : List (Nat × FormRs) := storeR ++ [(280, col 0 1)]

/-- F's records at `fS`: the `Flushes` its first row, the stores. -/
abbrev rFS : GRecs := { rFN with fl := some (({} : FlushesRs).stateStep 0 1), fs := storeR, hz := hzF }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`Flushes::default()` and `col(pc, 1)`**, from `s2A3` to `fC1`: the stores moved, the `Flushes` at the frame's
408, `col(pc, 1)`'s form at 280. -/
theorem fA3_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2A3 (GFacts rt σ0 m0 7 { rFNa with fs := pS2 ++ [(280, sumS 10 3)] } []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fC1
      (GFacts rt σ0 m0 7 { rFL with fs := fsC1 } []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have hA := hA.reP (P' := GFacts rt σ0 m0 7
    { rFN with hz := [280, 88, 56, 24, 112, 136], fs := pS2 ++ [(280, sumS 10 3)] } []) (hA.p.setHz (by decide))
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wTA ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := fA3_regs
  have hA0 : Std0 s2A3 = true := by decide
  have hw := callOk2_within fA3_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hF0 := GFacts.leafMv hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq fA3_writes rfl) (by decide)
    (mv [(280, 136), (56, 88), (24, 112)]) (all_of_eq (movedOk2_of fA3_moved) rfl) (by decide) (by decide)
  have hF : GFacts rt σ0 m0 7 { rFL with fs := storeR } [] g st1.data :=
    (hF0.setHz (hz := hzF) (by decide)).addFl rfl (flushes_default hm hb0 (by decide) fA3_fl)
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 280 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (s2A3.envAt k g st.data).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := colLabel) (B := fC1) (σs := []) (res := [])
    (padF := fun _ => []) (r := { rFL with fs := storeR }) (r' := { rFL with fs := fsC1 })
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc hF
    (fun s hat j hj b sz hb i hi => ?_) (o := 280) (by omega) fA3_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ =>
      colPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, _, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the born region: the result's buffer
    have hj6 : j = 6 := by simpa [s2A3, sE, cutG] using hj
    subst hj6
    rw [show (s2A3.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_cons_self, inRange_add hi⟩
  · -- the result, a record
    rw [hrsi, hrdx, hrdi] at hform
    exact push_new hat (by rw [off]; exact hform)

/-- **`malloc(8)`**, from `fC1` to `fM9`: `col(fp, 0)`'s key's buffer null or a new block. -/
theorem fC1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fC1 (GFacts rt σ0 m0 7 { rFL with fs := fsC1 } []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM9 (FM rt σ0 m0 rFL fsC1 [] 48 8 fun _ => True) g' st')
      st :=
  f_mal (r0 := rFL) (fs := fsC1) hp hmal hSr hpre wTC1 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fC1_writes rfl) (all_of_eq (movedOk2_of fC1_moved) rfl) (by decide) fC1_call (by decide)
    fC1_regs.1 fC1_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The key's buffer**, from `fM9` to `fB9`. -/
theorem fM9_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM9 (FM rt σ0 m0 rFL fsC1 [] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB9
      (FS rt σ0 m0 rFL fsC1 [(48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wTM9 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM9_edge fM9_within hA

/-- **The key `[fp]` and `malloc(544)`**, from `fB9` to `fM10`. -/
theorem fB9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB9 (FS rt σ0 m0 rFL fsC1 [(48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM10 (FM rt σ0 m0 rFL fsC1 [(48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFL) (fs := fsC1) hp hmal hSr hpre wTB9 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fB9_writes rfl) (all_of_eq (movedOk2_of fB9_moved) rfl) (by decide) fB9_call (by decide)
    fB9_regs.1 fB9_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The leaf**, from `fM10` to `fB10`. -/
theorem fM10_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM10 (FM rt σ0 m0 rFL fsC1 [(48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB10
      (FS rt σ0 m0 rFL fsC1 [(48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wTM10 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM10_edge fM10_within hA

/-- **`col(fp, 0)` a record**, from `fB10` to `fSD`, at the frame's 200. -/
theorem fB10_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fB10 (FS rt σ0 m0 rFL fsC1 [(48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fSD (FS rt σ0 m0 rFL (fsC1 ++ [(200, col 1 0)]) [] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := []) (r0 := rFL) (fs := fsC1) (ns := [1]) hp hpre hS wTB10 (by decide) (by decide)
    (le_refl _) rfl rfl rfl (by decide) fB10_edge fB10_within (by decide) (all_of_eq fB10_writes rfl)
    (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) fB10_inline fB10_len (col_term 1)
    hA fun _ _ => rfl

/-- **`state_derived(pc, fp, col(pc, 1), col(fp, 0))`**, from `fSD` to `fS`: the `Flushes` its first row, the two
forms moved into it. -/
theorem fSD_step (hp : Placed code k) (hsd : StateDerivedSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fSD (FS rt σ0 m0 rFL (fsC1 ++ [(200, col 1 0)]) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fS (GFacts rt σ0 m0 7 rFS []) g' st')
      st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsT) (jt := jt) wTSD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := fSD_regs
  have hA0 : Std0 fSD = true := by decide
  have hw := callOk2_within fSD_call
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 7 { rFL with fs := fsC1 ++ [(200, col 1 0)] } []) hA.p.1
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq fSD_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  exact g_stateDerived (r0 := { rFN with hz := hzF }) (fs0 := storeR) hsd hSr hpre hA0 (by decide) rfl rfl rfl rfl
    (by decide) rfl rfl hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide)
    fSD_call
    (by decide) hr1 hr2 hr5 hr6 hrsi hrdx (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
