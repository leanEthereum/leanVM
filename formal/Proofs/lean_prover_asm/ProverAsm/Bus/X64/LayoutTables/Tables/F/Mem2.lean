module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Mem
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WV
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Memory
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.DropF

/-!
# `tables`' phase F: `memory` and the second `memory_cols`

From `fMC1`, `memory(prod(3, 7, 0), cnt_target, &store)`: the address built inline and a record at the frame's 200
(`Store`'s lemmas), then `g_memory`, the three stores the values (height `0`, `hzF`) and kept. From `fMM`,
`memory_cols(prod(1, 4, 0), cnt_local, &v3)` likewise (`g_memCols`): DEREF's `Flushes` is `flushesDerefRs`. From `fMC2`, a leaf moves the `Flushes` to the frame's 200
(`GFacts.leafFl`) and `drop_glue::<[Form]>` drops the stores (`g_dropForms`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The stores, `memory`'s values. -/
abbrev storeV : Vector FormRs 3 := #v[sumF 5, sumS 9 3, sumS 10 3]

theorem memVals_store : memVals 88 storeV = storeR := rfl

/-- The `Flushes` after `memory`, and after the second `memory_cols`. -/
abbrev flUMM : FlushesRs := flUM1.memory (prod 3 7 0) 12 storeV
abbrev flUM2 : FlushesRs := flUMM.memoryCols (prod 1 4 0) 13 [8, 9, 10]

/-- F's records at `fMM` and at `fMC2`. -/
abbrev rUMM : GRecs := { rFS with fl := some flUMM }
abbrev rUM2 : GRecs := { rFS with fl := some flUM2 }

/-- F's records at `fDr`: the stores dropped, the `Flushes` at the frame's 200. -/
abbrev rDr : GRecs := { rUM2 with fs := [], fo := 200 }

/-- **DEREF's `Flushes`** is the model's. -/
theorem flUM2_eq : flUM2 = flushesDerefRs := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## `memory` -/

/-- **`malloc(16)`**, from `fMC1` to `fM14`: `prod(3, 7, 0)`'s key's buffer null or a new block. -/
theorem fMC1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fMC1 (GFacts rt σ0 m0 7 rUM1 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM14 (FM rt σ0 m0 rUM1 storeR [] 48 16 fun _ => True) g' st') st :=
  f_mal (r0 := rUM1) (fs := storeR) hp hmal hSr hpre wVMC1 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fMC1_writes rfl) (all_of_eq (movedOk2_of fMC1_moved) rfl) (by decide) fMC1_call (by decide)
    fMC1_regs.1 fMC1_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The key's buffer**, from `fM14` to `fB14`. -/
theorem fM14_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM14 (FM rt σ0 m0 rUM1 storeR [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB14
      (FS rt σ0 m0 rUM1 storeR [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wVM14 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM14_edge fM14_within hA

/-- **The key `[3, 7]` and `malloc(544)`**, from `fB14` to `fM15`. -/
theorem fB14_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB14 (FS rt σ0 m0 rUM1 storeR [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM15 (FM rt σ0 m0 rUM1 storeR [(48, 16)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rUM1) (fs := storeR) hp hmal hSr hpre wVB14 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fB14_writes rfl) (all_of_eq (movedOk2_of fB14_moved) rfl) (by decide) fB14_call
    (by decide) fB14_regs.1 fB14_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl)
    fun _ => trivial

/-- **The leaf**, from `fM15` to `fB15`. -/
theorem fM15_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM15 (FM rt σ0 m0 rUM1 storeR [(48, 16)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB15
      (FS rt σ0 m0 rUM1 storeR [(48, 16), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wVM15 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM15_edge fM15_within hA

/-- **`prod(3, 7, 0)` a record**, from `fB15` to `fD15`, at the frame's 200. -/
theorem fB15_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fB15 (FS rt σ0 m0 rUM1 storeR [(48, 16), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fD15
      (FS rt σ0 m0 rUM1 (storeR ++ [(200, prod 3 7 0)]) [] fun _ => True) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rUM1) (fs := storeR) (ns := [3, 7]) (rk := 10) (rl := 11) hp hpre hS wVB15
    (by decide) (by decide) (by decide) (le_refl _) rfl rfl rfl (by decide) fB15_edge fB15_within fB15_cov
    (all_of_eq fB15_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    fB15_inline fB15_len (prod_term (by decide)) hA fun _ _ => rfl

/-- **`memory(prod(3, 7, 0), cnt_target, &store)`**, from `fD15` to `fMM` (`g_memory`). -/
theorem fD15_step (hp : Placed code k) (hmem : MemorySpec rt Sr) (hSr : memoryStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fD15 (FS rt σ0 m0 rUM1 (storeR ++ [(200, prod 3 7 0)]) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fMM (GFacts rt σ0 m0 7 rUMM []) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 7 { rUM1 with fs := memVals 88 storeV ++ [(200, prod 3 7 0)] } [])
    hA.p.1
  refine At2.walk hp hA1 (cuts := cutsV) (jt := jt) wVD15 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := fD15_regs
  have hA0 : Std0 fD15 = true := by decide
  have hw := callOk2_within fD15_call
  have hrod := rod_leaf hpre hS hA1 hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq fD15_writes rfl) (by decide)
  have hb0 := frame_region (d := st.data) hA1 hA0
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) (200 + 8)) 0 :=
    usize_has hA1 hm fD15_ht hb0 (by show 208 + 8 ≤ 2072; omega)
  have hrdx : (reg st1.data .rdx).toNat = 12 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 32).toNat = 12
    rw [show g 32 = 12 from hA.p.1.1.2.1.2 1 (by omega)]
    rfl
  exact g_memory (r0 := rUM1) (vs := storeV) (ov := 88) (oa := 200) hmem hSr hpre hA0 (by decide) rfl rfl rfl rfl
    rfl (by decide) (by decide) (fun _ => rfl) rfl hA1 hm hpc hF (by decide) hrod (by decide) (by decide) fD15_call
    (by decide) hr1 hr2 hr3 hr5 hrdx hH (by decide) (by decide)

/-! ## The second `memory_cols` -/

/-- **`malloc(16)`**, from `fMM` to `fM16`: `prod(1, 4, 0)`'s key's buffer null or a new block. -/
theorem fMM_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fMM (GFacts rt σ0 m0 7 rUMM []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM16 (FM rt σ0 m0 rUMM storeR [] 48 16 fun _ => True) g' st') st :=
  f_mal (r0 := rUMM) (fs := storeR) hp hmal hSr hpre wVMM rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fMM_writes rfl) (all_of_eq (movedOk2_of fMM_moved) rfl) (by decide) fMM_call (by decide)
    fMM_regs.1 fMM_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The key's buffer**, from `fM16` to `fB16`. -/
theorem fM16_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM16 (FM rt σ0 m0 rUMM storeR [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB16
      (FS rt σ0 m0 rUMM storeR [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wVM16 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM16_edge fM16_within hA

/-- **The key `[1, 4]` and `malloc(544)`**, from `fB16` to `fM17`. -/
theorem fB16_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB16 (FS rt σ0 m0 rUMM storeR [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM17 (FM rt σ0 m0 rUMM storeR [(48, 16)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rUMM) (fs := storeR) hp hmal hSr hpre wVB16 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fB16_writes rfl) (all_of_eq (movedOk2_of fB16_moved) rfl) (by decide) fB16_call
    (by decide) fB16_regs.1 fB16_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl)
    fun _ => trivial

/-- **The leaf**, from `fM17` to `fB17`. -/
theorem fM17_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM17 (FM rt σ0 m0 rUMM storeR [(48, 16)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB17
      (FS rt σ0 m0 rUMM storeR [(48, 16), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wVM17 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM17_edge fM17_within hA

/-- **`prod(1, 4, 0)` a record**, from `fB17` to `fD17`, at the frame's 200. -/
theorem fB17_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fB17 (FS rt σ0 m0 rUMM storeR [(48, 16), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fD17
      (FS rt σ0 m0 rUMM (storeR ++ [(200, prod 1 4 0)]) [] fun _ => True) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rUMM) (fs := storeR) (ns := [1, 4]) (rk := 10) (rl := 11) hp hpre hS wVB17
    (by decide) (by decide) (by decide) (le_refl _) rfl rfl rfl (by decide) fB17_edge fB17_within fB17_cov
    (all_of_eq fB17_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    fB17_inline fB17_len (prod_term (by decide)) hA fun _ _ => rfl

/-- **`memory_cols(prod(1, 4, 0), cnt_local, &v3)`**, from `fD17` to `fMC2` (`g_memCols`): DEREF's `Flushes`
done. -/
theorem fD17_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fD17 (FS rt σ0 m0 rUMM (storeR ++ [(200, prod 1 4 0)]) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fMC2 (GFacts rt σ0 m0 7 rUM2 []) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 7 { rUMM with fs := storeR ++ [(200, prod 1 4 0)] } []) hA.p.1
  refine At2.walk hp hA1 (cuts := cutsV) (jt := jt) wVD17 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := fD17_regs
  have hA0 : Std0 fD17 = true := by decide
  have hw := callOk2_within fD17_call
  have hrod := rod_leaf hpre hS hA1 hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq fD17_writes rfl) (by decide)
  have hb0 := frame_region (d := st.data) hA1 hA0
  have hwd := List.all_eq_true.mp fD17_words
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) (200 + 8)) 0 :=
    usize_has hA1 hm (hwd _ List.mem_cons_self) hb0 (by show 208 + 8 ≤ 2072; omega)
  have hGP := hA.p.1.1.2.1.2
  have hv : NatsAt st1.data.dmem (off (fr0 m0) 824) [8, 9, 10] := fun i hi => by
    have hi3 : i < 3 := by simpa using hi
    have h := usize_has hA1 hm (hwd ⟨0, 824 + 8 * i, 8, .var (35 + i)⟩ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi3, rfl⟩))) hb0 (by show 824 + 8 * i + 8 ≤ 2072; omega)
    have hg := hGP (4 + i) (by omega)
    rw [show 31 + (4 + i) = 35 + i by omega] at hg
    rw [show ((Sym.var (35 + i)).eval (fD17.envAt k g st.data)) = g (35 + i) from rfl, hg] at h
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    interval_cases i <;> exact h
  have hrdx : (reg st1.data .rdx).toNat = 13 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 33).toNat = 13
    rw [show g 33 = 13 from hGP 2 (by omega)]
    rfl
  have hr8 : (reg st1.data .r8).toNat = 3 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := storeR) (r0 := rUMM) (oa := 200) (oc := 824) (cs := [8, 9, 10]) hmc hSr hpre hA0
    (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA1 hm hpc hF hrod (by decide)
    (by decide) fD17_call (by decide) hr1 hr2 hr3 hr5 hrdx hr8 hv hH (by decide) (by decide)


/-- **The stores' drop**, from `fMC2` to `fDr`: the `Flushes` moved to the frame's 200, the stores' trees freed. -/
theorem fMC2_step (hp : Placed code k) (hdrop : DropFormsSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fMC2 (GFacts rt σ0 m0 7 rUM2 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fDr (GFacts rt σ0 m0 7 rDr []) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsV) (jt := jt) wVMC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := fMC2_regs
  have hA0 : Std0 fMC2 = true := by decide
  have hw := callOk2_within fMC2_call
  have hF := GFacts.leafFl hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq fMC2_writes rfl) (by decide) 200
    fMC2_moved (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 3 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    rfl
  exact g_dropForms (r0 := rDr) (fs := storeR) (o := 88) hdrop hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl
    (by decide) (by decide) (fun _ => rfl) rfl (fun i h => by
      have h3 : i < 3 := h
      interval_cases i <;> rfl) (by decide) hA hm hpc hF
    fMC2_call fMC2_cov hr1 hr2 hrsi (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
