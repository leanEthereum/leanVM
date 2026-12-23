module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Ops
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUd
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.MemCols

/-!
# `tables`' phase F: the memory rows

From `fBC`, `memory_cols(prod(1, 2, 0), cnt_ptr, &[7])`: the address built inline and a record at the frame's 200
(`Store`'s lemmas), then `g_memCols`, the stores kept.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The `Flushes` after the first `memory_cols`. -/
abbrev flUM1 : FlushesRs := flUB.memoryCols (prod 1 2 0) 11 [7]

/-- F's records at `fMC1`. -/
abbrev rUM1 : GRecs := { rFS with fl := some flUM1 }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(16)`**, from `fBC` to `fM12`: `prod(1, 2, 0)`'s key's buffer null or a new block. -/
theorem fBC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fBC (GFacts rt σ0 m0 7 rUB []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM12 (FM rt σ0 m0 rUB storeR [] 48 16 fun _ => True) g' st') st :=
  f_mal (r0 := rUB) (fs := storeR) hp hmal hSr hpre wUBC rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fBC_writes rfl) (all_of_eq (movedOk2_of fBC_moved) rfl) (by decide) fBC_call (by decide)
    fBC_regs.1 fBC_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-- **The key's buffer**, from `fM12` to `fB12`. -/
theorem fM12_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM12 (FM rt σ0 m0 rUB storeR [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB12
      (FS rt σ0 m0 rUB storeR [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wUM12 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM12_edge fM12_within hA

/-- **The key `[1, 2]` and `malloc(544)`**, from `fB12` to `fM13`. -/
theorem fB12_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fB12 (FS rt σ0 m0 rUB storeR [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 fM13 (FM rt σ0 m0 rUB storeR [(48, 16)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rUB) (fs := storeR) hp hmal hSr hpre wUB12 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fB12_writes rfl) (all_of_eq (movedOk2_of fB12_moved) rfl) (by decide) fB12_call
    (by decide) fB12_regs.1 fB12_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl)
    fun _ => trivial

/-- **The leaf**, from `fM13` to `fB13`. -/
theorem fM13_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fM13 (FM rt σ0 m0 rUB storeR [(48, 16)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB13
      (FS rt σ0 m0 rUB storeR [(48, 16), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wUM13 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) fM13_edge fM13_within hA

/-- **`prod(1, 2, 0)` a record**, from `fB13` to `fD12`, at the frame's 200. -/
theorem fB13_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 fB13 (FS rt σ0 m0 rUB storeR [(48, 16), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fD12
      (FS rt σ0 m0 rUB (storeR ++ [(200, prod 1 2 0)]) [] fun _ => True) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rUB) (fs := storeR) (ns := [1, 2]) (rk := 10) (rl := 11) hp hpre hS wUB13
    (by decide) (by decide) (by decide) (le_refl _) rfl rfl rfl (by decide) fB13_edge fB13_within fB13_cov
    (all_of_eq fB13_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    fB13_inline fB13_len (prod_term (by decide)) hA fun _ _ => rfl

/-- **`memory_cols(prod(1, 2, 0), cnt_ptr, &[7])`**, from `fD12` to `fMC1` (`g_memCols`). -/
theorem fD12_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fD12 (FS rt σ0 m0 rUB (storeR ++ [(200, prod 1 2 0)]) [] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fMC1 (GFacts rt σ0 m0 7 rUM1 []) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 7 { rUB with fs := storeR ++ [(200, prod 1 2 0)] } []) hA.p.1
  refine At2.walk hp hA1 (cuts := cutsU) (jt := jt) wUD12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := fD12_regs
  have hA0 : Std0 fD12 = true := by decide
  have hw := callOk2_within fD12_call
  have hrod := rod_leaf hpre hS hA1 hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hw (fun h => .inl h) (all_of_eq fD12_writes rfl) (by decide)
  have hb0 := frame_region (d := st.data) hA1 hA0
  have hv : UsizeAt st1.data.dmem (off (fr0 m0) 24) 7 := usize_leaf hm hb0 (by omega) (wrote_spec hr7)
  have hH : UsizeAt st1.data.dmem (off (fr0 m0) (200 + 8)) 0 :=
    usize_has hA1 hm fD12_ht hb0 (by show 208 + 8 ≤ 2072; omega)
  have hrdx : (reg st1.data .rdx).toNat = 11 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 31).toNat = 11
    rw [show g 31 = 11 from hA.p.1.1.2.1.2 0 (by omega)]
    rfl
  have hr8 : (reg st1.data .r8).toNat = 1 := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact g_memCols (fs0 := storeR) (r0 := rUB) (oa := 200) (oc := 24) (cs := [7]) hmc hSr hpre hA0 (by decide) rfl
    rfl rfl rfl rfl (by decide) (by decide) (fun _ => rfl) rfl hA1 hm hpc hF hrod (by decide) (by decide) fD12_call
    (by decide) hr1 hr2 hr3 hr5 hrdx hr8 (natsAt_one hv) hH (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
