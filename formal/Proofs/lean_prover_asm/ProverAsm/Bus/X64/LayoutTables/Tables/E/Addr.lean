module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.Vec
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W4

/-!
# `tables`' phase E: `memory_cols`' address

From `eBC` (`bytecode` done) `prod(fp, o, 0)` is built inline (`F/Store`'s `f_mal`, `f_blk`, `f_rec`), its key
`[1, 2]`, and becomes a record at the frame's 408 (`eD5`).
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

theorem eBC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 eBC (GFacts rt σ0 m0 8 rBCE []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM13
      (FM rt σ0 m0 rBCE [] [] 48 16 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rBCE) (fs := []) hp hmal hSr hpre wEBC rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eBC_writes rfl) (by decide) (by decide) eBC_call (by decide) eBC_regs.1 eBC_regs.2
    (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG (fun _ => rfl)
    (fun _ => rfl) fun _ => trivial

theorem eM13_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eM13 (FM rt σ0 m0 rBCE [] [] 48 16 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB13
      (FS rt σ0 m0 rBCE [] [(48, 16)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM13 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM13_edge eM13_within hA

/-- **The key `[min(fp, o), max(fp, o)]` and `malloc(544)`**, from `eB13` to `eM14`: the key `[1, 2]`. -/
theorem eB13_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB13 (FS rt σ0 m0 rBCE [] [(48, 16)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM14
      (FM rt σ0 m0 rBCE [] [(48, 16)] 49 544 (Key2 1 2) 8) g' st') st := by
  have h32 : g 32 = 1 := hA.p.1.1.2.1.2 1 (by omega)
  have h33 : g 33 = 2 := hA.p.1.1.2.1.2 2 (by omega)
  exact f_mal (r0 := rBCE) (fs := []) hp hmal hSr hpre wEB13 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB13_writes rfl) (by decide) (by decide) eB13_call (by decide) eB13_regs.1 eB13_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun d2 => by
      have e32 : (eB13.envAt k g st.data).vars 32 = 1 := h32
      have e33 : (eB13.envAt k g st.data).vars 33 = 2 := h33
      refine ⟨?_, ?_⟩
      · show (minV 33 32).eval (eB13.envAt k g st.data) = 1
        simp only [minV, Sym.eval, SBool.eval, e32, e33]
        decide
      · show (maxV 33 32).eval (eB13.envAt k g st.data) = 2
        simp only [maxV, Sym.eval, SBool.eval, e32, e33]
        decide

theorem eM14_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eM14 (FM rt σ0 m0 rBCE [] [(48, 16)] 49 544 (Key2 1 2) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB14
      (FS rt σ0 m0 rBCE [] [(48, 16), (49, 544)] (Key2 1 2) 8) g' st') st :=
  f_blk hp hpre hS wEM14 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM14_edge eM14_within hA

/-- **`prod(fp, o, 0)` a record**, from `eB14` to `eD5`, at the frame's 408. -/
theorem eB14_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 eB14 (FS rt σ0 m0 rBCE [] [(48, 16), (49, 544)] (Key2 1 2) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eD5
      (FS rt σ0 m0 rBCE [(408, prod 1 2 0)] [] (fun _ => True) 8) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rBCE) (fs := []) (ns := [1, 2]) hp hpre hS wEB14 (by decide) (by decide)
    (by decide) (le_refl _) rfl rfl rfl (by decide) eB14_edge eB14_within (by decide) (all_of_eq eB14_writes rfl)
    (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) eB14_inline eB14_len
    (by rw [prod_term (a := 1) (b := 2) (by decide)]; rfl) hA fun _ h => by
      show [(g 50).toNat, (g 51).toNat] = [1, 2]
      rw [h.1, h.2]
      rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
