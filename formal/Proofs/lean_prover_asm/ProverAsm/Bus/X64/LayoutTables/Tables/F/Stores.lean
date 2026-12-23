module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Store
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WS2b

/-!
# `tables`' phase F: `store[1]` and `store[2]`

Each builds `col(v, 0)`, `prod(f_pc, v, 0)` and `prod(f_fp, v, 0)` inline (`v` the column `v3_1`, `9`, then `v3_2`,
`10`) and adds them (`sumS`): `store[1]` from `fT2` (`store[0]`'s sum moved to the frame's 56) to `s1A3`, its sum at
280; `store[2]` from there (`store[1]`'s sum moved to 24) to `s2A3`. Each step is one of `Store`'s lemmas applied to
its walk (`WS1a` to `WS2b`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## `store[1]` -/

/-- F's records while `store[1]` is summed and `store[2]` built: the sums at 280, 56 and 24 and the copy `add` reads
at 88 of height `0`. -/
abbrev rFNa : GRecs := { rFN with hz := [280, 88, 56, 24] }

/-- At `store[2]`'s first `add`, whose `Form::default()` at 88 is of unknown height. -/
abbrev rFNb : GRecs := { rFN with hz := [280, 56, 24] }

/-- The records before `store[1]`'s forms: the earlier stores' sums. -/
abbrev pS1 : List (Nat × FormRs) := [(56, sumF 5)]

/-- **`malloc(8)`**, from `fT2` to `s1M1`: `store[0]`'s sum moved to the frame's 56, `col(v3_1, 0)`'s key's
buffer null or a new block. -/
theorem s1E_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} 
    (hA : AtT k S σ0 m0 fT2 (GFacts rt σ0 m0 7 rT2 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M1 (FM rt σ0 m0 rFNs pS1 [] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFNs) (fs := [(280, sumF 5)]) hp hmal hSr hpre wS1E rfl (by decide) (by decide) rfl rfl rfl
    (by decide)
    (mv [(280, 56)]) (by decide) s1E_writes (all_of_eq (movedOk2_of s1E_moved) rfl) (by decide) s1E_call (by decide)
    s1E_regs.1 s1E_regs.2 (by decide)
    (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩)
    keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s1M1_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M1 (FM rt σ0 m0 rFNs pS1 [] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B1
      (FS rt σ0 m0 rFNs pS1 [(48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS1M1 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M1_edge s1M1_within hA

theorem s1B1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1B1 (FS rt σ0 m0 rFNs pS1 [(48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M2 (FM rt σ0 m0 rFNs pS1 [(48, 8)] 49 544 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNs) (fs := pS1) hp hmal hSr hpre wS1B1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s1B1_writes (all_of_eq (movedOk2_of s1B1_moved) rfl) (by decide) s1B1_call (by decide) s1B1_regs.1 s1B1_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s1M2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M2 (FM rt σ0 m0 rFNs pS1 [(48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B2
      (FS rt σ0 m0 rFNs pS1 [(48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS1M2 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M2_edge s1M2_within hA

/-- The records once `col(v3_1, 0)` is one, at the frame's 88. -/
abbrev s1F1 : List (Nat × FormRs) := pS1 ++ [(88, col 9 0)]

/-- The records once `prod(f_pc, v3_1, 0)` is one too, at 408. -/
abbrev s1F2 : List (Nat × FormRs) := pS1 ++ [(88, col 9 0), (408, prod 5 9 0)]

/-- **`col(v3_1, 0)` a record**, from `s1B2` to `s1D1`, at the frame's 88. -/
theorem s1B2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1B2 (FS rt σ0 m0 rFNs pS1 [(48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1D1 (FS rt σ0 m0 rFNs s1F1 [] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := []) (r0 := rFNs) (fs := pS1) (ns := [9]) hp hpre hS wS1B2 (by decide) (by decide) (by decide)
    (le_refl _) rfl rfl rfl (by decide) s1B2_edge s1B2_within (by decide) (all_of_eq s1B2_writes rfl) (by decide)
    (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) s1B2_inline s1B2_len (col_term 9) hA
    fun h _ => by
      show [(g 36).toNat] = [9]
      rw [show g 36 = 9 from h.2 5 (by omega)]
      rfl

theorem s1D1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1D1 (FS rt σ0 m0 rFNs s1F1 [] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M3 (FM rt σ0 m0 rFNs s1F1 [] 48 16 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNs) (fs := s1F1) hp hmal hSr hpre wS1D1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s1D1_writes (all_of_eq (movedOk2_of s1D1_moved) rfl) (by decide) s1D1_call (by decide) s1D1_regs.1 s1D1_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s1M3_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M3 (FM rt σ0 m0 rFNs s1F1 [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B3
      (FS rt σ0 m0 rFNs s1F1 [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS1M3 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M3_edge s1M3_within hA

theorem s1B3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1B3 (FS rt σ0 m0 rFNs s1F1 [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M4 (FM rt σ0 m0 rFNs s1F1 [(48, 16)] 49 544 (Key2 5 9)) g' st') st := by
  have hx : g 36 = 9 := hA.p.1.1.2.1.2 5 (by omega)
  exact f_mal (r0 := rFNs) (fs := s1F1) hp hmal hSr hpre wS1B3 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s1B3_writes (all_of_eq (movedOk2_of s1B3_moved) rfl) (by decide) s1B3_call (by decide) s1B3_regs.1 s1B3_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun d2 => by
      have e : (s1B3.envAt k g st.data).vars 36 = 9 := hx
      refine ⟨?_, ?_⟩
      · show (minC 36 5).eval (s1B3.envAt k g st.data) = 5
        simp only [minC, Sym.eval, SBool.eval, e]
        decide
      · show (maxC 36 5).eval (s1B3.envAt k g st.data) = 9
        simp only [maxC, Sym.eval, SBool.eval, e]
        decide

theorem s1M4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M4 (FM rt σ0 m0 rFNs s1F1 [(48, 16)] 49 544 (Key2 5 9)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B4
      (FS rt σ0 m0 rFNs s1F1 [(48, 16), (49, 544)] (Key2 5 9)) g' st') st :=
  f_blk hp hpre hS wS1M4 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M4_edge s1M4_within hA

/-- **`prod(f_pc, v3_1, 0)` a record**, from `s1B4` to `s1D2`, at the frame's 408. -/
theorem s1B4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1B4 (FS rt σ0 m0 rFNs s1F1 [(48, 16), (49, 544)] (Key2 5 9)) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1D2 (FS rt σ0 m0 rFNs s1F2 [] fun _ => True) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rFNs) (fs := s1F1) (ns := [5, 9]) hp hpre hS wS1B4 (by decide) (by decide)
    (by decide) (le_refl _) rfl rfl rfl (by decide) s1B4_edge s1B4_within (by decide) (all_of_eq s1B4_writes rfl)
    (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) s1B4_inline s1B4_len
    (by rw [prod_term (a := 5) (b := 9) (by decide)]; rfl) hA fun _ h => by
      show [(g 50).toNat, (g 51).toNat] = [5, 9]
      rw [h.1, h.2]
      rfl

theorem s1D2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1D2 (FS rt σ0 m0 rFNs s1F2 [] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M5 (FM rt σ0 m0 rFNs s1F2 [] 48 16 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNs) (fs := s1F2) hp hmal hSr hpre wS1D2 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s1D2_writes (all_of_eq (movedOk2_of s1D2_moved) rfl) (by decide) s1D2_call (by decide) s1D2_regs.1 s1D2_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s1M5_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M5 (FM rt σ0 m0 rFNs s1F2 [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B5
      (FS rt σ0 m0 rFNs s1F2 [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS1M5 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M5_edge s1M5_within hA

theorem s1B5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1B5 (FS rt σ0 m0 rFNs s1F2 [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s1M6 (FM rt σ0 m0 rFNs s1F2 [(48, 16)] 49 544 (Key2 6 9)) g' st') st := by
  have hx : g 36 = 9 := hA.p.1.1.2.1.2 5 (by omega)
  exact f_mal (r0 := rFNs) (fs := s1F2) hp hmal hSr hpre wS1B5 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s1B5_writes (all_of_eq (movedOk2_of s1B5_moved) rfl) (by decide) s1B5_call (by decide) s1B5_regs.1 s1B5_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun d2 => by
      have e : (s1B5.envAt k g st.data).vars 36 = 9 := hx
      refine ⟨?_, ?_⟩
      · show (minC 36 6).eval (s1B5.envAt k g st.data) = 6
        simp only [minC, Sym.eval, SBool.eval, e]
        decide
      · show (maxC 36 6).eval (s1B5.envAt k g st.data) = 9
        simp only [maxC, Sym.eval, SBool.eval, e]
        decide

theorem s1M6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s1M6 (FM rt σ0 m0 rFNs s1F2 [(48, 16)] 49 544 (Key2 6 9)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1B6
      (FS rt σ0 m0 rFNs s1F2 [(48, 16), (49, 544)] (Key2 6 9)) g' st') st :=
  f_blk hp hpre hS wS1M6 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s1M6_edge s1M6_within hA

/-- **The first `add`**, from `s1B6` to `s1A1`: `prod(f_fp, v3_1, 0)`, built inline, a record at the frame's 472,
`col(v3_1, 0)` moved to 112 and `prod(f_pc, v3_1, 0)` to 224, `Form::default()` at 88 plus `col(v3_1, 0)` into
280. -/
theorem s1B6_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1B6 (FS rt σ0 m0 rFNs s1F2 [(48, 16), (49, 544)] (Key2 6 9)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1A1
      (GFacts rt σ0 m0 7 { rFNs with fs := pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0), (280, sumS 9 1)] } [])
      g' st') st := by
  rw [show ({ rFNs with fs := pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0), (280, sumS 9 1)] } : GRecs) =
    { rFNs with fs := (pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0)]) ++
      [(280, ({} : FormRs).add (col 9 0))] } from rfl]
  exact f_addInl (r0 := rFNs) (fs := s1F2) (ns := [6, 9])
    (fsk := pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0)]) (f := prod 6 9 0) (f2 := col 9 0) (oi := 472)
    (os := 88) (ox := 112) hp hadd hSr hpre wS1B6 rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide)
    (mv [(88, 112), (408, 224)]) s1B6_writes (all_of_eq (movedOk2_of s1B6_moved) rfl) (by decide) (by decide)
    (by decide) rfl
    s1B6_inline s1B6_len (by rw [prod_term (a := 6) (b := 9) (by decide)]; rfl) s1B6_empty
    (perm_of_eq (List.Perm.append_left pS1
      (List.perm_append_comm (l₁ := [(112, col 9 0)]) (l₂ := [(224, prod 5 9 0), (472, prod 6 9 0),
        (88, ({} : FormRs))]))) rfl rfl)
    (List.mem_append_right _ (by simp)) s1B6_call (by decide) s1B6_regs (by decide) (by decide) (by decide)
    (by decide) hA
    (fun h => by
      show [(g 50).toNat, (g 51).toNat] = [6, 9]
      rw [h.1, h.2]
      rfl)
    keepG

/-- **The second `add`**, from `s1A1` to `s1A2`: the sum moved to 88, `prod(f_pc, v3_1, 0)` to 112. -/
theorem s1A1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1A1
      (GFacts rt σ0 m0 7 { rFNs with fs := pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0), (280, sumS 9 1)] } [])
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1A2
      (GFacts rt σ0 m0 7 { rFNa with fs := pS1 ++ [(472, prod 6 9 0), (280, sumS 9 2)] } []) g' st') st := by
  rw [show ({ rFNa with fs := pS1 ++ [(472, prod 6 9 0), (280, sumS 9 2)] } : GRecs) =
    { rFNa with fs := (pS1 ++ [(472, prod 6 9 0)]) ++ [(280, (sumS 9 1).add (prod 5 9 0))] } from rfl]
  have hA := hA.reP (P' := GFacts rt σ0 m0 7
    { rFNa with fs := pS1 ++ [(224, prod 5 9 0), (472, prod 6 9 0), (280, sumS 9 1)] } []) (hA.p.setHz (by decide))
  refine At2.walk hp hA (cuts := cutsS) (jt := jt) wS1A1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact f_add (r0 := rFNa) (fsk := pS1 ++ [(472, prod 6 9 0)])
    (f := sumS 9 1) (f2 := prod 5 9 0) (od := 280) (os := 88)
    (ox := 112) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) (mv [(280, 88), (224, 112)]) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt]))
    s1A1_writes
    (all_of_eq (movedOk2_of s1A1_moved) rfl) (by decide)
    (perm_of_eq (List.Perm.append_left pS1
      (List.perm_append_comm (l₁ := [(112, prod 5 9 0)]) (l₂ := [(472, prod 6 9 0), (88, sumS 9 1)]))) rfl rfl)
    s1A1_call (by decide) s1A1_regs (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-- **The third `add`**, from `s1A2` to `s1A3`: the sum moved to 88, `prod(f_fp, v3_1, 0)` written at 112 from
R15; `store[1]`'s sum at 280. -/
theorem s1A2_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s1A2
      (GFacts rt σ0 m0 7 { rFNa with fs := pS1 ++ [(472, prod 6 9 0), (280, sumS 9 2)] } []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s1A3
      (GFacts rt σ0 m0 7 { rFNa with fs := pS1 ++ [(280, sumS 9 3)] } []) g' st') st := by
  rw [show ({ rFNa with fs := pS1 ++ [(280, sumS 9 3)] } : GRecs) =
    { rFNa with fs := pS1 ++ [(280, (sumS 9 2).add (prod 6 9 0))] } from rfl]
  refine At2.walk hp hA (cuts := cutsS) (jt := jt) wS1A2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact f_add (r0 := rFNa) (fsk := pS1)
    (f := sumS 9 2) (f2 := prod 6 9 0) (od := 280) (os := 88) (ox := 112) hadd hSr hpre
    (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (FormRs.sum_sorted _)
    (mv [(280, 88), (472, 112)]) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) s1A2_writes
    (all_of_eq s1A2_moved rfl)
    (by decide)
    (perm_of_eq (List.Perm.append_left pS1
      (List.perm_append_comm (l₁ := [(112, prod 6 9 0)]) (l₂ := [(88, sumS 9 2)]))) rfl rfl)
    s1A2_call (by decide) s1A2_regs (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-! ## `store[2]` -/

/-- The records before `store[2]`'s forms: the earlier stores' sums. -/
abbrev pS2 : List (Nat × FormRs) := pS1 ++ [(24, sumS 9 3)]

/-- **`malloc(8)`**, from `s1A3` to `s2M1`: `store[1]`'s sum moved to the frame's 24, `col(v3_2, 0)`'s key's
buffer null or a new block. -/
theorem s2E_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} 
    (hA : AtT k S σ0 m0 s1A3 (GFacts rt σ0 m0 7 { rFNa with fs := pS1 ++ [(280, sumS 9 3)] } []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M1 (FM rt σ0 m0 rFNa pS2 [] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFNa) (fs := pS1 ++ [(280, sumS 9 3)]) hp hmal hSr hpre wS2E rfl (by decide) (by decide) rfl rfl rfl
    (by decide)
    (mv [(280, 24)]) (by decide) s2E_writes (all_of_eq (movedOk2_of s2E_moved) rfl) (by decide) s2E_call (by decide)
    s2E_regs.1 s2E_regs.2 (by decide)
    (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩)
    keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s2M1_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M1 (FM rt σ0 m0 rFNa pS2 [] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B1
      (FS rt σ0 m0 rFNa pS2 [(48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS2M1 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M1_edge s2M1_within hA

theorem s2B1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2B1 (FS rt σ0 m0 rFNa pS2 [(48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M2 (FM rt σ0 m0 rFNa pS2 [(48, 8)] 49 544 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNa) (fs := pS2) hp hmal hSr hpre wS2B1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s2B1_writes (all_of_eq (movedOk2_of s2B1_moved) rfl) (by decide) s2B1_call (by decide) s2B1_regs.1 s2B1_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s2M2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M2 (FM rt σ0 m0 rFNa pS2 [(48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B2
      (FS rt σ0 m0 rFNa pS2 [(48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS2M2 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M2_edge s2M2_within hA

/-- The records once `col(v3_2, 0)` is one, at the frame's 88. -/
abbrev s2F1 : List (Nat × FormRs) := pS2 ++ [(88, col 10 0)]

/-- The records once `prod(f_pc, v3_2, 0)` is one too, at 408. -/
abbrev s2F2 : List (Nat × FormRs) := pS2 ++ [(88, col 10 0), (408, prod 5 10 0)]

/-- **`col(v3_2, 0)` a record**, from `s2B2` to `s2D1`, at the frame's 88. -/
theorem s2B2_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2B2 (FS rt σ0 m0 rFNa pS2 [(48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2D1 (FS rt σ0 m0 rFNa s2F1 [] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := []) (r0 := rFNa) (fs := pS2) (ns := [10]) hp hpre hS wS2B2 (by decide) (by decide) (by decide)
    (le_refl _) rfl rfl rfl (by decide) s2B2_edge s2B2_within (by decide) (all_of_eq s2B2_writes rfl) (by decide)
    (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) s2B2_inline s2B2_len (col_term 10) hA
    fun h _ => by
      show [(g 37).toNat] = [10]
      rw [show g 37 = 10 from h.2 6 (by omega)]
      rfl

theorem s2D1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2D1 (FS rt σ0 m0 rFNa s2F1 [] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M3 (FM rt σ0 m0 rFNa s2F1 [] 48 16 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNa) (fs := s2F1) hp hmal hSr hpre wS2D1 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s2D1_writes (all_of_eq (movedOk2_of s2D1_moved) rfl) (by decide) s2D1_call (by decide) s2D1_regs.1 s2D1_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s2M3_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M3 (FM rt σ0 m0 rFNa s2F1 [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B3
      (FS rt σ0 m0 rFNa s2F1 [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS2M3 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M3_edge s2M3_within hA

theorem s2B3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2B3 (FS rt σ0 m0 rFNa s2F1 [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M4 (FM rt σ0 m0 rFNa s2F1 [(48, 16)] 49 544 (Key2 5 10)) g' st') st := by
  have hx : g 37 = 10 := hA.p.1.1.2.1.2 6 (by omega)
  exact f_mal (r0 := rFNa) (fs := s2F1) hp hmal hSr hpre wS2B3 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s2B3_writes (all_of_eq (movedOk2_of s2B3_moved) rfl) (by decide) s2B3_call (by decide) s2B3_regs.1 s2B3_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun d2 => by
      have e : (s2B3.envAt k g st.data).vars 37 = 10 := hx
      refine ⟨?_, ?_⟩
      · show (minC 37 5).eval (s2B3.envAt k g st.data) = 5
        simp only [minC, Sym.eval, SBool.eval, e]
        decide
      · show (maxC 37 5).eval (s2B3.envAt k g st.data) = 10
        simp only [maxC, Sym.eval, SBool.eval, e]
        decide

theorem s2M4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M4 (FM rt σ0 m0 rFNa s2F1 [(48, 16)] 49 544 (Key2 5 10)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B4
      (FS rt σ0 m0 rFNa s2F1 [(48, 16), (49, 544)] (Key2 5 10)) g' st') st :=
  f_blk hp hpre hS wS2M4 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M4_edge s2M4_within hA

/-- **`prod(f_pc, v3_2, 0)` a record**, from `s2B4` to `s2D2`, at the frame's 408. -/
theorem s2B4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2B4 (FS rt σ0 m0 rFNa s2F1 [(48, 16), (49, 544)] (Key2 5 10)) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2D2 (FS rt σ0 m0 rFNa s2F2 [] fun _ => True) g' st') st :=
  f_rec (n := 2) (bl0 := []) (r0 := rFNa) (fs := s2F1) (ns := [5, 10]) hp hpre hS wS2B4 (by decide) (by decide)
    (by decide) (le_refl _) rfl rfl rfl (by decide) s2B4_edge s2B4_within (by decide) (all_of_eq s2B4_writes rfl)
    (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide) s2B4_inline s2B4_len
    (by rw [prod_term (a := 5) (b := 10) (by decide)]; rfl) hA fun _ h => by
      show [(g 50).toNat, (g 51).toNat] = [5, 10]
      rw [h.1, h.2]
      rfl

theorem s2D2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2D2 (FS rt σ0 m0 rFNa s2F2 [] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M5 (FM rt σ0 m0 rFNa s2F2 [] 48 16 fun _ => True) g' st') st := by
  exact f_mal (r0 := rFNa) (fs := s2F2) hp hmal hSr hpre wS2D2 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s2D2_writes (all_of_eq (movedOk2_of s2D2_moved) rfl) (by decide) s2D2_call (by decide) s2D2_regs.1 s2D2_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem s2M5_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M5 (FM rt σ0 m0 rFNa s2F2 [] 48 16 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B5
      (FS rt σ0 m0 rFNa s2F2 [(48, 16)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wS2M5 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M5_edge s2M5_within hA

theorem s2B5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2B5 (FS rt σ0 m0 rFNa s2F2 [(48, 16)] fun _ => True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 s2M6 (FM rt σ0 m0 rFNa s2F2 [(48, 16)] 49 544 (Key2 6 10)) g' st') st := by
  have hx : g 37 = 10 := hA.p.1.1.2.1.2 6 (by omega)
  exact f_mal (r0 := rFNa) (fs := s2F2) hp hmal hSr hpre wS2B5 rfl (by decide) (by decide) rfl rfl rfl
    (by decide) id (by decide)
    s2B5_writes (all_of_eq (movedOk2_of s2B5_moved) rfl) (by decide) s2B5_call (by decide) s2B5_regs.1 s2B5_regs.2
    (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) fun d2 => by
      have e : (s2B5.envAt k g st.data).vars 37 = 10 := hx
      refine ⟨?_, ?_⟩
      · show (minC 37 6).eval (s2B5.envAt k g st.data) = 6
        simp only [minC, Sym.eval, SBool.eval, e]
        decide
      · show (maxC 37 6).eval (s2B5.envAt k g st.data) = 10
        simp only [maxC, Sym.eval, SBool.eval, e]
        decide

theorem s2M6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 s2M6 (FM rt σ0 m0 rFNa s2F2 [(48, 16)] 49 544 (Key2 6 10)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2B6
      (FS rt σ0 m0 rFNa s2F2 [(48, 16), (49, 544)] (Key2 6 10)) g' st') st :=
  f_blk hp hpre hS wS2M6 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) s2M6_edge s2M6_within hA

/-- **The first `add`**, from `s2B6` to `s2A1`: `prod(f_fp, v3_2, 0)`, built inline, a record at the frame's 472,
`col(v3_2, 0)` moved to 112 and `prod(f_pc, v3_2, 0)` to 224, `Form::default()` at 88 plus `col(v3_2, 0)` into
280. -/
theorem s2B6_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2B6 (FS rt σ0 m0 rFNa s2F2 [(48, 16), (49, 544)] (Key2 6 10)) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2A1
      (GFacts rt σ0 m0 7 { rFNb with fs := pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0), (280, sumS 10 1)] } [])
      g' st') st := by
  rw [show ({ rFNb with fs := pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0), (280, sumS 10 1)] } : GRecs) =
    { rFNb with fs := (pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0)]) ++
      [(280, ({} : FormRs).add (col 10 0))] } from rfl]
  exact f_addInl (r0 := rFNb) (fs := s2F2) (ns := [6, 10])
    (fsk := pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0)]) (f := prod 6 10 0) (f2 := col 10 0) (oi := 472)
    (os := 88) (ox := 112) hp hadd hSr hpre wS2B6 rfl (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide)
    (mv [(88, 112), (408, 224)]) s2B6_writes (all_of_eq (movedOk2_of s2B6_moved) rfl) (by decide) (by decide)
    (by decide) rfl
    s2B6_inline s2B6_len (by rw [prod_term (a := 6) (b := 10) (by decide)]; rfl) s2B6_empty
    (perm_of_eq (List.Perm.append_left pS2
      (List.perm_append_comm (l₁ := [(112, col 10 0)]) (l₂ := [(224, prod 5 10 0), (472, prod 6 10 0),
        (88, ({} : FormRs))]))) rfl rfl)
    (List.mem_append_right _ (by simp)) s2B6_call (by decide) s2B6_regs (by decide) (by decide) (by decide)
    (by decide) (hA.reP (P' := FS rt σ0 m0 rFNb s2F2 [(48, 16), (49, 544)] (Key2 6 10))
      ⟨hA.p.1.setHz (by decide), hA.p.2⟩)
    (fun h => by
      show [(g 50).toNat, (g 51).toNat] = [6, 10]
      rw [h.1, h.2]
      rfl)
    keepG

/-- **The second `add`**, from `s2A1` to `s2A2`: the sum moved to 88, `prod(f_pc, v3_2, 0)` to 112. -/
theorem s2A1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2A1
      (GFacts rt σ0 m0 7 { rFNb with fs := pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0), (280, sumS 10 1)] } [])
      g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2A2
      (GFacts rt σ0 m0 7 { rFNa with fs := pS2 ++ [(472, prod 6 10 0), (280, sumS 10 2)] } []) g' st') st := by
  rw [show ({ rFNa with fs := pS2 ++ [(472, prod 6 10 0), (280, sumS 10 2)] } : GRecs) =
    { rFNa with fs := (pS2 ++ [(472, prod 6 10 0)]) ++ [(280, (sumS 10 1).add (prod 5 10 0))] } from rfl]
  have hA := hA.reP (P' := GFacts rt σ0 m0 7
    { rFNa with fs := pS2 ++ [(224, prod 5 10 0), (472, prod 6 10 0), (280, sumS 10 1)] } []) (hA.p.setHz (by decide))
  refine At2.walk hp hA (cuts := cutsS) (jt := jt) wS2A1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact f_add (r0 := rFNa) (fsk := pS2 ++ [(472, prod 6 10 0)])
    (f := sumS 10 1) (f2 := prod 5 10 0) (od := 280) (os := 88)
    (ox := 112) hadd hSr hpre (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
    (FormRs.sum_sorted _) (mv [(280, 88), (224, 112)]) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt]))
    s2A1_writes
    (all_of_eq (movedOk2_of s2A1_moved) rfl) (by decide)
    (perm_of_eq (List.Perm.append_left pS2
      (List.perm_append_comm (l₁ := [(112, prod 5 10 0)]) (l₂ := [(472, prod 6 10 0), (88, sumS 10 1)]))) rfl rfl)
    s2A1_call (by decide) s2A1_regs (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

/-- **The third `add`**, from `s2A2` to `s2A3`: the sum moved to 88, `prod(f_fp, v3_2, 0)` written at 112 from
R15; `store[2]`'s sum at 280. -/
theorem s2A2_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 s2A2
      (GFacts rt σ0 m0 7 { rFNa with fs := pS2 ++ [(472, prod 6 10 0), (280, sumS 10 2)] } []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 s2A3
      (GFacts rt σ0 m0 7 { rFNa with fs := pS2 ++ [(280, sumS 10 3)] } []) g' st') st := by
  rw [show ({ rFNa with fs := pS2 ++ [(280, sumS 10 3)] } : GRecs) =
    { rFNa with fs := pS2 ++ [(280, (sumS 10 2).add (prod 6 10 0))] } from rfl]
  refine At2.walk hp hA (cuts := cutsS) (jt := jt) wS2A2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact f_add (r0 := rFNa) (fsk := pS2)
    (f := sumS 10 2) (f2 := prod 6 10 0) (od := 280) (os := 88) (ox := 112) hadd hSr hpre
    (by decide) (by decide) rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (FormRs.sum_sorted _)
    (mv [(280, 88), (472, 112)]) hA hm hpc (fun s _ => cutG_born (by simp) (by simp [blksAt])) s2A2_writes
    (all_of_eq s2A2_moved rfl)
    (by decide)
    (perm_of_eq (List.Perm.append_left pS2
      (List.perm_append_comm (l₁ := [(112, prod 6 10 0)]) (l₂ := [(88, sumS 10 2)]))) rfl rfl)
    s2A2_call (by decide) s2A2_regs (by decide) (by decide) (by decide) (by decide)
    (hzd := fun _ => ⟨by decide, add_len (by decide)⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
