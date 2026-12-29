module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW0
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW1
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW2
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SD
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec

/-!
# `tables`' phase B: `bytecode`'s operands, `col(F, 0)` and operands 0 to 4

Each step a `malloc` (`f_malL`; `f_malRo` for the walk that reads `.LCPI1172_5`) or its null test (`f_blkL`), at F's
facts over the records `rBSt` and the blocks being filled (`opBl`).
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

/-- **`malloc(8)`**, from `bS` to `bM3`: its result ghost 100. -/
theorem bS_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bS (GFacts rt σ0 m0 12 rBSt []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bM3
      (FM rt σ0 m0 rBSt [] [] 100 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wBS rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id bS_lim (all_of_eq bS_writes rfl) rfl
    (fun _ h => nomatch h) bS_call bS_cov bS_regs.1 bS_regs.2 (by decide) (by decide) (by decide)
        (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `bM3` to `bB3`. -/
theorem bM3_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bM3 (FM rt σ0 m0 rBSt [] [] 100 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bB3
      (FS rt σ0 m0 rBSt [] [(100, 8)] (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wBM3 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) bM3_edge bM3_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `bB3` to `bM4`: its result ghost 101. -/
theorem bB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 bB3 (FS rt σ0 m0 rBSt [] [(100, 8)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bM4
      (FM rt σ0 m0 rBSt [] [(100, 8)] 101 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wBB3 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id bB3_lim (all_of_eq bB3_writes rfl) rfl
    (fun _ h => nomatch h) bB3_call bB3_cov bB3_regs.1 bB3_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `bM4` to `bB4`. -/
theorem bM4_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bM4 (FM rt σ0 m0 rBSt [] [(100, 8)] 101 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bB4
      (FS rt σ0 m0 rBSt [] [(100, 8), (101, 544)] (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wBM4 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) bM4_edge bM4_within hA rfl
    (by decide +kernel)

/-- **`malloc(264)`**, from `bB4` to `bM5`: its result ghost 102. -/
theorem bB4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 bB4 (FS rt σ0 m0 rBSt [] [(100, 8), (101, 544)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bM5
      (FM rt σ0 m0 rBSt [] [(100, 8), (101, 544)] 102 264 (fun _ => True) 12) g' st') st :=
  f_malRo (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre
      (fun w hw => (List.mem_filter.mp hw).1) wBB4 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id bB4_lim (all_of_eq bB4_writes rfl) rfl
    (fun _ h => nomatch h) bB4_call bB4_cov bB4_regs.1 bB4_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `bM5` to `bB5`. -/
theorem bM5_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 bM5
        (FM rt σ0 m0 rBSt [] [(100, 8), (101, 544)] 102 264 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bB5
      (FS rt σ0 m0 rBSt [] (opBl 0) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wBM5 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) bM5_edge bM5_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `bB5` to `oK 0`: its result ghost 103. -/
theorem bB5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 bB5 (FS rt σ0 m0 rBSt [] (opBl 0) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 0)
      (FM rt σ0 m0 rBSt [] (opBl 0) 103 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wBB5 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id bB5_lim (all_of_eq bB5_writes rfl) rfl
    (fun _ h => nomatch h) bB5_call bB5_cov bB5_regs.1 bB5_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 0` to `oKB 0`. -/
theorem oK0_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 0) (FM rt σ0 m0 rBSt [] (opBl 0) 103 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 0)
      (FS rt σ0 m0 rBSt [] (opBl 0 ++ [(103, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK0 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK0_edge oK0_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 0` to `oL 0`: its result ghost 104. -/
theorem oKB0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 0) (FS rt σ0 m0 rBSt [] (opBl 0 ++ [(103, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 0)
      (FM rt σ0 m0 rBSt [] (opBl 0 ++ [(103, 8)]) 104 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB0 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB0_lim (all_of_eq oKB0_writes rfl) rfl
    (fun _ h => nomatch h) oKB0_call oKB0_cov oKB0_regs.1 oKB0_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 0` to `oLB 0`. -/
theorem oL0_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 0)
        (FM rt σ0 m0 rBSt [] (opBl 0 ++ [(103, 8)]) 104 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 0)
      (FS rt σ0 m0 rBSt [] (opBl 1) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL0 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL0_edge oL0_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 0` to `oK 1`: its result ghost 105. -/
theorem oLB0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 0) (FS rt σ0 m0 rBSt [] (opBl 1) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 1)
      (FM rt σ0 m0 rBSt [] (opBl 1) 105 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB0 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB0_lim (all_of_eq oLB0_writes rfl) rfl
    (fun _ h => nomatch h) oLB0_call oLB0_cov oLB0_regs.1 oLB0_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 1` to `oKB 1`. -/
theorem oK1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 1) (FM rt σ0 m0 rBSt [] (opBl 1) 105 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 1)
      (FS rt σ0 m0 rBSt [] (opBl 1 ++ [(105, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK1 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK1_edge oK1_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 1` to `oL 1`: its result ghost 106. -/
theorem oKB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 1) (FS rt σ0 m0 rBSt [] (opBl 1 ++ [(105, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 1)
      (FM rt σ0 m0 rBSt [] (opBl 1 ++ [(105, 8)]) 106 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB1 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB1_lim (all_of_eq oKB1_writes rfl) rfl
    (fun _ h => nomatch h) oKB1_call oKB1_cov oKB1_regs.1 oKB1_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 1` to `oLB 1`. -/
theorem oL1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 1)
        (FM rt σ0 m0 rBSt [] (opBl 1 ++ [(105, 8)]) 106 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 1)
      (FS rt σ0 m0 rBSt [] (opBl 2) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL1 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL1_edge oL1_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 1` to `oK 2`: its result ghost 107. -/
theorem oLB1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 1) (FS rt σ0 m0 rBSt [] (opBl 2) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 2)
      (FM rt σ0 m0 rBSt [] (opBl 2) 107 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB1 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB1_lim (all_of_eq oLB1_writes rfl) rfl
    (fun _ h => nomatch h) oLB1_call oLB1_cov oLB1_regs.1 oLB1_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 2` to `oKB 2`. -/
theorem oK2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 2) (FM rt σ0 m0 rBSt [] (opBl 2) 107 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 2)
      (FS rt σ0 m0 rBSt [] (opBl 2 ++ [(107, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK2 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK2_edge oK2_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 2` to `oL 2`: its result ghost 108. -/
theorem oKB2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 2) (FS rt σ0 m0 rBSt [] (opBl 2 ++ [(107, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 2)
      (FM rt σ0 m0 rBSt [] (opBl 2 ++ [(107, 8)]) 108 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB2 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB2_lim (all_of_eq oKB2_writes rfl) rfl
    (fun _ h => nomatch h) oKB2_call oKB2_cov oKB2_regs.1 oKB2_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 2` to `oLB 2`. -/
theorem oL2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 2)
        (FM rt σ0 m0 rBSt [] (opBl 2 ++ [(107, 8)]) 108 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 2)
      (FS rt σ0 m0 rBSt [] (opBl 3) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL2 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL2_edge oL2_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 2` to `oK 3`: its result ghost 109. -/
theorem oLB2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 2) (FS rt σ0 m0 rBSt [] (opBl 3) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 3)
      (FM rt σ0 m0 rBSt [] (opBl 3) 109 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB2 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB2_lim (all_of_eq oLB2_writes rfl) rfl
    (fun _ h => nomatch h) oLB2_call oLB2_cov oLB2_regs.1 oLB2_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 3` to `oKB 3`. -/
theorem oK3_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 3) (FM rt σ0 m0 rBSt [] (opBl 3) 109 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 3)
      (FS rt σ0 m0 rBSt [] (opBl 3 ++ [(109, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK3 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK3_edge oK3_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 3` to `oL 3`: its result ghost 110. -/
theorem oKB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 3) (FS rt σ0 m0 rBSt [] (opBl 3 ++ [(109, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 3)
      (FM rt σ0 m0 rBSt [] (opBl 3 ++ [(109, 8)]) 110 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB3 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB3_lim (all_of_eq oKB3_writes rfl) rfl
    (fun _ h => nomatch h) oKB3_call oKB3_cov oKB3_regs.1 oKB3_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 3` to `oLB 3`. -/
theorem oL3_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 3)
        (FM rt σ0 m0 rBSt [] (opBl 3 ++ [(109, 8)]) 110 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 3)
      (FS rt σ0 m0 rBSt [] (opBl 4) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL3 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL3_edge oL3_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 3` to `oK 4`: its result ghost 111. -/
theorem oLB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 3) (FS rt σ0 m0 rBSt [] (opBl 4) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 4)
      (FM rt σ0 m0 rBSt [] (opBl 4) 111 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB3 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB3_lim (all_of_eq oLB3_writes rfl) rfl
    (fun _ h => nomatch h) oLB3_call oLB3_cov oLB3_regs.1 oLB3_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 4` to `oKB 4`. -/
theorem oK4_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 4) (FM rt σ0 m0 rBSt [] (opBl 4) 111 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 4)
      (FS rt σ0 m0 rBSt [] (opBl 4 ++ [(111, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK4 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK4_edge oK4_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 4` to `oL 4`: its result ghost 112. -/
theorem oKB4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 4) (FS rt σ0 m0 rBSt [] (opBl 4 ++ [(111, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 4)
      (FM rt σ0 m0 rBSt [] (opBl 4 ++ [(111, 8)]) 112 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB4 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB4_lim (all_of_eq oKB4_writes rfl) rfl
    (fun _ h => nomatch h) oKB4_call oKB4_cov oKB4_regs.1 oKB4_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 4` to `oLB 4`. -/
theorem oL4_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 4)
        (FM rt σ0 m0 rBSt [] (opBl 4 ++ [(111, 8)]) 112 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 4)
      (FS rt σ0 m0 rBSt [] (opBl 5) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL4 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL4_edge oL4_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 4` to `oK 5`: its result ghost 113. -/
theorem oLB4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 4) (FS rt σ0 m0 rBSt [] (opBl 5) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 5)
      (FM rt σ0 m0 rBSt [] (opBl 5) 113 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB4 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB4_lim (all_of_eq oLB4_writes rfl) rfl
    (fun _ h => nomatch h) oLB4_call oLB4_cov oLB4_regs.1 oLB4_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
