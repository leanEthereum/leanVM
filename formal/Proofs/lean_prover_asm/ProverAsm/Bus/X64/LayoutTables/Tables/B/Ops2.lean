module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW3
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW4
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OW5
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.SD
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OVec

/-!
# `tables`' phase B: `bytecode`'s operands, operands 5 to 9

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

/-- B's records at `bV`: the operands a `Vec<Form>` at the frame's 1416, of height `0`. -/
abbrev rBV : GRecs := { rBSt with vs := [(1416, opsB)], hz := [1416] }

/-- B's records at `bBC`: the `Flushes` after `state_step` and `bytecode` (`flBB`). -/
abbrev rBB : GRecs := { rBSt with fl := some flBB }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc`'s null test**, from `oK 5` to `oKB 5`. -/
theorem oK5_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 5) (FM rt σ0 m0 rBSt [] (opBl 5) 113 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 5)
      (FS rt σ0 m0 rBSt [] (opBl 5 ++ [(113, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK5 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK5_edge oK5_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 5` to `oL 5`: its result ghost 114. -/
theorem oKB5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 5) (FS rt σ0 m0 rBSt [] (opBl 5 ++ [(113, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 5)
      (FM rt σ0 m0 rBSt [] (opBl 5 ++ [(113, 8)]) 114 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB5 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB5_lim (all_of_eq oKB5_writes rfl) rfl
    (fun _ h => nomatch h) oKB5_call oKB5_cov oKB5_regs.1 oKB5_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 5` to `oLB 5`. -/
theorem oL5_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 5)
        (FM rt σ0 m0 rBSt [] (opBl 5 ++ [(113, 8)]) 114 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 5)
      (FS rt σ0 m0 rBSt [] (opBl 6) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL5 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL5_edge oL5_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 5` to `oK 6`: its result ghost 115. -/
theorem oLB5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 5) (FS rt σ0 m0 rBSt [] (opBl 6) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 6)
      (FM rt σ0 m0 rBSt [] (opBl 6) 115 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB5 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB5_lim (all_of_eq oLB5_writes rfl) rfl
    (fun _ h => nomatch h) oLB5_call oLB5_cov oLB5_regs.1 oLB5_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 6` to `oKB 6`. -/
theorem oK6_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 6) (FM rt σ0 m0 rBSt [] (opBl 6) 115 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 6)
      (FS rt σ0 m0 rBSt [] (opBl 6 ++ [(115, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK6 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK6_edge oK6_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 6` to `oL 6`: its result ghost 116. -/
theorem oKB6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 6) (FS rt σ0 m0 rBSt [] (opBl 6 ++ [(115, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 6)
      (FM rt σ0 m0 rBSt [] (opBl 6 ++ [(115, 8)]) 116 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB6 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB6_lim (all_of_eq oKB6_writes rfl) rfl
    (fun _ h => nomatch h) oKB6_call oKB6_cov oKB6_regs.1 oKB6_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 6` to `oLB 6`. -/
theorem oL6_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 6)
        (FM rt σ0 m0 rBSt [] (opBl 6 ++ [(115, 8)]) 116 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 6)
      (FS rt σ0 m0 rBSt [] (opBl 7) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL6 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL6_edge oL6_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 6` to `oK 7`: its result ghost 117. -/
theorem oLB6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 6) (FS rt σ0 m0 rBSt [] (opBl 7) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 7)
      (FM rt σ0 m0 rBSt [] (opBl 7) 117 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB6 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB6_lim (all_of_eq oLB6_writes rfl) rfl
    (fun _ h => nomatch h) oLB6_call oLB6_cov oLB6_regs.1 oLB6_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 7` to `oKB 7`. -/
theorem oK7_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 7) (FM rt σ0 m0 rBSt [] (opBl 7) 117 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 7)
      (FS rt σ0 m0 rBSt [] (opBl 7 ++ [(117, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK7 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK7_edge oK7_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 7` to `oL 7`: its result ghost 118. -/
theorem oKB7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 7) (FS rt σ0 m0 rBSt [] (opBl 7 ++ [(117, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 7)
      (FM rt σ0 m0 rBSt [] (opBl 7 ++ [(117, 8)]) 118 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB7 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB7_lim (all_of_eq oKB7_writes rfl) rfl
    (fun _ h => nomatch h) oKB7_call oKB7_cov oKB7_regs.1 oKB7_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 7` to `oLB 7`. -/
theorem oL7_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 7)
        (FM rt σ0 m0 rBSt [] (opBl 7 ++ [(117, 8)]) 118 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 7)
      (FS rt σ0 m0 rBSt [] (opBl 8) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL7 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL7_edge oL7_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 7` to `oK 8`: its result ghost 119. -/
theorem oLB7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 7) (FS rt σ0 m0 rBSt [] (opBl 8) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 8)
      (FM rt σ0 m0 rBSt [] (opBl 8) 119 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB7 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB7_lim (all_of_eq oLB7_writes rfl) rfl
    (fun _ h => nomatch h) oLB7_call oLB7_cov oLB7_regs.1 oLB7_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 8` to `oKB 8`. -/
theorem oK8_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 8) (FM rt σ0 m0 rBSt [] (opBl 8) 119 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 8)
      (FS rt σ0 m0 rBSt [] (opBl 8 ++ [(119, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK8 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK8_edge oK8_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 8` to `oL 8`: its result ghost 120. -/
theorem oKB8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 8) (FS rt σ0 m0 rBSt [] (opBl 8 ++ [(119, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 8)
      (FM rt σ0 m0 rBSt [] (opBl 8 ++ [(119, 8)]) 120 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB8 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB8_lim (all_of_eq oKB8_writes rfl) rfl
    (fun _ h => nomatch h) oKB8_call oKB8_cov oKB8_regs.1 oKB8_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 8` to `oLB 8`. -/
theorem oL8_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 8)
        (FM rt σ0 m0 rBSt [] (opBl 8 ++ [(119, 8)]) 120 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 8)
      (FS rt σ0 m0 rBSt [] (opBl 9) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL8 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL8_edge oL8_within hA rfl
    (by decide +kernel)

/-- **`malloc(8)`**, from `oLB 8` to `oK 9`: its result ghost 121. -/
theorem oLB8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oLB 8) (FS rt σ0 m0 rBSt [] (opBl 9) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oK 9)
      (FM rt σ0 m0 rBSt [] (opBl 9) 121 8 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOLB8 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oLB8_lim (all_of_eq oLB8_writes rfl) rfl
    (fun _ h => nomatch h) oLB8_call oLB8_cov oLB8_regs.1 oLB8_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oK 9` to `oKB 9`. -/
theorem oK9_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oK 9) (FM rt σ0 m0 rBSt [] (opBl 9) 121 8 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oKB 9)
      (FS rt σ0 m0 rBSt [] (opBl 9 ++ [(121, 8)]) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOK9 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oK9_edge oK9_within hA rfl
    (by decide +kernel)

/-- **`malloc(544)`**, from `oKB 9` to `oL 9`: its result ghost 122. -/
theorem oKB9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 (oKB 9) (FS rt σ0 m0 rBSt [] (opBl 9 ++ [(121, 8)]) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (oL 9)
      (FM rt σ0 m0 rBSt [] (opBl 9 ++ [(121, 8)]) 122 544 (fun _ => True) 12) g' st') st :=
  f_malL (r0 := rBSt) (fs := []) (Q0 := fun _ => True) hp hmal hSr hpre wOKB9 rfl (by decide +kernel)
    (by decide +kernel) rfl rfl rfl (by decide +kernel) id oKB9_lim (all_of_eq oKB9_writes rfl) rfl
    (fun _ h => nomatch h) oKB9_call oKB9_cov oKB9_regs.1 oKB9_regs.2 (by decide) (by decide) (by decide) hA keepG
    (fun _ => rfl) (fun _ => rfl) (fun _ => trivial) (by decide) (by decide) rfl (by decide +kernel)

/-- **`malloc`'s null test**, from `oL 9` to `oLB 9`. -/
theorem oL9_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oL 9)
        (FM rt σ0 m0 rBSt [] (opBl 9 ++ [(121, 8)]) 122 544 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (oLB 9)
      (FS rt σ0 m0 rBSt [] (opBl 10) (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wOL9 (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) oL9_edge oL9_within hA rfl
    (by decide +kernel)

/-- **The operands a record**, from `oLB 9` to `bV`: the last operand's leaf, `col(F, 0)` copied into slot 10, the
vector's header at the frame's 1416 (`GFacts.vecInl`); the edge drops the blocks. -/
theorem oLB9_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (oLB 9) (FS rt σ0 m0 rBSt [] (opBl 10) (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 bV (GFacts rt σ0 m0 12 rBV []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsBO) (jt := jt) wOLB9 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 (oLB 9) = true := by decide +kernel
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 12 rBSt (blksAt (opBl 10) g)) hA.p.1
  have hP := hA.p.1.1.2.1
  have hF2 : GFacts rt σ0 m0 12 rBV [] g st1.data :=
    GFacts.vecInl (r0 := rBSt) (m := 11) (rb := 52) (padK := []) (rk := slotK) (rl := fun i => slotK i + 1)
      (gk := fun i => g (if i < 10 then 103 + 2 * i else 100)) (gl := fun i => g (if i < 10 then 104 + 2 * i else 101))
      (ks := fun i => if i < 10 then opV i else .var 33) (ns := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 2]) (oV := 1416)
      hpre hS hA0 hA1 hm oLB9_within (fun h => cutG_lim hA1 oLB9_lim h) (all_of_eq oLB9_writes rfl)
      (by decide) rfl (fun i hi => by interval_cases i <;> rfl) (fun i hi => by interval_cases i <;> rfl)
      (List.perm_append_comm (l₁ := [(g 100, 8), (g 101, 544)])
        (l₂ := (g 102, 264) :: (List.range 10).flatMap fun i => [(g (103 + 2 * i), 8), (g (104 + 2 * i), 544)]))
      (fun _ h => nomatch h) oLB9_forms rfl (fun i hi => by
        interval_cases i
        · exact gB_col (i := 4) hP (by decide) (by decide)
        · exact gB_col (i := 5) hP (by decide) (by decide)
        · exact gB_col (i := 6) hP (by decide) (by decide)
        · exact gB_col (i := 7) hP (by decide) (by decide)
        · exact gB_col (i := 8) hP (by decide) (by decide)
        · exact gB_col (i := 9) hP (by decide) (by decide)
        · exact gB_col (i := 10) hP (by decide) (by decide)
        · exact gB_col (i := 11) hP (by decide) (by decide)
        · rfl
        · rfl
        · exact gB_col (i := 2) hP (by decide) (by decide))
      (by omega) oLB9_hdr (by decide) (by decide) (by decide)
  exact g_drop (B := bV) (p := 50) hpre hS hA0 (by decide +kernel) rfl (by decide) (by decide +kernel)
    (by decide +kernel) rfl rfl hA hA.p.1 (cutG_born (fun h => absurd h (by decide)) (by simp [blksAt])) hm hpc
    oLB9_edge oLB9_cov hF2

/-- **`bytecode(pc, KECCAK_CNT_BC, OP_KECCAK, operands)`**, from `bV` to `bBC`: KECCAK's `Flushes` its second row, the
operands freed (`g_bytecodeL`, the label regions kept). -/
theorem bV_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 bV (GFacts rt σ0 m0 12 rBV []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bBC
      (GFacts rt σ0 m0 12 rBB []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsBO) (jt := jt) wBV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := bV_regs
  have hA0 : Std0 bV = true := by decide +kernel
  have hw := callOk2_within bV_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide +kernel) hm hw (by decide +kernel)
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq bV_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gB_col (i := 0) hA.p.1.2.1 (by decide) (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 136 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = 5 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  exact g_bytecodeL (r0 := rBSt) (oV := 1416) (p := 50) hbc hSr hpre hA0 (by decide +kernel) rfl (by decide)
    (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel) rfl rfl hA hm hpc hF
    (fun s _ => cutG_born (fun h => absurd h (by decide)) (by simp [blksAt])) hrod (by decide) (by decide) bV_call
    bV_cov hr1 hr2 hr6 hrsi hrdx hrcx (fun f hf => by
      simp only [opsB, List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with (⟨i, -, rfl⟩ | rfl) <;> simp [col, FormRs.term]) (by simp [opsB]) (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
