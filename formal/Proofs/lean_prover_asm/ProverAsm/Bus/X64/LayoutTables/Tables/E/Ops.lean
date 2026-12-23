module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.SD
public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W3

/-!
# `tables`' phase E: the operands

`[col(o, 0), col(k_0, 0), col(k_1, 0), col(k_2, 0), constant(E::ZERO)]`: from `eS` the buffer (`malloc(120)`, a block
being filled), then each `col` built inline (`F/Store`'s `f_mal`, `f_blk`, `f_rec`, the buffer `bl0`) and a record at
the frame's 280, 200, 920 and 408, then the constant's leaf (`eB12`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The operands' forms on the frame once the first `i` are records: `col(o, 0)` at 280, `col(k_0, 0)` at 200,
`col(k_1, 0)` at 920, `col(k_2, 0)` at 408. -/
abbrev fsE (i : Nat) : List (Nat × FormRs) := [(280, col 2 0), (200, col 3 0), (920, col 4 0), (408, col 5 0)].take i

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

theorem eS_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 eS (GFacts rt σ0 m0 8 rES []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM3
      (FM rt σ0 m0 rES (fsE 0) [] 52 120 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := fsE 0) hp hmal hSr hpre wES rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eS_writes rfl) (by decide) (by decide) eS_call (by decide) eS_regs.1 eS_regs.2
    (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG (fun _ => rfl)
    (fun _ => rfl) fun _ => trivial

theorem eM3_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM3 (FM rt σ0 m0 rES (fsE 0) [] 52 120 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB3
      (FS rt σ0 m0 rES (fsE 0) [(52, 120)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM3 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM3_edge eM3_within hA

theorem eB3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB3 (FS rt σ0 m0 rES (fsE 0) [(52, 120)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM4
      (FM rt σ0 m0 rES (fsE 0) [(52, 120)] 48 8 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := fsE 0) hp hmal hSr hpre wEB3 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB3_writes rfl) (by decide) (by decide) eB3_call (by decide) eB3_regs.1 eB3_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM4_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM4 (FM rt σ0 m0 rES (fsE 0) [(52, 120)] 48 8 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB4
      (FS rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM4 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM4_edge eM4_within hA

theorem eB4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB4 (FS rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM5
      (FM rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := fsE 0) hp hmal hSr hpre wEB4 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB4_writes rfl) (by decide) (by decide) eB4_call (by decide) eB4_regs.1 eB4_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM5_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM5 (FM rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB5
      (FS rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM5 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM5_edge eM5_within hA

theorem eB5_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB5 (FS rt σ0 m0 rES (fsE 0) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eD1
      (FS rt σ0 m0 rES (fsE 1) [(52, 120)] (fun _ => True) 8) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rES) (fs := fsE 0) (ns := [2]) hp hpre hS wEB5 (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) eB5_edge eB5_within (by decide)
    (all_of_eq eB5_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    eB5_inline eB5_len (col_term 2) hA fun hP _ => by
      show [(g (31 + 2)).toNat] = [2]
      rw [gE_col (i := 2) hP (by decide)]
      rfl

theorem eD1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD1 (FS rt σ0 m0 rES (fsE 1) [(52, 120)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM6
      (FM rt σ0 m0 rES (fsE 1) [(52, 120)] 48 8 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 1)) hp hmal hSr hpre wED1 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eD1_writes rfl) (all_of_eq (movedOk2_of eD1_moved) rfl) (by decide) eD1_call (by decide)
    eD1_regs.1 eD1_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM6_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM6 (FM rt σ0 m0 rES (fsE 1) [(52, 120)] 48 8 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB6
      (FS rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM6 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM6_edge eM6_within hA

theorem eB6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB6 (FS rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM7
      (FM rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 1)) hp hmal hSr hpre wEB6 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB6_writes rfl) (all_of_eq (movedOk2_of eB6_moved) rfl) (by decide) eB6_call (by decide)
    eB6_regs.1 eB6_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM7_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM7 (FM rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB7
      (FS rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM7 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM7_edge eM7_within hA

theorem eB7_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB7 (FS rt σ0 m0 rES (fsE 1) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eD2
      (FS rt σ0 m0 rES (fsE 2) [(52, 120)] (fun _ => True) 8) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rES) (fs := (fsE 1)) (ns := [3]) hp hpre hS wEB7 (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) eB7_edge eB7_within (by decide)
    (all_of_eq eB7_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    eB7_inline eB7_len (col_term 3) hA fun hP _ => by
      show [(g (31 + 5)).toNat] = [3]
      rw [gE_col (i := 5) hP (by decide)]
      rfl

theorem eD2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD2 (FS rt σ0 m0 rES (fsE 2) [(52, 120)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM8
      (FM rt σ0 m0 rES (fsE 2) [(52, 120)] 48 8 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 2)) hp hmal hSr hpre wED2 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eD2_writes rfl) (all_of_eq (movedOk2_of eD2_moved) rfl) (by decide) eD2_call (by decide)
    eD2_regs.1 eD2_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM8_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM8 (FM rt σ0 m0 rES (fsE 2) [(52, 120)] 48 8 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB8
      (FS rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM8 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM8_edge eM8_within hA

theorem eB8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB8 (FS rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM9
      (FM rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 2)) hp hmal hSr hpre wEB8 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB8_writes rfl) (all_of_eq (movedOk2_of eB8_moved) rfl) (by decide) eB8_call (by decide)
    eB8_regs.1 eB8_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM9_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM9 (FM rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB9
      (FS rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM9 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM9_edge eM9_within hA

theorem eB9_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB9 (FS rt σ0 m0 rES (fsE 2) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eD3
      (FS rt σ0 m0 rES (fsE 3) [(52, 120)] (fun _ => True) 8) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rES) (fs := (fsE 2)) (ns := [4]) hp hpre hS wEB9 (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) eB9_edge eB9_within (by decide)
    (all_of_eq eB9_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    eB9_inline eB9_len (col_term 4) hA fun hP _ => by
      show [(g (31 + 6)).toNat] = [4]
      rw [gE_col (i := 6) hP (by decide)]
      rfl

theorem eD3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD3 (FS rt σ0 m0 rES (fsE 3) [(52, 120)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM10
      (FM rt σ0 m0 rES (fsE 3) [(52, 120)] 48 8 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 3)) hp hmal hSr hpre wED3 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eD3_writes rfl) (all_of_eq (movedOk2_of eD3_moved) rfl) (by decide) eD3_call (by decide)
    eD3_regs.1 eD3_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM10_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM10 (FM rt σ0 m0 rES (fsE 3) [(52, 120)] 48 8 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB10
      (FS rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM10 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM10_edge eM10_within hA

theorem eB10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eB10 (FS rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM11
      (FM rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 3)) hp hmal hSr hpre wEB10 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eB10_writes rfl) (all_of_eq (movedOk2_of eB10_moved) rfl) (by decide) eB10_call (by decide)
    eB10_regs.1 eB10_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM11_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM11 (FM rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB11
      (FS rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM11 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM11_edge eM11_within hA

theorem eB11_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eB11 (FS rt σ0 m0 rES (fsE 3) [(52, 120), (48, 8), (49, 544)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eD4
      (FS rt σ0 m0 rES (fsE 4) [(52, 120)] (fun _ => True) 8) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rES) (fs := (fsE 3)) (ns := [5]) hp hpre hS wEB11 (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl (by decide) eB11_edge eB11_within (by decide)
    (all_of_eq eB11_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    eB11_inline eB11_len (col_term 5) hA fun hP _ => by
      show [(g (31 + 7)).toNat] = [5]
      rw [gE_col (i := 7) hP (by decide)]
      rfl

theorem eD4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 eD4 (FS rt σ0 m0 rES (fsE 4) [(52, 120)] (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 eM12
      (FM rt σ0 m0 rES (fsE 4) [(52, 120)] 49 544 (fun _ => True) 8) g' st') st :=
  f_mal (r0 := rES) (fs := (fsE 4)) hp hmal hSr hpre wED4 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq eD4_writes rfl) (all_of_eq (movedOk2_of eD4_moved) rfl) (by decide) eD4_call (by decide)
    eD4_regs.1 eD4_regs.2
    (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem eM12_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 eM12 (FM rt σ0 m0 rES (fsE 4) [(52, 120)] 49 544 (fun _ => True) 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 eB12
      (FS rt σ0 m0 rES (fsE 4) [(52, 120), (49, 544)] (fun _ => True) 8) g' st') st :=
  f_blk hp hpre hS wEM12 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl
    (by decide) (by decide) (by decide) eM12_edge eM12_within hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
