module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.SD
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUc
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# `tables`' phase F: `bytecode`'s operands and `bytecode`

From `fS`, the operands' buffer from `malloc(120)` (region 10, a block being filled), `col(2, 0)` to `col(5, 0)`
built inline and records at the frame's 56, 24, 280 and 200 (`Store`'s lemmas), then the leaf from `u5Bk` builds
`col(6, 0)` in the buffer, copies the four forms in and writes the header at the frame's 280 (`GFacts.opsVec`), and
`bytecode(pc, cnt_bc, OP_DEREF, operands)` pushes the `Flushes`' second row (`g_bytecode`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The first `i` operands as records: `col(2, 0)` to `col(5, 0)` at the frame's 56, 24, 280 and 200. -/
abbrev opsU (i : Nat) : List (Nat × FormRs) := ([(56, col 2 0), (24, col 3 0), (280, col 4 0), (200, col 5 0)]).take i

/-- `bytecode`'s operands: `col(2, 0)` to `col(6, 0)`. -/
abbrev opsD : List FormRs := [col 2 0, col 3 0, col 4 0, col 5 0, col 6 0]

/-- F's records at `fV`: the stores, the `Flushes` its first row, the operands at the frame's 280. -/
abbrev rUV : GRecs := { rFS with vs := [(280, opsD)], hz := hzF ++ [280] }

/-- The `Flushes` after `bytecode`: `pc` `0`, `cnt_bc` `14`, `OP_DEREF`. -/
abbrev flUB : FlushesRs := (({} : FlushesRs).stateStep 0 1).bytecode 0 14 opDerefRs opsD

/-- F's records at `fBC`. -/
abbrev rUB : GRecs := { rFS with fl := some flUB }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The buffer -/

theorem fS_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fS
      (GFacts rt σ0 m0 7 rFS []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fM11
      (FM rt σ0 m0 rFS storeR [] 52 120 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := storeR) hp hmal hSr hpre wUS rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fS_writes rfl) (all_of_eq (movedOk2_of fS_moved) rfl) (by decide) fS_call (by decide)
    fS_regs.1 fS_regs.2 (by decide) (by decide) (by decide) (Q0 := fun _ => True) (hA.reP ⟨hA.p, trivial⟩) keepG
    (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem fM11_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 fM11 (FM rt σ0 m0 rFS storeR [] 52 120 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fB11
      (FS rt σ0 m0 rFS storeR [(52, 120)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wUM11 (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) fM11_edge fM11_within hA

theorem fB11_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 fB11
      (FS rt σ0 m0 rFS storeR [(52, 120)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u1M
      (FM rt σ0 m0 rFS storeR [(52, 120)] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := storeR) hp hmal hSr hpre wUB11 rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq fB11_writes rfl) (all_of_eq (movedOk2_of fB11_moved) rfl) (by decide) fB11_call (by decide)
    fB11_regs.1 fB11_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

/-! ## `col(2, 0)` -/

theorem u1M_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u1M (FM rt σ0 m0 rFS storeR [(52, 120)] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u1B
      (FS rt σ0 m0 rFS storeR [(52, 120), (48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU1M (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u1M_edge u1M_within hA

theorem u1B_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u1B
      (FS rt σ0 m0 rFS storeR [(52, 120), (48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u1Mk
      (FM rt σ0 m0 rFS storeR [(52, 120), (48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := storeR) hp hmal hSr hpre wU1B rfl (by decide) (by decide) rfl rfl rfl (by decide) id
    (by decide) (all_of_eq u1B_writes rfl) (all_of_eq (movedOk2_of u1B_moved) rfl) (by decide) u1B_call (by decide)
    u1B_regs.1 u1B_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u1Mk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u1Mk (FM rt σ0 m0 rFS storeR [(52, 120), (48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u1Bk
      (FS rt σ0 m0 rFS storeR [(52, 120), (48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU1Mk (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u1Mk_edge u1Mk_within hA

/-- **`col(2, 0)` a record**, from `u1Bk` to `u2D`, at the frame's 56. -/
theorem u1Bk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u1Bk (FS rt σ0 m0 rFS storeR [(52, 120), (48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u2D
      (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120)] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rFS) (fs := storeR) (ns := [2]) (rk := 11) (rl := 12) hp hpre hS wU1Bk
    (by decide) (by decide) (by decide) rfl rfl rfl (by decide) u1Bk_edge u1Bk_within u1Bk_cov
    (all_of_eq u1Bk_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    u1Bk_inline u1Bk_len (col_term 2) hA fun _ _ => rfl

/-! ## `col(3, 0)` -/

theorem u2D_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u2D
      (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u2M
      (FM rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120)] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 1)) hp hmal hSr hpre wU2D rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u2D_writes rfl) (all_of_eq (movedOk2_of u2D_moved) rfl) (by decide) u2D_call (by decide)
    u2D_regs.1 u2D_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u2M_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u2M (FM rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120)] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u2B
      (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU2M (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u2M_edge u2M_within hA

theorem u2B_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u2B
      (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u2Mk
      (FM rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 1)) hp hmal hSr hpre wU2B rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u2B_writes rfl) (all_of_eq (movedOk2_of u2B_moved) rfl) (by decide) u2B_call (by decide)
    u2B_regs.1 u2B_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u2Mk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u2Mk (FM rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u2Bk
      (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU2Mk (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u2Mk_edge u2Mk_within hA

/-- **`col(3, 0)` a record**, from `u2Bk` to `u3D`, at the frame's 24. -/
theorem u2Bk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u2Bk (FS rt σ0 m0 rFS (storeR ++ opsU 1) [(52, 120), (48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u3D
      (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120)] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rFS) (fs := (storeR ++ opsU 1)) (ns := [3]) (rk := 11) (rl := 12) hp hpre
    hS wU2Bk (by decide) (by decide) (by decide) rfl rfl rfl (by decide) u2Bk_edge u2Bk_within u2Bk_cov
    (all_of_eq u2Bk_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    u2Bk_inline u2Bk_len (col_term 3) hA fun _ _ => rfl

/-! ## `col(4, 0)` -/

theorem u3D_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u3D
      (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u3M
      (FM rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120)] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 2)) hp hmal hSr hpre wU3D rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u3D_writes rfl) (all_of_eq (movedOk2_of u3D_moved) rfl) (by decide) u3D_call (by decide)
    u3D_regs.1 u3D_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u3M_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u3M (FM rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120)] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u3B
      (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU3M (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u3M_edge u3M_within hA

theorem u3B_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u3B
      (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u3Mk
      (FM rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 2)) hp hmal hSr hpre wU3B rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u3B_writes rfl) (all_of_eq (movedOk2_of u3B_moved) rfl) (by decide) u3B_call (by decide)
    u3B_regs.1 u3B_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u3Mk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u3Mk (FM rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u3Bk
      (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU3Mk (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u3Mk_edge u3Mk_within hA

/-- **`col(4, 0)` a record**, from `u3Bk` to `u4D`, at the frame's 280. -/
theorem u3Bk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u3Bk (FS rt σ0 m0 rFS (storeR ++ opsU 2) [(52, 120), (48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u4D
      (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120)] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rFS) (fs := (storeR ++ opsU 2)) (ns := [4]) (rk := 11) (rl := 12) hp hpre
    hS wU3Bk (by decide) (by decide) (by decide) rfl rfl rfl (by decide) u3Bk_edge u3Bk_within u3Bk_cov
    (all_of_eq u3Bk_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    u3Bk_inline u3Bk_len (col_term 4) hA fun _ _ => rfl

/-! ## `col(5, 0)` -/

theorem u4D_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u4D
      (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u4M
      (FM rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120)] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 3)) hp hmal hSr hpre wU4D rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u4D_writes rfl) (all_of_eq (movedOk2_of u4D_moved) rfl) (by decide) u4D_call (by decide)
    u4D_regs.1 u4D_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u4M_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u4M (FM rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120)] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u4B
      (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU4M (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u4M_edge u4M_within hA

theorem u4B_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u4B
      (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u4Mk
      (FM rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 3)) hp hmal hSr hpre wU4B rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u4B_writes rfl) (all_of_eq (movedOk2_of u4B_moved) rfl) (by decide) u4B_call (by decide)
    u4B_regs.1 u4B_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u4Mk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u4Mk (FM rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u4Bk
      (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU4Mk (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u4Mk_edge u4Mk_within hA

/-- **`col(5, 0)` a record**, from `u4Bk` to `u5D`, at the frame's 200. -/
theorem u4Bk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u4Bk (FS rt σ0 m0 rFS (storeR ++ opsU 3) [(52, 120), (48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u5D
      (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120)] fun _ => True) g' st') st :=
  f_rec (n := 1) (bl0 := [(52, 120)]) (r0 := rFS) (fs := (storeR ++ opsU 3)) (ns := [5]) (rk := 11) (rl := 12) hp hpre
    hS wU4Bk (by decide) (by decide) (by decide) rfl rfl rfl (by decide) u4Bk_edge u4Bk_within u4Bk_cov
    (all_of_eq u4Bk_writes rfl) (by decide) (fun _ => rfl) (fun _ => rfl) (by decide) rfl (by decide) (by decide)
    u4Bk_inline u4Bk_len (col_term 5) hA fun _ _ => rfl

/-! ## `col(6, 0)` -/

theorem u5D_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u5D
      (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u5M
      (FM rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120)] 48 8 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 4)) hp hmal hSr hpre wU5D rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u5D_writes rfl) (all_of_eq (movedOk2_of u5D_moved) rfl) (by decide) u5D_call (by decide)
    u5D_regs.1 u5D_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u5M_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u5M (FM rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120)] 48 8 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u5B
      (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU5M (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u5M_edge u5M_within hA

theorem u5B_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 u5B
      (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 u5Mk
      (FM rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8)] 49 544 fun _ => True) g' st') st :=
  f_mal (r0 := rFS) (fs := (storeR ++ opsU 4)) hp hmal hSr hpre wU5B rfl (by decide) (by decide) rfl rfl rfl (by decide)
    id (by decide) (all_of_eq u5B_writes rfl) (all_of_eq (movedOk2_of u5B_moved) rfl) (by decide) u5B_call (by decide)
    u5B_regs.1 u5B_regs.2 (by decide) (by decide) (by decide) hA keepG (fun _ => rfl) (fun _ => rfl) fun _ => trivial

theorem u5Mk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u5Mk (FM rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8)] 49 544 fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 u5Bk
      (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8), (49, 544)] fun _ => True) g' st') st :=
  f_blk hp hpre hS wU5Mk (by simp [stopEntries]) (by decide) (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
    (by decide) (by decide) u5Mk_edge u5Mk_within hA

/-! ## The operands' vector and `bytecode` -/

/-- **The operands a record**, from `u5Bk` to `fV`: `col(6, 0)` in the buffer at 96, the four forms copied into it,
the header at the frame's 280 (`GFacts.opsVec`); the edge drops regions 10 to 12. -/
theorem u5Bk_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 u5Bk (FS rt σ0 m0 rFS (storeR ++ opsU 4) [(52, 120), (48, 8), (49, 544)] fun _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 fV (GFacts rt σ0 m0 7 rUV []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsU) (jt := jt) wU5Bk ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 u5Bk = true := by decide
  have hb0 := frame_region (d := st.data) hA hA0
  have h10 : (u5Bk.regions g)[10]? = some (g 52, 24 * (4 + 1)) := rfl
  have h11 : (u5Bk.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (u5Bk.regions g)[12]? = some (g 49, 544) := rfl
  have hw := List.all_eq_true.mp u5Bk_words
  obtain ⟨h48, h48a⟩ := hA.p.1.2 (g 48, 8) (by simp [blksAt])
  -- `col(6, 0)`, the buffer's fifth form
  have hform := inline_form hA hm h10 (o := 96) (by omega) h11 h12 (n := 1) (by decide) h48 h48a (ks := [.lit 6]) rfl
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) u5Bk_len
  rw [show ([Sym.lit 6].map fun s => (s.eval (u5Bk.envAt k g st.data)).toNat) = [6] from rfl, col_term] at hform
  have h104 := usize_has hA hm (hw ⟨10, 104, 8, .lit 0⟩ (by simp [formWr])) h10 (by show 104 + 8 ≤ 120; omega)
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [6], eNew 1 0 0)] [])) = [(g 49, 544), (g 48, 8 * 1)] :=
    Term.leaf_blocks _ _ (by decide) _
  have hpp : (blksAt [(52, 120), (48, 8), (49, 544)] g).Perm
      ([] ++ (g 52, 24 * ((opsU 4).length + 1)) ::
        formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [6], eNew 1 0 0)] []))) := by
    rw [hfb]
    exact List.perm_iff_count.mpr fun a => by simp [blksAt, List.count_cons]; omega
  have hF2 : GFacts rt σ0 m0 7 rUV [] g st1.data := GFacts.opsVec (r0 := rFS) (fs0 := storeR) (ops := opsU 4)
    hpre hS hA0 (hA.reP (P' := GFacts rt σ0 m0 7 { rFS with fs := storeR ++ opsU 4 }
      (blksAt [(52, 120), (48, 8), (49, 544)] g)) hA.p.1) hm u5Bk_within (fun h => cutG_lim hA (by decide) h)
    (all_of_eq u5Bk_writes rfl) (by decide) h10 (padK := []) (fl := col 6 0)
    (tl := some (Node.mk (g 49) [(⟨1, g 48⟩, [6], eNew 1 0 0)] []))
    hpp
    (fun _ h => nomatch h) (by rw [off]; exact hform) (by rw [off]; exact h104) u5Bk_copies u5Bk_known (by decide)
    (oV := 280) (by omega) (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_right _ hw')) (by decide)
    (by decide)
  exact g_drop (B := fV) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p.1
    (cutG_born (by simp) fun x hx => List.mem_append_left _ hx) hm hpc u5Bk_edge u5Bk_cov hF2

/-- **`bytecode(pc, cnt_bc, OP_DEREF, operands)`**, from `fV` to `fBC`: the `Flushes` its second row, the operands
freed (`g_bytecode`). -/
theorem fV_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 fV (GFacts rt σ0 m0 7 rUV []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 fBC (GFacts rt σ0 m0 7 rUB []) g' st')
      st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsU) (jt := jt) wUV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := fV_regs
  have hA0 : Std0 fV = true := by decide
  have hw := callOk2_within fV_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) (all_of_eq fV_writes rfl) (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 14 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 34).toNat = 14
    rw [show g 34 = 14 from hA.p.1.2.1.2 3 (by omega)]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = opDerefRs := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  exact g_bytecode (r0 := rFS) (oV := 280) hbc hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) fV_call (by decide) hr1
    hr2 hr6 hrsi hrdx hrcx (by simp [col, FormRs.term]) (by simp) (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
