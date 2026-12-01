module

public import X86.Pilot.NC10Stage2Kit

/-!
# `New_call_10`'s stage: a turn of a column's rows loop (`w440`)

Row `i`'s word of column `q` copied from `staged` to the column; then the next row, the next column, the next stage
or the task's tail.
-/

namespace X86.Pilot.NC10Stage2Col

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_f142c997 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageWalks X86.Pilot.NC10StageCols
open X86.Pilot.NC10Stage2Kit

@[expose] public section

theorem ofN (b : BitVec 64) (n : Nat) (h : b.toNat + n < 2 ^ 64) :
    b + BitVec.ofNat 64 n = BitVec.ofNat 64 (b.toNat + n) :=
  BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

theorem addP (p : BitVec 64) {a b c : Nat} (h : a + b = c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 b) (p + BitVec.ofNat 64 a) = p + BitVec.ofNat 64 c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, h]

/-- The chunk's length bound `w440` checks. -/
def c15 : Sym := .ite (.not (.cmp .ult .W64 (.reg .r11) (.reg .r9))) (.reg .r9) (.reg .r11)

/-- The task's rows to the stage's end from its first rows and every column's stage rows. -/
theorem done_of_cols {cv : Cv} {m : MachineData} {t j : Nat} {d : DataMem} (hcur : DoneR cv m t (64 * j) d)
    (hcols : ColsW cv m t j (nch m t) d) : DoneR cv m t (64 * j + sl m t j) d := fun k hk i hi hl => by
  rcases Nat.lt_or_ge i (64 * j) with h | h
  · exact hcur k hk i h hl
  · have e := hcols k hk (i - 64 * j) (by omega)
    rwa [show 64 * j + (i - 64 * j) = i by omega, show 4096 * t + 64 * j + (i - 64 * j) = 4096 * t + i by omega]
      at e

theorem done_mono {cv : Cv} {m : MachineData} {t r r' : Nat} {d : DataMem} (h : DoneR cv m t r d)
    (hr : ∀ i, i < r' → i < lenOf m t → i < r) : DoneR cv m t r' d := fun k hk i hi hl => h k hk i (hr i hi hl) hl

theorem cols_succ {cv : Cv} {m : MachineData} {t j q : Nat} {d : DataMem} (h : ColsW cv m t j q d)
    (hi : ColI cv m t j q (sl m t j) d) : ColsW cv m t j (q + 1) d := fun k hk i' hi' => by
  rcases Nat.lt_or_ge k q with h' | h'
  · exact h k h' i' hi'
  · rw [show k = q by omega]
    exact hi i' hi'

variable [AllocModel] [XHostV]

/-- The column rows loop's environment: the frame, `staged`'s word, the column's word. -/
abbrev E440 (d m : MachineData) (t q j i : Nat) (p : BitVec 64) : Env :=
  Env.ofMachine d [(G m, 392), (sA m p i q, 8), (cA m t q j i, 8)] (fun _ => 0) 0

end

end X86.Pilot.NC10Stage2Col
