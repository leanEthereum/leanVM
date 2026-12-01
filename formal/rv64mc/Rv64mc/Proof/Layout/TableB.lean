/-
  Rv64mc.Proof.Layout.TableB

  `Table::n_constraints` and `Table::count_columns` (49, 177) never abort on a table's opcode below six: the total
  contracts `TableT.nConstraintsSpecT`, `TableT.countColumnsSpecT` and `CountColumnsWinT.SpecT` with no stopping set,
  under `(regs .x10).toNat < 6`. The opcode indexes a six-entry table, so `panic_bounds_check` is not reached. The
  proofs are the total ones, the bounds check's failure refuted by the precondition. Neither allocates, and the
  precondition reads no memory, so it holds at every heap end.

  ## Main definitions

  * `OpPre`, `nConstraintsSpecB`, `countColumnsSpecB`, `countColumnsWinSpecB`

  ## Main results

  * `nConstraints_total`, `countColumns_total`, `countColumnsWin_total`
-/

import Rv64mc.Proof.Layout.CountColumnsWinT

namespace Rv64mc.Proof.Layout.TableB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout.Table Rv64mc.Proof.Layout.Table
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Layout.CountColumnsWinT (CountColumnsIn SliceIn)

/-- The table's opcode (`a0`) below six. -/
def OpPre (regs : Reg → Word) (_m : MachineState) : Prop := (regs .x10).toNat < 6

/-- **`Table::n_constraints` with no abort** on an opcode below six. -/
def nConstraintsSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need OpPre NConstraintsPost

/-- **`Table::count_columns` with no abort** on an opcode below six. -/
def countColumnsSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need OpPre (CountColumnsPost env)

/-- **`Table::count_columns` with no abort**, the returned slice readable (`CountColumnsWinT.SpecT`'s post). -/
def countColumnsWinSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need OpPre (fun regs m r' m' => CountColumnsPost env regs m r' m' ∧ SliceIn regs m r' m')

set_option rv_sym.heap true in
theorem nConstraints_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Layout.Table.NConstraints.Link)
    (hp : p[i]? = some (Gen.Verifier.Layout.Table.NConstraints.tmpl L))
    (hdata : DataRef.InData env [(L.d_c48_401b839e, Gen.Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hL : L.WF p) :
    nConstraintsSpecB env p i need := by
  have hw := hdata.words (List.mem_singleton_self _)
  have hl : Gen.Verifier.Layout.Table.NConstraints.d_c48_401b839e_words.length = 6 := rfl
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    obtain ⟨e, hk⟩ := shl_small hc 3
    rw [e, show 2 ^ 3 * (regs .x10).toNat = 8 * (regs .x10).toNat from rfl]
    have hd := hpre_8.data_ok _ (hdata _ (List.mem_singleton_self _) (regs .x10).toNat (by rw [hl]; omega))
  · exact hd.1
  · exact hd.2
  · rw [hw.get hpre_4 _ (by rw [hl]; omega)]
    simp only [Model.nConstraintsRust, Gen.Verifier.Layout.Table.NConstraints.d_c48_401b839e_words]
    rcases (by omega : (regs .x10).toNat = 0 ∨ (regs .x10).toNat = 1 ∨ (regs .x10).toNat = 2 ∨
      (regs .x10).toNat = 3 ∨ (regs .x10).toNat = 4 ∨ (regs .x10).toNat = 5) with h | h | h | h | h | h <;>
      simp [h]

set_option rv_sym.heap true in
theorem countColumns_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Layout.Table.CountColumns.Link)
    (hp : p[i]? = some (Gen.Verifier.Layout.Table.CountColumns.tmpl L))
    (hin : DataRef.InData env [(L.d_c96_da3654e1, Gen.Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words L)])
    (hdata : CountColumnsData env L.d_c96_da3654e1)
    {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hL : L.WF p) :
    countColumnsSpecB env p i need := by
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    obtain ⟨e, hk⟩ := shl_small hc 4
    have e8 : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) + 8#64 =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (8 * (2 * (regs .x10).toNat + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have e0 : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (8 * (2 * (regs .x10).toNat)) := by
      congr 2; omega
    have hlen : (Gen.Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words L).length = 12 := rfl
    have d0 := hpre_8.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat) (by rw [hlen]; omega))
    have d1 := hpre_8.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat + 1)
      (by rw [hlen]; omega))
    rw [e, show 2 ^ 4 * (regs .x10).toNat = 16 * (regs .x10).toNat from rfl]
  · rw [e0]; exact d0.1
  · rw [e0]; exact d0.2
  · rw [e8]; exact d1.1
  · rw [e8]; exact d1.2
  · obtain ⟨q, hq⟩ := hdata (regs .x10).toNat (by omega)
    intro M hM
    obtain ⟨h1, h2, -⟩ := hq m hpre_4
    obtain ⟨-, -, h3⟩ := hq M hM
    have e8' : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) + 8#64 =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [e8', h1, h2]
    exact ⟨by simp, h3⟩

set_option rv_sym.heap true in
theorem countColumnsWin_total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Layout.Table.CountColumns.Link)
    (hp : p[i]? = some (Gen.Verifier.Layout.Table.CountColumns.tmpl L))
    (hin : DataRef.InData env [(L.d_c96_da3654e1, Gen.Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words L)])
    (hdata : CountColumnsData env L.d_c96_da3654e1) (hcc : CountColumnsIn env L.d_c96_da3654e1)
    {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hL : L.WF p) :
    countColumnsWinSpecB env p i need := by
  rv_autoT hp with [hL] using [hpanic]
  all_goals
    obtain ⟨e, hk⟩ := shl_small hc 4
    have e8 : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) + 8#64 =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (8 * (2 * (regs .x10).toNat + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
    have e0 : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (8 * (2 * (regs .x10).toNat)) := by
      congr 2; omega
    have hlen : (Gen.Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words L).length = 12 := rfl
    have d0 := hpre_8.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat) (by rw [hlen]; omega))
    have d1 := hpre_8.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat + 1)
      (by rw [hlen]; omega))
    rw [e, show 2 ^ 4 * (regs .x10).toNat = 16 * (regs .x10).toNat from rfl]
  · rw [e0]; exact d0.1
  · rw [e0]; exact d0.2
  · rw [e8]; exact d1.1
  · rw [e8]; exact d1.2
  · obtain ⟨q, hq⟩ := hdata (regs .x10).toNat (by omega)
    intro M hM
    obtain ⟨h1, h2, -⟩ := hq m hpre_4
    obtain ⟨-, -, h3⟩ := hq M hM
    have e8' : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) + 8#64 =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [e8', h1, h2]
    exact ⟨by simp, h3⟩
  · obtain ⟨q, hq⟩ := hdata (regs .x10).toNat (by omega)
    obtain ⟨h1, h2, -⟩ := hq m hpre_4
    have e8' : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat) + 8#64 =
        L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (regs .x10).toNat + 8) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    rw [e8', h2]
    intro j hj
    have hl : (BitVec.ofNat 64 (Model.countColumnsRust.getD (regs .x10).toNat []).length).toNat =
        (Model.countColumnsRust.getD (regs .x10).toNat []).length := by
      rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt
      rcases (by omega : (regs .x10).toNat = 0 ∨ (regs .x10).toNat = 1 ∨ (regs .x10).toNat = 2 ∨
        (regs .x10).toNat = 3 ∨ (regs .x10).toNat = 4 ∨ (regs .x10).toNat = 5) with h | h | h | h | h | h <;>
        simp only [h, Model.countColumnsRust] <;> decide
    rw [hl] at hj
    obtain ⟨w, hw⟩ := hcc _ (by omega) m hpre_4 j hj
    exact hpre_8.data_ok _ hw

end Rv64mc.Proof.Layout.TableB

/-- info: 'Rv64mc.Proof.Layout.TableB.nConstraints_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TableB.nConstraints_total

/-- info: 'Rv64mc.Proof.Layout.TableB.countColumns_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TableB.countColumns_total

/-- info: 'Rv64mc.Proof.Layout.TableB.countColumnsWin_total' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.TableB.countColumnsWin_total
