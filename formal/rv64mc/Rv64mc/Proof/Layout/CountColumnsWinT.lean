/-
  Rv64mc.Proof.Layout.CountColumnsWinT

  A second total contract of `Table::count_columns` (function 177), beside `TableT.countColumnsSpecT`: besides
  `CountColumnsPost` (the slice's words wherever the static data hold), the returned slice's words lie in windows,
  8-byte aligned (`SliceIn`), so that a caller may load them (`build_layout`, 45, at its label 272). It takes, besides
  the partial proof's `CountColumnsData`, the environment fact that the slices' words are in the static data
  (`CountColumnsIn`), from which `Windows.data_ok` places them. The proof is `TableT.countColumns_total`'s.

  ## Main definitions

  * `CountColumnsIn`, `SliceIn`, `SpecT`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Layout.TableT

namespace Rv64mc.Proof.Layout.CountColumnsWinT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Layout.Table Rv64mc.Proof.Layout.Table
open Rv64mc.Proof.Runtime (Aborts)

/-- **The `COUNT_COLUMNS` slices in the static data**: for each table `k < 6`, every word of its slice (its pointer
    the word at `d + 16 k` wherever the static data hold) a word of the static data. -/
def CountColumnsIn (env : Env) (d : DataRef) : Prop :=
  ∀ k, k < 6 → ∀ m, env.Static m → ∀ j, j < (Model.countColumnsRust.getD k []).length →
    ∃ w, (m.getMem (d.hi + d.lo + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 (8 * j), w) ∈ env.data

/-- **The returned slice readable**: each of its `a1` words in a window, 8-byte aligned. -/
def SliceIn (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  ∀ j, j < (r' .x11).toNat → inWindow (r' .x10 + BitVec.ofNat 64 (8 * j)) 8 = true ∧
    (r' .x10 + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0

/-- **The second total contract of `Table::count_columns`**: `CountColumnsPost` and `SliceIn`. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True) (fun regs m r' m' => CountColumnsPost env regs m r' m' ∧ SliceIn regs m r' m')
    (Stop := AbortStop)

set_option rv_sym.heap true in
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Layout.Table.CountColumns.Link)
    (hp : p[i]? = some (Gen.Verifier.Layout.Table.CountColumns.tmpl L))
    (hin : DataRef.InData env [(L.d_c96_da3654e1, Gen.Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words L)])
    (hdata : CountColumnsData env L.d_c96_da3654e1) (hcc : CountColumnsIn env L.d_c96_da3654e1)
    {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hL : L.WF p) :
    SpecT env p i need := by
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
    have d0 := hpre_7.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat) (by rw [hlen]; omega))
    have d1 := hpre_7.data_ok _ (hin _ (List.mem_singleton_self _) (2 * (regs .x10).toNat + 1)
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
    exact hpre_7.data_ok _ hw

end Rv64mc.Proof.Layout.CountColumnsWinT

/-- info: 'Rv64mc.Proof.Layout.CountColumnsWinT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CountColumnsWinT.total
