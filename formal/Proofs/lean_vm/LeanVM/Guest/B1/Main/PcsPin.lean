/-
  LeanVM.Guest.B1.Main.PcsPin

  B1 for `main_loop6`, the loop that pins the padding of the leanPCS table's slots: its body checked by evaluation, and what a run of it establishes.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Main.Unfolds
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.main_loop6

/-!
# `main_loop6`: the padding of the leanPCS table's slots

Slot `s` of the leanPCS table, at `slot = pc_table · g^(SLOT_CELLS s)`: its third cell is read and asserted in `K`, and `0` is written to its fourth and fifth cells (`pcsPinOk`, by evaluation). So after the loop every slot below its bound holds nothing past a statement's `40` bytes (`pcsPin_sound`, `PcsPadAt`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

def pcsPinOk (fn : Fn) : Bool :=
  let A := atomsIn (loopPre fn)
  loopShapeF fn fn_idx% «main_loop6» &&
  decide (fn.params.length = 3) &&
  monoIs A (.n (val% «main_loop6» "slot")) (.n (val% «main_loop6» "pc_table")) (.n (val% «main_loop6» "xs")) slotCells &&
  isLoad A (.n (val% «main_loop6» "fifth")) (.n (val% «main_loop6» "slot")) 2 &&
  decide (Atom.assertInK (.n (val% «main_loop6» "fifth")) (.n (val% «main_loop6» "fifth")) ∈ A) &&
  A.any (isConstAt (.n (val% «main_loop6» "s3#0")) 0 0) &&
  isLoad A (.n (val% «main_loop6» "s3#0")) (.n (val% «main_loop6» "slot")) 3 &&
  A.any (isConstAt (.n (val% «main_loop6» "s4#0")) 0 0) &&
  isLoad A (.n (val% «main_loop6» "s4#0")) (.n (val% «main_loop6» "slot")) 4

theorem pcsPin_ok : pcsPinOk fn% «main_loop6» = true := by decide +kernel

theorem pcsPin_idx : coreProgram.find? fn_idx% «main_loop6» = some fn% «main_loop6» :=
  find% «main_loop6»

/-- `main_loop6`'s iteration at `x`: at `x = g^s`, slot `s` of the table holds nothing past a statement's bytes, and, while `x·g ≠ N`, the run at `x·g`. -/
theorem pcsPin_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop6» (x :: ps) []) :
    (∀ N pct s, ps = [N, pct] → x = gen ^ s → PcsPadAt rd pct s) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop6» (x * gen :: ps) []) := by
  have hok := pcsPin_ok
  simp only [pcsPinOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hshape, hlen, hsl, hl2, hk, hc3, hl3, hc4, hl4⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC pcsPin_idx hshape h
  refine ⟨fun N pct s hN hs => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (fn% «main_loop6»).params = (List.range 3).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hpct⟩ := hps
  have hslot : σ (.n (val% «main_loop6» "slot")) = pct * gen ^ (slotCells * s) := by
    rw [monoIs_sound hsl hat, hpct, hx, hs, ← pow_mul, mul_comm s slotCells]
  have l2 := load_sound hl2 hat
  have l3 := load_sound hl3 hat
  have l4 := load_sound hl4 hat
  rw [hslot, loadHolds_mul_gen_pow] at l2 l3 l4
  rw [const_sound hc3 hat, word_zero] at l3
  rw [const_sound hc4 hat, word_zero] at l4
  have hin : IsInK (σ (.n (val% «main_loop6» "fifth"))) := (hat _ hk).1
  refine ⟨?_, ?_, ?_⟩
  · rw [cellAt, l2.2, Option.getD_some]; exact hin.1
  · rw [cellAt, l3.2, Option.getD_some]
  · rw [cellAt, l4.2, Option.getD_some]

/-- **After `main_loop6` from `1` to `N = g^m`, every slot below `m` of the table at `pct` holds nothing past a statement's `40` bytes.** -/
theorem pcsPin_sound {rd : Reader} {C : CallRel} (hC : Unfolds rd C) {N pct : E} {m : ℕ}
    (hm : m < ordG) (hN : N = gen ^ m) (h : 1 + N ≠ 0 → C fn_idx% «main_loop6» [1, N, pct] []) :
    ∀ s < m, PcsPadAt rd pct s := fun s hs =>
  loop_soundC (f := fn_idx% «main_loop6») (ps := [N, pct]) (N := N)
    (B := fun x => ∀ s, x = gen ^ s → PcsPadAt rd pct s) hm hN
    (fun _ hx => ⟨fun s hs => (pcsPin_stepC hC hx).1 N pct s rfl hs, (pcsPin_stepC hC hx).2⟩) h s hs s rfl

end
end LeanVM.Guest.B1.Main
