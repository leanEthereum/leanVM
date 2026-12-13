/-
  LeanVM.Guest.B1.Tables.Kids.Families

  The leaf callees of `verify_tables` that load through their parameters: their relations load
  from any region holding the runs they read.
-/

module

public import LeanVM.Guest.B1.Tables.Kids.Direct
public import LeanVM.Guest.B1.Tables.Kids.Loop9
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Eq.MeaningP
public import LeanVM.Guest.B1.Selectors.InterfaceP
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.StmtsAppend

/-!
# Leaf callees, loading from a region

Each family's specializations pass `dloadCheck` with its per-parameter bounds (the kernel):

* `padding_weight__L{n}` (`n < 31`), `[rows, zeta]`: `zeta`'s `n` words;
* `plus_one_run__L{n}` (`n ≤ 33`), `[out, src]`: `n` words each;
* `index_mle__L{n}` (`n < 34`), `[zeta]`: `n` words;
* `block_selector__L{n}` (`n < 34`), `[sel_bits, zeta1_hi, idxc_hi]`: `n` words each;
* `eq_prefix_run__L{n}` (`n ≤ 40`), `[chain, seed, a, b1]`: the chain's `n + 1`, `a`'s and
  `b1`'s `n`;
* `sel_partial_nibble__L{w}` (`w < 4`), `[eq_out, g_out, z, z1, gs]`: the padded tables' `8w` and
  `4w`, and `w` each;
* `plain_round`, `[fs, cur, claim]`: the state's `13` cells, the cursor's `2` words.

`plain_round` writes its permutation's output run in its frame (`frameAddr`), so it is no leaf:
`plCheck g n tbl` asks of a flat body with no call that its parameters are `.n 0 ..< .n n` and that it loads
only through the table's parameters below their bounds.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory

@[expose] public section

theorem pw_dload : ∀ n < 31, dloadCheck (lName paddingWeightS n) [0, n] = true := by
  decide +kernel

theorem por_dload : ∀ n < 34, dloadCheck (plusOneRunNames.getD n 0) [n, n] = true := by
  decide +kernel

theorem im_dload : ∀ n < 34, dloadCheck (lName indexMleS n) [n] = true := by decide +kernel

theorem bs_dload : ∀ n < 34, dloadCheck (lName blockSelectorS n) [n, n, n] = true := by
  decide +kernel

theorem epr_dload : ∀ n < 41, dloadCheck (eqPrefixRunNames.getD n 0) [n + 1, 0, n, n] = true := by
  decide +kernel

/-- `sel_partial_nibble__L{w}`'s runs: the eq levels and the `g` table, padded to `8w` and `4w`, the
`w` coordinates, complements and shares. -/
def spnB (w : ℕ) : List ℕ := [8 * w, 4 * w, w, w, w]

theorem spn_dload : ∀ w < 4, dloadCheck (lName selPartialNibbleS w) (spnB w) = true := by
  decide +kernel

/-- A flat body with no call whose parameters are `.n 0 ..< .n n`, loading through the table's parameters below
their bounds. -/
noncomputable def plCheck (g : FnId) (n : ℕ) (tbl : List (ℕ × ℕ)) : Bool :=
  match coreProgram.find? g with
  | some fn => decide (fn.params = (List.range n).map V.n) &&
      (match fn.body.getLast? with
        | some (.ret _) => true
        | _ => false) &&
      fn.body.dropLast.all Stmt.flat && fn.body.dropLast.all (loadsViaB tbl) &&
      fn.body.dropLast.all noDispB && fn.body.dropLast.all noLoadIte &&
      (fn.body.dropLast.filterMap Main.Stmt.callS).isEmpty
  | none => false

section
variable {rd : Reader} {R : ℕ → Prop}

theorem padding_weight_relIn {n : ℕ} (hn : n < 31) {rows zeta : E} {rets : List E}
    (hz : PtrIn R zeta n) (h : coreProgram.Rel rd (lName paddingWeightS n) [rows, zeta] rets) :
    coreProgram.RelIn rd R (lName paddingWeightS n) [rows, zeta] rets :=
  relIn_of_dload (pw_dload n hn) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun h ↦ absurd h (by simp)
    · exact fun _ ↦ hz) h

theorem plus_one_run_relIn {n : ℕ} (hn : n ≤ 33) {out src : E} {rets : List E}
    (ho : PtrIn R out n) (hs : PtrIn R src n)
    (h : coreProgram.Rel rd (plusOneRunNames.getD n 0) [out, src] rets) :
    coreProgram.RelIn rd R (plusOneRunNames.getD n 0) [out, src] rets :=
  relIn_of_dload (por_dload n (by omega)) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ ho
    · exact fun _ ↦ hs) h

theorem index_mle_relIn {n : ℕ} (hn : n < 34) {zeta : E} {rets : List E} (hz : PtrIn R zeta n)
    (h : coreProgram.Rel rd (lName indexMleS n) [zeta] rets) :
    coreProgram.RelIn rd R (lName indexMleS n) [zeta] rets :=
  relIn_of_dload (im_dload n hn) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    exact fun _ ↦ hz) h

theorem block_selector_relIn {n : ℕ} (hn : n < 34) {sb z1 ic : E} {rets : List E}
    (hsb : PtrIn R sb n) (hz1 : PtrIn R z1 n) (hic : PtrIn R ic n)
    (h : coreProgram.Rel rd (lName blockSelectorS n) [sb, z1, ic] rets) :
    coreProgram.RelIn rd R (lName blockSelectorS n) [sb, z1, ic] rets :=
  relIn_of_dload (bs_dload n hn) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ hsb
    · exact fun _ ↦ hz1
    · exact fun _ ↦ hic) h

theorem eq_prefix_run_relIn {n : ℕ} (hn : n ≤ 40) {chain seed a b1 : E} {rets : List E}
    (hc : PtrIn R chain (n + 1)) (ha : PtrIn R a n) (hb : PtrIn R b1 n)
    (h : coreProgram.Rel rd (eqPrefixRunNames.getD n 0) [chain, seed, a, b1] rets) :
    coreProgram.RelIn rd R (eqPrefixRunNames.getD n 0) [chain, seed, a, b1] rets :=
  relIn_of_dload (epr_dload n (by omega)) (fun p hp ↦ by
    simp only [List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ hc
    · exact fun h ↦ absurd h (by simp)
    · exact fun _ ↦ ha
    · exact fun _ ↦ hb) h

theorem sel_partial_nibble_relIn {w : ℕ} (hw : w < 4) {eqo go z z1 gs : E} {rets : List E}
    (he : PtrIn R eqo (8 * w)) (hg : 0 < w → PtrIn R go (4 * w)) (hz : PtrIn R z w)
    (hz1 : PtrIn R z1 w) (hgs : PtrIn R gs w)
    (h : coreProgram.Rel rd (lName selPartialNibbleS w) [eqo, go, z, z1, gs] rets) :
    coreProgram.RelIn rd R (lName selPartialNibbleS w) [eqo, go, z, z1, gs] rets :=
  relIn_of_dload (spn_dload w hw) (fun p hp ↦ by
    simp only [spnB, List.length_cons, List.length_nil] at hp
    interval_cases p
    · exact fun _ ↦ he
    · by_cases h0 : w = 0
      · simp only [spnB, h0]; exact fun h ↦ absurd h (by simp)
      · simp only [spnB]; exact fun _ ↦ hg (by omega)
    · exact fun _ ↦ hz
    · exact fun _ ↦ hz1
    · exact fun _ ↦ hgs) h

end

end
end LeanVM.Guest.B1.Tables
