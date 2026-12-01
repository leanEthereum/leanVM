/-
  LeanVM.Guest.Compiled.Cpl.Tables

  The back end's tables of the guest are its placement's: frame sizes, path maxima, the counted
  arms and the decoder's place codes, from the per-function test passing for every entry.
-/

module

public import LeanVM.Guest.Compiled.Cpl.Eval.All
public import LeanVM.Guest.Compiled.Cpl.Placed
public import LeanVM.Compiler.Sound.Pool
public import LeanVM.Guest.Compiled.Places
public import LeanVM.Compiler.Complete.ProgPlace
public import LeanVM.Guest.PlaceCode
public meta import LeanVM.Compiler.KernelLit

/-!
# The back end's tables, from the per-function test

`CplEval.cplOkAll` decides the per-function test (`cplOkWith`) for every entry; what it compares
with the back end's generated tables (`Deployed.Data`, `Deployed.Places`) becomes, for the guest's
world `W0`:

* `fsB_eq`: the layout's frame size of each function is `Deployed.Data`'s (`main`'s with the jump
  tables' slots);
* `pmax_eq`, `arms_eq`: the counts of each placed function are `Deployed.Data.pmax`, and the arms
  of function `Deployed.Data.armFn` counted apart are `Deployed.Data.arms`;
* `places_val`: reading a value through its place code (`placeWith`) is the valuation by the back
  end's places (`valP`, `gLocs`), for every value of the row; `core_vals`: every value a core
  function names is in its row.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Parameters LeanVM.Semantics LeanVM.Core GuestPiece

/-- The guest's jump tables have `Deployed.Data.jtSlots` slots. -/
kernel_rfl slotsG_size_deployed : slotsG.size = Deployed.Data.jtSlots

@[expose] public section

/-- The back end's input has an entry per core function. -/
theorem traced_length : guestTraced.length = coreProgram.length := _root_.LeanVM.Guest.guestTraced_length

/-- **What the per-function test says of entry `i`**, placed. -/
theorem factsG {i : ℕ} (hi : i < coreProgram.length) : CplFacts i (placedG i) := by
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  obtain ⟨hat, -, -⟩ := guest_placed hi'
  exact cplOkWith_spec (cplOkWith_of hat (CplEval.cplOkAll i (coreProgram_length ▸ hi)))

theorem coreProgram_getElem {i : ℕ} (hi : i < coreProgram.length) :
    coreProgram[i] = coreOf (i + 1) := by
  rw [coreOf_eq (j := i + 1) (by omega) (by have := coreProgram_length_succ; omega)]
  simp only [Nat.add_sub_cancel]

theorem traced_core {i : ℕ} (hi : i < coreProgram.length) :
    (guestTraced.getD i default).core = coreProgram[i] := by
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  rw [List.getD_eq_getElem _ _ hi', guestTraced_getElem hi', coreProgram_getElem hi]

theorem id_main_iff {i : ℕ} (hi : i < coreProgram.length) : coreProgram[i].id = 1 ↔ i = 0 := by
  rw [coreProgram_getElem_id hi]
  omega

/-- **The layout's frame sizes are the back end's table's**: `main`'s frame and the jump tables'
slots, another function's frame, at least `2`. -/
theorem fsB_eq {i : ℕ} (hi : i < coreProgram.length) :
    W0.fsB (i + 1) =
      if i = 0 then Deployed.Data.mainCells + Deployed.Data.jtSlots
      else max 2 (Deployed.Data.frameSizes.getD (i + 1) 0) := by
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  obtain ⟨-, hpa, -⟩ := guest_placed hi'
  have hframe := (factsG hi).sfacts.frame
  have hid : (guestTraced.getD i default).core.id = i + 1 := by
    rw [traced_core hi, coreProgram_getElem_id hi]
  by_cases h0 : i = 0
  · subst h0
    show W0.fsB 1 = _
    rw [(Complete.fsB_main W0_compiled hpa hid).2, hframe, show W0.slots = slotsG from rfl,
      slotsG_size_deployed]
    rfl
  · conv_lhs => rw [← hid]
    rw [Complete.fsB_fn W0_compiled (tf_mem hi') hpa (by omega), hframe]
    simp only [fsWant, h0, ↓reduceIte]

/-- **Each placed function's path maxima are the back end's table's** (`Deployed.Data.pmax`). -/
theorem pmax_eq : ∀ i < coreProgram.length,
    Complete.ofCnt (Complete.pmaxP (keyedOf i) (placedG i)) = Deployed.Data.pmax.getD (i + 1) [] :=
  fun _ hi => (factsG hi).pmax

/-- The entry of function `Deployed.Data.armFn`, whose `match`es count their arms apart. -/
abbrev armIdx : ℕ := Deployed.Data.armFn - 1

theorem led_getD {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), listElementOrDefault l n d = l.getD n d
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: as, n + 1, d => led_getD as n d

/-- **The arms counted apart are the back end's table's** (`Deployed.Data.arms`). -/
theorem arms_eq :
    Complete.armsP true (guestTraced.getD armIdx default) (placedG armIdx) =
      Deployed.Data.arms.getD Deployed.Data.armFn [] := by
  have h := (factsG (i := armIdx) (by rw [coreProgram_length]; decide)).arms
  have hk : keyedOf armIdx = true := by decide
  have ha : armsOf armIdx = Deployed.Data.arms.getD Deployed.Data.armFn [] := by
    rw [armsOf, led_getD, show armIdx + 1 = Deployed.Data.armFn by decide]
  rw [hk, ha] at h
  exact h

/-! ## The places -/

theorem gLocs_eq {i : ℕ} (hi : i < coreProgram.length) : gLocs (i + 1) = (placedG i).locs := by
  have hi' : i < guestTraced.length := lt_of_lt_of_eq hi traced_length.symm
  obtain ⟨-, hpa, -⟩ := guest_placed hi'
  obtain ⟨pf, hfo, hpa'⟩ := Complete.fnOf_of_mem W0_compiled (tf_mem hi')
  obtain ⟨hn, hnd⟩ := Complete.placed_names W0_compiled
  have hnd' : (W0.placed.map (·.fn.id)).Nodup := by rw [hn]; exact hnd
  have he : pf = placedG i := List.inj_on_of_nodup_map hnd' hpa'.1 hpa.1 (hpa'.2.trans hpa.2.symm)
  have hid : (guestTraced.getD i default).core.id = i + 1 := by
    rw [traced_core hi, coreProgram_getElem_id hi]
  rw [← hid, gLocs, ← locs_of_p (W := W0) (W' := gWorld) (W0_p.trans gWorld_p.symm),
    (Complete.fnOf_spec hfo).2.2.2, he]

theorem shift_code {n e : ℕ} (hn : n < 2048) (he : e < 16) :
    ¬(32768 + 2048 * e + n = 0) ∧ ¬(32768 + 2048 * e + n < 32768) ∧
      (32768 + 2048 * e + n) % 2048 = n ∧ (32768 + 2048 * e + n) / 2048 - 16 = e :=
  ⟨by omega, by omega, by omega, by omega⟩

theorem placeWith_code {κ : ℕ} (L : MemoryImage κ) (fp : K) {l : Loc} {c : ℕ}
    (h : codeOf (some l) = some c) : placeWith L.read fp c = locVal L fp l := by
  cases l with
  | cell n =>
    rw [codeOf] at h
    split at h
    · next hn =>
      obtain rfl := Option.some.inj h
      have h0 : ¬((n : ℕ) = 0) := Nat.pos_iff_ne_zero.mp hn.1
      rw [placeWith, ite_eq_right h0, ite_eq_left hn.2]
      rfl
    · cases h
  | shifted n e =>
    rw [codeOf] at h
    split at h
    · next hn =>
      obtain rfl := Option.some.inj h
      obtain ⟨h0, hlt, h1, h2⟩ := shift_code (n := n) (e := e) hn.1 hn.2
      rw [placeWith, show (2 : ℕ) ^ 15 = 32768 from rfl, show (2 : ℕ) ^ 11 = 2048 from rfl,
        ite_eq_right h0, ite_eq_right hlt, h1, h2]
      rfl
    · cases h

/-- The place codes of function `j`. -/
noncomputable def rowOf (j : ℕ) : List ℕ := Deployed.Places.rows.getD j []

theorem core_places {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    PlacesAre (coreOf j) (gLocs j) (rowOf j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < coreProgram.length := by have := coreProgram_length_succ; omega
  have hp := (factsG hi).places
  rw [traced_core hi, coreProgram_getElem hi] at hp
  rw [gLocs_eq hi]
  exact hp

/-- **Reading a row's code is the valuation by places**, on a function whose places are the row's
codes (`PlacesAre`), for every value index below the row. -/
theorem placeWith_row {κ : ℕ} (L : MemoryImage κ) (fp : K) {f : Fn} {locs : VMap Loc} {row : List ℕ}
    (hp : PlacesAre f locs row) {k : ℕ} (hk : k < row.length) :
    placeWith L.read fp (row.getD k 0) = valP L fp locs ⟨[], 0, k⟩ := by
  have hc := hp.codes k hk
  rw [List.getD_eq_getElem _ _ hk]
  unfold valP
  cases hl : locs[(⟨[], 0, k⟩ : V)]? with
  | none =>
    rw [hl] at hc
    simp only [codeOf, Option.some.injEq] at hc
    rw [← hc]
    rfl
  | some l =>
    rw [hl] at hc
    exact placeWith_code L fp hc

/-- **The place codes are the back end's places**: the word code `k` of function `j`'s row names
in the frame at `fp` is the valuation by `gLocs j` of value `⟨[], 0, k⟩`, for every `k` below the
row (every value the core function names is such a value, `core_vals`). -/
theorem places_val {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) {κ : ℕ} (L : MemoryImage κ) (fp : K) {k : ℕ}
    (hk : k < (rowOf j).length) :
    placeWith L.read fp ((rowOf j).getD k 0) = valP L fp (gLocs j) ⟨[], 0, k⟩ :=
  placeWith_row L fp (core_places h1 h2) hk

/-- **A value with a place is numbered**: `⟨[], 0, k⟩`. -/
theorem places_keys {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) {v : V} {l : Loc}
    (h : (gLocs j)[v]? = some l) : v = ⟨[], 0, v.idx⟩ :=
  (core_places h1 h2).keys v l h

/-- **Every value a core function names has a place code**: it is `⟨[], 0, k⟩`, `k` below its
row. -/
theorem core_vals {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    ∀ v ∈ (coreOf j).params ++ Stmt.valsList (coreOf j).body, v = ⟨[], 0, v.idx⟩ ∧ v.idx < (rowOf j).length :=
  (core_places h1 h2).core

end
end LeanVM.Guest.Compiled.Cpl
