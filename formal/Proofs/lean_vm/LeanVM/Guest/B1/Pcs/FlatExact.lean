/-
  LeanVM.Guest.B1.Pcs.FlatExact

  A flat body that inlines `grind_check` once: its events are exact at the grind's honest values,
  and the grind's loads lie in the exponent table.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRoundsAtGrind
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Bits.GrindWin
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.Value.Bits

/-!
# Flat bodies with one inlined grind

`pcs_level` and `pcs_final` are flat bodies that inline `grind_check` on the query nonce's
permutation. Their window hints are the grind's, so their events are exact where the grind's own
values are the honest ones and every other computed hint is pinned.

* `noWinS`, `noWin_of_flEvs`: a run of atoms, calls and dispatches without a window hint has none
  on its path.
* **`flat_exact_gc`**: the events of a flat body `A ++ gcInlineT b o w tabs ++ B` whose computed
  hints but the window hints are pinned, where it holds at a valuation with the grind's honest
  values, are exact.
* `gcLoadOk`, **`gc_loadAt`**: a load of the inlined grind reads the exponent table.
* `dispOk_pow`, `dispS`, `dispOk_of_dispS`: a dispatch on `g^j` with `j` one of its arms is in
  range; a run whose dispatches are so.
* `readsAt_left`, `regionL_in`, `list_six`: a run's first words, an address inside an entry, a
  list of six.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_limb ptr_mul_gen_limb)

@[expose] public section

/-- A statement that is an atom other than a window hint, a call or a dispatch. -/
def noWinS : Stmt → Bool
  | .atom a => a.noWin
  | .call .. => true
  | .dispatch .. => true
  | _ => false

/-- **A run of statements without a window hint has none on its path.** -/
theorem noWin_of_flEvs {σ : Val} {l : List Stmt} (h : l.all noWinS = true) {a : Atom}
    (ha : Ev.atom a ∈ l.flatMap (flEvs σ)) : a.noWin = true := by
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp ha
  have hn := List.all_eq_true.mp h s hs
  cases s with
  | atom b =>
    have hb : Ev.atom a ∈ [Ev.atom b] := hm
    rw [List.mem_singleton, Ev.atom.injEq] at hb
    rw [hb]
    exact hn
  | call f args rets =>
    have hb : Ev.atom a ∈ [Ev.call f args rets] := hm
    simp at hb
  | dispatch x fs args rets =>
    have hb : Ev.atom a ∈ [Ev.call (fs.getD (logG (σ x)) 0) args rets] := hm
    simp at hb
  | _ => simp [noWinS] at hn

/-- **The events of a flat body that inlines `grind_check` once are exact**, where the body holds
at a valuation with the grind's honest values on its own: every other computed hint is pinned, and
no statement before or after the grind is a window hint. -/
theorem flat_exact_gc {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {pre A B : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Core.Stmt.flat = true)
    (hpin : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] fn.body = true)
    {b o : ℕ} (hbd : b ∈ grindBitsDeployed) {w tabs : V}
    (hsplit : pre = A ++ (gcInlineT b o w tabs ++ B)) (hA : A.all noWinS = true)
    (hB : B.all noWinS = true) {C : CallRel} {rd rd0 : Reader} {σ : Val}
    (hdo : ∀ s ∈ pre, DispOk σ s) {kret : List E → Prop}
    (hh : Stmt.HoldsList C rd σ fn.body False kret)
    (hv : ∀ k, 2 ≤ k → k < gcLen b → σ (.n (o + k - 2)) = gcVals rd0 b (σ w) (σ tabs) k) :
    ∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ := by
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  refine exact_of_pins_except (p2 := isWin) hpin hw (fun e he ↦ (hsat.1 e he).1) fun a ha hwa ↦ ?_
  have hwa' : a.noWin = false := by simpa [isWin] using hwa
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.mem_append, List.mem_append] at ha
  rcases ha with ha | ha | ha
  · exact absurd (noWin_of_flEvs hA ha) (by rw [hwa']; decide)
  · obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨a', rfl, hex⟩ := gcInline_exact_of_vals (rd0 := rd0) hbd hv s hs
    have hb' : Ev.atom a ∈ [Ev.atom a'] := hm
    rw [List.mem_singleton, Ev.atom.injEq] at hb'
    rw [hb']
    exact hex rd
  · exact absurd (noWin_of_flEvs hB ha) (by rw [hwa']; decide)

/-- A load of `grind_check` inlined at `b` bits from the value `o`: its top window's table read or
a window's, at offset zero. -/
def gcLoadOk (b o : ℕ) (q : V × ℕ) : Bool :=
  decide (q.2 = 0) && (decide (q.1 = .n (o + (gcW b + 7) - 2)) ||
    (List.range (gcW b)).any fun i ↦ decide (q.1 = .n (o + (gcW b + 9 * (i + 1) + 6) - 2)))

/-- **A load of the inlined grind reads the exponent table**, at a valuation with the grind's
honest values on the lane `w` and the window table of the exponent table at `sqE`. -/
theorem gc_loadAt {b : ℕ} (hb : b ∈ grindBitsDeployed) {rd : Reader} {σ : Val} {o sqE : ℕ}
    {w : E} {L : Main.Layout} (mTL : (sqE, expTabAllWords) ∈ L)
    (G : ∀ j, 2 ≤ j → j < gcLen b →
      σ (.n (o + j - 2)) = gcVals rd b w (ptr sqE * gen ^ winTabAt) j)
    {q : V × ℕ} (hq : gcLoadOk b o q = true) :
    ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL L i := by
  obtain ⟨hT1, hT11, hsum⟩ := gc_shape b hb
  have hwt : winTabAt + 2 ^ 11 ≤ expTabAllWords.length := by
    rw [length_expTabAllWords]
    decide
  obtain ⟨v, off⟩ := q
  simp only [gcLoadOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range] at hq
  obtain ⟨rfl, hq⟩ := hq
  have hwin : ∀ e, e < 2 ^ 11 →
      (ptr sqE * gen ^ winTabAt * gen ^ e).limb 0 * addressOfIndex 0 =
        addressOfIndex (sqE + (winTabAt + e) + 0) ∧
      RegionL L (sqE + (winTabAt + e) + 0) := fun e he ↦ by
    refine ⟨?_, regionL_within mTL le_rfl le_rfl (by omega)
      (show sqE + (winTabAt + e) + 0 < sqE + expTabAllWords.length by omega)⟩
    rw [mul_assoc, ← pow_add]
    exact ptr_mul_gen_limb _ _ 0
  rcases hq with rfl | ⟨i, hi, rfl⟩
  · have hv := G (gcW b + 7) (by omega) (by unfold gcLen; omega)
    rw [gv_top_ptr] at hv
    obtain ⟨e1, e2⟩ := hwin (gcV b w 0)
      (lt_of_lt_of_le (gcV_zero_lt hsum _) (Nat.pow_le_pow_right (by norm_num) hT11))
    exact ⟨_, by
      show (σ (.n (o + (gcW b + 7) - 2))).limb 0 * addressOfIndex 0 = _
      rw [hv]
      exact e1, e2⟩
  · have hv := G (gcW b + 9 * (i + 1) + 6) (by omega) (by unfold gcLen; omega)
    rw [gv_iter (by omega) (by omega) (by omega)] at hv
    obtain ⟨e1, e2⟩ := hwin (gcV b w (i + 1) % 2 ^ 11) (Nat.mod_lt _ (by norm_num))
    exact ⟨_, by
      show (σ (.n (o + (gcW b + 9 * (i + 1) + 6) - 2))).limb 0 * addressOfIndex 0 = _
      rw [hv]
      exact e1, e2⟩

/-- **A dispatch on `g^j`, `j` one of its arms, is in range.** -/
theorem dispOk_pow {σ : Val} {x : V} {fs : List FnId} {args rets : List V} {j : ℕ}
    (hx : σ x = gen ^ j) (hj : j < fs.length) (h64 : j < 2 ^ 64 - 1) :
    DispOk σ (.dispatch x fs args rets) :=
  ⟨j, hj, h64, by rw [hx, gen_pow_eq_ofK]⟩

/-- A dispatch's selector and arms. -/
def dispS : Stmt → Option (V × List FnId)
  | .dispatch x fs _ _ => some (x, fs)
  | _ => none

/-- **A run's dispatches are in range** when each one's selector is `g^j`, `j` one of its arms. -/
theorem dispOk_of_dispS {σ : Val} {l : List Stmt}
    (h : ∀ q ∈ l.filterMap dispS, ∃ j < q.2.length, j < 2 ^ 64 - 1 ∧ σ q.1 = gen ^ j) :
    ∀ t ∈ l, DispOk σ t := by
  intro t ht
  cases t with
  | dispatch y fs a r =>
    obtain ⟨j, hj, h64, hx⟩ := h (y, fs) (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)
    exact ⟨j, hj, h64, by rw [hx, gen_pow_eq_ofK]⟩
  | _ => trivial

/-- A memory that holds a run holds its first words. -/
theorem readsAt_left {rd : Reader} {p : E} {xs ys : List E} (h : ReadsAt rd p (xs ++ ys)) :
    ReadsAt rd p xs := fun k hk ↦ by
  have := h k (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hk] at this

/-- An address inside a run within an entry of a layout is in the layout's region. -/
theorem regionL_in {L : Main.Layout} {a : ℕ} {xs : List E} (hm : (a, xs) ∈ L) {b len j : ℕ}
    (h1 : b ≤ j) (h2 : j < b + len) (ha : a ≤ b) (hb : b + len ≤ a + xs.length) : RegionL L j :=
  ⟨_, hm, by dsimp only; omega, by dsimp only; omega⟩

/-- Six words of a list of length six. -/
theorem list_six {α : Type} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, l⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp only [List.length_cons, List.length_nil] at h; omega)
  exact ⟨a, b, c, d, e, f, rfl⟩

end
end LeanVM.Guest.B1.Pcs
