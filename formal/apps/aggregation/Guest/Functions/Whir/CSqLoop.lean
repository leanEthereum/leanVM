/-
  Guest.Functions.Whir.CSqLoop

  One iteration of `open_stacked`'s squeeze loop at its honest values.
-/

module

public import Guest.Functions.Whir.SqLoop
import Guest.ValRef
import Guest.Data.ValNames.level_positions__L_loop0
import Guest.Functions.FiatShamir.Templates
import VCVio.EvalDist.ProbabilityNotation
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The squeeze loop's iteration, honestly

`SqIterC' lv`: at `x = X`, on a memory holding the pointer `t` at the row `sqz·X`, the sponge `S`
at `t` (`PtrAt`) and, after the row's pointer, a pointer `t'` to a run of the squeeze's state (the
permutation of `S` with nothing waiting, `StateAt`), some valuation of the iteration's parameters
`X, N, sqz, queries, tabs` makes the body before its tail's `callIf` hold (every call
unconstrained), the row at `sqz·X`, the decoder called on the squeeze's challenge and the records'
pointer `queries·X^(128/d)`, and the tail on `X·g`, its guard `X·g + N`. `sqIterC'_holds`: it
holds at every level row whose power digits read `128/d`.

* `powVals`, `powRes`, `powSteps_ok`: the square-and-multiply steps at their values.
* `sqTab`: the iteration's values, segment by segment.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions Common
  Common.Parameters
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open Common.Transcript

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## Square and multiply, honestly -/

/-- The values `osPowSteps x ds acc k` writes, from `acc`'s value `a`, `x`'s value `xv`. -/
def powVals (xv : E) : List Bool → E → ℕ → ℕ → E
  | [], _, _, _ => 0
  | true :: ds, a, k, i =>
    if i = k then a * a else if i = k + 1 then a * a * xv else powVals xv ds (a * a * xv) (k + 2) i
  | false :: ds, a, k, i => if i = k then a * a else powVals xv ds (a * a) (k + 1) i

/-- The value they end at. -/
def powRes (xv : E) : List Bool → E → E
  | [], a => a
  | true :: ds, a => powRes xv ds (a * a * xv)
  | false :: ds, a => powRes xv ds (a * a)

/-- The values they take. -/
def powLen (ds : List Bool) : ℕ := ds.length + (ds.filter id).length

theorem powLen_true (ds : List Bool) : powLen (true :: ds) = powLen ds + 2 := by
  simp [powLen]
  omega

theorem powLen_false (ds : List Bool) : powLen (false :: ds) = powLen ds + 1 := by
  simp [powLen]
  omega

theorem powRes_eq (xv : E) : ∀ (ds : List Bool) (n : ℕ), powRes xv ds (xv ^ n) = xv ^ digitsVal ds n
  | [], _ => rfl
  | true :: ds, n => by
    rw [powRes, show xv ^ n * xv ^ n * xv = xv ^ (2 * n + 1) by ring, powRes_eq xv ds]; rfl
  | false :: ds, n => by
    rw [powRes, show xv ^ n * xv ^ n = xv ^ (2 * n + 0) by ring, powRes_eq xv ds]; rfl

/-- **The square-and-multiply steps hold at their values.** -/
theorem powSteps_ok (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ) (a : E) (σ : Val), acc < k → x < k →
    σ (.n acc) = a →
    (∀ i, k ≤ i → i < k + powLen ds → σ (.n i) = powVals (σ (.n x)) ds a k i) →
    AllOk C rd σ (osPowSteps x ds acc k).1 ∧
      σ (.n (osPowSteps x ds acc k).2) = powRes (σ (.n x)) ds a
  | [], _, _, _, _, _, _, ha, _ => ⟨allOk_nil, ha⟩
  | true :: ds, acc, k, a, σ, hak, hxk, ha, hv => by
    rw [powLen_true] at hv
    have e0 : σ (.n k) = a * a := by rw [hv k le_rfl (by omega)]; simp [powVals]
    have e1 : σ (.n (k + 1)) = a * a * σ (.n x) := by
      rw [hv (k + 1) (by omega) (by omega)]; simp [powVals]
    have ih := powSteps_ok x ds (k + 1) (k + 2) (a * a * σ (.n x)) σ (by omega) (by omega) e1
      fun i h1 h2 ↦ by
        rw [hv i (by omega) (by omega)]
        simp [powVals, show i ≠ k by omega, show i ≠ k + 1 by omega]
    simp only [osPowSteps, ↓reduceIte, osMul]
    refine ⟨allOk_cons.mpr ⟨?_, allOk_cons.mpr ⟨?_, ih.1⟩⟩, ih.2⟩
    · show σ (.n k) = σ (.n acc) * σ (.n acc); rw [e0, ha]
    · show σ (.n (k + 1)) = σ (.n k) * σ (.n x); rw [e1, e0]
  | false :: ds, acc, k, a, σ, hak, hxk, ha, hv => by
    rw [powLen_false] at hv
    have e0 : σ (.n k) = a * a := by rw [hv k le_rfl (by omega)]; simp [powVals]
    have ih := powSteps_ok x ds k (k + 1) (a * a) σ (by omega) (by omega) e0
      fun i h1 h2 ↦ by
        rw [hv i (by omega) (by omega)]
        simp [powVals, show i ≠ k by omega]
    simp only [osPowSteps, Bool.false_eq_true, ↓reduceIte, osMul]
    refine ⟨allOk_cons.mpr ⟨?_, ih.1⟩, ih.2⟩
    show σ (.n k) = σ (.n acc) * σ (.n acc); rw [e0, ha]

/-! ## The iteration's values -/

theorem sqLoopE_eq (lv : OsLv) : sqLoopE lv = 31 + powLen (osPowDigits (128 / lv.depth)) := rfl

theorem sqLoopE_ge (lv : OsLv) : 31 ≤ sqLoopE lv := by unfold sqLoopE; omega

/-- The squeeze's state: the permutation of `S`, nothing waiting. -/
def sqState (S : KeccakState) : KeccakState := (⟨S, []⟩ : Fs).perm

/-- The iteration's head from the row: the row `sqz·X`, its pointer `t`, the five words loaded
through it (`S`'s), the padding run, the squeeze's output run (`P`'s cells) and the pointer `t'`
to it. -/
def sqHead (X sqz t t' : E) (S P : KeccakState) : List E :=
  [sqz * X, t] ++ capOf S ++ [keccakPadValue, 0, 0, 0, 0] ++ cellsList P ++ [t']

/-- **The iteration's values**, segment by segment: the parameters, the head, the powers, the
records' pointer, the tail. -/
def sqTab (lv : OsLv) (X N sqz queries tabs t t' : E) (S P : KeccakState) (i : ℕ) : E :=
  if i < 5 then [X, N, sqz, queries, tabs].getD i 0
  else if i < 31 then (sqHead X sqz t t' S P).getD (i - 5) 0
  else if i < sqLoopE lv then powVals X (osPowDigits (128 / lv.depth)) X 31 i
  else if i = sqLoopE lv then queries * powRes X (osPowDigits (128 / lv.depth)) X
  else [gw 1, X * gw 1, X * gw 1 + N, gw 1, X * gw 1].getD (i - (sqLoopE lv + 1)) 0

/-- The iteration's valuation. -/
def sqVal (lv : OsLv) (X N sqz queries tabs t t' : E) (S P : KeccakState) : Val :=
  fun v ↦ sqTab lv X N sqz queries tabs t t' S P v.idx

/-- **One iteration of the squeeze loop, honestly** (`Place/SqAt`): on a memory holding the
pointer `t` at the row `sqz·X`, the sponge `S` at it, and after it the pointer `t'` to a run of the
squeeze's state; the decoder called on the squeeze's challenge. -/
def SqIterC' (lv : OsLv) : Prop :=
  ∀ (rd : Reader) (X N sqz queries tabs t t' : E) (S : KeccakState),
    LoadHolds rd (sqz * X) 0 t → PtrAt rd t S → LoadHolds rd (sqz * X) 1 t' →
    StateAt rd t' (sqState S) →
    ∃ σ : Val, (osParams 5).map σ = [X, N, sqz, queries, tabs] ∧
      AllOk (fun _ _ _ ↦ True) rd σ (sqLoopA lv ++ osLoopTailA (sqLoopE lv + 1)) ∧
      σ (.n (valf% «level_positions» «_loop0» "row")) = sqz * X ∧
      ([.n (valf% «level_positions» «_loop0» "nxt[0]"), .n (sqLoopE lv),
          .n (valf% «level_positions» «_loop0» "tabs")] : List V).map σ =
        [challengeOf (sqState S), queries * X ^ (128 / lv.depth), tabs] ∧
      σ (.n (sqLoopE lv + 1 + 2)) = X * gen + N ∧
      (.n (sqLoopE lv + 1 + 4) :: (List.range (5 - 1)).map fun i ↦ V.n (i + 1)).map σ =
        [X * gen, N, sqz, queries, tabs] ∧ σ (.n 6) = t ∧ σ (.n 30) = t'

theorem cellsList_getD (S : KeccakState) {k : ℕ} (hk : k < 13) :
    (cellsList S).getD k 0 = cellsOfState S false ⟨k, hk⟩ := by
  interval_cases k <;> rfl

theorem capOf_getD (S : KeccakState) {j : ℕ} (hj : j < 5) :
    (capOf S).getD j 0 = cellsOfState S false ⟨8 + j, by omega⟩ := by
  interval_cases j <;> rfl

/-- **The squeeze loop's iteration holds at its values**, at a row whose power digits read
`128/d`. -/
theorem sqIterC'_holds (lv : OsLv) (hpw : digitsVal (osPowDigits (128 / lv.depth)) 1 = 128 / lv.depth) :
    SqIterC' lv := by
  intro rd X N sqz queries tabs t t' S hrow hS hnext ht'
  obtain ⟨P, hP⟩ : ∃ P, P = sqState S := ⟨_, rfl⟩
  rw [← hP] at ht'
  have hPe : (⟨S, []⟩ : Fs).perm = P := hP.symm
  set σ := sqVal lv X N sqz queries tabs t t' S P with hσ
  have hK := sqLoopE_ge lv
  have hK1 := sqLoopE_eq lv
  -- reading the segments
  have vp : ∀ i < 5, σ (.n i) = [X, N, sqz, queries, tabs].getD i 0 := fun i hi ↦ by
    simp [σ, sqVal, sqTab, hi]
  have h0 : σ (.n 0) = X := by simpa using vp 0 (by omega)
  have h1 : σ (.n 1) = N := by simpa using vp 1 (by omega)
  have h2 : σ (.n 2) = sqz := by simpa using vp 2 (by omega)
  have h3 : σ (.n 3) = queries := by simpa using vp 3 (by omega)
  have h4 : σ (.n 4) = tabs := by simpa using vp 4 (by omega)
  have vh : ∀ i, 5 ≤ i → i < 31 → σ (.n i) = (sqHead X sqz t t' S P).getD (i - 5) 0 :=
    fun i h1 h2 ↦ by simp [σ, sqVal, sqTab, show ¬ i < 5 by omega, h2]
  have vw : ∀ i, 31 ≤ i → i < sqLoopE lv → σ (.n i) = powVals X (osPowDigits (128 / lv.depth)) X 31 i :=
    fun i h1 h2 ↦ by
      simp [σ, sqVal, sqTab, show ¬ i < 5 by omega, show ¬ i < 31 by omega, h2]
  have vm : σ (.n (sqLoopE lv)) = queries * powRes X (osPowDigits (128 / lv.depth)) X := by
    simp [σ, sqVal, sqTab, show ¬ sqLoopE lv < 5 by omega, show ¬ sqLoopE lv < 31 by omega]
  have vt : ∀ j, σ (.n (sqLoopE lv + 1 + j)) = [gw 1, X * gw 1, X * gw 1 + N, gw 1, X * gw 1].getD j 0 :=
    fun j ↦ by
      simp [σ, sqVal, sqTab, show ¬ sqLoopE lv + 1 + j < 5 by omega,
        show ¬ sqLoopE lv + 1 + j < 31 by omega, show ¬ sqLoopE lv + 1 + j < sqLoopE lv by omega,
        show sqLoopE lv + 1 + j ≠ sqLoopE lv by omega]
  have t0 : σ (.n (sqLoopE lv + 1)) = gw 1 := by simpa using vt 0
  have t1 : σ (.n (sqLoopE lv + 1 + 1)) = X * gw 1 := by simpa using vt 1
  have t2 : σ (.n (sqLoopE lv + 1 + 2)) = X * gw 1 + N := by simpa using vt 2
  have t3 : σ (.n (sqLoopE lv + 1 + 3)) = gw 1 := by simpa using vt 3
  have t4 : σ (.n (sqLoopE lv + 1 + 4)) = X * gw 1 := by simpa using vt 4
  have h5 : σ (.n 5) = sqz * X := by rw [vh 5 (by omega) (by omega)]; rfl
  have h6 : σ (.n 6) = t := by rw [vh 6 (by omega) (by omega)]; rfl
  have h30 : σ (.n 30) = t' := by rw [vh 30 (by omega) (by omega)]; rfl
  have hcap : ∀ j < 5, σ (.n (7 + j)) = (capOf S).getD j 0 := fun j hj ↦ by
    rw [vh (7 + j) (by omega) (by omega)]
    interval_cases j <;> rfl
  have hpad : PadRunOk σ 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [vh 12 (by omega) (by omega)]; rfl
    · rw [vh 13 (by omega) (by omega)]; rfl
    · rw [vh 14 (by omega) (by omega)]; rfl
    · rw [vh 15 (by omega) (by omega)]; rfl
    · rw [vh 16 (by omega) (by omega)]; rfl
  have hout : ∀ k (hk : k < 13), σ (.n (17 + k)) = cellsOfState P false ⟨k, hk⟩ :=
    fun k hk ↦ by
      rw [vh (17 + k) (by omega) (by omega), ← cellsList_getD _ hk]
      interval_cases k <;> rfl
  -- the permutation
  have hcapm : (osRun 7 5).map σ = capOf S := by
    refine List.ext_getElem (by simp [osRun, capOf]) fun j hj _ ↦ ?_
    simp only [osRun, List.length_map, List.length_range] at hj
    simp only [osRun, List.getElem_map, List.getElem_range]
    rw [hcap j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [capOf]; omega),
      Option.getD_some]
  have hrate : (rateIns 0 (([] : List ℕ).map V.n) 13).map σ = rateOf [] :=
    rateIns_words (ps := []) (rate := ([] : List ℕ).map V.n) (z := 13) (by simp) (by simp)
      (by simpa using hpad) (by omega) (by simp)
  have hperm : StmtOk (fun _ _ _ ↦ True) rd σ (osPerm 0 [] 13 7 17) := by
    rw [osPerm, permA, stmtOk_atom,
      holds_keccak_permA (by simp [rateIns, osRun]) (by simp [osRun]) (padRunOk_zeros (by simpa using hpad) (by omega))]
    intro c
    rw [List.map_append, hrate, hcapm, permOf_carried, hPe]
    simp only [osRun, List.getElem_map, List.getElem_range]
    exact hout c.val c.isLt
  have haddr : StmtOk (fun _ _ _ ↦ True) rd σ (addrT 30 (osRun 17 13)) := by
    rw [addrT, stmtOk_atom]
    refine ⟨by rw [h30]; exact ht'.1, fun k hk w hw ↦ ?_⟩
    have hk' : k < 13 := by simpa [osRun] using hk
    rw [h30] at hw
    simp only [osRun, List.getElem_map, List.getElem_range]
    rw [hout k hk']
    exact ht'.2 k hk' w ⟨ht'.1, hw⟩
  -- the powers
  have hpow := powSteps_ok (C := fun _ _ _ ↦ True) (rd := rd) 0 (osPowDigits (128 / lv.depth)) 0 31
    X σ (by omega) (by omega) h0 (fun i h1 h2 ↦ by rw [h0]; exact vw i h1 (by omega))
  rw [h0] at hpow
  have hprv : powRes X (osPowDigits (128 / lv.depth)) X = X ^ (128 / lv.depth) := by
    rw [show powRes X (osPowDigits (128 / lv.depth)) X = powRes X (osPowDigits (128 / lv.depth)) (X ^ 1)
      by rw [pow_one], powRes_eq, hpw]
  have hg1 : gw 1 = gen := by rw [gw_eq (by decide), pow_one]
  refine ⟨σ, ?_, ?_, h5, ?_, ?_, ?_, h6, h30⟩
  · simp [osParams, List.range_succ, h0, h1, h2, h3, h4]
  · rw [allOk_append]
    refine ⟨?_, ?_⟩
    · unfold sqLoopA
      simp only [allOk_append]
      refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hpow.1⟩, ?_⟩, ?_⟩
      · simp only [allOk_cons, allOk_nil, and_true, osMul, osLd, stmtOk_atom, holds_mul, holds_load]
        refine ⟨by rw [h5, h0, h2, mul_comm], by rw [h5, h6]; exact hrow⟩
      · simp only [stLoadT, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, h6]
        have hl : ∀ j < 5, LoadHolds rd t (8 + j) (σ (.n (7 + j))) := fun j hj ↦ by
          rw [hcap j hj]; exact hS j hj
        exact ⟨hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega), hl 4 (by omega)⟩
      · simp only [padRunT, allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_const]
        exact hpad
      · simp only [allOk_cons, allOk_nil, and_true, osLd, stmtOk_atom, holds_load]
        exact ⟨hperm, haddr, by rw [h5, h30]; exact hnext⟩
      · simp only [allOk_cons, allOk_nil, and_true, osMul, stmtOk_atom, holds_mul]
        rw [vm, h3, hpow.2]
      · simp only [allOk_cons, allOk_nil, and_true, stmtOk_call]
    · simp only [osLoopTailA, allOk_cons, allOk_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show σ (.n (sqLoopE lv + 1)) = gw 1; exact t0
      · show σ (.n (sqLoopE lv + 1 + 1)) = σ (.n 0) * σ (.n (sqLoopE lv + 1)); rw [t1, t0, h0]
      · show σ (.n (sqLoopE lv + 1 + 2)) = σ (.n (sqLoopE lv + 1 + 1)) + σ (.n 1); rw [t2, t1, h1]
      · show σ (.n (sqLoopE lv + 1 + 3)) = gw 1; exact t3
      · show σ (.n (sqLoopE lv + 1 + 4)) = σ (.n 0) * σ (.n (sqLoopE lv + 1 + 3)); rw [t4, t3, h0]
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    exact ⟨by rw [hout 0 (by omega)]; exact (cellsOfState_zero P).trans (by rw [hP]),
      by rw [vm, hprv], h4⟩
  · rw [t2, hg1]
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
      List.cons_append, List.cons.injEq, and_true]
    exact ⟨by rw [t4, hg1], h1, h2, h3, h4⟩

end
end LeanVM.Guest.Functions.Whir
