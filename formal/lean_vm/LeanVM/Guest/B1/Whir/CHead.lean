/-
  LeanVM.Guest.B1.Whir.CHead

  The head of open_stacked honestly: the lane count pinned, the twelve fixed buffers allocated at
  given pointers, the root stored into `level_roots`, the positions' totals by rate, the zero run.
-/

module

public import LeanVM.Guest.B1.Whir.CBlk
public import LeanVM.Guest.B1.Whir.CLow
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.Value.Bits
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The head, honestly

`LanesH c placed n e e'`: the lane count's honest data, `n` lanes of `2^laneLog` words holding the
`placed` words (`e`, `e'` the two small exponents the head bounds). `lanesVals`: the values of the
lane count's statements from `13`, the range check's witness read on a memory `rd0` every memory of
`H` agrees with below `2^11`; `osLanes_complete`: the block (`osLanes`) at them.
`headSizes c`: the fixed buffers' sizes in allocation order (`osSizesL c`'s first twelve);
`headVals c P sel pt ov`: the values from `osB c + 11`: the nine heap buffers' sizes `g^size` and
pointers `P i`, `pos_totals`' pointer `P 9`, the totals by rate, `P 9` times the rate's selector
`sel`, the rate's total `pt`, the positions' and window pointers' buffers `P 10`, `P 11`, `over`,
the zero run. `osHead_complete`: the head as a block at fixed values, the root's two cells (the
arguments `7`, `8`) stored at `level_roots`, the totals at `pos_totals`, the two bounds' calls.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-! ## The lane count -/

/-- **The lane count's honest data**: `n` lanes of `2^laneLog` words hold the `placed` words and
`n - 1` do not, `n` at most `LANES_0` and leaving fewer than `ZERO_LANES_CAP` out. -/
structure LanesH (c : OsCfg) (placed n e e' : ℕ) : Prop where
  lo : placed + 2 ^ c.laneLog - 1 = e + n * 2 ^ c.laneLog
  hi : n * 2 ^ c.laneLog = e' + placed
  n64 : n ≤ lanes0
  z : lanes0 - n < zeroLanesCap
  ll : c.laneLog ≤ 24
  p34 : placed + 2 ^ c.laneLog - 1 < 2 ^ (guest_const% SIZE_BITS)
  digit : lanes0 < 2 ^ ((c.levels.headD default).folds + 1)

/-- The honest lane count's small exponents: what the rounded total leaves in its last lane, and
what the lanes hold past the placed words. -/
def laneE (c : OsCfg) (placed : ℕ) : ℕ := (placed + 2 ^ c.laneLog - 1) % 2 ^ c.laneLog

def laneE' (c : OsCfg) (placed μ : ℕ) : ℕ := committedLanes placed μ * 2 ^ c.laneLog - placed

/-- **The honest lane count**: a stack of log-size `μ` more than half filled by its `placed`
words commits `committedLanes placed μ` lanes, leaving fewer than `ZERO_LANES_CAP` out. -/
theorem lanesH_of {c : OsCfg} {μ placed : ℕ} (hll : c.laneLog = μ - Whir.initialFold)
    (h6 : Whir.initialFold ≤ μ) (hμ : μ ≤ 30) (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ)
    (hd : lanes0 < 2 ^ ((c.levels.headD default).folds + 1)) :
    LanesH c placed (committedLanes placed μ) (laneE c placed) (laneE' c placed μ) ∧
      laneE c placed < 2 ^ 36 ∧ laneE' c placed μ < 2 ^ 36 := by
  have h6' : (6 : ℕ) ≤ μ := h6
  have hll' : c.laneLog = μ - 6 := hll
  set L := 2 ^ c.laneLog with hLd
  have hLpos : 0 < L := Nat.two_pow_pos _
  have hL24 : L ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h64 : 2 ^ μ = 64 * L := by
    rw [hLd, hll', show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add]; congr 1; omega
  have h32 : 2 ^ (μ - 1) = 32 * L := by
    rw [hLd, hll', show (32 : ℕ) = 2 ^ 5 from rfl, ← pow_add]; congr 1; omega
  have hn : committedLanes placed μ = (placed + L - 1) / L := by rw [committedLanes, ← hll]
  have dm := Nat.div_add_mod (placed + L - 1) L
  have hr := Nat.mod_lt (placed + L - 1) hLpos
  rw [← hn] at dm
  have hcomm : committedLanes placed μ * L = L * committedLanes placed μ := Nat.mul_comm _ _
  have hn64 : committedLanes placed μ ≤ 64 := by
    have : L * committedLanes placed μ < L * 65 := by omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hn33 : 32 < committedLanes placed μ := Nat.lt_of_mul_lt_mul_left (a := L) (by omega)
  refine ⟨⟨?_, ?_, hn64, ?_, by omega, ?_, hd⟩, ?_, ?_⟩
  · show placed + L - 1 = (placed + L - 1) % L + committedLanes placed μ * L
    omega
  · show committedLanes placed μ * L = committedLanes placed μ * L - placed + placed
    omega
  · show 64 - committedLanes placed μ < 32
    omega
  · show placed + L - 1 < 2 ^ 34
    have : (2 : ℕ) ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
    omega
  · show (placed + L - 1) % L < 2 ^ 36
    omega
  · show committedLanes placed μ * L - placed < 2 ^ 36
    omega

/-- The lane count's values from `13`: `g_rounded` and its constant, `lanes[0] = g^n` and its
squarings, `g_rounded` again, `rest`, `g^LANES_0`, `zeros`, the range check's bound and witness
`w`. -/
def lanesVals (c : OsCfg) (placed n e : ℕ) (w : E × E × E) (i : ℕ) : E :=
  if i < 15 then [gw (2 ^ c.laneLog - 1), gen ^ placed * gw (2 ^ c.laneLog - 1)].getD (i - 13) 0
  else if i ≤ 15 + c.laneLog then gen ^ (n * 2 ^ (i - 15))
  else [gw (2 ^ c.laneLog - 1), gen ^ placed * gw (2 ^ c.laneLog - 1), gen ^ e, gw lanes0,
    gen ^ (lanes0 - n), gw (zeroLanesCap - 1), w.1, w.2.1, w.2.2].getD (i - (16 + c.laneLog)) 0

theorem lanesVals_sq (c : OsCfg) (placed n e : ℕ) (w : E × E × E) {i : ℕ} (hi : i ≤ c.laneLog) :
    lanesVals c placed n e w (15 + i) = gen ^ (n * 2 ^ i) := by
  simp only [lanesVals, show ¬ 15 + i < 15 by omega, show 15 + i ≤ 15 + c.laneLog by omega,
    ↓reduceIte, Nat.add_sub_cancel_left]

theorem lanesVals_hi (c : OsCfg) (placed n e : ℕ) (w : E × E × E) (j : ℕ) :
    lanesVals c placed n e w (osSpread c + 1 + j) =
      [gw (2 ^ c.laneLog - 1), gen ^ placed * gw (2 ^ c.laneLog - 1), gen ^ e, gw lanes0,
        gen ^ (lanes0 - n), gw (zeroLanesCap - 1), w.1, w.2.1, w.2.2].getD j 0 := by
  simp only [lanesVals, osSpread, show ¬ 15 + c.laneLog + 1 + j < 15 by omega,
    show ¬ 15 + c.laneLog + 1 + j ≤ 15 + c.laneLog by omega, ↓reduceIte,
    show 15 + c.laneLog + 1 + j - (16 + c.laneLog) = j by omega]

/-- **The lane hint is exact** on a valuation holding `g_rounded` and `lanes[0] = g^n`: `n` is
the exponent's digit above the lane's bits. -/
theorem osLanes_winEx (c : OsCfg) {σ' : Val} {placed n e e' : ℕ} (hL : LanesH c placed n e e')
    (h14 : σ' (.n 14) = gen ^ (placed + 2 ^ c.laneLog - 1)) (h15 : σ' (.n osLanesV) = gen ^ n) :
    WinEx (osLanes c) σ' := by
  intro s hs
  simp only [osLanes, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hs
  rcases hs with ((rfl | rfl | rfl) | ⟨i, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case inl.inl.inr.inr =>
    intro _ rd
    have hdiv : (placed + 2 ^ c.laneLog - 1) / 2 ^ c.laneLog = n :=
      lanes_eq_div (Nat.two_pow_pos _) hL.lo hL.hi
    refine ⟨placed + 2 ^ c.laneLog - 1, c.laneLog, hL.p34, by rw [h14, gen_pow_eq_ofK], rfl, ?_⟩
    have hll := hL.ll
    simp only [Dest.words, List.map_cons, List.map_nil, List.range_one, Nat.mul_zero, Nat.add_zero,
      show ¬ 128 ≤ c.laneLog by omega, ↓reduceIte, List.cons.injEq, and_true]
    rw [h15, gen_pow_eq_ofK, Nat.shiftRight_eq_div_pow, hdiv,
      Nat.mod_eq_of_lt (lt_of_le_of_lt hL.n64 hL.digit)]
  all_goals exact winOk_of_noWin rfl

theorem osLanes_noLoad (c : OsCfg) : (osLanes c).filterMap ldT = [] := by
  simp only [osLanes, List.filterMap_eq_nil_iff]
  intro a ha
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil,
    or_false] at ha
  rcases ha with ((rfl | rfl | rfl) | ⟨i, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The lane count's statements, honestly**: at `lanesVals`, the range check's witness read on
`rd0`; `zeros`, `rest` and `spread` are the honest powers. -/
theorem osLanes_complete (c : OsCfg) (σ : Val) {placed n e e' : ℕ}
    (hg : σ (.n osGTotal) = gen ^ placed) (hL : LanesH c placed n e e')
    (rd0 : Reader) (hl0 : LowDef 11 rd0) (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ 13 (osB c + 11) (osLanes c) (fun σ' ↦
      σ' (.n (osZeros c)) = gen ^ (lanes0 - n) ∧ σ' (.n (osRest c)) = gen ^ e ∧
      σ' (.n (osSpread c)) = gen ^ (n * 2 ^ c.laneLog)) := by
  set w := rcWit rd0 (gen ^ (lanes0 - n)) (wBound 5) with hw
  have hLu : 2 ^ c.laneLog - 1 < u128Bound :=
    lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hL.ll)
      (by decide))
  have hb5 : gw (zeroLanesCap - 1) = wBound 5 := by
    rw [gw_eq (by decide), wBound_eq (by decide)]
    exact congrArg (gen ^ ·) (by decide)
  refine BlkA.mk (lanesVals c placed n e w) (fun C rd hH σ' ha hr ↦ ?_)
    (fun C rd hH σ' ha hr rd' _ q hq ↦ absurd hq (by rw [osLanes_noLoad]; exact List.not_mem_nil))
    (fun σ' ha hr ↦ osLanes_winEx c hL
      (by
        rw [hr 14 (by omega) (by rw [osB]; omega)]
        simp only [lanesVals, show (14 : ℕ) < 15 by decide, ↓reduceIte,
          show (14 : ℕ) - 13 = 1 from rfl, List.getD_cons_succ, List.getD_cons_zero]
        rw [gw_eq hLu, ← pow_add]
        congr 1
        have : 0 < 2 ^ c.laneLog := Nat.two_pow_pos _
        omega)
      (by
        rw [show osLanesV = 15 + 0 from rfl, hr _ (by omega) (by rw [osB]; omega),
          lanesVals_sq _ _ _ _ _ (Nat.zero_le _), pow_zero, Nat.mul_one]))
  have v13 : σ' (.n 13) = gw (2 ^ c.laneLog - 1) := by
    rw [hr 13 (by omega) (by rw [osB]; omega)]; simp [lanesVals]
  have v14 : σ' (.n 14) = gen ^ placed * gw (2 ^ c.laneLog - 1) := by
    rw [hr 14 (by omega) (by rw [osB]; omega)]; simp [lanesVals]
  have vsq : ∀ i ≤ c.laneLog, σ' (.n (15 + i)) = gen ^ (n * 2 ^ i) := fun i hi ↦ by
    rw [hr _ (by omega) (by rw [osB]; omega), lanesVals_sq _ _ _ _ _ hi]
  have vhi : ∀ j < 9, σ' (.n (osSpread c + 1 + j)) =
      [gw (2 ^ c.laneLog - 1), gen ^ placed * gw (2 ^ c.laneLog - 1), gen ^ e, gw lanes0,
        gen ^ (lanes0 - n), gw (zeroLanesCap - 1), w.1, w.2.1, w.2.2].getD j 0 := fun j hj ↦ by
    rw [hr _ (by rw [osSpread]; omega) (by rw [osB, osSpread]; omega), lanesVals_hi]
  have h9 : σ' (.n osGTotal) = gen ^ placed := by rw [ha _ (by decide), hg]
  have vsp : σ' (.n (osSpread c)) = gen ^ (n * 2 ^ c.laneLog) := vsq c.laneLog le_rfl
  have a1 := vhi 0 (by omega)
  have a2 := vhi 1 (by omega)
  have a3 := vhi 2 (by omega)
  have a4 := vhi 3 (by omega)
  have a5 := vhi 4 (by omega)
  have a6 := vhi 5 (by omega)
  have a7 := vhi 6 (by omega)
  have a8 := vhi 7 (by omega)
  have a9 := vhi 8 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  -- the range check's witness on `rd`
  have hz5 : lanes0 - n < 2 ^ 5 := hL.z
  have hrc := rcWit_spec (gcRc_of_lowDef (le_refl 11) ((hag0 C rd hH).lowDef hl0) 5 (by decide)
    (lanes0 - n) hz5)
  rw [rcWit_agree (hag0 C rd hH) (by decide) hz5, ← hw] at hrc
  refine ⟨?_, a5, a3, vsp⟩
  simp only [osLanes, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, osCst, osMul,
    Atom.Holds]
  refine ⟨⟨⟨v13, by rw [v14, h9, v13]⟩, fun s hs ↦ ?_⟩, a1, by rw [a2, h9, a1], ?_, a4, ?_, a6, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have hi' := List.mem_range.mp hi
    show σ' (.n (16 + i)) = σ' (.n (15 + i)) * σ' (.n (15 + i))
    rw [show 16 + i = 15 + (i + 1) by omega, vsq _ hi', vsq _ (by omega), ← pow_add, pow_succ]
    congr 1; ring
  · show σ' (.n (osSpread c + 2)) = σ' (.n (osSpread c + 3)) * σ' (.n (osSpread c))
    rw [a2, a3, vsp, gw_eq hLu, ← pow_add, ← pow_add]
    congr 1
    have := hL.lo
    have : 0 < 2 ^ c.laneLog := Nat.two_pow_pos _
    omega
  · show σ' (.n (osSpread c + 4)) = σ' (.n (osSpread c + 5)) * σ' (.n osLanesV)
    rw [a4, a5, show osLanesV = 15 + 0 from rfl, vsq 0 (Nat.zero_le _), gw_eq (by decide),
      pow_zero, Nat.mul_one, ← pow_add, Nat.sub_add_cancel hL.n64]
  · show LoadHolds rd (σ' (.n (osSpread c + 5))) 0 (σ' (.n (osSpread c + 8))) ∧
      σ' (.n (osSpread c + 6)) = σ' (.n (osSpread c + 5)) * σ' (.n (osSpread c + 7)) ∧
      LoadHolds rd (σ' (.n (osSpread c + 7))) 0 (σ' (.n (osSpread c + 9)))
    rw [a5, a6, a7, a8, a9, hb5]
    exact hrc

/-! ## The buffers -/

/-- The fixed buffers' sizes, in allocation order (`osSizesL c`'s first eleven), `qt` the
positions' total: the queries' cells are `qFold` and it. -/
def headSizes (c : OsCfg) (qt : ℕ) : List ℕ :=
  [c.yrLen + (c.levels.getD c.yrLevel default).folds, 2 * c.levels.length, c.nFolds, 2 * c.nFolds,
    c.levels.length, c.levels.length, c.levels.length * hsStride, c.levels.length * ligColsCap,
    c.levels.length, ligNRates, qt + qFold]

/-- The head's values from `osB c + 11`. -/
def headVals (c : OsCfg) (P : ℕ → E) (sel pt ov : E) : List E :=
  [gw (c.yrLen + (c.levels.getD c.yrLevel default).folds), P 0, gw (2 * c.levels.length), P 1,
    gw c.nFolds, P 2, gw (2 * c.nFolds), P 3, gw c.levels.length, P 4, gw c.levels.length, P 5,
    gw (c.levels.length * hsStride), P 6, gw (c.levels.length * ligColsCap), P 7,
    gw c.levels.length, P 8, P 9] ++ (List.range ligNRates).map (fun r ↦ gw (c.posTotal.getD r 0)) ++
    [P 9 * sel, pt, gw qFold, pt * gw qFold, P 10, ov, word 1 0, word 0 0, word 0 0, word 0 0, word 0 0]

theorem headVals_length (c : OsCfg) (P : ℕ → E) (sel pt ov : E) :
    (headVals c P sel pt ov).length = 34 := by
  simp [headVals, ligNRates]

theorem holds_hint {rd : Reader} {σ : Val} (h : Hint) : (Atom.hint h).Holds rd σ ↔ True := Iff.rfl

/-- The head after the lane count's statements. -/
def osHeadB (c : OsCfg) : List Stmt :=
  let n := c.levels.length
  let lastFolds := (c.levels.getD c.yrLevel default).folds
  let b := osB c
  let t := b + 30 + ligNRates
  osHeap (c.yrLen + lastFolds) (b + 11) ++ osHeap (2 * n) (b + 13) ++
    [osLd 7 (osRoots c) 0, osLd 8 (osRoots c) 1] ++
    osHeap c.nFolds (b + 15) ++ osHeap (2 * c.nFolds) (b + 17) ++ osHeap n (b + 19) ++ osHeap n (b + 21) ++
    osHeap (n * hsStride) (b + 23) ++ osHeap (n * ligColsCap) (b + 25) ++ osHeap n (b + 27) ++
    [.atom (.hint (.alloc (.n (osPosTab c)) ligNRates))] ++
    ((List.range ligNRates).map fun r ↦
      [osCst (b + 30 + r) (gw (c.posTotal.getD r 0)), osLd (b + 30 + r) (osPosTab c) r]).flatten ++
    [osMul t (osPosTab c) osRate, osLd (t + 1) t 0, osCst (t + 2) (gw qFold), osMul (t + 3) (t + 1) (t + 2),
      .atom (.hint (.allocDyn (.n (osQpos c)) (.n (t + 3))))] ++
    osLanesChk c ++ (osPad none (osPadV c)).1

theorem osHead_eq (c : OsCfg) : (osHead c).1 = osLanes c ++ osHeadB c := by
  simp only [osHead, osHeadB, List.append_assoc]

/-- The head's state's static facts. -/
theorem osHead_sf (c : OsCfg) : (osHead c).2.Sf c := by
  refine ⟨rfl, ⟨fun f hf ↦ ?_, show 10 < osB c + 30 + 4 + 6 + 5 by omega,
    show 6 < osB c + 30 + 4 + 6 + 5 by omega, fun m hm ↦ absurd hm (by simp [osHead])⟩,
    by show 0 < u128Bound; unfold u128Bound; positivity,
    fun p hp ↦ ?_, show osB c + 44 ≤ osB c + 30 + 4 + 6 + 5 by omega⟩
  · have hf' : f ∈ [1, 2, 3, 4, 5] := hf
    show f < osB c + 30 + 4 + 6 + 5
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
    omega
  · have hp' : some (osPadV c) = some p := hp
    simp only [Option.some.injEq] at hp'
    subst hp'
    show osPadV c + 4 < osPadV c + 5
    omega

/-- **The head, honestly**: the lane count pinned at its honest data (`LanesH`), the fixed buffers
at the pointers `P i`, the root's two cells (the arguments `7`, `8`) stored in `level_roots`
(`P 1`), the totals by rate in `pos_totals` (`P 9`), the rate's total read at its selector
`σ 0 = g^ri`, the two bounds' calls holding. -/
theorem osHead_complete (c : OsCfg) (σ : Val) (P : ℕ → E) {ri placed n e e' : ℕ}
    (hsel : σ (.n osRate) = gen ^ ri) (hri : ri < ligNRates)
    (hg : σ (.n osGTotal) = gen ^ placed) (hL : LanesH c placed n e e')
    (rd0 : Reader) (hl0 : LowDef 11 rd0) (hag0 : ∀ C rd, H C rd → LowAgree rd rd0)
    (hr : ∀ C rd, HM M H C rd → LoadHolds rd (P 1) 0 (σ (.n 7)) ∧ LoadHolds rd (P 1) 1 (σ (.n 8)) ∧
      (∀ r < ligNRates, LoadHolds rd (P 9) r (gw (c.posTotal.getD r 0))) ∧
      C fn_idx% «assert_small_g_power» [gen ^ e, σ (.n osGSq)] [] ∧
      C fn_idx% «assert_small_g_power» [gen ^ e', σ (.n osGSq)] []) :
    BlkA M H σ 13 (osPadV c + 5) (osHead c).1 (fun σ' ↦ (osHead c).2.Ok c σ' ∧
      (∀ j < 34, σ' (.n (osB c + 11 + j)) =
        (headVals c P (gen ^ ri) (gw (c.posTotal.getD ri 0)) (gen ^ e')).getD j 0) ∧
      σ' (.n (osZeros c)) = gen ^ (lanes0 - n) ∧ σ' (.n (osRest c)) = gen ^ e ∧
      AgreeBelow 13 σ σ') := by
  set L := headVals c P (gen ^ ri) (gw (c.posTotal.getD ri 0)) (gen ^ e') with hLd
  have hlen : L.length = 34 := headVals_length _ _ _ _ _
  have hB : ∀ σ1, AgreeBelow 13 σ σ1 → (∀ C rd, HM M H C rd →
      σ1 (.n (osZeros c)) = gen ^ (lanes0 - n) ∧ σ1 (.n (osRest c)) = gen ^ e ∧
      σ1 (.n (osSpread c)) = gen ^ (n * 2 ^ c.laneLog)) →
      BlkA M H σ1 (osB c + 11) (osPadV c + 5) (osHeadB c) (fun σ' ↦ (osHead c).2.Ok c σ' ∧
        (∀ j < 34, σ' (.n (osB c + 11 + j)) = L.getD j 0) ∧
        σ' (.n (osZeros c)) = gen ^ (lanes0 - n) ∧ σ' (.n (osRest c)) = gen ^ e) := by
    intro σ1 ha1 ho1
    refine blk_lst L (by rw [hlen]; show osB c + 11 + 34 ≤ osB c + 30 + 4 + 6 + 5; omega)
      fun C rd hH σ' ha hv ↦ ?_
    obtain ⟨z1, r1, s1⟩ := ho1 C rd hH
    have lo : ∀ i, i < osB c + 11 → σ' (.n i) = σ1 (.n i) := fun i hi ↦ ha i hi
    have b13 : 13 ≤ osB c := by rw [osB]; omega
    have lo0 : ∀ i, i < 13 → σ' (.n i) = σ (.n i) := fun i hi ↦ by
      rw [lo i (by omega), ha1 i hi]
    have v : ∀ j < 34, σ' (.n (osB c + 11 + j)) = L.getD j 0 := fun j hj ↦ hv j (by omega)
    have w : ∀ j, 11 ≤ j → j < 45 → σ' (.n (osB c + j)) = L.getD (j - 11) 0 := fun j h1 h2 ↦ by
      have := v (j - 11) (by omega)
      rwa [show osB c + 11 + (j - 11) = osB c + j by omega] at this
    have hz' : σ' (.n (osZeros c)) = gen ^ (lanes0 - n) := by
      rw [lo _ (by show osSpread c + 5 < osB c + 11; rw [osSpread, osB]; omega), z1]
    have er : σ' (.n (osRest c)) = gen ^ e := by
      rw [lo _ (by show osSpread c + 3 < osB c + 11; rw [osSpread, osB]; omega), r1]
    refine ⟨?_, ⟨osHead_sf c, fun m hm ↦ absurd hm (by simp [osHead]), fun p hp ↦ ?_⟩, v, hz', er⟩
    rotate_left
    · have hp' : some (osPadV c) = some p := hp
      simp only [Option.some.injEq] at hp'
      subst hp'
      simp only [osPadV, ligNRates, Nat.add_assoc, Nat.reduceAdd]
      simp (disch := omega) only [w]
      simp [hLd, headVals, ligNRates, List.range_succ]
      exact word_zero
    obtain ⟨l0, l1, lt, c1, c2⟩ := hr C rd hH
    have e0 : σ' (.n osRate) = gen ^ ri := by rw [lo0 _ (by decide), hsel]
    have lt' : LoadHolds rd (P 9 * gen ^ ri) 0 (gw (c.posTotal.getD ri 0)) := by
      rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact lt ri hri
    have es : σ' (.n (osSpread c)) = gen ^ (n * 2 ^ c.laneLog) := by
      rw [lo _ (by rw [osSpread, osB]; omega), s1]
    have eg : σ' (.n osGTotal) = gen ^ placed := by rw [lo0 _ (by decide), hg]
    have esq : σ' (.n osGSq) = σ (.n osGSq) := lo0 _ (by decide)
    simp only [osHeadB, osLanesChk, osHeap, osPad, osCst, osLd, osMul, List.cons_append, List.nil_append,
      List.append_assoc, allOk_append, allOk_cons, allOk_nil, and_true, stmtOk_atom, stmtOk_call,
      holds_const, holds_load, holds_mul, holds_hint, true_and, allOk_flatten, List.mem_map,
      List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.map_cons,
      List.map_nil, e0, er, es, eg, esq, lo0 7 (by omega), lo0 8 (by omega)]
    simp only [osPadV, osOver, osPosTab, osRoots, ligNRates, Nat.add_assoc, Nat.reduceAdd]
    simp (disch := omega) only [w]
    simp only [hLd, headVals, ligNRates, List.range_succ]
    simp
    refine ⟨l0, l1, fun a ha' ↦ ?_, by simpa using lt', c1, by rw [← pow_add, hL.hi], c2⟩
    rw [show osB c + (30 + a) = osB c + (30 + a) from rfl, w (30 + a) (by omega) (by omega)]
    have e : L.getD (30 + a - 11) 0 = gw (c.posTotal.getD a 0) := by
      interval_cases a <;> simp [hLd, headVals, ligNRates, List.range_succ]
    rw [e]
    exact ⟨by simp, by simpa using lt a (by simp [ligNRates]; omega)⟩
  have h2 : osB c + 11 ≤ osPadV c + 5 := by show osB c + 11 ≤ osB c + 30 + 4 + 6 + 5; omega
  have h := BlkA.seq (M := M) (H := H) (by rw [osB]; omega) h2
    (osLanes_complete c σ hg hL rd0 hl0 hag0) hB
  rw [osHead_eq]
  exact h.agree.mono fun σ' ⟨⟨_, ho, hv, hz, hr⟩, ha⟩ ↦ ⟨ho, hv, hz, hr, ha⟩

/-- The head's heap buffers: buffer `i`'s size word at `osB c + 11 + 2i`, its pointer at
`osB c + 12 + 2i`. -/
theorem headVals_at {c : OsCfg} {P : ℕ → E} {sel pt ov : E} {σ' : Val} {qt : ℕ}
    (h : ∀ j < 34, σ' (.n (osB c + 11 + j)) = (headVals c P sel pt ov).getD j 0) (i : ℕ) (hi : i < 9) :
    σ' (.n (osB c + 11 + 2 * i)) = gw ((headSizes c qt).getD i 0) ∧
      σ' (.n (osB c + 12 + 2 * i)) = P i := by
  rw [h (2 * i) (by omega), show osB c + 12 + 2 * i = osB c + 11 + (2 * i + 1) by omega,
    h (2 * i + 1) (by omega)]
  interval_cases i <;> simp [headVals, headSizes]

end
end LeanVM.Guest.B1.Whir
