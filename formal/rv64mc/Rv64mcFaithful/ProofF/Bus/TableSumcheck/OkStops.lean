/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkStops

  **`ok_term`'s stops from the contract's two stops**: after `sumcheck`'s `Ok`, the reversed point's, the weights',
  the rows' buffer's, a row's prefix's and a row's `next_scalars` allocation stops each ask for less than `Room`
  for `tableSumcheckP` at `τ0` (the parts' tops are prefixes of its sum, `sumcheck`'s top within its peak), and a
  row's `next_scalars` panic after `k` rows is `rowsFail`'s, so `TableSumcheckFail`'s.

  ## Main results

  * `bud_le`, `rcost_pre`, `hi_post`, `sc_hi`, `ok_stops`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFail

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.Model LeanVM.Protocol.Verifier

/-- **The terminal's budget from the entry's**: the reversed point, the weights, the rows' buffer, the rows and the
terminal on top of `sumcheck`'s top `hi` are within `tableSumcheckP`, for `hi` within `vec![None; n]` and
`sumcheck`'s peak. -/
theorem bud_le {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)} {τ0 τ2 hi : Nat}
    (hT0 : 0 < tables.length)
    (hg : hi ≤ τ0 + allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) + sumcheckP 4 (maxHeight heights))
    (hτ0 : maxHeight heights = 0 → τ2 = hi)
    (hτp : 0 < maxHeight heights → τ2 = hi + alignSize (16 * maxHeight heights)) :
    τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) + ((tables.zip heights).map rcost).sum +
      ((tables.zip busForms).map tcostT).sum ≤ τ0 + tableSumcheckP tables heights busForms := by
  have eT : allocP (GenF.Layouts.E.byteSize * tables.length) = alignSize (16 * tables.length) := by
    simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
  have eV : allocP (GenF.Layouts.VecEVecE.byteSize * tables.length) = alignSize (48 * tables.length) := by
    simp only [allocP, GenF.Layouts.VecEVecE.byteSize]; split <;> omega
  have eP : τ2 ≤ hi + allocP (GenF.Layouts.E.byteSize * maxHeight heights) := by
    rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
    · rw [hτ0 h]; omega
    · rw [hτp h]; simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
  unfold tableSumcheckP
  rw [eT, eV]
  change _ ≤ _ + (_ + ((tables.zip heights).map rcost).sum + ((tables.zip busForms).map tcostT).sum)
  omega

/-- **The rows' cost through row `k`** is at most all the rows'. -/
theorem rcost_pre (Z : List (Model.TableRust × Nat)) {k : Nat} (hk : k < Z.length) :
    ((Z.take k).map rcost).sum + rcost Z[k] ≤ (Z.map rcost).sum := by
  have e := congrArg (fun l => (l.map rcost).sum) (List.take_append_drop (k + 1) Z)
  simp only [List.map_append, List.sum_append] at e
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e
  omega

/-- **A callee's top on return** is within its drift, with or without room: past the heap's top, the top is the
heap's. -/
theorem hi_post {ae : AllocEnv} {h h' : LHeap} {live own live' : List Hole} {τ D : Nat} (hg : GhostOk ae h live)
    (hτ : h.list.hi ≤ τ) (hg' : GhostOk ae h' live') (hr : PostRel live own τ D live') (hb : ae.bottom ≤ τ) :
    h'.list.hi ≤ τ + D := by
  by_cases hroom : τ + D ≤ ae.top
  · exact hr.hi_le hg hτ hg' hroom hb
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this
    omega

/-- **`sumcheck`'s top** (`ok_term`'s `hg`): its drift, the point's buffer, is within its peak, on top of
`vec![None; n]`. -/
theorem sc_hi {ae : AllocEnv} {g g' : LHeap} {lv lv' : List Hole} {τ τ' n : Nat} (hg : GhostOk ae g lv)
    (hτ : g.list.hi ≤ τ') (hg' : GhostOk ae g' lv')
    (hr : PostRel lv [] τ' (allocP (GenF.Layouts.E.byteSize * n)) lv') (hb : ae.bottom ≤ τ')
    (h0 : n = 0 → τ' = τ) (hpos : 0 < n → τ' = τ + alignSize (24 * n)) :
    g'.list.hi ≤ τ + allocP (GenF.Layouts.OptionE.byteSize * n) + sumcheckP 4 n := by
  have := hi_post hg hτ hg' hr hb
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [h0 rfl] at this
    simp only [allocP, sumcheckP, GenF.Layouts.E.byteSize, GenF.Layouts.OptionE.byteSize] at this ⊢
    simpa using this
  · rw [hpos h] at this
    have e : allocP (GenF.Layouts.OptionE.byteSize * n) = alignSize (24 * n) := by
      simp only [allocP, GenF.Layouts.OptionE.byteSize]; split <;> omega
    rw [e]
    have hn : n ≠ 0 := by omega
    unfold sumcheckP
    simp only [hn, ↓reduceIte]
    omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {Q : State rvIsa → Prop}

/-- **`ok_term`'s stops** (`hstop`, `hstopW`, `hstopR`, `hstopA`, `hstopN`) from a stop without `Room τ0 D` and a
stop where `TableSumcheckFail` holds, for `D = tableSumcheckP` and `sumcheck`'s top `hi` within `vec![None; n]`
and `sumcheck`'s peak. -/
theorem ok_stops {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {fps : List E} {target : E} {t : Model.TState} {ch : List E} {c : E} {t₁ : Model.TState} {τ0 D τ2 hi : Nat}
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hDP : D = tableSumcheckP tables heights busForms)
    (hg : hi ≤ τ0 + allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) + sumcheckP 4 (maxHeight heights))
    (hτ0 : maxHeight heights = 0 → τ2 = hi)
    (hτp : 0 < maxHeight heights → τ2 = hi + alignSize (16 * maxHeight heights))
    (hstR : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ0 D → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstF : ∀ fr st r' m', r' .x10 = 2 → TableSumcheckFail tables heights busForms fps target t →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) :
    (∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc hi (alignSize (16 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩) ∧
    (∀ fr st r'' m'', r'' .x10 = 2 ∧ 0 < tables.length ∧ ¬ Room env.alloc τ2 (alignSize (16 * tables.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r'', m''⟩ → Q ⟨fr :: st, r'', m''⟩) ∧
    (∀ fr st r' m', r' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc (τ2 + alignSize (16 * tables.length)) (alignSize (48 * tables.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) ∧
    (∀ k (hk : k < (tables.zip heights).length) fr st r' m', r' .x10 = 2 ∧
      0 < (tables.zip heights)[k].2 ∧ ¬ Room env.alloc (τ2 + alignSize (16 * tables.length) +
        alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum) (alignSize (16 * (tables.zip heights)[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) ∧
    (∀ k (hk : k < (tables.zip heights).length) rows t', rowsK ch.reverse (tables.zip heights) t₁ k =
      some (rows, t') → ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum + allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2))
        (collectP (tables.zip heights)[k].1.width) ∨ nextScalarsFail (tables.zip heights)[k].1.width t') →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) := by
  subst hDP
  have hB0 : τ2 ≤ τ0 + tableSumcheckP tables heights busForms := by
    have eP : τ2 ≤ hi + allocP (GenF.Layouts.E.byteSize * maxHeight heights) := by
      rcases Nat.eq_zero_or_pos (maxHeight heights) with h | h
      · rw [hτ0 h]; omega
      · rw [hτp h]; simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
    unfold tableSumcheckP
    omega
  have hB : 0 < tables.length → τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
      ((tables.zip heights).map rcost).sum ≤ τ0 + tableSumcheckP tables heights busForms := fun hT => by
    have := bud_le (busForms := busForms) hT hg hτ0 hτp
    omega
  have hzT : ∀ {k}, k < (tables.zip heights).length → 0 < tables.length := fun hk => by
    rw [List.length_zip] at hk; omega
  refine ⟨fun fr st r m ⟨h2, hn, hr⟩ => hstR fr st r m h2 fun hR => hr ?_,
    fun fr st r m ⟨h2, hT, hr⟩ => hstR fr st r m h2 fun hR => hr ?_,
    fun fr st r m ⟨h2, hT, hr⟩ => hstR fr st r m h2 fun hR => hr ?_,
    fun k hk fr st r m ⟨h2, hh, hr⟩ => hstR fr st r m h2 fun hR => hr ?_,
    fun k hk rows t' hrk fr st r m h2 h => h.elim (fun hr => hstR fr st r m h2 fun hR => hr ?_)
      fun hf => hstF fr st r m h2 (.inr ⟨ch, c, t₁, hrun, .inl (rowsFail_of_take hk hrk hf)⟩)⟩
  · rw [hτp hn] at hB0
    simp only [Room] at hR ⊢
    omega
  · have := hB hT
    simp only [Room] at hR ⊢
    omega
  · have := hB hT
    simp only [Room] at hR ⊢
    omega
  · have := hB (hzT hk)
    have hp := rcost_pre (tables.zip heights) hk
    have e : allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2) =
        alignSize (16 * (tables.zip heights)[k].2) := by
      simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
    simp only [rcost, e] at hp
    simp only [Room] at hR ⊢
    omega
  · have := hB (hzT hk)
    have hp := rcost_pre (tables.zip heights) hk
    simp only [rcost] at hp
    simp only [Room] at hR ⊢
    omega

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ok_stops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ok_stops

end Rv64mc.ProofF.Bus.TableSumcheck
