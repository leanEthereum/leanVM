/-
  LeanVM.Guest.B1.Opening.QueriesPlaced5

  A level-0 iteration of `opening_queries`' loop and `opening_first` at their honest values: their
  statements hold, and their paths' events, loads and entries.
-/

module

import LeanVM.Guest.B1.Opening.QueriesPlaced2
public import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesPlaced1
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# Level 0, at the honest values

A level-0 iteration (`oqLoop1A`) is a block (its link, its two slots), the dispatch of its rows on
`zeros`, then two walks and the guard (`oqLoop1A_eq`); `opening_first` (`oqFirstA`) a slot, the
dispatch of its row and a walk (`oqFirstA_eq`). A walk emitting the padding run reads it off its
own values (`WV.at_pad`); the iteration's second walk reads the first's.

* `oqIter1F`, `oqFirstF`: the honest values;
* **`oqIter1_run`**, **`oqFirst_run`**: the bodies run (`Run`) along `oqLoop1Ev`, `oqFirstEv`,
  popping the slots, the rows' call's entries and the siblings, their loads in the region and the
  frame's own runs; their one call is the rows' arm at `zeros = g^z`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## A walk with its padding run -/

/-- The padding run a walk emits, at its cells. -/
theorem WV.pad_of_vals {W : WV} {A : ℕ}
    (hv : ∀ o < W.len true, σ (.n (A + o)) = W.val true o) :
    σ (.n (oqBd W.s A + 4)) = word 1 0 ∧ ∀ i < 4, σ (.n (oqBd W.s A + 4 + 1 + i)) = word 0 0 := by
  have h : ∀ k < 5, σ (.n (oqBd W.s A + 4 + k)) =
      [word 1 0, word 0 0, word 0 0, word 0 0, word 0 0].getD k 0 := fun k hk ↦ by
    rw [show oqBd W.s A + 4 + k = A + (W.mid + (7 + k)) by rw [W.oqBd_eq]; omega,
      hv _ (by simp only [WV.len, WV.tieAt, WV.hoAt, padN]; omega), WV.val,
      ite_neg' (by omega), ite_pos' (by simp only [WV.hoAt, padN]; omega),
      Nat.add_sub_cancel_left]
    interval_cases k <;> rfl
  refine ⟨h 0 (by omega), fun i hi ↦ ?_⟩
  have := h (1 + i) (by omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  interval_cases i <;> rfl

/-- **A walk emitting its padding run** holds its values with the run. -/
theorem WV.at_pad {W : WV} {A d0 : ℕ} (hv : ∀ o < W.len true, σ (.n (A + o)) = W.val true o)
    (h0 : σ (.n d0) = (digestHalves (merkleLeafDigest W.w.2.1)).1)
    (h1 : σ (.n (d0 + 1)) = (digestHalves (merkleLeafDigest W.w.2.1)).2) :
    W.At σ true A A d0 (oqBd W.s A + 4) (oqPv W.s A) :=
  WV.At.of_vals hv (by rw [halfOf_zero, qwNode, climbNode_zero]; exact h0)
    (by rw [halfOf_one, qwNode, climbNode_zero]; exact h1) (WV.pad_of_vals hv).1
    (WV.pad_of_vals hv).2

/-! ## A level-0 iteration -/

/-- **A level-0 iteration before its rows**: its link `links·x²`, its mark `x²` and its two
slots. -/
def oqLoop1B : List Stmt :=
  [.atom (.mul (.n 10) (.n oqLinks) (.n oqX)), .atom (.mul (.n 11) (.n 10) (.n oqX)),
      .atom (.mul (.n 12) (.n oqX) (.n oqX))] ⧺
    oqSlotT (.n oqQueries) (.n oqNLast) (.n 12) 13 ⧺ oqSlotGT (.n oqQueries) (.n oqNLast) (.n 12) 19

/-- The rows' dispatch. -/
def oqLoop1D (rows : List FnId) : Stmt :=
  .dispatch (.n oqZeros) rows [.n oqCoefs, .n 18, .n 24] [.n 27, .n 28, .n 29, .n 30]

/-- The first walk's run's address. -/
def oqLoop1FaA (s : Oq) : Atom := .frameAddr (.n oqAa) (oqRun s oqAa 27)

/-- The first walk's block. -/
def oqLoop1RA (s : Oq) : List Stmt :=
  oqWalkR s (.n 18) (.n 11) (oqPv s oqAa) (.n 14) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0 27
    (oqBd s oqAa + 4) oqAa true

/-- The second walk's run's address. -/
def oqLoop1FaB (s : Oq) : Atom := .frameAddr (.n (oqAb s)) (oqRun s (oqAb s) 29)

/-- The second walk's block. -/
def oqLoop1RB (s : Oq) : List Stmt :=
  oqWalkR s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap) (.n oqFlags) false 1 29
    (oqBd s oqAa + 4) (oqAb s) false

theorem oqLoop1A_eq (s : Oq) (rows : List FnId) :
    oqLoop1A s rows = oqLoop1B ++ ([oqLoop1D rows] ++ (.atom (oqLoop1FaA s) :: (oqLoop1RA s ++
      (.atom (oqLoop1FaB s) :: (oqLoop1RB s ++ oqGuardA (oqEnd s (oqAbt s) false)))))) := by
  rw [oqLoop1A, oqWalkT_eq, oqWalkT_eq, oqLoop1B, oqLoop1RA, oqLoop1RB, oqLoop1FaA, oqLoop1FaB,
    oqLoop1D]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **A level-0 iteration's events**, its rows' arm `f`. -/
noncomputable def oqLoop1Ev (s : Oq) (f : FnId) (σ : Val) : List Ev :=
  oqLoop1B.flatMap (fmEvs σ) ++
    ([.call f [.n oqCoefs, .n 18, .n 24] [.n 27, .n 28, .n 29, .n 30]] ++
      ([.atom (oqLoop1FaA s)] ++ ((oqLoop1RA s).flatMap (fmEvs σ) ++
        ([.atom (oqLoop1FaB s)] ++ ((oqLoop1RB s).flatMap (fmEvs σ) ++
          (oqGuardA (oqEnd s (oqAbt s) false)).flatMap (fmEvs σ))))))

theorem oqLoop1FaA_run (s : Oq) :
    (Ev.atom (oqLoop1FaA s)).run? = some (.n 27, 4 * s.pd + oqNpw s + 4) := by
  simp only [oqLoop1FaA, oqRun, List.cons_append, List.nil_append, Ev.run?, List.length_cons,
    List.length_map, List.length_range]

theorem oqLoop1FaB_run (s : Oq) :
    (Ev.atom (oqLoop1FaB s)).run? = some (.n 29, 4 * s.pd + oqNpw s + 4) := by
  simp only [oqLoop1FaB, oqRun, List.cons_append, List.nil_append, Ev.run?, List.length_cons,
    List.length_map, List.length_range]

/-- **A level-0 iteration's honest values**: its arguments, its link, its mark `x²`, its two slots'
values (the second's mark `x²·g` after them), the words `rets` of its rows' call, its two walks'
(the first emitting the padding run), its guard's. -/
noncomputable def oqIter1F (s : Oq) (args svA svB rets : List E) (WA WB : WV) (i : ℕ) : E :=
  if i < 10 then args.getD i 0
  else if i = 10 then args.getD oqLinks 0 * args.getD oqX 0
  else if i = 11 then args.getD oqLinks 0 * args.getD oqX 0 * args.getD oqX 0
  else if i = 12 then args.getD oqX 0 * args.getD oqX 0
  else if i < 19 then svA.getD (i - 13) 0
  else if i < 27 then svB.getD (i - 19) 0
  else if i < 31 then rets.getD (i - 27) 0
  else if i < oqAb s then WA.val true (i - 31)
  else if i ≤ oqAb s + WB.mid + 1 then WB.val false (i - oqAb s)
  else if i < oqEnd s (oqAbt s) false then WB.val false (i - oqAbt s)
  else (oqGuardV (args.getD oqX 0) (args.getD oqN 0)).getD (i - oqEnd s (oqAbt s) false) 0

/-- **The values, piece by piece.** -/
theorem oqIter1F_facts {s : Oq} {args svA svB rets : List E} {WA WB : WV} (hA : WA.s = s)
    (hB : WB.s = s) (hσ : ∀ v : V, σ v = oqIter1F s args svA svB rets WA WB v.idx) :
    (∀ i < 10, σ (.n i) = args.getD i 0) ∧ σ (.n 10) = args.getD oqLinks 0 * args.getD oqX 0 ∧
      σ (.n 11) = args.getD oqLinks 0 * args.getD oqX 0 * args.getD oqX 0 ∧
      σ (.n 12) = args.getD oqX 0 * args.getD oqX 0 ∧
      (∀ c < 6, σ (.n (13 + c)) = svA.getD c 0) ∧ (∀ c < 8, σ (.n (19 + c)) = svB.getD c 0) ∧
      (∀ c < 4, σ (.n (27 + c)) = rets.getD c 0) ∧
      (∀ o < WA.len true, σ (.n (oqAa + o)) = WA.val true o) ∧
      (∀ o ≤ WB.mid + 1, σ (.n (oqAb s + o)) = WB.val false o) ∧
      (∀ o, WB.mid + 3 ≤ o → o < WB.len false → σ (.n (oqAbt s + o)) = WB.val false o) ∧
      ∀ o < 5, σ (.n (oqEnd s (oqAbt s) false + o)) =
        (oqGuardV (args.getD oqX 0) (args.getD oqN 0)).getD o 0 := by
  have hAb : oqAb s = 31 + WA.len true := by
    rw [oqAb, ← hA, WA.oqEnd_eq]
  have hAbt : oqAbt s + 1 = oqAb s := by
    have : oqAbt s = oqAb s - 1 := rfl
    omega
  have hE : oqEnd s (oqAbt s) false = oqAbt s + WB.len false := by
    rw [← hB]; exact WB.oqEnd_eq _ _
  have hlenB : WB.mid + 3 < WB.len false := by simp only [WV.len, WV.tieAt, WV.hoAt]; omega
  replace hσ : ∀ i, σ (.n i) = oqIter1F s args svA svB rets WA WB i := fun i ↦ hσ (.n i)
  -- the cells from `31` on
  have past : ∀ i, 31 ≤ i → σ (.n i) =
      if i < oqAb s then WA.val true (i - 31)
      else if i ≤ oqAb s + WB.mid + 1 then WB.val false (i - oqAb s)
      else if i < oqEnd s (oqAbt s) false then WB.val false (i - oqAbt s)
      else (oqGuardV (args.getD oqX 0) (args.getD oqN 0)).getD (i - oqEnd s (oqAbt s) false) 0 :=
    fun i hi ↦ by
      rw [hσ, oqIter1F, ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
        ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega)]
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun o ho ↦ ?_,
    fun o ho ↦ ?_, fun o ho1 ho ↦ ?_, fun o ho ↦ ?_⟩
  · rw [hσ, oqIter1F, ite_pos' (show i < 10 from hi)]
  · rw [hσ, oqIter1F, ite_neg' (by simp), ite_pos' (by rfl)]
  · rw [hσ, oqIter1F, ite_neg' (by simp), ite_neg' (by simp), ite_pos' (by rfl)]
  · rw [hσ, oqIter1F, ite_neg' (by simp), ite_neg' (by simp), ite_neg' (by simp), ite_pos' (by rfl)]
  · rw [hσ, oqIter1F, ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
      ite_neg' (by omega), ite_pos' (show 13 + c < 19 by omega), Nat.add_sub_cancel_left]
  · rw [hσ, oqIter1F, ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
      ite_neg' (by omega), ite_neg' (show ¬ 19 + c < 19 by omega),
      ite_pos' (show 19 + c < 27 by omega), Nat.add_sub_cancel_left]
  · rw [hσ, oqIter1F, ite_neg' (by omega), ite_neg' (by omega), ite_neg' (by omega),
      ite_neg' (by omega), ite_neg' (show ¬ 27 + c < 19 by omega),
      ite_neg' (show ¬ 27 + c < 27 by omega), ite_pos' (show 27 + c < 31 by omega),
      Nat.add_sub_cancel_left]
  · have e31 : oqAa = 31 := rfl
    rw [past _ (by omega), ite_pos' (show oqAa + o < oqAb s by omega), show oqAa + o - 31 = o by omega]
  · rw [past _ (by omega), ite_neg' (show ¬ oqAb s + o < oqAb s by omega),
      ite_pos' (show oqAb s + o ≤ oqAb s + WB.mid + 1 by omega), Nat.add_sub_cancel_left]
  · rw [past _ (by omega), ite_neg' (show ¬ oqAbt s + o < oqAb s by omega),
      ite_neg' (show ¬ oqAbt s + o ≤ oqAb s + WB.mid + 1 by omega), ite_pos' (by rw [hE]; omega),
      Nat.add_sub_cancel_left]
  · rw [past _ (by omega), ite_neg' (show ¬ oqEnd s (oqAbt s) false + o < oqAb s by omega),
      ite_neg' (show ¬ oqEnd s (oqAbt s) false + o ≤ oqAb s + WB.mid + 1 by omega),
      ite_neg' (show ¬ oqEnd s (oqAbt s) false + o < oqEnd s (oqAbt s) false by omega),
      Nat.add_sub_cancel_left]

/-- **A level-0 iteration runs at its honest values**, on two opened positions the memory holds,
the second tied to the first: along `oqLoop1Ev`, popping the two slots, its rows' call's entries
`kR` and the two paths' siblings, loading from the region and the frame's own runs. Its one call
is the rows' arm at `zeros = g^z`. -/
theorem oqIter1_run {s : Oq} (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24) {κ : ℕ}
    (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ} (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {R Own : ℕ → Prop}
    {x N links queries coefs tabs cap flags : E} {rounds : List FoldRound} {z : ℕ}
    {rows : List FnId} (hz : z < rows.length) (hrows : rows.length ≤ 2 ^ 64 - 1)
    {slotA tieA slotB tieB : ℕ} {wA pwA wB : QW} {raA prevA bpA raB bpB : E}
    (HA : PosOk rd R s cd n queries tabs cap flags (links * x * x) 0 rounds slotA tieA (x * x) wA
      pwA raA prevA bpA)
    (HB : PosOk rd (fun i ↦ R i ∨ Own i) s cd n queries tabs cap flags (links * x * x) 1 rounds
      slotB tieB (x * x * gen) wB wA raB raA bpB)
    (hownA : ∀ off < 4 * s.pd + oqNpw s + 4, InR Own raA off)
    (hownB : ∀ off < 4 * s.pd + oqNpw s + 4, InR Own raB off) (kR : List Pop)
    (hσ : ∀ v : V, σ v = oqIter1F s
      [x, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags]
      (slotV rd queries n slotA tieA) (slotV rd queries n slotB tieB ++ [word 2 0, x * x * gen])
      [(digestHalves (merkleLeafDigest wA.2.1)).1, (digestHalves (merkleLeafDigest wA.2.1)).2,
        (digestHalves (merkleLeafDigest wB.2.1)).1, (digestHalves (merkleLeafDigest wB.2.1)).2]
      (posWV rd s cd rounds tabs cap flags tieA wA pwA raA prevA bpA)
      (posWV rd s cd rounds tabs cap flags tieB wB wA raB raA bpB) v.idx) :
    oqLoopParams.map σ = [x, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags] ∧
      Run rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop1A s rows) (oqLoop1Ev s rows[z]! σ) [kR]
        ([("merkle_slots", [gen ^ slotA, gen ^ tieA]), ("merkle_slots", [gen ^ slotB, gen ^ tieB])] ++
          kR ++ oqSibsE s.pd wA.2.2 ++ oqSibsE s.pd wB.2.2) ∧
      calls (oqLoop1Ev s rows[z]! σ) =
        [⟨rows[z]!, [.n oqCoefs, .n 18, .n 24], [.n 27, .n 28, .n 29, .n 30], true⟩] ∧
      allocs σ (oqLoop1Ev s rows[z]! σ) = [] ∧ allocDsts (oqLoop1Ev s rows[z]! σ) = [] ∧
      addrs (oqLoop1Ev s rows[z]! σ) = [(.n oqAa, .n 27), (.n (oqAb s), .n 29)] ∧
      runs (oqLoop1Ev s rows[z]! σ) =
        [(.n 27, 4 * s.pd + oqNpw s + 4), (.n 29, 4 * s.pd + oqNpw s + 4)] ∧
      σ (.n oqAa) = raA ∧ σ (.n (oqAb s)) = raB ∧
      [V.n oqCoefs, .n 18, .n 24].map σ = [coefs, queries * gen ^ slotA, queries * gen ^ slotB] ∧
      [V.n 27, .n 28, .n 29, .n 30].map σ =
        [(digestHalves (merkleLeafDigest wA.2.1)).1, (digestHalves (merkleLeafDigest wA.2.1)).2,
          (digestHalves (merkleLeafDigest wB.2.1)).1, (digestHalves (merkleLeafDigest wB.2.1)).2] ∧
      σ (.n (oqEnd s (oqAbt s) false + 2)) = x * gen + N ∧
      σ (.n (oqEnd s (oqAbt s) false + 4)) = x * gen := by
  set WA := posWV rd s cd rounds tabs cap flags tieA wA pwA raA prevA bpA with hWA
  set WB := posWV rd s cd rounds tabs cap flags tieB wB wA raB raA bpB with hWB
  obtain ⟨hpar, h10, h11, h12, hsA, hsB', hrets, hvA, hvBf, hvBt, hgv⟩ :=
    oqIter1F_facts (s := s) (WA := WA) (WB := WB) rfl rfl hσ
  have p : ∀ i < 10, σ (.n i) =
      [x, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags].getD i 0 := hpar
  have p0 : σ (.n oqX) = x := p 0 (by omega)
  have p1 : σ (.n oqN) = N := p 1 (by omega)
  have p2 : σ (.n oqLinks) = links := p 2 (by omega)
  have p3 : σ (.n oqQueries) = queries := p 3 (by omega)
  have p4 : σ (.n oqNLast) = gen ^ (n - 1) := p 4 (by omega)
  have p5 : σ (.n oqZeros) = gen ^ z := p 5 (by omega)
  have p6 : σ (.n oqCoefs) = coefs := p 6 (by omega)
  have p7 : σ (.n oqTabs) = tabs := p 7 (by omega)
  have p8 : σ (.n oqCap) = cap := p 8 (by omega)
  have p9 : σ (.n oqFlags) = flags := p 9 (by omega)
  have h10' : σ (.n 10) = links * x := h10
  have h11' : σ (.n 11) = links * x * x := h11
  have h12' : σ (.n 12) = x * x := h12
  have hsB : ∀ c < 6, σ (.n (19 + c)) = (slotV rd queries n slotB tieB).getD c 0 := fun c hc ↦ by
    rw [hsB' c (by omega), List.getD_append _ _ _ _ (by rw [slotV_length]; exact hc)]
  have b6 : σ (.n (19 + 6)) = word 2 0 := hsB' 6 (by omega)
  have b7 : σ (.n (19 + 7)) = x * x * gen := hsB' 7 (by omega)
  have a1 : σ (.n 14) = gen ^ tieA := hsA 1 (by omega)
  have a5 : σ (.n 18) = queries * gen ^ slotA := hsA 5 (by omega)
  have a0 : σ (.n 13) = gen ^ slotA := hsA 0 (by omega)
  have b0 : σ (.n 19) = gen ^ slotB := hsB 0 (by omega)
  have b1 : σ (.n 20) = gen ^ tieB := hsB 1 (by omega)
  have b5 : σ (.n 24) = queries * gen ^ slotB := hsB 5 (by omega)
  have r0 : σ (.n 27) = (digestHalves (merkleLeafDigest wA.2.1)).1 := hrets 0 (by omega)
  have r1 : σ (.n 28) = (digestHalves (merkleLeafDigest wA.2.1)).2 := hrets 1 (by omega)
  have r2 : σ (.n 29) = (digestHalves (merkleLeafDigest wB.2.1)).1 := hrets 2 (by omega)
  have r3 : σ (.n 30) = (digestHalves (merkleLeafDigest wB.2.1)).2 := hrets 3 (by omega)
  -- the walks
  have hatA : WA.At σ true oqAa oqAa 27 (oqBd s oqAa + 4) (oqPv s oqAa) := WV.at_pad hvA r0 r1
  have hatB : WB.At σ false (oqAb s) (oqAbt s) 29 (oqBd s oqAa + 4) (.n oqAa) :=
    ⟨hvBf, hvBt, hatA.ra, by rw [halfOf_zero, qwNode, climbNode_zero]; exact r2,
      by rw [halfOf_one, qwNode, climbNode_zero]; exact r3, hatA.pad1, hatA.zeros⟩
  obtain ⟨hfaA', hRA'⟩ := HA.walk hl hκ hcd hpd hpd24 Own hownA (ld := true) hatA
    (queryV := .n 18) (linkV := .n 11) (tieV := .n 14) (tabsV := .n oqTabs) (capV := .n oqCap)
    (flagsV := .n oqFlags) a5 h11' a1 p7 p8 p9
  obtain ⟨hfaB', hRB'⟩ := HB.walk hl hκ hcd hpd hpd24 Own hownB (ld := false) hatB
    (queryV := .n 24) (linkV := .n 11) (tieV := .n 20) (tabsV := .n oqTabs) (capV := .n oqCap)
    (flagsV := .n oqFlags) b5 h11' b1 p7 p8 p9
  have hfaA : (oqLoop1FaA s).Holds rd σ := hfaA'
  have hfaB : (oqLoop1FaB s).Holds rd σ := hfaB'
  have hRA : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop1RA s) := hRA'
  have hRB : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop1RB s) :=
    BlockOkQ.mono hRB' fun p off h ↦ h.mono fun i hi ↦ hi.elim id Or.inr
  have inl : ∀ {p : E} {off : ℕ}, InR R p off → InR (fun i ↦ R i ∨ Own i) p off :=
    fun h ↦ h.mono fun _ ↦ Or.inl
  have hB0 : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) oqLoop1B := by
    unfold oqLoop1B
    refine blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨?_, ?_⟩, ?_⟩
    · exact blockOkQ_cons.mpr ⟨atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [h10', p2, p0]) rfl,
        blockOkQ_cons.mpr ⟨atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [h11', h10', p0]) rfl,
          blockOkQ_cons.mpr ⟨atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [h12', p0]) rfl,
            blockOkQ_nil⟩⟩⟩
    · exact oqSlot_block hl hn HA.slot_lt HA.mark
        (inl (inR_mul_gen (by rw [Nat.add_comm]; exact HA.rq _ (Or.inr (Or.inr (Or.inl rfl))))))
        p3 p4 h12' hsA
    · exact oqSlotG_block hl hn HB.slot_lt HB.mark
        (inR_mul_gen (by rw [Nat.add_comm]; exact HB.rq _ (Or.inr (Or.inr (Or.inl rfl)))))
        p3 p4 h12' hsB b6 b7
  obtain ⟨hG, g2, g4⟩ := oqGuard_block (rd := rd) (Q := InR fun i ↦ R i ∨ Own i) p0 p1 hgv
  have hpB : blockPops rd σ oqLoop1B =
      [("merkle_slots", [gen ^ slotA, gen ^ tieA]), ("merkle_slots", [gen ^ slotB, gen ^ tieB])] := by
    unfold oqLoop1B
    simp only [blockPops_append, oqSlot_pops, oqSlotG_pops, a0, a1, b0, b1]
    rfl
  have hpRA : blockPops rd σ (oqLoop1RA s) = oqSibsE s.pd wA.2.2 := by
    rw [oqLoop1RA, oqWalkR_pops, oqSibsE]
    refine List.map_congr_left fun l hl' ↦ ?_
    obtain ⟨c0, c1⟩ := hatA.sib (List.mem_range.mp hl')
    rw [c0, c1]
    rfl
  have hpRB : blockPops rd σ (oqLoop1RB s) = oqSibsE s.pd wB.2.2 := by
    rw [oqLoop1RB, oqWalkR_pops, oqSibsE]
    refine List.map_congr_left fun l hl' ↦ ?_
    obtain ⟨c0, c1⟩ := hatB.sib (List.mem_range.mp hl')
    rw [c0, c1]
    rfl
  have hdisp : Run rd σ (InR fun i ↦ R i ∨ Own i) [oqLoop1D rows]
      [.call rows[z]! [.n oqCoefs, .n 18, .n 24] [.n 27, .n 28, .n 29, .n 30]] [kR] kR :=
    Run.dispatch hz hrows (by rw [p5, gen_pow_eq_ofK]) _ _ kR
  have hrun := (Run.block hB0).append (hdisp.append ((Run.atom (Q := InR fun i ↦ R i ∨ Own i)
    hfaA (fun _ _ _ e ↦ by cases e)).append ((Run.block hRA).append
      ((Run.atom (Q := InR fun i ↦ R i ∨ Own i) hfaB (fun _ _ _ e ↦ by cases e)).append
        ((Run.block hRB).append (Run.block hG))))))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hatA.ra, hatB.ra, ?_, ?_, g2, g4⟩
  · simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  · refine hrun.congr (oqLoop1A_eq s rows).symm rfl rfl ?_
    rw [hpB, hpRA, hpRB, blockPops_noWit (show noWit (oqGuardA _) = true from rfl)]
    simp [Atom.pops, oqLoop1FaA, oqLoop1FaB]
  · simp only [oqLoop1Ev, calls, List.filterMap_append, block_part plainF_call hB0,
      block_part plainF_call hRA, block_part plainF_call hRB, block_part plainF_call hG]
    rfl
  · simp only [oqLoop1Ev, allocs, List.filterMap_append, block_part (plainF_alloc σ) hB0,
      block_part (plainF_alloc σ) hRA, block_part (plainF_alloc σ) hRB,
      block_part (plainF_alloc σ) hG]
    rfl
  · simp only [oqLoop1Ev, allocDsts, List.filterMap_append, block_part plainF_allocDst hB0,
      block_part plainF_allocDst hRA, block_part plainF_allocDst hRB,
      block_part plainF_allocDst hG]
    rfl
  · simp only [oqLoop1Ev, addrs, List.filterMap_append, block_part plainF_addr hB0,
      block_part plainF_addr hRA, block_part plainF_addr hRB, block_part plainF_addr hG]
    rfl
  · simp only [oqLoop1Ev, runs, List.filterMap_append, block_part plainF_run hB0,
      block_part plainF_run hRA, block_part plainF_run hRB, block_part plainF_run hG,
      List.filterMap_cons_some (oqLoop1FaA_run s), List.filterMap_cons_some (oqLoop1FaB_run s)]
    rfl
  · simp only [List.map_cons, List.map_nil, p6, a5, b5]
  · simp only [List.map_cons, List.map_nil, r0, r1, r2, r3]

/-! ## `opening_first` -/

/-- `opening_first`'s run's address. -/
def oqFirstFa (s : Oq) : Atom := .frameAddr (.n oqAf) (oqRun s oqAf 15)

/-- `opening_first`'s walk's block. -/
def oqFirstR (s : Oq) : List Stmt :=
  oqWalkR s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap) (.n oqFFlags)
    true 0 15 (oqBd s oqAf + 4) oqAf true

theorem oqFirstA_eq (s : Oq) (row : List FnId) :
    oqFirstA s row = oqSlotZT (.n oqFQueries) (.n oqFNLast) 8 ++
      ([.dispatch (.n oqFZeros) row [.n oqFCoefs, .n 13] [.n 15, .n 16]] ++
        (.atom (oqFirstFa s) :: oqFirstR s)) := by
  rw [oqFirstA, oqWalkT_eq, oqFirstR, oqFirstFa]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **`opening_first`'s events**, its row's arm `f`. -/
noncomputable def oqFirstEv (s : Oq) (f : FnId) (σ : Val) : List Ev :=
  (oqSlotZT (.n oqFQueries) (.n oqFNLast) 8).flatMap (fmEvs σ) ++
    ([.call f [.n oqFCoefs, .n 13] [.n 15, .n 16]] ++
      ([.atom (oqFirstFa s)] ++ (oqFirstR s).flatMap (fmEvs σ)))

theorem oqFirstFa_run (s : Oq) :
    (Ev.atom (oqFirstFa s)).run? = some (.n 15, 4 * s.pd + oqNpw s + 4) := by
  simp only [oqFirstFa, oqRun, List.cons_append, List.nil_append, Ev.run?, List.length_cons,
    List.length_map, List.length_range]

/-- **`opening_first`'s honest values**: its arguments, its slot's values (its mark `0` after them),
the words `rets` of its row's call, its walk's. -/
noncomputable def oqFirstF (args sv rets : List E) (W : WV) (i : ℕ) : E :=
  if i < 8 then args.getD i 0
  else if i < 15 then sv.getD (i - 8) 0
  else if i < 17 then rets.getD (i - 15) 0
  else W.val true (i - 17)

/-- **`opening_first` runs at its honest values**, on the first opened position: along
`oqFirstEv`, popping the slot, its row's call's entries `kR` and the path's siblings. -/
theorem oqFirst_run {s : Oq} (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24) {κ : ℕ}
    (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ} (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {R Own : ℕ → Prop}
    {links queries coefs tabs cap flags : E} {rounds : List FoldRound} {z : ℕ}
    {row : List FnId} (hz : z < row.length) (hrow : row.length ≤ 2 ^ 64 - 1)
    {slot tie : ℕ} {w pw : QW} {ra prev bp : E}
    (H : PosOk rd R s cd n queries tabs cap flags links 0 rounds slot tie 0 w pw ra prev bp)
    (hown : ∀ off < 4 * s.pd + oqNpw s + 4, InR Own ra off) (kR : List Pop)
    (hσ : ∀ v : V, σ v = oqFirstF
      [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z]
      (slotV rd queries n slot tie ++ [word 0 0])
      [(digestHalves (merkleLeafDigest w.2.1)).1, (digestHalves (merkleLeafDigest w.2.1)).2]
      (posWV rd s cd rounds tabs cap flags tie w pw ra prev bp) v.idx) :
    oqFirstParams.map σ = [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z] ∧
      Run rd σ (InR fun i ↦ R i ∨ Own i) (oqFirstA s row) (oqFirstEv s row[z]! σ) [kR]
        ([("merkle_slots", [gen ^ slot, gen ^ tie])] ++ kR ++ oqSibsE s.pd w.2.2) ∧
      calls (oqFirstEv s row[z]! σ) = [⟨row[z]!, [.n oqFCoefs, .n 13], [.n 15, .n 16], true⟩] ∧
      allocs σ (oqFirstEv s row[z]! σ) = [] ∧ allocDsts (oqFirstEv s row[z]! σ) = [] ∧
      addrs (oqFirstEv s row[z]! σ) = [(.n oqAf, .n 15)] ∧
      runs (oqFirstEv s row[z]! σ) = [(.n 15, 4 * s.pd + oqNpw s + 4)] ∧
      σ (.n oqAf) = ra ∧
      [V.n oqFCoefs, .n 13].map σ = [coefs, queries * gen ^ slot] ∧
      [V.n 15, .n 16].map σ =
        [(digestHalves (merkleLeafDigest w.2.1)).1, (digestHalves (merkleLeafDigest w.2.1)).2] := by
  set W := posWV rd s cd rounds tabs cap flags tie w pw ra prev bp with hW
  replace hσ : ∀ i, σ (.n i) = oqFirstF
      [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z]
      (slotV rd queries n slot tie ++ [word 0 0])
      [(digestHalves (merkleLeafDigest w.2.1)).1, (digestHalves (merkleLeafDigest w.2.1)).2] W i :=
    fun i ↦ hσ (.n i)
  have p : ∀ i < 8, σ (.n i) =
      [cap, flags, coefs, queries, links, tabs, gen ^ (n - 1), gen ^ z].getD i 0 := fun i hi ↦ by
    rw [hσ, oqFirstF, ite_pos' hi]
  have hsl' : ∀ c < 7, σ (.n (8 + c)) = (slotV rd queries n slot tie ++ [word 0 0]).getD c 0 :=
    fun c hc ↦ by
      rw [hσ, oqFirstF, ite_neg' (show ¬ 8 + c < 8 by omega), ite_pos' (show 8 + c < 15 by omega),
        Nat.add_sub_cancel_left]
  have hsl : ∀ c < 6, σ (.n (8 + c)) = (slotV rd queries n slot tie).getD c 0 := fun c hc ↦ by
    rw [hsl' c (by omega), List.getD_append _ _ _ _ (by rw [slotV_length]; exact hc)]
  have s6 : σ (.n (8 + 6)) = word 0 0 := hsl' 6 (by omega)
  have r0 : σ (.n 15) = (digestHalves (merkleLeafDigest w.2.1)).1 := by
    rw [hσ, oqFirstF, ite_neg' (by simp), ite_neg' (by simp), ite_pos' (by simp)]
    rfl
  have r1 : σ (.n 16) = (digestHalves (merkleLeafDigest w.2.1)).2 := by
    rw [hσ, oqFirstF, ite_neg' (by simp), ite_neg' (by simp), ite_pos' (by simp)]
    rfl
  have hwv : ∀ o < W.len true, σ (.n (oqAf + o)) = W.val true o := fun o _ ↦ by
    have e17 : oqAf = 17 := rfl
    rw [hσ, oqFirstF, ite_neg' (show ¬ oqAf + o < 8 by omega),
      ite_neg' (show ¬ oqAf + o < 15 by omega), ite_neg' (show ¬ oqAf + o < 17 by omega),
      show oqAf + o - 17 = o by omega]
  have p0 : σ (.n oqFCap) = cap := p 0 (by omega)
  have p1 : σ (.n oqFFlags) = flags := p 1 (by omega)
  have p2 : σ (.n oqFCoefs) = coefs := p 2 (by omega)
  have p3 : σ (.n oqFQueries) = queries := p 3 (by omega)
  have p4 : σ (.n oqFLinks) = links := p 4 (by omega)
  have p5 : σ (.n oqFTabs) = tabs := p 5 (by omega)
  have p6 : σ (.n oqFNLast) = gen ^ (n - 1) := p 6 (by omega)
  have p7 : σ (.n oqFZeros) = gen ^ z := p 7 (by omega)
  have s0 : σ (.n 8) = gen ^ slot := hsl 0 (by omega)
  have s1 : σ (.n 9) = gen ^ tie := hsl 1 (by omega)
  have s5 : σ (.n 13) = queries * gen ^ slot := hsl 5 (by omega)
  have hat : W.At σ true oqAf oqAf 15 (oqBd s oqAf + 4) (oqPv s oqAf) := WV.at_pad hwv r0 r1
  obtain ⟨hfa', hRk'⟩ := H.walk hl hκ hcd hpd hpd24 Own hown (ld := true) hat (queryV := .n 13)
    (linkV := .n oqFLinks) (tieV := .n 9) (tabsV := .n oqFTabs) (capV := .n oqFCap)
    (flagsV := .n oqFFlags) s5 p4 s1 p5 p0 p1
  have hfa : (oqFirstFa s).Holds rd σ := hfa'
  have hRk : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqFirstR s) := hRk'
  have inl : ∀ {p : E} {off : ℕ}, InR R p off → InR (fun i ↦ R i ∨ Own i) p off :=
    fun h ↦ h.mono fun _ ↦ Or.inl
  have hS : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqSlotZT (.n oqFQueries) (.n oqFNLast) 8) :=
    oqSlotZ_block hl hn H.slot_lt H.mark
      (inl (inR_mul_gen (by rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inr (Or.inl rfl))))))
      p3 p6 hsl s6
  have hpR : blockPops rd σ (oqFirstR s) = oqSibsE s.pd w.2.2 := by
    rw [oqFirstR, oqWalkR_pops, oqSibsE]
    refine List.map_congr_left fun l hl' ↦ ?_
    obtain ⟨c0, c1⟩ := hat.sib (List.mem_range.mp hl')
    rw [c0, c1]
    rfl
  have hdisp : Run rd σ (InR fun i ↦ R i ∨ Own i)
      [.dispatch (.n oqFZeros) row [.n oqFCoefs, .n 13] [.n 15, .n 16]]
      [.call row[z]! [.n oqFCoefs, .n 13] [.n 15, .n 16]] [kR] kR :=
    Run.dispatch hz hrow (by rw [p7, gen_pow_eq_ofK]) _ _ kR
  have hrun := (Run.block hS).append (hdisp.append ((Run.atom (Q := InR fun i ↦ R i ∨ Own i)
    hfa (fun _ _ _ e ↦ by cases e)).append (Run.block hRk)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hat.ra, ?_, ?_⟩
  · simp only [oqFirstParams, List.range, List.range.loop, List.map_cons, List.map_nil]
    rw [p0, p1, p2, p3, p4, p5, p6, p7]
  · refine hrun.congr (oqFirstA_eq s row).symm rfl rfl ?_
    rw [hpR, oqSlotZ_pops, s0, s1]
    simp [Atom.pops, oqFirstFa]
  · simp only [oqFirstEv, calls, List.filterMap_append, block_part plainF_call hS,
      block_part plainF_call hRk]
    rfl
  · simp only [oqFirstEv, allocs, List.filterMap_append, block_part (plainF_alloc σ) hS,
      block_part (plainF_alloc σ) hRk]
    rfl
  · simp only [oqFirstEv, allocDsts, List.filterMap_append, block_part plainF_allocDst hS,
      block_part plainF_allocDst hRk]
    rfl
  · simp only [oqFirstEv, addrs, List.filterMap_append, block_part plainF_addr hS,
      block_part plainF_addr hRk]
    rfl
  · simp only [oqFirstEv, runs, List.filterMap_append, block_part plainF_run hS,
      block_part plainF_run hRk, List.filterMap_cons_some (oqFirstFa_run s)]
    rfl
  · simp only [List.map_cons, List.map_nil, p2, s5]
  · simp only [List.map_cons, List.map_nil, r0, r1]

end
end LeanVM.Guest.B1
