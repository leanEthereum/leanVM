/-
  LeanVM.Guest.B1.Opening.QueriesPlaced2

  A deeper iteration of `opening_queries`' loop at its honest values: its statements hold, and
  its path's events, loads and entries.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlaced1
public import LeanVM.Guest.B1.Opening.LeafPops
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Opening.QueriesComplete2
import LeanVM.Guest.B1.Opening.QueriesComplete1
import LeanVM.Guest.B1.Opening.Nodes
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# A deeper iteration, at the honest values

`oqLoop0A` is the block `oqLoop0B` (the link, the slot, the row, its leaf hash and its fold), the
walk's run's address, then the walk's block and the guard (`oqLoop0A_eq`).

`oqIter0F`: the iteration's honest values: its arguments, its link, its slot's (`slotV`), its
row's (`QD.val`), its walk's (`WV.val`), its guard's (`oqGuardV`).

**`oqIter0_run`**: at these values, on an opened position the memory holds (`PosOk`), the body
runs (`Run`) along `oqLoop0Ev`, popping the position's slot, row and siblings, its loads in the
region and the frame's own run; its events have no call and no `HeapBuf`, and one run. The valuation holds the
walk's honest values (`WV.At`) and the row's cells.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- A block of atoms, none a witness hint, pops nothing. -/
theorem blockPops_noWit {ss : List Stmt} (h : noWit ss = true) : blockPops rd σ ss = [] := by
  refine blockPops_nil_of fun s hs ↦ ?_
  have h1 := noWit_iff.mp h s hs
  match s, h1 with
  | .atom a, h1 =>
    cases a with
    | hint x => cases x <;> simp_all [Atom.pops, Hint.pops, stmtPops]
    | _ => rfl

/-- A row's hint pops its cells. -/
theorem oqRow_pops (b I : ℕ) : blockPops rd σ (oqRowT b I) = [rowPop σ b I] := by
  simp [blockPops, stmtPops, oqRowT, Atom.pops, Hint.pops, Dest.words, rowPop]

/-! ## A walk with its padding run -/

/-- The padding run a walk emits, at its cells. -/
theorem WV.pad_of_vals {W : WV} {A : ℕ}
    (hv : ∀ o < W.len true, σ (.n (A + o)) = W.val true o) :
    σ (.n (oqBd W.s A + 4)) = word 1 0 ∧ ∀ i < 2, σ (.n (oqBd W.s A + 4 + 1 + i)) = word 0 0 := by
  have h : ∀ k < 3, σ (.n (oqBd W.s A + 4 + k)) = [word 1 0, word 0 0, word 0 0].getD k 0 :=
    fun k hk ↦ by
      rw [show oqBd W.s A + 4 + k = A + (W.mid + (6 + k)) by rw [W.oqBd_eq]; omega,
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

/-! ## The body -/

/-- **A deeper iteration before its walk**: its link, its slot, its row, the leaf hash, the fold at
the record's point, stored in the record. -/
def oqLoop0B (s : Oq) : List Stmt :=
  [.atom (.mul (.n 10) (.n oqLinks) (.n oqX))] ⧺
    oqSlotT (.n oqQueries) (.n oqNLast) 11 ⧺
    oqRowT oqB0 s.I ⧺ oqLeafT s (oqB0 + ·) (oqK1 s oqB0) ⧺
    [.atom (.load (.n (oqX0 s)) (.n 16) 0)] ⧺
    oqFoldT s (.n oqCoefs) (.n (oqX0 s)) oqB0 (oqX0 s + 1) ⧺
    [.atom (.load (.n (oqV0 s)) (.n 16) qFold)]

/-- A deeper iteration's run's address. -/
def oqLoop0Fa (s : Oq) : Atom :=
  .frameAddr (.n (oqA0 s)) (oqRun s (oqA0 s) (oqDig s oqB0))

theorem oqLoop0Fa_addr (s : Oq) :
    (Ev.atom (oqLoop0Fa s)).addr? = some (.n (oqA0 s), .n (oqDig s oqB0)) := rfl

theorem oqLoop0Fa_run (s : Oq) :
    (Ev.atom (oqLoop0Fa s)).run? = some (.n (oqDig s oqB0), 4 * s.pd + oqNpw s + 3) := by
  simp only [oqLoop0Fa, oqRun, List.cons_append, List.nil_append, Ev.run?, List.length_cons,
    List.length_map, List.length_range]

/-- A deeper iteration's walk's block. -/
def oqLoop0R (s : Oq) : List Stmt :=
  oqWalkR s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0
    (oqDig s oqB0) (oqBd s (oqA0 s) + 4) (oqA0 s) true

theorem oqLoop0A_eq (s : Oq) :
    oqLoop0A s = oqLoop0B s ++ (.atom (oqLoop0Fa s) ::
      (oqLoop0R s ++ oqGuardA (oqEnd s (oqA0 s) true))) := by
  rw [oqLoop0A, oqWalkT_eq, oqLoop0B, oqLoop0R, oqLoop0Fa]
  simp only [List.append_assoc, List.cons_append]

/-- **A deeper iteration's events.** -/
noncomputable def oqLoop0Ev (s : Oq) (σ : Val) : List Ev :=
  (oqLoop0B s).flatMap (fmEvs σ) ++ (.atom (oqLoop0Fa s) ::
    ((oqLoop0R s).flatMap (fmEvs σ) ++ (oqGuardA (oqEnd s (oqA0 s) true)).flatMap (fmEvs σ)))

/-! ## The honest values -/

/-- **A deeper iteration's honest values**: its arguments, its link `links·x`, its slot's values,
its row's, its walk's, its guard's. -/
noncomputable def oqIter0F (s : Oq) (args sv : List E) (D : QD) (W : WV) (i : ℕ) : E :=
  if i < 10 then args.getD i 0
  else if i = 10 then args.getD oqLinks 0 * args.getD oqX 0
  else if i < 18 then sv.getD (i - 11) 0
  else if i < oqA0 s then D.val i
  else if i < oqEnd s (oqA0 s) true then W.val true (i - oqA0 s)
  else (oqGuardV (args.getD oqX 0) (args.getD oqN 0)).getD (i - oqEnd s (oqA0 s) true) 0

/-- A deeper row's honest data from `oqB0`. -/
def oqD0 (s : Oq) (rounds : List FoldRound) (w : QW) : QD := ⟨s, oqB0, w.2.1, w.1, rounds⟩

theorem oqB0_le_A0 (s : Oq) : oqB0 ≤ oqA0 s := by
  have h1 := (oqD0 s [] (0, [], [])).b_le_ch
  have h2 := (oqD0 s [] (0, [], [])).ch_le_v
  have h3 : (oqD0 s [] (0, [], [])).v + 1 = oqA0 s := rfl
  have h4 : (oqD0 s [] (0, [], [])).b = oqB0 := rfl
  omega

/-- **The values, piece by piece.** -/
theorem oqIter0F_facts {s : Oq} {args sv : List E} {rounds : List FoldRound} {w : QW} {W : WV}
    (hW : W.s = s) (hσ : ∀ v : V, σ v = oqIter0F s args sv (oqD0 s rounds w) W v.idx) :
    (∀ i < 10, σ (.n i) = args.getD i 0) ∧ σ (.n 10) = args.getD oqLinks 0 * args.getD oqX 0 ∧
      (∀ c < 7, σ (.n (11 + c)) = sv.getD c 0) ∧ (oqD0 s rounds w).Hv σ ∧
      (∀ o < W.len true, σ (.n (oqA0 s + o)) = W.val true o) ∧
      ∀ o < 5, σ (.n (oqEnd s (oqA0 s) true + o)) =
        (oqGuardV (args.getD oqX 0) (args.getD oqN 0)).getD o 0 := by
  have hA := oqB0_le_A0 s
  have hE : oqEnd s (oqA0 s) true = oqA0 s + W.len true := by rw [← hW]; exact W.oqEnd_eq _ _
  have hB : oqB0 = 18 := rfl
  replace hσ : ∀ i, σ (.n i) = oqIter0F s args sv (oqD0 s rounds w) W i := fun i ↦ hσ (.n i)
  refine ⟨fun i hi ↦ ?_, ?_, fun c hc ↦ ?_, fun i h1 h2 ↦ ?_, fun o ho ↦ ?_, fun o ho ↦ ?_⟩
  · rw [hσ, oqIter0F, ite_pos' (show i < 10 from hi)]
  · rw [hσ, oqIter0F, ite_neg' (by simp), ite_pos' (by rfl)]
  · rw [hσ, oqIter0F, ite_neg' (show ¬ 11 + c < 10 by omega), ite_neg' (show ¬ 11 + c = 10 by omega),
      ite_pos' (show 11 + c < 18 by omega), Nat.add_sub_cancel_left]
  · have h1' : 18 ≤ i := h1
    have h2' : i < oqA0 s := h2
    rw [hσ, oqIter0F, ite_neg' (show ¬ i < 10 by omega), ite_neg' (show ¬ i = 10 by omega),
      ite_neg' (show ¬ i < 18 by omega), ite_pos' h2']
  · rw [hσ, oqIter0F, ite_neg' (show ¬ oqA0 s + o < 10 by omega),
      ite_neg' (show ¬ oqA0 s + o = 10 by omega), ite_neg' (show ¬ oqA0 s + o < 18 by omega),
      ite_neg' (show ¬ oqA0 s + o < oqA0 s by omega), ite_pos' (by rw [hE]; omega),
      Nat.add_sub_cancel_left]
  · rw [hσ, oqIter0F, ite_neg' (show ¬ oqEnd s (oqA0 s) true + o < 10 by omega),
      ite_neg' (show ¬ oqEnd s (oqA0 s) true + o = 10 by omega),
      ite_neg' (show ¬ oqEnd s (oqA0 s) true + o < 18 by omega),
      ite_neg' (show ¬ oqEnd s (oqA0 s) true + o < oqA0 s by omega),
      ite_neg' (show ¬ oqEnd s (oqA0 s) true + o < oqEnd s (oqA0 s) true by omega),
      Nat.add_sub_cancel_left]

/-! ## The iteration -/

/-- **A deeper iteration runs at its honest values**, on an opened position the memory holds: along
`oqLoop0Ev`, popping the position's slot, row and siblings, loading from the region and the
frame's own run. Its events have no call and no `HeapBuf`, and the walk's run. The valuation holds the walk's
honest values and the row's cells. -/
theorem oqIter0_run {s : Oq} (hs : s.RowShape) (hb0 : s.base = 0) (hpd : s.pd = 6 * oqNpw s)
    (hpd24 : s.pd ≤ 24) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ} (hn : n ≤ 2 ^ κ)
    (hcd : cd ≤ 8) {R : ℕ → Prop} {x N links queries zeros coefs tabs cap flags : E}
    {rounds : List FoldRound} {slot tie : ℕ} {w pw : QW} {ra prev bp : E}
    (H : PosOk rd R s cd n queries tabs cap flags (links * x) 0 rounds slot tie w pw ra prev bp)
    (hrl : rounds.length = s.folds) (hrow : w.2.1.length = rowLen s.base s.folds)
    (hR : RoundsAt rd coefs rounds) (hRc : ∀ l < 2 * s.folds, InR R coefs l)
    (Own : ℕ → Prop) (hown : ∀ off < 4 * s.pd + oqNpw s + 3, InR Own ra off)
    (hσ : ∀ v : V, σ v = oqIter0F s
      [x, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags]
      (slotV rd queries n slot tie) (oqD0 s rounds w)
      (posWV rd s cd tabs cap flags tie w pw ra prev bp) v.idx) :
    oqLoopParams.map σ = [x, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags] ∧
      Run rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop0A s) (oqLoop0Ev s σ) []
        (("merkle_slots", [gen ^ slot, gen ^ tie]) :: oqRowE s w.2.1 :: oqSibsE s.pd w.2.2) ∧
      calls (oqLoop0Ev s σ) = [] ∧ allocs σ (oqLoop0Ev s σ) = [] ∧
      allocDsts (oqLoop0Ev s σ) = [] ∧
      addrs (oqLoop0Ev s σ) = [(.n (oqA0 s), .n (oqDig s oqB0))] ∧
      runs (oqLoop0Ev s σ) = [(.n (oqDig s oqB0), 4 * s.pd + oqNpw s + 3)] ∧
      σ (.n (oqA0 s)) = ra ∧
      σ (.n (oqEnd s (oqA0 s) true + 2)) = x * gen + N ∧
      σ (.n (oqEnd s (oqA0 s) true + 4)) = x * gen ∧
      (posWV rd s cd tabs cap flags tie w pw ra prev bp).At σ true (oqA0 s) (oqA0 s) (oqDig s oqB0)
        (oqBd s (oqA0 s) + 4) (oqPv s (oqA0 s)) ∧
      ∀ j < s.I, σ (.n (oqB0 + j)) = (oqD0 s rounds w).cell j := by
  set D := oqD0 s rounds w with hD
  set W := posWV rd s cd tabs cap flags tie w pw ra prev bp with hWdef
  obtain ⟨hpar, h10, hsl, hv, hwv, hgv⟩ := oqIter0F_facts (s := s) (W := W) rfl hσ
  have p : ∀ i < 10, σ (.n i) =
      [x, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags].getD i 0 := hpar
  have p0 : σ (.n oqX) = x := p 0 (by omega)
  have p1 : σ (.n oqN) = N := p 1 (by omega)
  have p2 : σ (.n oqLinks) = links := p 2 (by omega)
  have p3 : σ (.n oqQueries) = queries := p 3 (by omega)
  have p4 : σ (.n oqNLast) = gen ^ (n - 1) := p 4 (by omega)
  have p5 : σ (.n oqZeros) = zeros := p 5 (by omega)
  have p6 : σ (.n oqCoefs) = coefs := p 6 (by omega)
  have p7 : σ (.n oqTabs) = tabs := p 7 (by omega)
  have p8 : σ (.n oqCap) = cap := p 8 (by omega)
  have p9 : σ (.n oqFlags) = flags := p 9 (by omega)
  have h10' : σ (.n 10) = links * x := h10
  have s0 : σ (.n 11) = gen ^ slot := hsl 0 (by omega)
  have s1 : σ (.n 12) = gen ^ tie := hsl 1 (by omega)
  have s5 : σ (.n 16) = queries * gen ^ slot := hsl 5 (by omega)
  have hf1 : 1 ≤ s.folds := by rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hdig := D.oqLeaf_digest hv
  have hx0 : σ (.n (oqX0 s)) = eOfNat w.1 := by
    have h := D.hv_of hv (i := D.ch) D.b_le_ch D.ch_le_v
    rw [D.val_x] at h
    exact h
  have hv0 : σ (.n (oqV0 s)) = qwFold s.base rounds w := by
    have h := D.hv_of hv (i := D.v) (le_trans D.b_le_ch D.ch_le_v) le_rfl
    rw [D.val_v hf1, D.foldVal_eq hs (by show s.base ≠ 1; omega) hrow hrl] at h
    exact h
  have hrowv : ∀ j < s.I, σ (.n (oqB0 + j)) = D.cell j := fun j hj ↦ by
    have hI : D.rowVals.length = s.I := D.rowVals_length
    have hc := D.ch_off
    have hcv := D.ch_le_v
    show σ (.n (D.b + j)) = _
    rw [D.hv_of hv (i := D.b + j) (by omega) (by omega), D.val_row hj]
  -- the walk
  have hat : W.At σ true (oqA0 s) (oqA0 s) (oqDig s oqB0) (oqBd s (oqA0 s) + 4)
      (oqPv s (oqA0 s)) :=
    WV.at_pad hwv (congrArg Prod.fst hdig) (congrArg Prod.snd hdig)
  obtain ⟨hfa', hRk'⟩ := H.walk hl hκ hcd hpd hpd24 Own hown (ld := true) hat (queryV := .n 16)
    (linkV := .n 10) (tieV := .n 12) (tabsV := .n oqTabs) (capV := .n oqCap) (flagsV := .n oqFlags)
    s5 h10' s1 p7 p8 p9
  have hfa : (oqLoop0Fa s).Holds rd σ := hfa'
  have hRk : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop0R s) := hRk'
  have inl : ∀ {p : E} {off : ℕ}, InR R p off → InR (fun i ↦ R i ∨ Own i) p off :=
    fun h ↦ h.mono fun _ ↦ Or.inl
  -- the block before the walk
  have hB0 : BlockOkQ rd σ (InR fun i ↦ R i ∨ Own i) (oqLoop0B s) := by
    unfold oqLoop0B
    refine blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr
      ⟨blockOkQ_append.mpr ⟨blockOkQ_append.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact blockOkQ_cons.mpr ⟨atomOkQ_of_quiet (by show σ _ = σ _ * σ _; rw [h10', p2, p0]) rfl,
        blockOkQ_nil⟩
    · exact oqSlot_block hl hn H.slot_lt H.mark
        (inl (inR_mul_gen (by rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inr (Or.inl rfl))))))
        p3 p4 hsl
    · exact blockOkQ_of_quiet rfl fun a ha ↦ by
        simp only [oqRowT, List.mem_singleton, Stmt.atom.injEq] at ha
        subst ha; trivial
    · exact D.oqLeaf_block hl.free_eq hs hv
    · refine blockOkQ_cons.mpr ⟨atomOkQ_load ?_
        (by rw [s5]; exact inl (inR_mul_gen (H.rq _ (Or.inl rfl)))), blockOkQ_nil⟩
      rw [s5, hx0, loadHolds_mul_gen_pow]
      exact H.pos
    · exact D.oqFold_block hf1 hv (by rw [p6]; exact hR) hrl hx0
        (fun l hl' ↦ by rw [p6]; exact inl (hRc l hl'))
    · refine blockOkQ_cons.mpr ⟨atomOkQ_load ?_ (by
        rw [s5]
        exact inl (inR_mul_gen (by
          rw [Nat.add_comm]; exact H.rq _ (Or.inr (Or.inr (Or.inr rfl)))))), blockOkQ_nil⟩
      rw [s5, hv0, loadHolds_mul_gen_pow, Nat.add_comm]
      exact H.fold
  obtain ⟨hG, g2, g4⟩ := oqGuard_block (rd := rd) (Q := InR fun i ↦ R i ∨ Own i) p0 p1 hgv
  -- the entries
  have hpB : blockPops rd σ (oqLoop0B s) =
      [("merkle_slots", [gen ^ slot, gen ^ tie]), oqRowE s w.2.1] := by
    unfold oqLoop0B
    simp only [blockPops_append, oqSlot_pops, oqRow_pops, blockPops_noWit (oqLeafT_noWit _ _ _),
      blockPops_noWit (oqFoldT_noWit _ _ _ _ _), s0, s1]
    have e : rowPop σ oqB0 s.I = oqRowE s w.2.1 := by
      unfold rowPop oqRowE
      congr 1
      exact List.map_congr_left fun j hj ↦ hrowv j (List.mem_range.mp hj)
    rw [e]
    rfl
  have hpR : blockPops rd σ (oqLoop0R s) = oqSibsE s.pd w.2.2 := by
    rw [oqLoop0R, oqWalkR_pops, oqSibsE]
    refine List.map_congr_left fun l hl' ↦ ?_
    obtain ⟨c0, c1⟩ := hat.sib (List.mem_range.mp hl')
    rw [c0, c1]
    rfl
  have hrun := (Run.block hB0).append ((Run.atom (Q := InR fun i ↦ R i ∨ Own i) hfa
    (fun _ _ _ e ↦ by cases e)).append ((Run.block hRk).append (Run.block hG)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hat.ra, g2, g4, hat, hrowv⟩
  · simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
  · refine hrun.congr (oqLoop0A_eq s).symm rfl rfl ?_
    rw [hpB, hpR, blockPops_noWit (show noWit (oqGuardA _) = true from rfl)]
    simp [Atom.pops, oqLoop0Fa]
  · rw [oqLoop0Ev, calls, List.filterMap_append, List.filterMap_cons_none rfl,
      List.filterMap_append, block_part plainF_call hB0, block_part plainF_call hRk,
      block_part plainF_call hG]
    rfl
  · rw [oqLoop0Ev, allocs, List.filterMap_append, List.filterMap_cons_none rfl,
      List.filterMap_append, block_part (plainF_alloc σ) hB0, block_part (plainF_alloc σ) hRk,
      block_part (plainF_alloc σ) hG]
    rfl
  · rw [oqLoop0Ev, allocDsts, List.filterMap_append, List.filterMap_cons_none rfl,
      List.filterMap_append, block_part plainF_allocDst hB0, block_part plainF_allocDst hRk,
      block_part plainF_allocDst hG]
    rfl
  · rw [oqLoop0Ev, addrs, List.filterMap_append, List.filterMap_cons_some (oqLoop0Fa_addr s),
      List.filterMap_append, block_part plainF_addr hB0, block_part plainF_addr hRk,
      block_part plainF_addr hG]
    rfl
  · rw [oqLoop0Ev, runs, List.filterMap_append, List.filterMap_cons_some (oqLoop0Fa_run s),
      List.filterMap_append, block_part plainF_run hB0, block_part plainF_run hRk,
      block_part plainF_run hG]
    rfl

end
end LeanVM.Guest.B1
