/-
  LeanVM.Guest.B1.Opening.QueriesMainW

  `opening_queries`, its opened positions named: the function's body gives its meaning.
-/

module

import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.Opening.LoopFrames
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `opening_queries`, its opened positions named

`oqMain0_sound` (deeper levels): on a memory image, under a call relation `C ≤ Rel` unfolding at
`V`, a valuation holding the function's body gives `MeaningOpeningQueries` at
`oqsOf … σ V`. The loop's bound `n_iters_g` is hinted: the loop ends (`loop_bound`), so it is
`g^N`, and its `N` iterations hold at their frames (`loopV_frames`), each a path at its index of
`links` (`oqIter0_sound`), which `paths_assemble` chains from `links[0] = 0`.

`oqMain1_sound` (level 0): the same with two paths an iteration (`oqIter1_sound`, the rows by
`level0_rows`' call), after `opening_first`'s (`oqFirst_sound`) when `odd_g = g`, which the
function's branch decides.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {P : Program}

/-- The function's parameters' values, from its arguments. -/
theorem oqMain_args {fm : Fn} (hpm : fm.params = oqMainParams) {σ : Val} {args : List E}
    (hp : fm.params.map σ = args) :
    args = [σ (.n oqMCap), σ (.n oqMFlags), σ (.n oqMCoefs), σ (.n oqMQueries), σ (.n oqMTabs),
      σ (.n oqMN), σ (.n oqMOdd), σ (.n oqMNLast), σ (.n oqMZeros)] := by
  rw [← hp, hpm]; rfl

/-- A loop helper's frame's parameters. -/
theorem oqLoop_params {fl : Fn} (hpl : fl.params = oqLoopParams) {τ : Val} {x Nv : E}
    {rest : List E} (hp : fl.params.map τ = x :: Nv :: rest) :
    τ (.n oqX) = x ∧ τ (.n oqN) = Nv ∧
      rest = [τ (.n oqLinks), τ (.n oqQueries), τ (.n oqNLast), τ (.n oqZeros), τ (.n oqCoefs),
        τ (.n oqTabs), τ (.n oqCap), τ (.n oqFlags)] := by
  rw [hpl] at hp
  simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.symm⟩

/-- The loop's bound is a power of `g` below its order, where its first call holds. -/
theorem oqLoop_count {rd : Reader} {C : CallRel} (hCle : CallRel.Le C (P.Rel rd)) {loop : FnId}
    {fl : Fn} (hfl : P.find? loop = some fl) (hpl : fl.params = oqLoopParams) {A : List Stmt}
    {g : ℕ} (hbl : fl.body = A ⧺ oqNextT g loop) (hA : FlatC A)
    (hsub : ∀ a, a ∈ oqGuardA g → a ∈ A) {Nv : E} {rest : List E}
    (hcall : 1 + Nv ≠ 0 → C loop (1 :: Nv :: rest) []) :
    ∃ N < ordG, Nv = gen ^ N := by
  by_cases h1 : 1 + Nv = 0
  · exact ⟨0, by decide, by rw [pow_zero]; exact (e_add_eq_zero_iff.mp h1).symm⟩
  · obtain ⟨d, hd⟩ := hCle _ _ _ (hcall h1)
    obtain ⟨m, hm⟩ := loop_bound hfl (A := A) (c := g + 2) (args := oqNextArgs g)
      (by rw [hbl]; rfl) hA (fun C' τ x hp hA' ↦ oqGuard_hc hpl hp hA' hsub) d 1 hd
    exact ⟨(m + 1) % ordG, Nat.mod_lt _ (by decide), by
      rw [← gen_pow_mod_ordG, ← hm, one_mul]⟩

/-- **`opening_queries` deeper is sound with its paths named** (`base = 0`). -/
theorem oqMain0_sound {sh : OqShape} (hs : sh.oq.RowShape) (hb0 : sh.base = 0)
    (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24) {row rows : List FnId}
    {name loop first : FnId} {fm fl : Fn}
    (hfm : P.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT sh.oq first loop)
    (hfl : P.find? loop = some fl) (hpl : fl.params = oqLoopParams)
    (hbl : fl.body = oqLoop0T sh.oq loop) :
    opening_queries_sound_SpecP P row rows name loop first sh := by
  intro cd n hcd hcd8 hn1 hn κ hκ L rd hrd C V hU hCle fm' σ args rets hfm' hp hh hnl
    hrecs hT
  rw [hfm] at hfm'
  cases hfm'
  have hargs := oqMain_args hpm hp
  subst hargs
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hnl hrecs hT
  set s := sh.oq with hsd
  have hsb : s.base ≠ 1 := by show sh.base ≠ 1; omega
  -- the function's body
  rw [hbm, oqMainT, holdsList_append] at hh
  simp only [oqMainA, hsb, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList,
    Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hh
  obtain ⟨-, -, -, h12, hl12, h13, h14, h15, -, hcall, hret⟩ := hh
  have hlinks0 : LoadHolds rd (σ (.n 11)) 0 0 := by rw [h12, word_zero] at hl12; exact hl12
  have hflat := oqLoop0A_flat s
  have hsub : ∀ a, a ∈ oqGuardA (oqEnd s (oqA0 s) false) → a ∈ oqLoop0A s := fun a h ↦ by
    unfold oqLoop0A; exact List.mem_append_right _ h
  have hcall' : 1 + σ (.n oqMN) ≠ 0 → C loop (1 :: σ (.n oqMN) :: [σ (.n 11), σ (.n oqMQueries),
      σ (.n oqMNLast), σ (.n oqMZeros), σ (.n oqMCoefs), σ (.n oqMTabs), σ (.n oqMCap),
      σ (.n oqMFlags)]) [] := fun hne ↦ by
    have := hcall (by rw [h14, h13, word_one]; exact hne)
    rwa [h15, word_one] at this
  -- the loop's count
  obtain ⟨N, hNo, hN⟩ := oqLoop_count hCle hfl hpl (by rw [hbl]; rfl) (flatC_of_flat hflat) hsub
    hcall'
  -- the iterations' frames
  have hfr := loopV_frames hU hfl (A := oqLoop0A s) (c := oqEnd s (oqA0 s) false + 2)
    (args := oqNextArgs (oqEnd s (oqA0 s) false)) (by rw [hbl]; rfl) (flatC_of_flat hflat)
    (fun τ x hp hA ↦ oqGuard_hc hpl hp hA hsub) hN hNo (fun hN0 ↦ hcall' (by
      rw [hN]
      intro h0
      have := (gen_pow_eq_one_iff hNo).mp (e_add_eq_zero_iff.mp h0).symm
      omega))
  have hws : oqsOf s 0 row rows first loop N rd σ V =
      (List.range N).map fun j ↦ oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) []) :=
    oqsOf_zero hsb _ _ _ _ _ _ _ _
  have hla : oqLoopArgs s σ = [σ (.n oqMN), σ (.n 11), σ (.n oqMQueries), σ (.n oqMNLast),
      σ (.n oqMZeros), σ (.n oqMCoefs), σ (.n oqMTabs), σ (.n oqMCap), σ (.n oqMFlags)] := by
    simp [oqLoopArgs, oqMLoopLinks, hsb]
  refine ⟨N, 0, ?_⟩
  rw [hws]
  have hlen : ((List.range N).map fun j ↦
      oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) [])).length = N := by simp
  have hall : ∀ k < ((List.range N).map fun j ↦
      oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) [])).length,
      ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
        RoundsAt rd (σ (.n oqMCoefs)) rounds ∧
        PathAt sh cd n rd (σ (.n oqMCap)) (σ (.n oqMFlags)) (σ (.n oqMQueries))
          (σ (.n oqMZeros)) (σ (.n 11)) rounds (oqMark 0 k) k slot
          (((List.range N).map fun j ↦
            oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) [])).getD k default) := by
    intro k hk
    rw [hlen] at hk
    have hg : ((List.range N).map fun j ↦
        oqQueryW s rd (V loop (gen ^ j :: oqLoopArgs s σ) [])).getD k default =
        oqQueryW s rd (V loop (gen ^ k :: oqLoopArgs s σ) []) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hg, hla]
    obtain ⟨hpk, hAk⟩ := hfr k hk
    obtain ⟨e0, -, er⟩ := oqLoop_params hpl hpk
    simp only [List.cons.injEq, and_true] at er
    obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9⟩ := er
    have := oqIter0_sound hκ hrd hs hb0 hpd hpd24 hcd8 hn1 hn (hAk.blockOk hflat)
      (by rw [← r4]; exact hnl) (by rw [← r3]; exact hrecs) (by rw [← r7]; exact hT)
      (lk := σ (.n 11)) (k := k) (by rw [← r2, e0])
    rw [e0] at this
    rw [show oqMark 0 k = gen ^ k by simp [oqMark]]
    rwa [← r6, ← r8, ← r9, ← r3, ← r5] at this
  obtain ⟨rounds, slots, hrl, hsl, hfirst, hopen, htied⟩ := paths_assemble hlinks0 hall
  exact ⟨hret.symm, hN, hNo, fun h1 ↦ absurd h1 (by omega), Nat.zero_le _,
    by rw [hlen]; simp [oqCount, hb0], rounds, slots, hrl, hsl, hfirst, hopen, htied⟩

/-! ## Level 0 -/

/-- A dispatch on `zeros` over the level-0 rows' functions calls the arm `gLog7 zeros`. -/
theorem l0_dispatch {C : CallRel} {σ : Val} {fs : List FnId}
    (hlen : fs.length = l0Zeros) {x : V} {args rets : List V}
    (h : ∃ (j : ℕ) (h : j < fs.length), σ x = ofK (addressOfIndex j) ∧
      C fs[j] (args.map σ) (rets.map σ)) :
    gLog7 (σ x) < l0Zeros ∧ σ x = gen ^ gLog7 (σ x) ∧
      C (fs.getD (gLog7 (σ x)) 1) (args.map σ) (rets.map σ) := by
  obtain ⟨j, hj, hx, hc⟩ := h
  have hj32 : j < l0Zeros := hlen ▸ hj
  have hg : σ x = gen ^ j := by rw [hx, gen_pow_eq_ofK]
  have hl : gLog7 (σ x) = j := by
    rw [hg]; exact gLog7_gen_pow (lt_trans hj32 (by decide))
  rw [hl]
  exact ⟨hj32, hg, by rw [List.getD_eq_getElem _ _ hj]; exact hc⟩

/-- **A level-0 iteration** (`base = 1`): its body, with the rows' functions, gives its two paths at
the indices `k` and `k + 1` of the links `lk`, its link `links·x² = lk·g^k`, marked `x²` and
`x²·g`. -/
theorem oqIter1_sound {κ : ℕ} {L : MemoryImage κ} {rd : Reader} {σ : Val} (hκ : κ ≤ 32)
    (hrd : rd = L.read) {sh : OqShape}
    (hb1 : sh.base = 1) (hf6 : sh.folds = 6) (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24)
    {cd n : ℕ} (hcd8 : cd ≤ 8) (hn1 : 1 ≤ n) (hn : n < 2 ^ 32) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP P rd C V) {row rows : List FnId} (hL0 : L0All P row rows)
    (hA : BlockOkC C rd σ (oqLoop1A sh.oq rows)) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hrecs : QueryRecsOk rd (σ (.n oqQueries)) n (sh.pd + cd) cd)
    (hT : SplitTabs rd (σ (.n oqTabs))) {lk : E} {k : ℕ}
    (hlk : σ (.n oqLinks) * σ (.n oqX) * σ (.n oqX) = lk * gen ^ k) :
    (∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd (σ (.n oqCoefs)) rounds ∧
      PathAt sh cd n rd (σ (.n oqCap)) (σ (.n oqFlags)) (σ (.n oqQueries)) (σ (.n oqZeros)) lk
        rounds (σ (.n oqX) * σ (.n oqX)) k slot ((oqIterOf sh.oq rows rd V σ).getD 0 default)) ∧
    ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd (σ (.n oqCoefs)) rounds ∧
      PathAt sh cd n rd (σ (.n oqCap)) (σ (.n oqFlags)) (σ (.n oqQueries)) (σ (.n oqZeros)) lk
        rounds (σ (.n oqX) * σ (.n oqX) * gen) (k + 1) slot ((oqIterOf sh.oq rows rd V σ).getD 1 default) := by
  set s := sh.oq with hsd
  have hsb : s.base = 1 := hb1
  have hmem : ∀ {a : Stmt} {l : List Stmt}, a ∈ l → (∀ b, b ∈ l → b ∈ oqLoop1A s rows) →
      a ∈ oqLoop1A s rows := fun h hl ↦ hl _ h
  -- the slots
  obtain ⟨slA, hslA, hqA, hmkA⟩ := oqSlot_sound hκ hrd hn1 hn (k := 13) (mark := .n 12)
    (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
  obtain ⟨slB, hslB, hqB, hmkB⟩ := oqSlotG_sound hκ hrd hn1 hn (k := 19) (link := .n 12)
    (fun a ha ↦ hA.atom (by unfold oqLoop1A; simp only [List.mem_append]; tauto)) hnl
  have h12 : σ (.n 12) = σ (.n oqX) * σ (.n oqX) :=
    hA.atom (a := .mul (.n 12) (.n oqX) (.n oqX)) (by unfold oqLoop1A; simp)
  rw [h12] at hmkA hmkB
  -- the rows
  have hd := hA.dispatch (x := .n oqZeros) (fs := rows) (args := [.n oqCoefs, .n 18, .n 24])
    (rets := [.n 27, .n 28, .n 29, .n 30]) (by unfold oqLoop1A; simp)
  obtain ⟨hz32, hzg, hcall⟩ := l0_dispatch hL0.rows_len hd
  obtain ⟨x0, v0, x1, v1, hx0, hv0, hx1, hv1, hr0, hr1⟩ :=
    l0Rows_call hU (lt_of_lt_of_le hz32 (by decide)) (hL0.fns _ hz32) hcall
  -- the walks
  have hWa : BlockOk rd σ (oqWalkT s (.n 18) (.n 11) (oqPv s oqAa) (.n 14) (.n oqTabs)
      (.n oqCap) (.n oqFlags) true 0 27 (oqBd s oqAa + 4) oqAa true) :=
    (hA.mono fun a ha ↦ by unfold oqLoop1A; simp only [List.mem_append]; tauto).blockOk
      (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hWb : BlockOk rd σ (oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap)
      (.n oqFlags) false 1 29 (oqBd s oqAa + 4) (oqAb s) false) :=
    (hA.mono fun a ha ↦ by unfold oqLoop1A; simp only [List.mem_append]; tauto).blockOk
      (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  obtain ⟨hpad, hz⟩ := oqPad_values (fun a ha ↦ hWa.atom (oqWalkT_mem_pad ha))
  have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
    hA.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop1A; simp)
  have h11 : σ (.n 11) = σ (.n 10) * σ (.n oqX) :=
    hA.atom (a := .mul (.n 11) (.n 10) (.n oqX)) (by unfold oqLoop1A; simp)
  have hl11 : σ (.n 11) = lk * gen ^ k := by rw [h11, h10, hlk]
  rw [oqIterOf_one hsb]
  refine ⟨?_, ?_⟩
  · exact oqPath1_sound (lo := 0) hκ hrd hb1 hf6 hpd hpd24 hcd8 hWa (hWa.atom oqWalkT_mem_prev) hpad hz hT
      hslA hrecs hqA hmkA hx0 hv0 hz32 hzg hr0 hl11
  · -- the second path's previous run is the first's, whose address the first stored at `link[1]`
    exact oqPath1_sound hκ hrd hb1 hf6 hpd hpd24 hcd8 hWb (hWa.atom oqWalkT_mem_store) hpad hz hT hslB
      hrecs hqB hmkB hx1 hv1 hz32 hzg hr1 hl11

/-- **`opening_first`** (level 0, the odd first query): a call of it gives its path at index `0`
of its links, which mark its query. -/
theorem oqFirst_sound {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hκ : κ ≤ 32)
    (hrd : rd = L.read) {sh : OqShape}
    (hb1 : sh.base = 1) (hf6 : sh.folds = 6) (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24)
    {cd n : ℕ} (hcd8 : cd ≤ 8) (hn1 : 1 ≤ n) (hn : n < 2 ^ 32) {C : CallRel} {V : FrameMap}
    (hU : UnfoldsVP P rd C V) {row rows : List FnId} (hL0 : L0All P row rows) {first : FnId}
    {ff : Fn} (hff : P.find? first = some ff) (hpf : ff.params = oqFirstParams)
    (hbf : ff.body = oqFirstT sh.oq row) {cap flags coefs queries links tabs nLast zeros : E}
    (hc : C first [cap, flags, coefs, queries, links, tabs, nLast, zeros] [])
    (hnl : nLast = gen ^ (n - 1)) (hrecs : QueryRecsOk rd queries n (sh.pd + cd) cd)
    (hT : SplitTabs rd tabs) :
    ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
      RoundsAt rd coefs rounds ∧
      PathAt sh cd n rd cap flags queries zeros links rounds 0 0 slot
        (oqFirstW sh.oq row rd V
          (V first [cap, flags, coefs, queries, links, tabs, nLast, zeros] [])) := by
  set s := sh.oq with hsd
  obtain ⟨fn, hfn, hp, hh⟩ := hU _ _ _ hc
  rw [hff] at hfn
  cases hfn
  set σ := V first [cap, flags, coefs, queries, links, tabs, nLast, zeros] [] with hσ
  rw [hpf] at hp
  simp only [oqFirstParams, List.range, List.range.loop, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at hp
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := hp
  rw [hbf, oqFirstT_eq, holdsList_append, holdsList_flatC (oqFirstA_flatC s row)] at hh
  obtain ⟨hA, -⟩ := hh
  obtain ⟨sl, hsl, hq, hmk⟩ := oqSlotZ_sound hκ hrd hn1 hn (k := 8)
    (fun a ha ↦ hA.atom (by unfold oqFirstA; simp only [List.mem_append]; tauto))
    (by rw [p6]; exact hnl)
  have hd := hA.dispatch (x := .n oqFZeros) (fs := row) (args := [.n oqFCoefs, .n 13])
    (rets := [.n 15, .n 16]) (by unfold oqFirstA; simp)
  obtain ⟨hz32, hzg, hcall⟩ := l0_dispatch hL0.row_len hd
  obtain ⟨x, v, hx, hv, hr⟩ :=
    l0Row_call hU (lt_of_lt_of_le hz32 (by decide)) (hL0.fns _ hz32) hcall
  have hW : BlockOk rd σ (oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs)
      (.n oqFCap) (.n oqFFlags) true 0 15 (oqBd s oqAf + 4) oqAf true) :=
    (hA.mono fun a ha ↦ by unfold oqFirstA; simp only [List.mem_append]; tauto).blockOk
      (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  obtain ⟨hpad, hz⟩ := oqPad_values (fun a ha ↦ hW.atom (oqWalkT_mem_pad ha))
  have := oqPath1_sound hκ hrd hb1 hf6 hpd hpd24 hcd8 hW (hW.atom oqWalkT_mem_prev) hpad hz
    (by rw [p5]; exact hT) hsl
    (by rw [p3]; exact hrecs) hq hmk hx hv hz32 hzg hr (lk := σ (.n oqFLinks)) (k := 0)
    (by rw [pow_zero, mul_one])
  rw [Nat.add_zero] at this
  rw [← p0, ← p1, ← p2, ← p3, ← p4, ← p7]
  exact this

/-- At level 0 the paths by index: the odd first query's, then the iterations' pairs. -/
theorem oqsOf_one_getD {s : Oq} (hb : s.base = 1) {odd : ℕ} (hodd : odd ≤ 1) (row rows : List FnId)
    (first loop : FnId) (N : ℕ) (rd : Reader) (σ : Val) (V : FrameMap) :
    (oqsOf s odd row rows first loop N rd σ V).length = odd + 2 * N ∧
    (odd = 1 → (oqsOf s odd row rows first loop N rd σ V).getD 0 default =
      oqFirstW s row rd V (V first (oqFirstArgs σ) [])) ∧
    ∀ j < N, ∀ i < 2, (oqsOf s odd row rows first loop N rd σ V).getD (odd + 2 * j + i) default =
      (oqIterOf s rows rd V (V loop (gen ^ j :: oqLoopArgs s σ) [])).getD i default := by
  have hp := pairs_getD
    (fun j ↦ oqQuery1W s rd (V loop (gen ^ j :: oqLoopArgs s σ) [] (.n 18))
      (l0Row (gLog7 (V loop (gen ^ j :: oqLoopArgs s σ) [] (.n oqZeros))) 3
        (oqRowsFrame rows V (V loop (gen ^ j :: oqLoopArgs s σ) []))) oqAa
      (V loop (gen ^ j :: oqLoopArgs s σ) []))
    (fun j ↦ oqQuery1W s rd (V loop (gen ^ j :: oqLoopArgs s σ) [] (.n 24))
      (l0Row (gLog7 (V loop (gen ^ j :: oqLoopArgs s σ) [] (.n oqZeros)))
        (l0B1 (gLog7 (V loop (gen ^ j :: oqLoopArgs s σ) [] (.n oqZeros))))
        (oqRowsFrame rows V (V loop (gen ^ j :: oqLoopArgs s σ) []))) (oqAb s)
      (V loop (gen ^ j :: oqLoopArgs s σ) [])) N
  obtain ⟨hl, hg⟩ := hp
  unfold oqsOf
  simp only [oqIterOf_one hb]
  have hi : ∀ j < N, ∀ i < 2, ∀ a b : QW, ([a, b] : List QW).getD i default =
      if i = 0 then a else b := fun j _ i hi a b ↦ by interval_cases i <;> rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hodd with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte, List.nil_append, Nat.zero_add]
    refine ⟨hl, fun h ↦ absurd h (by decide), fun j hj i hi2 ↦ ?_⟩
    obtain ⟨g0, g1⟩ := hg j hj
    interval_cases i
    · rw [Nat.add_zero, g0]; rfl
    · rw [g1]; rfl
  · simp only [↓reduceIte]
    refine ⟨by rw [List.length_append, hl]; simp, fun _ ↦ rfl, fun j hj i hi2 ↦ ?_⟩
    obtain ⟨g0, g1⟩ := hg j hj
    rw [show 1 + 2 * j + i = (2 * j + i) + 1 by omega, List.cons_append, List.nil_append,
      List.getD_cons_succ]
    interval_cases i
    · rw [Nat.add_zero, g0]; rfl
    · rw [g1]; rfl

/-- **`opening_queries` at level 0 is sound with its paths named** (`base = 1`). -/
theorem oqMain1_sound {sh : OqShape} (hb1 : sh.base = 1) (hf6 : sh.folds = 6)
    (hpd : sh.pd = 6 * (sh.pd / 6)) (hpd24 : sh.pd ≤ 24) {row rows : List FnId}
    (hL0 : L0All P row rows) {name loop first : FnId} {fm fl ff : Fn}
    (hfm : P.find? name = some fm) (hpm : fm.params = oqMainParams)
    (hbm : fm.body = oqMainT sh.oq first loop)
    (hfl : P.find? loop = some fl) (hpl : fl.params = oqLoopParams)
    (hbl : fl.body = oqLoop1T sh.oq rows loop)
    (hff : P.find? first = some ff) (hpf : ff.params = oqFirstParams)
    (hbf : ff.body = oqFirstT sh.oq row) :
    opening_queries_sound_SpecP P row rows name loop first sh := by
  intro cd n hcd hcd8 hn1 hn κ hκ L rd hrd C V hU hCle fm' σ args rets hfm' hp hh hnl
    hrecs hT
  rw [hfm] at hfm'
  cases hfm'
  have hargs := oqMain_args hpm hp
  subst hargs
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hnl hrecs hT
  set s := sh.oq with hsd
  have hsb : s.base = 1 := hb1
  -- the function's body
  rw [hbm, oqMainT, holdsList_append] at hh
  simp only [oqMainA, hsb, ↓reduceIte, oqMK, oqMCallArgs, oqMLoopLinks, Stmt.HoldsList,
    Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hh
  obtain ⟨-, -, -, -, -, -, h15, hl15, h16, h17, -, hzero, hnz⟩ := hh
  have hlinks0 : LoadHolds rd (σ (.n 14)) 0 0 := by rw [h15, word_zero] at hl15; exact hl15
  -- the branch on `odd_g`
  have hodd : ∃ odd ≤ 1, σ (.n oqMOdd) = gen ^ odd ∧
      (odd = 1 → C first (oqFirstArgs σ) []) ∧
      σ (.n 19) = σ (.n 14) * σ (.n oqMOdd) ∧
      (1 + σ (.n oqMN) ≠ 0 → C loop (1 :: σ (.n oqMN) :: [σ (.n 19), σ (.n oqMQueries),
        σ (.n oqMNLast), σ (.n oqMZeros), σ (.n oqMCoefs), σ (.n oqMTabs), σ (.n oqMCap),
        σ (.n oqMFlags)]) []) ∧ rets = [] := by
    by_cases h0 : σ (.n 17) = 0
    · obtain ⟨h19, h20, h21, h22, -, hcall, hret⟩ := hzero h0
      rw [h17, h16, word_one] at h0
      refine ⟨0, by decide, by rw [pow_zero]; exact e_add_eq_zero_iff.mp h0,
        fun h ↦ absurd h (by decide), h19, fun hne ↦ ?_, hret.symm⟩
      have := hcall (by rw [h21, h20, word_one]; exact hne)
      rwa [h22, word_one] at this
    · obtain ⟨h18, hass, hfirst, h19, h20, h21, h22, -, hcall, hret⟩ := hnz h0
      rw [h18, word_gen] at hass
      refine ⟨1, le_rfl, by rw [pow_one]; exact e_add_eq_zero_iff.mp hass, fun _ ↦ hfirst, h19,
        fun hne ↦ ?_, hret.symm⟩
      have := hcall (by rw [h21, h20, word_one]; exact hne)
      rwa [h22, word_one] at this
  obtain ⟨odd, hodd1, hoddG, hfirst, h19, hcall', hret⟩ := hodd
  have hflat := oqLoop1A_flatC s rows
  have hsub : ∀ a, a ∈ oqGuardA (oqEnd s (oqAbt s) false) → a ∈ oqLoop1A s rows := fun a h ↦ by
    unfold oqLoop1A; exact List.mem_append_right _ h
  obtain ⟨N, hNo, hN⟩ := oqLoop_count hCle hfl hpl (by rw [hbl]; rfl) hflat hsub hcall'
  have hfr := loopV_frames hU hfl (A := oqLoop1A s rows) (c := oqEnd s (oqAbt s) false + 2)
    (args := oqNextArgs (oqEnd s (oqAbt s) false)) (by rw [hbl]; rfl) hflat
    (fun τ x hp hA ↦ oqGuard_hc hpl hp hA hsub) hN hNo (fun hN0 ↦ hcall' (by
      rw [hN]
      intro h0
      have := (gen_pow_eq_one_iff hNo).mp (e_add_eq_zero_iff.mp h0).symm
      omega))
  have hla : oqLoopArgs s σ = [σ (.n oqMN), σ (.n 19), σ (.n oqMQueries), σ (.n oqMNLast),
      σ (.n oqMZeros), σ (.n oqMCoefs), σ (.n oqMTabs), σ (.n oqMCap), σ (.n oqMFlags)] := by
    simp [oqLoopArgs, oqMLoopLinks, hsb]
  obtain ⟨hlen, hg0, hgj⟩ := oqsOf_one_getD hsb hodd1 row rows first loop N rd σ V
  refine ⟨N, odd, ?_⟩
  have hall : ∀ k < (oqsOf s odd row rows first loop N rd σ V).length,
      ∃ (rounds : List FoldRound) (slot : ℕ), rounds.length = sh.folds ∧
        RoundsAt rd (σ (.n oqMCoefs)) rounds ∧
        PathAt sh cd n rd (σ (.n oqMCap)) (σ (.n oqMFlags)) (σ (.n oqMQueries))
          (σ (.n oqMZeros)) (σ (.n 14)) rounds (oqMark odd k) k slot
          ((oqsOf s odd row rows first loop N rd σ V).getD k default) := by
    intro k hk
    rw [hlen] at hk
    by_cases hko : k < odd
    · -- the odd first query
      obtain rfl : odd = 1 := by omega
      obtain rfl : k = 0 := by omega
      rw [hg0 rfl, show oqMark 1 0 = 0 by simp [oqMark]]
      exact oqFirst_sound hκ hrd hb1 hf6 hpd hpd24 hcd8 hn1 hn hU hL0 hff hpf hbf (hfirst rfl) hnl
        hrecs hT
    · -- an iteration's query
      obtain ⟨j, i, hi, rfl⟩ : ∃ j i, i < 2 ∧ k = odd + 2 * j + i :=
        ⟨(k - odd) / 2, (k - odd) % 2, Nat.mod_lt _ (by decide), by omega⟩
      have hj : j < N := by omega
      rw [hgj j hj i hi, hla]
      obtain ⟨hpk, hAk⟩ := hfr j hj
      obtain ⟨e0, -, er⟩ := oqLoop_params hpl hpk
      simp only [List.cons.injEq, and_true] at er
      obtain ⟨r2, r3, r4, r5, r6, r7, r8, r9⟩ := er
      have hit := oqIter1_sound hκ hrd hb1 hf6 hpd hpd24 hcd8 hn1 hn hU hL0 hAk
        (by rw [← r4]; exact hnl) (by rw [← r3]; exact hrecs) (by rw [← r7]; exact hT)
        (lk := σ (.n 14)) (k := odd + 2 * j) (by
          rw [← r2, e0, h19, hoddG, pow_add, show 2 * j = j + j by omega, pow_add]; ring)
      rw [← r6, ← r8, ← r9, ← r3, ← r5, e0, ← pow_add, ← pow_succ] at hit
      interval_cases i
      · rw [show oqMark odd (odd + 2 * j + 0) = gen ^ (j + j) by
          simp only [oqMark, show ¬(odd + 2 * j + 0 < odd) by omega, ↓reduceIte]; congr 1; omega]
        exact hit.1
      · rw [show oqMark odd (odd + 2 * j + 1) = gen ^ (j + j + 1) by
          simp only [oqMark, show ¬(odd + 2 * j + 1 < odd) by omega, ↓reduceIte]; congr 1; omega]
        exact hit.2
  obtain ⟨rounds, slots, hrl, hsl, hfst, hopen, htied⟩ := paths_assemble hlinks0 hall
  exact ⟨hret, hN, hNo, fun _ ↦ hoddG, by rw [hb1]; exact hodd1,
    by rw [hlen]; simp [oqCount, hb1], rounds, slots, hrl, hsl, hfst, hopen, htied⟩

end
end LeanVM.Guest.B1
