/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.Sub

  The paths a loop of `opening_queries` opens from an iteration on.
-/

module

public import LeanVM.Guest.CoreMode.Fn.opening_queries.OqQDefs
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
import LeanVM.Guest.B1.Opening.Level
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.Opening.QueriesMainW
import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Bits.QueryWindowsHonest
import LeanVM.Guest.B1.Opening.Level0Fns
import LeanVM.Guest.B1.Opening.QueriesFns
import LeanVM.Guest.Value.Bits
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The paths a loop opens from an iteration on

* `runHolds_cd`: a run reads the same cells at any cap depth its position fits;
* `pos_lt_of_recs`: a record's position, its window pointer read, fits the level;
* `loopV_frames_from`: a guarded loop called at `g^i` holds at the frames of its iterations from `i` on;
* `paths_chain`: paths at consecutive indices of `links` open marked queries at strictly increasing positions, every
  run at the first index below them;
* **`oq_sub`**: the iterations `i, …, N - 1` of a loop of `opening_queries` open `c·(N - i)` marked queries at
  strictly increasing positions, `c` paths an iteration (`oqC`), the first two iteration `i`'s own records, every
  run at its link cell `links·x^c` below them.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

public section

/-! ## A run at another cap depth -/

/-- A run's window `j ≤ pd / 6` of a position that fits both cap depths: the cap leaf's index window is the bits
above `pd`, the others six bits each. -/
theorem qwVal_cd {pd cd cd' q j : ℕ} (hq : q < 2 ^ (pd + cd)) (hq' : q < 2 ^ (pd + cd'))
    (hj : j ≤ pd / 6) : qwVal (pd + cd) cd q j = qwVal (pd + cd') cd' q j := by
  rcases Nat.lt_or_ge j (pd / 6) with h | h
  · rw [qwVal_path (by rw [qwNp_add]; exact h), qwVal_path (by rw [qwNp_add]; exact h)]
  · obtain rfl : j = pd / 6 := le_antisymm hj h
    have e : ∀ c, q < 2 ^ (pd + c) → qwVal (pd + c) c q (pd / 6) = q / 2 ^ pd := fun c hc ↦ by
      rw [← qwNp_add pd c, qwVal_cap (Nat.le_add_left _ _) hc, Nat.add_sub_cancel]
    rw [e cd hq, e cd' hq']

theorem runHolds_cd_of {rd : Reader} {v : E} {pd cd cd' : ℕ} {w0 : QW} (hq : w0.1 < 2 ^ (pd + cd))
    (hq' : w0.1 < 2 ^ (pd + cd')) (h : RunHolds rd v pd cd w0) : RunHolds rd v pd cd' w0 :=
  ⟨h.1, fun off u hu ↦ by
    obtain ⟨h1, h2, h3⟩ := h.2 off u hu
    exact ⟨h1, h2, fun j hj ho ↦ by rw [← qwVal_cd hq hq' hj]; exact h3 j hj ho⟩⟩

/-- **A run at another cap depth**: a run of a position fitting both depths holds at either. -/
theorem runHolds_cd {rd : Reader} {v : E} {pd cd cd' : ℕ} {w0 : QW} (hq : w0.1 < 2 ^ (pd + cd))
    (hq' : w0.1 < 2 ^ (pd + cd')) : RunHolds rd v pd cd w0 ↔ RunHolds rd v pd cd' w0 :=
  ⟨runHolds_cd_of hq hq', runHolds_cd_of hq' hq⟩

/-- **A record's position fits its level**: the position `q < 2^64` of record `s < n`, whose window pointer is
read, is below `2^(pd + cd)`. -/
theorem pos_lt_of_recs {rd : Reader} {Q bp : E} {n pd cd s q : ℕ} (hrecs : QueryRecsOk rd Q n (pd + cd) cd)
    (hd : pd + cd ≤ 64) (hs : s < n) (hbp : LoadHolds rd Q (qWins + s) bp) (hq : q < 2 ^ 64)
    (hx : LoadHolds rd Q s (eOfNat q)) : q < 2 ^ (pd + cd) := by
  obtain ⟨q', hq', e, -⟩ := hrecs s hs _ bp hx hbp
  rwa [eOfNat_inj hq (lt_of_lt_of_le hq' (Nat.pow_le_pow_right (by norm_num) hd)) e]

/-! ## A loop from an iteration on -/

/-- **A guarded loop's iterations from `i` on hold at their frames**: under a call relation unfolding at `V`, a
call of the loop at `g^i` with the bound `N_v = g^N` has its iterations `i ≤ j < N` at the frames
`V f (g^j :: N_v :: rest) []`. -/
theorem loopV_frames_from {P : Program} {rd : Reader} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {A : List Stmt} {c : ℕ} {args : List Core.V}
    (hb : fn.body = A ⧺ [.callIf (.n c) f args, .ret []]) (hA : FlatC A) {Nv : E} {rest : List E}
    (hc : ∀ (τ : Val) (x : E), fn.params.map τ = x :: Nv :: rest → BlockOkC C rd τ A →
      τ (.n c) = x * gen + Nv ∧ args.map τ = x * gen :: Nv :: rest)
    {i N : ℕ} (hN : Nv = gen ^ N) (hNo : N < ordG) (hi : C f (gen ^ i :: Nv :: rest) []) :
    ∀ j, i ≤ j → j < N → fn.params.map (V f (gen ^ j :: Nv :: rest) []) = gen ^ j :: Nv :: rest ∧
      BlockOkC C rd (V f (gen ^ j :: Nv :: rest) []) A := by
  have unf : ∀ j, C f (gen ^ j :: Nv :: rest) [] →
      fn.params.map (V f (gen ^ j :: Nv :: rest) []) = gen ^ j :: Nv :: rest ∧
      BlockOkC C rd (V f (gen ^ j :: Nv :: rest) []) A ∧
      (V f (gen ^ j :: Nv :: rest) [] (.n c) ≠ 0 →
        C f (args.map (V f (gen ^ j :: Nv :: rest) [])) []) := by
    intro j hC
    obtain ⟨fn', hf', hp, hh⟩ := hU _ _ _ hC
    rw [hf] at hf'
    cases hf'
    rw [hb, holdsList_append, holdsList_flatC hA] at hh
    obtain ⟨hall, h⟩ := hh
    simp only [Stmt.HoldsList, Stmt.Holds] at h
    exact ⟨hp, hall, h.2.1⟩
  have calls : ∀ j, i ≤ j → j < N → C f (gen ^ j :: Nv :: rest) [] := by
    intro j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ ↦ hi
    | succ j _ ih =>
      intro hj
      obtain ⟨hp, hall, hcall⟩ := unf j (ih (by omega))
      obtain ⟨e1, e2⟩ := hc _ _ hp hall
      have := hcall (by
        rw [e1, hN, ← pow_succ]
        intro h
        have := gen_pow_inj (lt_trans (show j + 1 < N by omega) hNo) hNo (e_add_eq_zero_iff.mp h)
        omega)
      rwa [e2, ← pow_succ] at this
  intro j hij hj
  obtain ⟨hp, hall, -⟩ := unf j (calls j hij hj)
  exact ⟨hp, hall⟩

/-! ## Paths at consecutive indices -/

/-- **Paths at consecutive indices open increasing positions**: paths at the indices `b + m`, `m < D`, of `links`
open marked queries at their witnesses' positions, which increase strictly, and every run at `links[b]` is below
the first. -/
theorem paths_chain {sh : OqShape} {cd n : ℕ} {rd : Reader} {capL flagsL queries zeros links : E}
    (hd : sh.pd + cd ≤ 64) {b D : ℕ} {W : ℕ → QW}
    (hall : ∀ m < D, ∃ (rounds : List FoldRound) (slot : ℕ),
      PathAt sh cd n rd capL flagsL queries zeros links rounds (b + m) slot (W m)) :
    ∃ sl : ℕ → ℕ,
      (∀ m < D, sl m < n ∧ CoreMode.Mk rd queries (sl m) ∧ CoreMode.posOf rd queries (sl m) = (W m).1) ∧
      (∀ m m', m < m' → m' < D → (W m).1 < (W m').1) ∧
      (0 < D → ∀ v, LoadHolds rd links b v → ∀ w0 : QW, w0.1 < 2 ^ (sh.pd + cd) →
        RunHolds rd v sh.pd cd w0 → w0.1 < (W 0).1) := by
  choose! rs sl hsl using hall
  have hpos : ∀ m < D, CoreMode.posOf rd queries (sl m) = (W m).1 := fun m hm ↦ by
    obtain ⟨⟨-, hq, hx, -⟩, -⟩ := hsl m hm
    unfold CoreMode.posOf
    exact recPos_of_load (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hd))
      ((loadHolds_mul_gen_pow _ _ _ _ _).mpr (by rw [Nat.add_zero]; exact hx))
  -- path `m + 1` reads the run path `m` stored, and is tied to it
  have hstep : ∀ m, m + 1 < D → (W m).1 < (W (m + 1)).1 := fun m hm ↦ by
    obtain ⟨ho, -, p, -, hp, hrun, -, -⟩ := hsl m (by omega)
    obtain ⟨-, prev', -, hprev', -, -, -, htie⟩ := hsl (m + 1) hm
    rw [← Nat.add_assoc] at hprev'
    obtain rfl : prev' = p := loadHolds_unique hprev' hp
    exact lt_of_tied (htie _ ho.2.1 hrun)
  have hlt : ∀ m m', m < m' → m' < D → (W m).1 < (W m').1 := by
    intro m m' hmm
    induction m', hmm using Nat.le_induction with
    | base => exact fun h ↦ hstep m h
    | succ m' _ ih => exact fun h ↦ lt_trans (ih (by omega)) (hstep m' h)
  refine ⟨sl, fun m hm ↦ ⟨(hsl m hm).1.1, (hsl m hm).1.2.2.2.1, hpos m hm⟩, hlt,
    fun hD v hv w0 hw0 hrun ↦ ?_⟩
  obtain ⟨-, prev, -, hprev, -, -, -, htie⟩ := hsl 0 hD
  rw [Nat.add_zero] at hprev
  obtain rfl : v = prev := loadHolds_unique hv hprev
  exact lt_of_tied (htie w0 hw0 hrun)

/-! ## A loop of `opening_queries` -/

/-- An iteration's first position is its record's: cell `17` at level 0, `16` deeper. -/
theorem oqIterOf_fst0 (sh : OqShape) (rows : List FnId) (rd : Reader) (V : FrameMap) (τ : Val) :
    ((oqIterOf sh.oq rows rd V τ).getD 0 default).1 =
      recPos rd (τ (.n (if sh.base = 1 then 17 else 16))) := by
  unfold oqIterOf
  by_cases h : sh.base = 1
  · rw [ite_pos' (show sh.oq.base = 1 from h), ite_pos' h]; rfl
  · rw [ite_neg' (show ¬sh.oq.base = 1 from h), ite_neg' h]; rfl

/-- A level-0 iteration's second position is its record's at cell `24`. -/
theorem oqIterOf_fst1 {sh : OqShape} (h : sh.base = 1) (rows : List FnId) (rd : Reader) (V : FrameMap)
    (τ : Val) : ((oqIterOf sh.oq rows rd V τ).getD 1 default).1 = recPos rd (τ (.n 24)) := by
  rw [oqIterOf_one (show sh.oq.base = 1 from h)]; rfl

theorem oqC_pos (base : ℕ) : 0 < CoreMode.oqC base := by
  unfold CoreMode.oqC; split_ifs <;> decide

/-- **A loop's iterations from `i` on, each a path an index**: iteration `k` of a loop of an entry of
`openingQueriesLoops`, called at `g^i`, is `c` paths at the indices `c·k + t` of `links`, its positions
`oqIterOf`'s. -/
theorem oq_iters {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read)
    (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {p : FnId × FnId × FnId × OqShape}
    (hp : p ∈ openingQueriesLoops) {V : FrameMap} (hU : UnfoldsVP coreProgram rd (coreProgram.Rel rd) V)
    {i N : ℕ} (hNo : N < ordG) {links queries nLast zeros coefs tabs cap flags : E}
    (hc : coreProgram.Rel rd p.2.1 [gen ^ i, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] [])
    {n cd : ℕ} (hrec : EndExec.OqRecs rd p.2.2.2.pd queries nLast tabs n cd) :
    ∀ k, i ≤ k → k < N → ∀ t < CoreMode.oqC p.2.2.2.base, ∃ (rounds : List FoldRound) (slot : ℕ),
      PathAt p.2.2.2 cd n rd cap flags queries zeros links rounds (CoreMode.oqC p.2.2.2.base * k + t) slot
        ((oqIterOf p.2.2.2.oq level0RowsFns rd V
          (V p.2.1 [gen ^ k, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] [])).getD t default) := by
  obtain ⟨hn1, hn11, -, hcd8, hnl, hrecs, -, hT⟩ := hrec
  have hn : n < 2 ^ 32 := lt_of_le_of_lt hn11 (by decide)
  obtain ⟨-, fl, -, -, -, hfl, hpl, htail⟩ := oqFns_all p hp
  obtain ⟨hs, hb, hpd, -, hpd24⟩ := oqSide_all p hp
  unfold OqTail at htail
  -- an iteration's frame holds its parameters' words
  have hparams : ∀ (τ : Val) (k : ℕ),
      fl.params.map τ = gen ^ k :: gen ^ N :: [links, queries, nLast, zeros, coefs, tabs, cap, flags] →
      τ (.n oqX) = gen ^ k ∧ τ (.n oqLinks) = links ∧ τ (.n oqQueries) = queries ∧ τ (.n oqNLast) = nLast ∧
        τ (.n oqZeros) = zeros ∧ τ (.n oqTabs) = tabs ∧ τ (.n oqCap) = cap ∧ τ (.n oqFlags) = flags := by
    intro τ k hpk
    obtain ⟨e0, -, er⟩ := oqLoop_params hpl hpk
    simp only [List.cons.injEq, and_true] at er
    obtain ⟨r2, r3, r4, r5, -, r7, r8, r9⟩ := er
    exact ⟨e0, r2.symm, r3.symm, r4.symm, r5.symm, r7.symm, r8.symm, r9.symm⟩
  rcases hb with hb0 | hb1
  · -- deeper: one path an iteration
    rw [hb0] at htail
    have hbl : fl.body = oqLoop0T p.2.2.2.oq p.2.1 := htail
    have hc1 : CoreMode.oqC p.2.2.2.base = 1 := by
      unfold CoreMode.oqC; rw [ite_neg' (show ¬p.2.2.2.base = 1 by omega)]
    have hflat := oqLoop0A_flat p.2.2.2.oq
    have hsub : ∀ a, a ∈ oqGuardA (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) true) → a ∈ oqLoop0A p.2.2.2.oq :=
      fun a h ↦ by unfold oqLoop0A; exact List.mem_append_right _ h
    have hfr := loopV_frames_from hU hfl (A := oqLoop0A p.2.2.2.oq)
      (c := oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) true + 2)
      (args := oqNextArgs (oqEnd p.2.2.2.oq (oqA0 p.2.2.2.oq) true)) (by rw [hbl]; rfl) (flatC_of_flat hflat)
      (fun τ x hp hA ↦ oqGuard_hc hpl hp hA hsub) rfl hNo hc
    intro k hik hkN t ht
    rw [hc1] at ht ⊢
    obtain rfl : t = 0 := by omega
    obtain ⟨hpk, hAk⟩ := hfr k hik hkN
    obtain ⟨e0, el, eq, enl, ez, et, ecap, efl⟩ := hparams _ k hpk
    obtain ⟨rounds, slot, -, -, hpath⟩ := oqIter0_sound hκ hrd hf hrows hs hb0 hpd hpd24 hcd8 hn1 hn
      (hAk.blockOk hflat)
      (by rw [enl]; exact hnl) (by rw [eq]; exact hrecs) (by rw [et]; exact hT) (lk := links) (k := k)
      (by rw [el, e0])
    rw [ecap, efl, eq, ez] at hpath
    have hw : (oqIterOf p.2.2.2.oq level0RowsFns rd V
        (V p.2.1 [gen ^ k, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] [])).getD 0 default =
        oqQueryW p.2.2.2.oq rd
          (V p.2.1 [gen ^ k, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] []) := by
      unfold oqIterOf
      rw [ite_neg' (show ¬p.2.2.2.oq.base = 1 by show ¬p.2.2.2.base = 1; omega)]
      rfl
    rw [hw, one_mul, Nat.add_zero]
    exact ⟨rounds, slot, hpath⟩
  · -- level 0: two paths an iteration
    rw [hb1] at htail
    obtain ⟨hbl, -⟩ := htail
    have hf6 : p.2.2.2.folds = 6 := by
      rcases hs with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd ((show p.2.2.2.base = 0 from h).symm.trans hb1) (by decide)
    have hc2 : CoreMode.oqC p.2.2.2.base = 2 := by unfold CoreMode.oqC; rw [ite_pos' hb1]
    have hflat := oqLoop1A_flatC p.2.2.2.oq level0RowsFns
    have hsub : ∀ a, a ∈ oqGuardA (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false) →
        a ∈ oqLoop1A p.2.2.2.oq level0RowsFns :=
      fun a h ↦ by unfold oqLoop1A; exact List.mem_append_right _ h
    have hfr := loopV_frames_from hU hfl (A := oqLoop1A p.2.2.2.oq level0RowsFns)
      (c := oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false + 2)
      (args := oqNextArgs (oqEnd p.2.2.2.oq (oqAbt p.2.2.2.oq) false)) (by rw [hbl]; rfl) hflat
      (fun τ x hp hA ↦ oqGuard_hc hpl hp hA hsub) rfl hNo hc
    intro k hik hkN t ht
    rw [hc2] at ht ⊢
    obtain ⟨hpk, hAk⟩ := hfr k hik hkN
    obtain ⟨e0, el, eq, enl, ez, et, ecap, efl⟩ := hparams _ k hpk
    have hit := oqIter1_sound hκ hrd hf hrows hb1 hf6 hpd hpd24 hcd8 hn1 hn hU l0All hAk
      (by rw [enl]; exact hnl) (by rw [eq]; exact hrecs) (by rw [et]; exact hT) (lk := links) (k := 2 * k)
      (by rw [el, e0, mul_assoc, ← pow_add, ← two_mul])
    rw [ecap, efl, eq, ez] at hit
    obtain ⟨⟨r0, s0, -, -, h0⟩, ⟨r1, s1, -, -, h1⟩⟩ := hit
    interval_cases t
    · exact ⟨r0, s0, by rw [Nat.add_zero]; exact h0⟩
    · exact ⟨r1, s1, h1⟩

/-- **The paths a loop of `opening_queries` opens from iteration `i` on**: at an entry `p` of
`openingQueriesLoops`, `c = oqC base` paths an iteration, a call of its loop at `x = g^i` with the bound `g^N`,
`i < N`, over a level's records and tables, opens `c·(N - i)` marked queries at strictly increasing positions: the
first two iteration `i`'s records (cell `16` deeper; `17` and `24` at level 0, in its frame `V p.2.1 (x :: …) []`),
and every run at its link cell `links·x^c` lies below the first. -/
theorem oq_sub {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read)
    (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {p : FnId × FnId × FnId × OqShape}
    (hp : p ∈ openingQueriesLoops) {V : FrameMap} (hU : UnfoldsVP coreProgram rd (coreProgram.Rel rd) V)
    {i N : ℕ} (hi : i < N) (hNo : N < ordG) {links queries nLast zeros coefs tabs cap flags : E}
    (hc : coreProgram.Rel rd p.2.1 [gen ^ i, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] [])
    {n cd : ℕ} (hrec : EndExec.OqRecs rd p.2.2.2.pd queries nLast tabs n cd) :
    ∃ sl : ℕ → ℕ,
      (∀ m < CoreMode.oqC p.2.2.2.base * (N - i), sl m < n ∧ CoreMode.Mk rd queries (sl m)) ∧
      (∀ m m', m < m' → m' < CoreMode.oqC p.2.2.2.base * (N - i) →
        CoreMode.posOf rd queries (sl m) < CoreMode.posOf rd queries (sl m')) ∧
      CoreMode.posOf rd queries (sl 0) =
        recPos rd (V p.2.1 [gen ^ i, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] []
          (.n (if p.2.2.2.base = 1 then 17 else 16))) ∧
      (p.2.2.2.base = 1 → CoreMode.posOf rd queries (sl 1) =
        recPos rd (V p.2.1 [gen ^ i, gen ^ N, links, queries, nLast, zeros, coefs, tabs, cap, flags] []
          (.n 24))) ∧
      ∀ v, LoadHolds rd (links * (gen ^ i) ^ CoreMode.oqC p.2.2.2.base) 0 v → ∀ w0 : QW,
        w0.1 < 2 ^ (p.2.2.2.pd + cd) → RunHolds rd v p.2.2.2.pd cd w0 →
        w0.1 < CoreMode.posOf rd queries (sl 0) := by
  obtain ⟨-, -, -, hcd8, -⟩ := id hrec
  obtain ⟨-, -, -, -, hpd24⟩ := oqSide_all p hp
  have hd : p.2.2.2.pd + cd ≤ 64 := by omega
  have hc0 := oqC_pos p.2.2.2.base
  have hD : 0 < CoreMode.oqC p.2.2.2.base * (N - i) := Nat.mul_pos hc0 (by omega)
  -- path `m` is iteration `i + m / c`'s path `m % c`, at the index `c·i + m`
  have hall : ∀ m < CoreMode.oqC p.2.2.2.base * (N - i), ∃ (rounds : List FoldRound) (slot : ℕ),
      PathAt p.2.2.2 cd n rd cap flags queries zeros links rounds (CoreMode.oqC p.2.2.2.base * i + m) slot
        ((oqIterOf p.2.2.2.oq level0RowsFns rd V
          (V p.2.1 [gen ^ (i + m / CoreMode.oqC p.2.2.2.base), gen ^ N, links, queries, nLast, zeros, coefs, tabs,
            cap, flags] [])).getD (m % CoreMode.oqC p.2.2.2.base) default) := by
    intro m hm
    have hk : i + m / CoreMode.oqC p.2.2.2.base < N := by
      have := Nat.div_lt_of_lt_mul hm
      omega
    have h := oq_iters hκ L hrd hf hrows hp hU hNo hc hrec _ (Nat.le_add_right _ _) hk _ (Nat.mod_lt m hc0)
    rwa [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod] at h
  obtain ⟨sl, hsl, hlt, hlow⟩ := paths_chain hd hall
  have hpos0 := (hsl 0 hD).2.2
  rw [Nat.zero_div, Nat.zero_mod, Nat.add_zero, oqIterOf_fst0] at hpos0
  refine ⟨sl, fun m hm ↦ ⟨(hsl m hm).1, (hsl m hm).2.1⟩, fun m m' hmm hm' ↦ ?_, hpos0, fun hb1 ↦ ?_,
    fun v hv w0 hw0 hrun ↦ ?_⟩
  · rw [(hsl m (by omega)).2.2, (hsl m' hm').2.2]
    exact hlt m m' hmm hm'
  · have hc2 : CoreMode.oqC p.2.2.2.base = 2 := by unfold CoreMode.oqC; rw [ite_pos' hb1]
    have hpos1 := (hsl 1 (by rw [hc2]; omega)).2.2
    rw [hc2, show 1 / 2 = 0 by decide, show 1 % 2 = 1 by decide, Nat.add_zero, oqIterOf_fst1 hb1] at hpos1
    exact hpos1
  · rw [← pow_mul, loadHolds_mul_gen_pow, Nat.add_zero, Nat.mul_comm] at hv
    have := hlow hD v hv w0 hw0 hrun
    rw [Nat.zero_div, Nat.zero_mod, Nat.add_zero, oqIterOf_fst0] at this
    rw [hpos0]
    exact this

end
end LeanVM.Guest.B1
