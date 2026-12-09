/-
  LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop

  The semantic contracts' obligations (`CoreMode.SemF`) of `opening_queries`' loop deeper, from the level's marks
  counted by position.
-/

module

public import LeanVM.Guest.CoreMode.Core
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fn.opening_queries.Count
import LeanVM.Guest.B1.Opening.QueriesSound
public import LeanVM.Guest.B1.Opening.QueriesMain
public import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.IntervalCases

/-!
# `opening_queries`' loop: the folds it writes

An iteration at `x = g^i` of `N` (`oqLoop0T`, one path an iteration deeper) needs at entry the windows of the run
before (`RunWinCells` at `links·x`: the cells it reads through the ghost `prev` while its tie's exponent is at least `1`,
its `xpre` runs) and guarantees at return the folds of the marked queries among the top `N - i` by position
(`oqTop`). Given that such a query is among the top `N - i - 1` or is the iteration's own (`hR`, from the counts,
`top_split`):

* `ret`: the iteration's own fold is its store's cell; a higher one is the tail call's return set, the call taken;
* `tail`: the next iteration's run before is this one's, stored at `link[1]`: cells of its frame run (`FaS`);
* `xpre`: a tie's arm past `0` loads through `prev`, which is so not `0`, the word at `link[0]`.
-/

namespace LeanVM.Guest.CoreMode.Own.opening_queries

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-! ## Paths -/

/-- **A loop's path**: its flat block, then its next call, taken or not, and its `ret []`. -/
theorem loop_walk {A : List Stmt} (hA : FlatC A) {g : ℕ} {name : FnId} {es : List Ev} {vs : List V}
    (h : walk σ (A ⧺ oqNextT g name) = .ret es vs) :
    ∃ esA, walk σ A = .fall esA ∧ es = esA ++ slEvs σ (.callIf (.n (g + 2)) name (oqNextArgs g)) ∧ vs = [] := by
  obtain ⟨esA, esB, h1, h2, rfl⟩ := walk_flatC_ret hA h
  have hB : walk σ ([.callIf (.n (g + 2)) name (oqNextArgs g)] ++ [.ret []]) =
      .ret ([Stmt.callIf (.n (g + 2)) name (oqNextArgs g)].flatMap (slEvs σ)) [] :=
    walk_straight σ [] _ rfl
  have e : oqNextT g name = [.callIf (.n (g + 2)) name (oqNextArgs g)] ++ [.ret []] := rfl
  rw [e, hB, Out.ret.injEq] at h2
  refine ⟨esA, h1, ?_, h2.2.symm⟩
  rw [← h2.1]
  simp

/-- A flat block has no call statement. -/
theorem flat_no_call {A : List Stmt} (hA : Flat A) {g : FnId} {args rets : List V} : Stmt.call g args rets ∉ A :=
  fun h ↦ by rcases hA _ h with ⟨a, ha⟩ | ⟨x', arms, ha, -⟩ <;> cases ha

/-- A flat block has no dispatch. -/
theorem flat_no_dispatch {A : List Stmt} (hA : Flat A) {x : V} {fs : List FnId} {args rets : List V} :
    Stmt.dispatch x fs args rets ∉ A :=
  fun h ↦ by rcases hA _ h with ⟨a, ha⟩ | ⟨x', arms, ha, -⟩ <;> cases ha

/-! ## The tie -/

/-- **A tie past arm `0` reads the run before**, so its pointer is not `0`. -/
theorem tie_prev_ne_zero {κ : ℕ} {L : MemoryImage κ} {rd : Reader} (hrd : rd.read = L.read) {s : Oq}
    {query link prev tie tabs cap flags : V} {ld : Bool} {lo d0 pr A : ℕ} {pad : Bool}
    (hW : B1.BlockOk rd σ (oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad)) {c : ℕ}
    (hc : σ tie = ofK (addressOfIndex c)) (hc0 : c ≠ 0) (hcE : c < capE) (hpd : s.pd ≤ 24) : σ prev ≠ 0 := by
  have hm : Stmt.match_ tie ((List.range (s.pd + 2)).map (oqTieT s A (oqAt A ld) pad prev tabs cap flags d0)) ∈
      oqWalkT s query link prev tie tabs cap flags ld lo d0 pr A pad := by simp [oqWalkT]
  obtain ⟨j, hj, hx, hat⟩ := hW _ hm
  rw [List.length_map, List.length_range] at hj
  have hjc : j = c := by
    rw [hc, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at hx
    exact (gen_pow_inj (by unfold capE at hcE; omega) (by omega) hx).symm
  subst hjc
  rw [List.getElem_map, List.getElem_range] at hat
  by_cases h1 : j = 1
  · subst h1
    have := hat (.load (.n (oqTi s (oqAt A ld) pad + 9)) prev (oqRunWin s (oqNpw s))) (by simp [oqTieT])
    exact load_ne_zero hrd this
  · have := hat (.load (.n (oqTi s (oqAt A ld) pad + 17 + 4 * (j - 2))) prev (oqRunWin s ((j - 2) / 6)))
      (by simp [oqTieT, hc0, h1])
    exact load_ne_zero hrd this

/-- **A `callIf`'s call event** is its call, taken. -/
theorem callIf_call {c : V} {f g : FnId} {args args' rets : List V}
    (h : Ev.call g args rets ∈ slEvs σ (.callIf c f args')) : g = f ∧ args = args' ∧ rets = [] ∧ σ c ≠ 0 := by
  simp only [slEvs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h
  · by_cases hc : σ c = 0
    · simp [hc] at h
    · simp only [hc, ↓reduceIte, Ev.call.injEq] at h
      exact ⟨h.1, h.2.1, h.2.2, hc⟩

/-- A `callIf` taken has its call event. -/
theorem callIf_mem {c : V} {f : FnId} {args : List V} (hc : σ c ≠ 0) :
    Ev.call f args [] ∈ slEvs σ (.callIf c f args) := by
  simp [slEvs, hc]

/-! ## The loop deeper -/

theorem oqLoop0A_mem_frameAddr {s : Oq} :
    Stmt.atom (.frameAddr (.n (oqA0 s)) (oqRun s (oqA0 s) (oqDig s oqB0))) ∈ oqLoop0A s :=
  oqLoop0A_mem_walk (by simp [oqWalkT])

theorem oqLoop0A_mem_fold {s : Oq} : Stmt.atom (.load (.n (oqV0 s)) (.n 16) qFold) ∈ oqLoop0A s := by
  unfold oqLoop0A; simp

theorem oqLoop0A_mem_link {s : Oq} : Stmt.atom (.mul (.n 10) (.n oqLinks) (.n oqX)) ∈ oqLoop0A s := by
  unfold oqLoop0A; simp

/-- A loop's ghost slots: `slotW` at `10 + j` is ghost `j`. -/
theorem slotW_ghost {Cf : CFun} (hpar : Cf.fn.params = oqLoopParams) (hgh : Cf.H.sig.ghosts = 2) {j : ℕ}
    (hj : j < 2) : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) (10 + j) = σ (.n (GB + j)) := by
  rw [hpar, ownG, hgh]
  interval_cases j <;> rfl

/-- **The loop's obligations deeper**, at a frame of iteration `i < N` of a level of `n` queries: for core data whose
body is the template, whose contract is `oqLoopSem 0 pd`, whose runs exempt at entry are the run before's windows at
its two ghost words (the run before, the tie), none at return; given that a marked query among the top `N - i` by
position is among the top `N - i - 1` or is the iteration's own (`hR`). -/
theorem oqLoop0_semF {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read) {s : Oq}
    (hpd : s.pd ≤ 24) {Cf : CFun}
    (hbody : Cf.fn.body = oqLoop0T s Cf.fn.id) (hpar : Cf.fn.params = oqLoopParams)
    (hsm : Cf.sm Cf.fn.id = some (oqLoopSem 0 s.pd)) (hxpre : ∀ q ∈ Cf.xpre, oqXpre 10 s.pd q = true)
    (hxpost : Cf.xpost = []) (hwo : Cf.H.wordOnly = true) (hgh : Cf.H.sig.ghosts = 2) (hg0 : σ (.n GB) = σ (oqPv s (oqA0 s)))
    (hg1 : σ (.n (GB + 1)) = σ (.n 12)) (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n N i : ℕ} (hN : N < 2 ^ 32) (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hNv : σ (.n oqN) = gen ^ N) (hx : σ (.n oqX) = gen ^ i) (hi : i < N)
    (hR : ∀ j < n, Mk rd (σ (.n oqQueries)) j → geCnt rd (σ (.n oqQueries)) n j ≤ N - i →
      geCnt rd (σ (.n oqQueries)) n j ≤ N - (i + 1) ∨ σ (.n 16) = σ (.n oqQueries) * gen ^ j) :
    SemF Cf rd σ := by
  set g := oqEnd s (oqA0 s) true with hg
  have hb : Cf.fn.body = oqLoop0A s ⧺ oqNextT g Cf.fn.id := hbody
  have hF := oqLoop0A_flat s
  have hFC := flatC_of_flat hF
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7), σ (.n 8), σ (.n 9)] := by rw [hpar]; rfl
  -- the block's statements hold
  obtain ⟨es0, vs0, hw0⟩ := hpath
  obtain ⟨esA0, hA0, hes0, -⟩ := loop_walk hFC (hb ▸ hw0)
  have hAC : BlockOkC (fun _ _ _ ↦ True) rd σ (oqLoop0A s) :=
    blockOkC_of_walk hFC hA0 (fun e he ↦ hholds _ _ hw0 e (by rw [hes0]; exact List.mem_append_left _ he))
      fun _ _ _ ↦ trivial
  have hA : B1.BlockOk rd σ (oqLoop0A s) := hAC.blockOk hF
  have hW : B1.BlockOk rd σ (oqWalkT s (.n 16) (.n 10) (oqPv s (oqA0 s)) (.n 12) (.n oqTabs) (.n oqCap)
      (.n oqFlags) true 0 (oqDig s oqB0) (oqBd s (oqA0 s) + 4) (oqA0 s) true) :=
    hA.mono fun a ha ↦ oqLoop0A_mem_walk ha
  have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) := hA.atom oqLoop0A_mem_link
  have hstore : LoadHolds rd (σ (.n 10)) 1 (σ (.n (oqA0 s))) := hW.atom oqWalkT_mem_store
  have hprev : LoadHolds rd (σ (.n 10)) 0 (σ (oqPv s (oqA0 s))) := hW.atom oqWalkT_mem_prev
  obtain ⟨hguard, hnext⟩ := oqGuard_hc (rd := rd) hpar hps hAC (g := g)
    fun a h ↦ by unfold oqLoop0A; exact List.mem_append_right _ h
  -- a call event is the next call's, taken
  have hcall : ∀ {es vs f args rets}, walk σ Cf.fn.body = .ret es vs → Ev.call f args rets ∈ es →
      f = Cf.fn.id ∧ args = oqNextArgs g ∧ rets = [] ∧ σ (.n (g + 2)) ≠ 0 := fun {es vs f args rets} hwk he ↦ by
    obtain ⟨esA, hA', rfl, -⟩ := loop_walk hFC (hb ▸ hwk)
    rcases List.mem_append.mp he with he | he
    · rcases call_mem_walk hFC hA' he with h | ⟨x, fs, h, -⟩
      · exact absurd h (flat_no_call hF)
      · exact absurd h (flat_no_dispatch hF)
    · exact callIf_call he
  have hQ : (Cf.fn.params.map σ).getD 3 0 = σ (.n oqQueries) := by rw [hps]; rfl
  refine
    { own := fun S hS ↦ ?_
      call := fun t f _ hne pre args rets es vs S hwk _ ↦
        absurd (hcall hwk (List.mem_append_right _ List.mem_cons_self)).1 hne
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    obtain ⟨-, -, -, rfl⟩ := loop_walk hFC (hb ▸ hwk)
    rfl
  · -- the next iteration's run before is this one's: cells of the frame's run
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', hes, -⟩ := loop_walk hFC (hb ▸ hwk)
    have hnot : Ev.call Cf.fn.id args [] ∉ esA := fun he ↦ by
      rcases call_mem_walk hFC hA' he with h | ⟨x, fs, h, -⟩
      · exact flat_no_call hF h
      · exact flat_no_dispatch hF h
    obtain ⟨hpre, hin⟩ := prefix_of_mem hes hnot
    obtain ⟨-, rfl, -, -⟩ := callIf_call hin
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inr ?_)⟩
    obtain ⟨w, -, hlw, o, ho, rfl⟩ := hy
    rw [hnext] at hlw
    simp only [List.getD_cons_succ, List.getD_cons_zero, oqC_zero, pow_one]
      at hlw
    rw [show σ (.n 2) * (σ (.n 0) * gen) = σ (.n 10) * gen ^ 1 by rw [h10, pow_one, mul_assoc],
      loadHolds_mul_gen_pow] at hlw
    obtain rfl := loadHolds_unique hlw hstore
    refine ⟨.n (oqA0 s), oqRun s (oqA0 s) (oqDig s oqB0), 4 * s.pd + 2 + o,
      hpre _ (atom_mem_walk hA' oqLoop0A_mem_frameAddr), ?_, rfl⟩
    rw [oqRun_length, oqNpw]
    omega
  · -- the return set: the own fold, or the next iteration's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', rfl, rfl⟩ := loop_walk hFC (hb ▸ hwk)
    obtain ⟨m, i', N', hm, hi', hN', e4, e0, e1, j, hj, hmk, hge, rfl⟩ := hy
    simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e4 e0 e1 hmk hge ⊢
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (e4.symm.trans hnl)
    obtain rfl : i = i' := exp_inj (by omega) hi' (hx.symm.trans e0)
    obtain rfl : N = N' := exp_inj hN hN' (hNv.symm.trans e1)
    rw [show n - 1 + 1 = n by omega] at hj hge
    simp only [oqC_zero, one_mul] at hge
    rcases hR j hj hmk hge with hlt | hown
    · -- a higher query: the next iteration's, its call taken
      have h1 : 1 ≤ geCnt rd (σ (.n oqQueries)) n j := geCnt_pos hj hmk
      have hne : σ (.n (g + 2)) ≠ 0 := by
        rw [hguard, hx, hNv, ← pow_succ, ne_eq, e_add_eq_zero_iff]
        intro h
        have := exp_inj (by omega) hN h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, oqNextArgs g, [], oqLoopSem 0 s.pd,
        List.mem_append_right _ (callIf_mem hne), hsm, ?_⟩))
      rw [List.append_nil, hnext]
      refine ⟨n - 1, i + 1, N, hm, by omega, hN, hnl, by rw [hx, pow_succ]; rfl, hNv, j, by omega, hmk, ?_, rfl⟩
      simp only [oqC_zero, one_mul]
      rw [show n - 1 + 1 = n by omega]
      exact hlt
    · -- the own query: its fold store's cell
      refine .inl (.inr ⟨.atom (.load (.n (oqV0 s)) (.n 16) qFold),
        List.mem_append_left _ (atom_mem_walk hA' oqLoop0A_mem_fold), HCert.kindOk_of_wordOnly hwo _, ?_⟩)
      show foldAddr _ j = cellAt σ (.n 16) qFold
      rw [cellAt, hown, limb_mul_gen_pow, foldAddr, Nat.add_comm]
  · -- the exempt runs: the run before's windows, read through `prev`, not `0`
    have hq := hxpre q hq
    obtain ⟨⟨bs, off⟩, st, lo, hi⟩ := q
    simp only [oqXpre, Bool.and_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff, Nat.ble_eq] at hq
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hoff1⟩, hoff2⟩ := hq
    obtain ⟨ylo, yhi, jj, hlo, hhi, -, hj1, rfl⟩ := hy
    have hw10 := slotW_ghost (σ := σ) hpar hgh (j := 0) (by decide)
    have hw11 := slotW_ghost (σ := σ) hpar hgh (j := 1) (by decide)
    change rep ((baseC 11).valW _) = some yhi at hhi
    simp only [baseC, CCell.valW, prodW, pow_one, mul_one] at hhi
    rw [show (11 : ℕ) = 10 + 1 from rfl, hw11, hg1, show addressOfIndex 0 = 1 from pow_zero _, ofK_one,
      mul_one] at hhi
    obtain ⟨hyE, htie⟩ := rep_spec hhi
    have hne := tie_prev_ne_zero hrd hW htie (by omega) hyE hpd
    refine .inl ⟨_, hsm, σ (oqPv s (oqA0 s)), hne, ?_, off - (4 * s.pd + 2), by omega, ?_⟩
    · show LoadHolds rd ((Cf.fn.params.map σ).getD 2 0 * (Cf.fn.params.map σ).getD 0 0 ^ oqC 0) 0 _
      rw [hps]
      simpa only [List.getD_cons_succ, List.getD_cons_zero, oqC_zero, pow_one,
        ← h10] using hprev
    · simp only [CCell.valW, prodW, pow_one, mul_one, zero_mul]
      rw [show (10 : ℕ) = 10 + 0 from rfl, hw10, Nat.add_zero, hg0, show addressOfIndex 0 = 1 from pow_zero _,
        ofK_one, mul_one, B1.limb0_mul_ofK, show 4 * s.pd + 2 + (off - (4 * s.pd + 2)) = off by omega]

/-! ## The loop at level 0 -/

/-- A level-0 iteration's block: its atoms and slots, its rows' dispatch, its walks and its guard. -/
theorem oqLoop1A_split (s : Oq) (rows : List FnId) :
    oqLoop1A s rows = ([.atom (.mul (.n 10) (.n oqLinks) (.n oqX)), .atom (.mul (.n 11) (.n 10) (.n oqX))] ++
      oqSlotT (.n oqQueries) (.n oqNLast) 12 ++ oqSlotT (.n oqQueries) (.n oqNLast) 19) ++
      [.dispatch (.n oqZeros) rows [.n oqCoefs, .n 17, .n 24] [.n 26, .n 27, .n 28, .n 29]] ++
      (oqWalkT s (.n 17) (.n 11) (oqPv s oqAa) (.n 13) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0 26
        (oqBd s oqAa + 4) oqAa true ++
      oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap) (.n oqFlags) false 1 28
        (oqBd s oqAa + 4) (oqAb s) false ++ oqGuardA (oqEnd s (oqAbt s) false)) := by
  simp only [oqLoop1A, List.append_assoc]

theorem oqLoop1A_pre_flat :
    Flat ([.atom (.mul (.n 10) (.n oqLinks) (.n oqX)), .atom (.mul (.n 11) (.n 10) (.n oqX))] ++
      oqSlotT (.n oqQueries) (.n oqNLast) 12 ++ oqSlotT (.n oqQueries) (.n oqNLast) 19) :=
  flat_append (flat_append (flat_of_atoms (allAtoms_atoms [_, _])) (flat_of_atoms (oqSlotT_atoms _ _ _)))
    (flat_of_atoms (oqSlotT_atoms _ _ _))

theorem oqLoop1A_post_flat (s : Oq) :
    Flat (oqWalkT s (.n 17) (.n 11) (oqPv s oqAa) (.n 13) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0 26
        (oqBd s oqAa + 4) oqAa true ++
      oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap) (.n oqFlags) false 1 28
        (oqBd s oqAa + 4) (oqAb s) false ++ oqGuardA (oqEnd s (oqAbt s) false)) :=
  flat_append (flat_append (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _) (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _))
    (flat_of_atoms (oqGuardA_atoms _))

/-- **A level-0 iteration's calls**: none but its rows' dispatch. -/
theorem oqLoop1A_calls {s : Oq} {rows : List FnId} {args rets : List V} :
    (∀ f, Stmt.call f args rets ∉ oqLoop1A s rows) ∧ ∀ x fs, Stmt.dispatch x fs args rets ∈ oqLoop1A s rows →
      fs = rows ∧ args = [.n oqCoefs, .n 17, .n 24] ∧ rets = [.n 26, .n 27, .n 28, .n 29] := by
  rw [oqLoop1A_split]
  refine ⟨fun f h ↦ ?_, fun x fs h ↦ ?_⟩
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact flat_no_call oqLoop1A_pre_flat h
      · simp at h
    · exact flat_no_call (oqLoop1A_post_flat s) h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (flat_no_dispatch oqLoop1A_pre_flat)
      · simp only [List.mem_singleton, Stmt.dispatch.injEq] at h
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · exact absurd h (flat_no_dispatch (oqLoop1A_post_flat s))

theorem oqLoop1A_mem_walkA {s : Oq} {rows : List FnId} {a : Stmt}
    (h : a ∈ oqWalkT s (.n 17) (.n 11) (oqPv s oqAa) (.n 13) (.n oqTabs) (.n oqCap) (.n oqFlags) true 0 26
      (oqBd s oqAa + 4) oqAa true) : a ∈ oqLoop1A s rows := by
  unfold oqLoop1A; simp only [List.mem_append]; tauto

theorem oqLoop1A_mem_walkB {s : Oq} {rows : List FnId} {a : Stmt}
    (h : a ∈ oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap) (.n oqFlags) false 1 28
      (oqBd s oqAa + 4) (oqAb s) false) : a ∈ oqLoop1A s rows := by
  unfold oqLoop1A; simp only [List.mem_append]; tauto

/-- **The loop's obligations at level 0**, two paths an iteration, the rows' folds left by `level0_rows` (whose
contract is `l0RowsSem`): as `oqLoop0_semF`, the iteration's own queries those of its records `17` and `24`. -/
theorem oqLoop1_semF {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read) {s : Oq}
    (hpd : s.pd ≤ 24) {rows : List FnId} {Cf : CFun}
    (hbody : Cf.fn.body = oqLoop1T s rows Cf.fn.id) (hpar : Cf.fn.params = oqLoopParams)
    (hsm : Cf.sm Cf.fn.id = some (oqLoopSem 1 s.pd)) (hrows : ∀ f ∈ rows, Cf.sm f = some l0RowsSem)
    (hxpre : ∀ q ∈ Cf.xpre, oqXpre 10 s.pd q = true)
    (hxpost : Cf.xpost = []) (hgh : Cf.H.sig.ghosts = 2) (hg0 : σ (.n GB) = σ (oqPv s oqAa))
    (hg1 : σ (.n (GB + 1)) = σ (.n 13)) (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n N i : ℕ} (hN : N < 2 ^ 32) (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ (.n oqNLast) = gen ^ (n - 1))
    (hNv : σ (.n oqN) = gen ^ N) (hx : σ (.n oqX) = gen ^ i) (hi : i < N)
    (hR : ∀ j < n, Mk rd (σ (.n oqQueries)) j → geCnt rd (σ (.n oqQueries)) n j ≤ 2 * (N - i) →
      geCnt rd (σ (.n oqQueries)) n j ≤ 2 * (N - (i + 1)) ∨ σ (.n 17) = σ (.n oqQueries) * gen ^ j ∨
        σ (.n 24) = σ (.n oqQueries) * gen ^ j) :
    SemF Cf rd σ := by
  set g := oqEnd s (oqAbt s) false with hg
  have hb : Cf.fn.body = oqLoop1A s rows ⧺ oqNextT g Cf.fn.id := hbody
  have hFC := oqLoop1A_flatC s rows
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7), σ (.n 8), σ (.n 9)] := by rw [hpar]; rfl
  -- the block's statements hold
  obtain ⟨es0, vs0, hw0⟩ := hpath
  obtain ⟨esA0, hA0, hes0, -⟩ := loop_walk hFC (hb ▸ hw0)
  have hAC : BlockOkC (fun _ _ _ ↦ True) rd σ (oqLoop1A s rows) :=
    blockOkC_of_walk hFC hA0 (fun e he ↦ hholds _ _ hw0 e (by rw [hes0]; exact List.mem_append_left _ he))
      fun _ _ _ ↦ trivial
  have hWa : B1.BlockOk rd σ (oqWalkT s (.n 17) (.n 11) (oqPv s oqAa) (.n 13) (.n oqTabs) (.n oqCap)
      (.n oqFlags) true 0 26 (oqBd s oqAa + 4) oqAa true) :=
    (hAC.mono fun a ha ↦ oqLoop1A_mem_walkA ha).blockOk (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hWb : B1.BlockOk rd σ (oqWalkT s (.n 24) (.n 11) (.n oqAa) (.n 20) (.n oqTabs) (.n oqCap)
      (.n oqFlags) false 1 28 (oqBd s oqAa + 4) (oqAb s) false) :=
    (hAC.mono fun a ha ↦ oqLoop1A_mem_walkB ha).blockOk (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have h10 : σ (.n 10) = σ (.n oqLinks) * σ (.n oqX) :=
    hAC.atom (a := .mul (.n 10) (.n oqLinks) (.n oqX)) (by unfold oqLoop1A; simp)
  have h11 : σ (.n 11) = σ (.n 10) * σ (.n oqX) :=
    hAC.atom (a := .mul (.n 11) (.n 10) (.n oqX)) (by unfold oqLoop1A; simp)
  have hstore : LoadHolds rd (σ (.n 11)) 2 (σ (.n (oqAb s))) := hWb.atom oqWalkT_mem_store
  have hprev : LoadHolds rd (σ (.n 11)) 0 (σ (oqPv s oqAa)) := hWa.atom oqWalkT_mem_prev
  obtain ⟨hguard, hnext⟩ := oqGuard_hc (rd := rd) hpar hps hAC (g := g)
    fun a h ↦ by unfold oqLoop1A; exact List.mem_append_right _ h
  have hdisp : Stmt.dispatch (.n oqZeros) rows [.n oqCoefs, .n 17, .n 24] [.n 26, .n 27, .n 28, .n 29] ∈
      oqLoop1A s rows := by unfold oqLoop1A; simp
  refine
    { own := fun S hS ↦ ?_
      call := fun t f _ hne pre args rets es vs S hwk hS ↦ ?_
      tail := fun pre args es vs S hwk hS ↦ ?_
      ret := fun es vs S hwk hS y hy ↦ ?_
      xpre := fun q hq y hy ↦ ?_
      xpost := fun es vs _ q hq ↦ (by rw [hxpost] at hq; cases hq) }
  · -- the slot counts
    rw [hsm, Option.some.injEq] at hS
    subst hS
    refine ⟨by rw [hpar]; rfl, fun es vs hwk ↦ ?_⟩
    obtain ⟨-, -, -, rfl⟩ := loop_walk hFC (hb ▸ hwk)
    rfl
  · -- the rows' call: its contract has no entry set
    obtain ⟨esA, hA', hes, -⟩ := loop_walk hFC (hb ▸ hwk)
    have he : Ev.call f args rets ∈ esA ++ slEvs σ (.callIf (.n (g + 2)) Cf.fn.id (oqNextArgs g)) := by
      rw [← hes]; simp
    rcases List.mem_append.mp he with he | he
    · rcases call_mem_walk hFC hA' he with h | ⟨x, fs, h, hf⟩
      · exact absurd h (oqLoop1A_calls.1 _)
      · obtain ⟨rfl, rfl, rfl⟩ := oqLoop1A_calls.2 x fs h
        rw [hrows f hf, Option.some.injEq] at hS
        subst hS
        exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
    · exact absurd (callIf_call he).1 hne
  · -- the next iteration's run before is this one's second: cells of the frame's run
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', hes, -⟩ := loop_walk hFC (hb ▸ hwk)
    have hnot : Ev.call Cf.fn.id args [] ∉ esA := fun he ↦ by
      rcases call_mem_walk hFC hA' he with h | ⟨x, fs, h, hf⟩
      · exact oqLoop1A_calls.1 _ h
      · obtain ⟨-, -, h⟩ := oqLoop1A_calls.2 x fs h
        cases h
    obtain ⟨hpre, hin⟩ := prefix_of_mem hes hnot
    obtain ⟨-, rfl, -, -⟩ := callIf_call hin
    refine ⟨rfl, rfl, fun y hy ↦ .inr (.inr ?_)⟩
    obtain ⟨w, -, hlw, o, ho, rfl⟩ := hy
    rw [hnext] at hlw
    simp only [List.getD_cons_succ, List.getD_cons_zero, oqC_one] at hlw
    rw [show σ (.n 2) * (σ (.n 0) * gen) ^ 2 = σ (.n 11) * gen ^ 2 by rw [h11, h10]; ring,
      loadHolds_mul_gen_pow] at hlw
    obtain rfl := loadHolds_unique hlw hstore
    refine ⟨.n (oqAb s), oqRun s (oqAb s) 28, 4 * s.pd + 2 + o,
      hpre _ (atom_mem_walk hA' (oqLoop1A_mem_walkB (by simp [oqWalkT]))), ?_, rfl⟩
    rw [oqRun_length, oqNpw]
    omega
  · -- the return set: the own folds, or the next iteration's
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨esA, hA', rfl, rfl⟩ := loop_walk hFC (hb ▸ hwk)
    obtain ⟨m, i', N', hm, hi', hN', e4, e0, e1, j, hj, hmk, hge, rfl⟩ := hy
    simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e4 e0 e1 hmk hge ⊢
    obtain rfl : m = n - 1 := exp_inj hm (by omega) (e4.symm.trans hnl)
    obtain rfl : i = i' := exp_inj (by omega) hi' (hx.symm.trans e0)
    obtain rfl : N = N' := exp_inj hN hN' (hNv.symm.trans e1)
    rw [show n - 1 + 1 = n by omega] at hj hge
    simp only [oqC_one] at hge
    rcases hR j hj hmk hge with hlt | hown
    · -- a higher query: the next iteration's, its call taken
      have h1 : 1 ≤ geCnt rd (σ (.n oqQueries)) n j := geCnt_pos hj hmk
      have hne : σ (.n (g + 2)) ≠ 0 := by
        rw [hguard, hx, hNv, ← pow_succ, ne_eq, e_add_eq_zero_iff]
        intro h
        have := exp_inj (by omega) hN h
        omega
      refine .inr (.inl (.inr ⟨Cf.fn.id, oqNextArgs g, [], oqLoopSem 1 s.pd,
        List.mem_append_right _ (callIf_mem hne), hsm, ?_⟩))
      rw [List.append_nil, hnext]
      refine ⟨n - 1, i + 1, N, hm, by omega, hN, hnl, by rw [hx, pow_succ]; rfl, hNv, j, by omega, hmk, ?_, rfl⟩
      simp only [oqC_one]
      rw [show n - 1 + 1 = n by omega]
      exact hlt
    · -- an own query: `level0_rows`' return set
      obtain ⟨f, hf, he⟩ := dispatch_mem_walk hA' hdisp
      refine .inr (.inl (.inr ⟨f, _, _, l0RowsSem, List.mem_append_left _ he, hrows f hf, ?_⟩))
      show _ = _ ∨ _ = _
      rcases hown with hown | hown
      · exact .inl (by show foldAddr _ j = (σ (.n 17)).limb 0 * _; rw [hown, limb_mul_gen_pow, foldAddr,
          Nat.add_comm])
      · exact .inr (by show foldAddr _ j = (σ (.n 24)).limb 0 * _; rw [hown, limb_mul_gen_pow, foldAddr,
          Nat.add_comm])
  · -- the exempt runs: the run before's windows, read through `prev`, not `0`
    have hq := hxpre q hq
    obtain ⟨⟨bs, off⟩, st, lo, hi⟩ := q
    simp only [oqXpre, Bool.and_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff, Nat.ble_eq] at hq
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hoff1⟩, hoff2⟩ := hq
    obtain ⟨ylo, yhi, jj, hlo, hhi, -, hj1, rfl⟩ := hy
    have hw10 := slotW_ghost (σ := σ) hpar hgh (j := 0) (by decide)
    have hw11 := slotW_ghost (σ := σ) hpar hgh (j := 1) (by decide)
    change rep ((baseC 11).valW _) = some yhi at hhi
    simp only [baseC, CCell.valW, prodW, pow_one, mul_one] at hhi
    rw [show (11 : ℕ) = 10 + 1 from rfl, hw11, hg1, show addressOfIndex 0 = 1 from pow_zero _, ofK_one,
      mul_one] at hhi
    obtain ⟨hyE, htie⟩ := rep_spec hhi
    have hne := tie_prev_ne_zero hrd hWa htie (by omega) hyE hpd
    refine .inl ⟨_, hsm, σ (oqPv s oqAa), hne, ?_, off - (4 * s.pd + 2), by omega, ?_⟩
    · show LoadHolds rd ((Cf.fn.params.map σ).getD 2 0 * (Cf.fn.params.map σ).getD 0 0 ^ oqC 1) 0 _
      rw [hps]
      simp only [List.getD_cons_succ, List.getD_cons_zero, oqC_one]
      rw [show σ (.n 2) * σ (.n 0) ^ 2 = σ (.n 11) by rw [h11, h10]; ring]
      exact hprev
    · simp only [CCell.valW, prodW, pow_one, mul_one, zero_mul]
      rw [show (10 : ℕ) = 10 + 0 from rfl, hw10, Nat.add_zero, hg0, show addressOfIndex 0 = 1 from pow_zero _,
        ofK_one, mul_one, B1.limb0_mul_ofK, show 4 * s.pd + 2 + (off - (4 * s.pd + 2)) = off by omega]

end

end LeanVM.Guest.CoreMode.Own.opening_queries
