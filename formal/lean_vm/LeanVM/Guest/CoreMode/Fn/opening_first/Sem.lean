/-
  LeanVM.Guest.CoreMode.Fn.opening_first.Sem

  `opening_first`'s semantic contract's obligations (`CoreMode.SemF`): the fold of the marked query lowest in
  position, and its run's windows.
-/

module

import LeanVM.Guest.CoreMode.Fn.opening_queries.SemLoop
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreMode.Fam.OpenSemDefs
public import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.B1.Opening.WalkPath
import Mathlib.Tactic.IntervalCases

/-!
# `opening_first`: the first fold and the first run

`opening_first` (`oqFirstT`, level 0, the odd first position) needs at entry the windows of the run at `links[0]`,
none on a level's first path, and guarantees at return the fold of the marked query lowest in position, its own
(`hF`, from the level's marks), left by its row's call (`level0_row`, contract `l0RowSem`), and the windows of its
run, which it stores at `links[1]`: cells of its frame run guaranteed at return (`FAW`, `faNeed`).
-/

namespace LeanVM.Guest.CoreMode.Own.opening_first

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Value
open LeanVM.Guest.CoreMode.Own.opening_queries
open LeanVM.Protocol.Verifier (gen)

public section

variable {σ : Val}

/-- `opening_first`'s block: its slot, its row's dispatch, its walk. -/
theorem oqFirstA_calls {s : Oq} {row : List FnId} {args rets : List V} :
    (∀ f, Stmt.call f args rets ∉ oqFirstA s row) ∧ ∀ x fs, Stmt.dispatch x fs args rets ∈ oqFirstA s row →
      fs = row ∧ args = [.n oqFCoefs, .n 13] ∧ rets = [.n 15, .n 16] := by
  have hW := oqWalkT_flat s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap) (.n oqFFlags)
    true 0 15 (oqBd s oqAf + 4) oqAf true
  have hS := flat_of_atoms (oqSlotT_atoms (.n oqFQueries) (.n oqFNLast) 8)
  refine ⟨fun f h ↦ ?_, fun x fs h ↦ ?_⟩
  · unfold oqFirstA at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact flat_no_call hS h
      · simp at h
    · exact flat_no_call hW h
  · unfold oqFirstA at h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (flat_no_dispatch hS)
      · simp only [List.mem_singleton, Stmt.dispatch.injEq] at h
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    · exact absurd h (flat_no_dispatch hW)

theorem oqFirstA_mem_walk {s : Oq} {row : List FnId} {a : Stmt}
    (h : a ∈ oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap) (.n oqFFlags)
      true 0 15 (oqBd s oqAf + 4) oqAf true) : a ∈ oqFirstA s row := by
  unfold oqFirstA; simp only [List.mem_append]; tauto

/-- `opening_first`'s path: its block, then its `ret []`. -/
theorem first_walk {s : Oq} {row : List FnId} {es : List Ev} {vs : List V}
    (h : walk σ (oqFirstT s row) = .ret es vs) : walk σ (oqFirstA s row) = .fall es ∧ vs = [] := by
  rw [oqFirstT_eq] at h
  obtain ⟨esA, esB, h1, h2, rfl⟩ := walk_flatC_ret (oqFirstA_flatC s row) h
  simp only [walk, walk1, Out.seq, Out.ret.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨by rw [List.append_nil]; exact h1, rfl⟩

/-- `opening_first`'s ghost slots: `slotW` at `8 + j` is ghost `j`. -/
theorem slotW_ghost8 {Cf : CFun} (hpar : Cf.fn.params = oqFirstParams) (hgh : Cf.H.sig.ghosts = 2) {j : ℕ}
    (hj : j < 2) : slotW (Cf.fn.params.map σ ++ ownG Cf.H.sig σ) (8 + j) = σ (.n (GB + j)) := by
  rw [hpar, ownG, hgh]
  interval_cases j <;> rfl

/-- **`opening_first`'s obligations**, at a frame of a level of `n` queries: for core data whose body is the
template over the rows' functions `row` (contract `l0RowSem`, none of them itself), whose contract is
`oqFirstSem pd`, whose runs exempt at entry are the run before's windows at its two ghost words, none at return,
whose frame run cells are guaranteed at return (`faNeed`); given that a marked query with none below it is its own
(`hF`). -/
theorem oqFirst_semF {κ : ℕ} (L : MemoryImage κ) {rd : Reader} (hrd : rd.read = L.read) {s : Oq} (hpd : s.pd ≤ 24)
    {row : List FnId} {Cf : CFun}
    (hbody : Cf.fn.body = oqFirstT s row) (hpar : Cf.fn.params = oqFirstParams)
    (hsm : Cf.sm Cf.fn.id = some (oqFirstSem s.pd)) (hrow : ∀ f ∈ row, Cf.sm f = some l0RowSem)
    (hrow' : Cf.fn.id ∉ row) (hxpre : ∀ q ∈ Cf.xpre, oqXpre 8 s.pd q = true) (hxpost : Cf.xpost = [])
    (hfa : faNeed Cf = true) (hgh : Cf.H.sig.ghosts = 2) (hg0 : σ (.n GB) = σ (oqPv s oqAf))
    (hg1 : σ (.n (GB + 1)) = σ (.n 9)) (hpath : ∃ es vs, walk σ Cf.fn.body = .ret es vs)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ)
    {n : ℕ} (hn : n ≤ 2 ^ 32) (hn1 : 1 ≤ n) (hnl : σ (.n oqFNLast) = gen ^ (n - 1))
    (hF : ∀ j < n, Mk rd (σ (.n oqFQueries)) j → ltCnt rd (σ (.n oqFQueries)) n j = 0 →
      σ (.n 13) = σ (.n oqFQueries) * gen ^ j) :
    SemF Cf rd σ := by
  have hFC := oqFirstA_flatC s row
  have hps : Cf.fn.params.map σ = [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6),
      σ (.n 7)] := by rw [hpar]; rfl
  -- the block's statements hold
  obtain ⟨es0, vs0, hw0⟩ := hpath
  obtain ⟨hA0, -⟩ := first_walk (hbody ▸ hw0)
  have hAC : BlockOkC (fun _ _ _ ↦ True) rd σ (oqFirstA s row) :=
    blockOkC_of_walk hFC hA0 (hholds _ _ hw0) fun _ _ _ ↦ trivial
  have hW : B1.BlockOk rd σ (oqWalkT s (.n 13) (.n oqFLinks) (oqPv s oqAf) (.n 9) (.n oqFTabs) (.n oqFCap)
      (.n oqFFlags) true 0 15 (oqBd s oqAf + 4) oqAf true) :=
    (hAC.mono fun a ha ↦ oqFirstA_mem_walk ha).blockOk (oqWalkT_flat _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hstore : LoadHolds rd (σ (.n oqFLinks)) 1 (σ (.n oqAf)) := hW.atom oqWalkT_mem_store
  have hprev : LoadHolds rd (σ (.n oqFLinks)) 0 (σ (oqPv s oqAf)) := hW.atom oqWalkT_mem_prev
  have hdisp : Stmt.dispatch (.n oqFZeros) row [.n oqFCoefs, .n 13] [.n 15, .n 16] ∈ oqFirstA s row := by
    unfold oqFirstA; simp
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
    obtain ⟨-, rfl⟩ := first_walk (hbody ▸ hwk)
    rfl
  · -- the row's call: its contract has no entry set
    obtain ⟨hA', -⟩ := first_walk (hbody ▸ hwk)
    rcases call_mem_walk (g := f) (args := args) (rets := rets) hFC hA' (by simp) with h | ⟨x, fs, h, hf⟩
    · exact absurd h (oqFirstA_calls.1 _)
    · obtain ⟨rfl, rfl, rfl⟩ := oqFirstA_calls.2 x fs h
      rw [hrow f hf, Option.some.injEq] at hS
      subst hS
      exact ⟨rfl, rfl, fun y hy ↦ hy.elim⟩
  · -- no call of itself
    obtain ⟨hA', -⟩ := first_walk (hbody ▸ hwk)
    rcases call_mem_walk (g := Cf.fn.id) (args := args) (rets := []) hFC hA' (by simp) with h | ⟨x, fs, h, hf⟩
    · exact absurd h (oqFirstA_calls.1 _)
    · obtain ⟨rfl, -, -⟩ := oqFirstA_calls.2 x fs h
      exact absurd hf hrow'
  · -- the return set: the lowest fold, its row's; the run's windows, frame run cells
    rw [hsm, Option.some.injEq] at hS
    subst hS
    obtain ⟨hA', rfl⟩ := first_walk (hbody ▸ hwk)
    rcases hy with ⟨m, hm, e6, j, hj, hmk, hlt, rfl⟩ | ⟨w, -, hlw, o, ho, rfl⟩
    · simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at e6 hmk hlt ⊢
      obtain rfl : m = n - 1 := exp_inj hm (by omega) (e6.symm.trans hnl)
      rw [show n - 1 + 1 = n by omega] at hj hlt
      have hown := hF j hj hmk hlt
      obtain ⟨f, hf, he⟩ := dispatch_mem_walk hA' hdisp
      refine .inr (.inl (.inr ⟨f, _, _, l0RowSem, he, hrow f hf, ?_⟩))
      show foldAddr _ j = (σ (.n 13)).limb 0 * _
      rw [hown, limb_mul_gen_pow, foldAddr, Nat.add_comm]
    · simp only [List.map_nil, List.append_nil, hps, List.getD_cons_succ, List.getD_cons_zero] at hlw
      obtain rfl := loadHolds_unique hlw hstore
      have hlen : 4 * s.pd + 2 + o < (oqRun s oqAf 15).length := by rw [oqRun_length, oqNpw]; omega
      refine .inr (.inr ⟨hfa, .inl ⟨.n oqAf, oqRun s oqAf 15, 4 * s.pd + 2 + o, .n (oqW s oqAf + o),
        atom_mem_walk hA' (oqFirstA_mem_walk (by simp [oqWalkT])), ?_,
        ⟨.load (.n (oqW s oqAf + o)) (.n (oqWp s oqAf)) o,
          atom_mem_walk hA' (oqFirstA_mem_walk (oqWalkT_mem_window (by rw [oqNpw]; omega))),
          List.mem_singleton_self _⟩, rfl⟩⟩)
      rw [List.getElem?_eq_getElem hlen, oqRun_getElem _ _ _ hlen]
      split_ifs with h0 h1
      · omega
      · omega
      · congr 2
        simp only [oqW]
        omega
  · -- the exempt runs: the run before's windows, read through `prev`, not `0`
    have hq := hxpre q hq
    obtain ⟨⟨bs, off⟩, st, lo, hi⟩ := q
    simp only [oqXpre, Bool.and_eq_true, Nat.beq_eq, CIdx.eqK_iff, basesEqK_iff, Nat.ble_eq] at hq
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hoff1⟩, hoff2⟩ := hq
    obtain ⟨ylo, yhi, jj, hlo, hhi, -, hj1, rfl⟩ := hy
    have hw8 := slotW_ghost8 (σ := σ) hpar hgh (j := 0) (by decide)
    have hw9 := slotW_ghost8 (σ := σ) hpar hgh (j := 1) (by decide)
    change rep ((baseC 9).valW _) = some yhi at hhi
    simp only [baseC, CCell.valW, prodW, pow_one, mul_one] at hhi
    rw [show (9 : ℕ) = 8 + 1 from rfl, hw9, hg1, show addressOfIndex 0 = 1 from pow_zero _, ofK_one,
      mul_one] at hhi
    obtain ⟨hyE, htie⟩ := rep_spec hhi
    have hne := tie_prev_ne_zero hrd hW htie (by omega) hyE hpd
    refine .inl ⟨_, hsm, σ (oqPv s oqAf), hne, ?_, off - (4 * s.pd + 2), by omega, ?_⟩
    · show LoadHolds rd ((Cf.fn.params.map σ).getD 4 0) 0 _
      rw [hps]
      exact hprev
    · simp only [CCell.valW, prodW, pow_one, mul_one, zero_mul]
      rw [show (8 : ℕ) = 8 + 0 from rfl, hw8, Nat.add_zero, hg0, show addressOfIndex 0 = 1 from pow_zero _,
        ofK_one, mul_one, B1.limb0_mul_ofK, show 4 * s.pd + 2 + (off - (4 * s.pd + 2)) = off by omega]

end

end LeanVM.Guest.CoreMode.Own.opening_first
