/-
  LeanVM.Guest.Compiled.Obl.Walk

  The obligations of `opening_queries`' specializations and loop helpers, whose inline walks
  dispatch on path windows, from B1's facts on their templates (`B1.Opening.QueriesWalk`).
-/

module

public import LeanVM.Guest.Compiled.Obl.GuestU
public import LeanVM.Guest.B1.Opening.QueriesWalk

/-!
# The windowed Merkle walk

A query of `opening_queries` (`walk_path` inline) dispatches on each path window `wins[g^i]`, `i <
pwN pd`, of a window pointer `wins` it loads: the window, if read, is below `2^pwW pd i`
(`WinsP`), a fact (`winFacts`) at the statement after the load, from the walk relations (`XSpec`):

* a loop helper of shape `s` (`oqLoop0T`, `oqLoop1T` at level `0`) on `[x, N, positions, qptrs,
  …]` runs the walk from `x` to `N` on `qptrs` (`XSpec.loop`, B1's `WinWalkP`, `WinWalk2P`, with
  `x ≠ N`): the pointers it loads name path windows (`oqLoop0T_wins`, `oqLoop1T_wins1`,
  `oqLoop1T_wins2`), and its tail call at `x·g` keeps the walk (`oqLoop0T_tail`, `oqLoop1T_tail`)
  and `x·g ≠ N` (its condition `x·g + N ≠ 0`);
* a deeper specialization (`oqMainT`) on `[…, qptrs, N, odd_g]` has the walk from `1`
  (`XSpec.main`), which its loop call at `x = 1` gets with `1 ≠ N` (its condition `1 + N ≠ 0`);
* a level-0 specialization has `OqStartP` for the `odd` that `odd_g` is: the odd first query, run
  under its branch on `odd_g + 1`, reads the first pointer's path windows, and the loop call gets
  the walk from `1` over `qptrs·odd_g` (`oqMainT_loop1`'s argument).

`loopOk`, `mainOk`: the decided checks, the body the template, the table's `ext` entries, the
analysis with those facts and the loop call as an `ext` site; `loop_obl`, `main_obl`: `OblFn` from
them. The level-0 specialization's odd query sits in a branch, where the analysis takes no facts:
its body is analysed in pieces, the start, the two branches (the odd one with its facts) and the
rest (`main1Ok`), and their obligations put together (`oblList_append`).
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Windows -/

/-- The facts that the path windows at `w`, if read, are below their widths, at statement `i`. -/
def winFacts (pd i w : ℕ) : List (ℕ × Hyp) :=
  (List.range (pwN pd)).map fun c => (i, .mem (.n w) c (2 ^ pwW pd c))

theorem fst_of_mem_winFacts {pd i w : ℕ} {p : ℕ × Hyp} (h : p ∈ winFacts pd i w) : p.1 = i := by
  simp only [winFacts, List.mem_map, List.mem_range] at h
  obtain ⟨c, -, rfl⟩ := h
  rfl

/-- The facts of `winFacts` hold where `w` names path windows. -/
theorem winFacts_holds {pd i w : ℕ} {rd : Reader} {σ : Val} {p : ℕ × Hyp}
    (hw : WinsP rd pd (σ (.n w))) (h : p ∈ winFacts pd i w) : p.2.Holds guestRel rd σ := by
  simp only [winFacts, List.mem_map, List.mem_range] at h
  obtain ⟨c, hc, rfl⟩ := h
  show MemB rd (σ (.n w)) c (2 ^ pwW pd c)
  exact fun v hv => hw c hc v hv

/-! ## Pieces of a body -/

section Pieces

variable {C : CallRel} {U : String → List E → Prop} {rd : Reader} {σ : Val}

/-- **The obligations of `A ++ B`** are `A`'s, then `B`'s. -/
theorem oblList_append : ∀ (A B : List Stmt) (N : Prop),
    OblList C U rd σ (A ++ B) N = OblList C U rd σ A (OblList C U rd σ B N)
  | [], _, _ => rfl
  | s :: A, B, N => by
      show Obl C U rd σ s (OblList C U rd σ (A ++ B) N) = Obl C U rd σ s (OblList C U rd σ A _)
      rw [oblList_append A B N]

end Pieces

/-- The hypotheses of the soundness lemmas at the guest: callees the table does not mark `ext`
meet `guestU` by their table part. -/
theorem guestU_of_sig {rd : Reader} : ∀ f a, (guestTab.sig f).ext = false →
    SigPre guestRel rd (guestTab.sig f) a → guestU rd f a :=
  fun _ _ hx hp => ⟨hp, fun he => absurd he (by rw [hx]; simp)⟩

/-- **A block the analysis accepts with facts, from no hypotheses, has its obligations**, then
any `N` that holds. -/
theorem oblBlock {κ : ℕ} {L : MemoryImage κ} (hκ : κ ≤ maxLogMem) {C : CallRel} {σ : Val}
    (hC : CallsOk L.read C) (w : Want) (facts : List (ℕ × Hyp)) (ss : List Stmt)
    (hf : ∀ p ∈ facts, Stmt.HoldsList C L.read σ (ss.take p.1) True (fun _ => True) →
      p.2.Holds guestRel L.read σ)
    (h : chkT guestTab w facts 0 [] ss = true) {N : Prop} (hN : N) :
    OblList C (guestU L.read) L.read σ ss N :=
  oblT_of_chk guestTab_pows (hκ.trans maxLogMem_le) guestU_of_sig (fun f a r hc => (hC f a r hc).2.2)
    w facts ss hf ss 0 [] N rfl trivial (fun _ h => absurd h List.not_mem_nil) h hN

/-- **A block the analysis with `ext` sites accepts, from no hypotheses, has its obligations**. -/
theorem oblBlockX {κ : ℕ} {L : MemoryImage κ} (hκ : κ ≤ maxLogMem) {C : CallRel} {σ : Val}
    (hC : CallsOk L.read C) (w : Want) (xs : List ℕ) (ss : List Stmt)
    (hx : ∀ i ∈ xs, ∀ s rest, ss.drop i = s :: rest →
      Stmt.HoldsList C L.read σ (ss.take i) True (fun _ => True) →
        XSite guestX guestTab L.read σ s)
    (h : chkTX guestTab w [] xs 0 [] ss = true) {N : Prop} (hN : N) :
    OblList C (guestU L.read) L.read σ ss N :=
  oblTX_of_chk guestTab_pows (hκ.trans maxLogMem_le) (fun f a r hc => (hC f a r hc).2.2) w [] xs ss
    (fun _ h => absurd h List.not_mem_nil) hx ss 0 [] N rfl trivial
    (fun _ h => absurd h List.not_mem_nil) h hN

/-! ## The loop helpers -/

/-- A loop helper's facts: the window pointers its queries read, at the statement after each
load. -/
def loopFacts (s : Oq) : List (ℕ × Hyp) :=
  if s.base = 1 then
    winFacts s.pd 5 14 ++
      winFacts s.pd
        ((oqQueryT s (.n 13) (.n 14) (.n oqCap) (.n oqFlags) (.n oqCoefs) (.n oqHs) 15 true 0).length + 7)
        (oqE1 s + 1)
  else winFacts s.pd 4 13

/-- A loop helper's tail call: its `ext` site. -/
def loopSite (s : Oq) : ℕ := if s.base = 1 then (oqLoop1A s).length else (oqLoop0A s).length

/-- A loop helper's body. -/
def loopT (s : Oq) (name : String) : List Stmt :=
  if s.base = 1 then oqLoop1T s name else oqLoop0T s name

/-- **A loop helper's decided check**: function `g` is named `name`, has ten parameters, its body
is the template, its table entry the walk at its path depth, and the analysis accepts it with its
facts and its tail call as a site. -/
def loopOkF (g : Fn) (name : String) (sh : OqShape) : Bool :=
  decide (g.name = name) && decide (g.params = (List.range 10).map V.n) &&
    decide (xSpecOf name = some (.loop sh.oq.pd sh.oq.base)) && (guestTab.sig name).ext &&
    stmtsEqb g.body (loopT sh.oq name) &&
    chkFnX guestTab (loopFacts sh.oq) [loopSite sh.oq] g

/-- `loopOkF` of function `j`. -/
noncomputable def loopOk (j : ℕ) (name : String) (sh : OqShape) : Bool :=
  loopOkF (coreProgram.getD j default) name sh

theorem guard_ne {C : CallRel} {rd : Reader} {σ : Val} {A : List Stmt} {g : ℕ}
    (hb : BlockOkC C rd σ A) (hsub : ∀ a, Stmt.atom a ∈ oqGuardA g → Stmt.atom a ∈ A)
    (hc : σ (.n (g + 2)) ≠ 0) : σ (.n (g + 4)) ≠ σ (.n oqN) := by
  have c0 := hb.atom (hsub _ (by simp [oqGuardA]) : Stmt.atom (.const (.n g) (word 2 0)) ∈ _)
  have c1 := hb.atom (hsub _ (by simp [oqGuardA]) : Stmt.atom (.mul (.n (g + 1)) (.n oqX) (.n g)) ∈ _)
  have c2 := hb.atom
    (hsub _ (by simp [oqGuardA]) : Stmt.atom (.add (.n (g + 2)) (.n (g + 1)) (.n oqN)) ∈ _)
  have c3 := hb.atom (hsub _ (by simp [oqGuardA]) : Stmt.atom (.const (.n (g + 3)) (word 2 0)) ∈ _)
  have c4 := hb.atom
    (hsub _ (by simp [oqGuardA]) : Stmt.atom (.mul (.n (g + 4)) (.n oqX) (.n (g + 3))) ∈ _)
  simp only [Atom.Holds] at c0 c1 c2 c3 c4
  intro he
  apply hc
  rw [c2, c1, c0, ← c3, ← c4, he, e_add_self]

theorem oqNextT_eq (g : ℕ) (name : String) : oqNextT g name =
    [.callIf (.n (g + 2)) name [.n (g + 4), .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9],
      .ret []] := rfl

theorem loop_tail_args {σ : Val} (g : ℕ) :
    (([.n (g + 4), .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] : List V).map σ).getD 3 0 =
      σ (.n 3) ∧
    (([.n (g + 4), .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] : List V).map σ).getD 0 0 =
      σ (.n (g + 4)) ∧
    (([.n (g + 4), .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8, .n 9] : List V).map σ).getD 1 0 =
      σ (.n 1) := ⟨rfl, rfl, rfl⟩

/-- **A loop helper's obligations**, from its decided check. -/
theorem loop_obl {j : ℕ} {name : String} {sh : OqShape} (hok : loopOk j name sh = true) :
    OblFn (coreProgram.getD j default) := by
  simp only [loopOk, loopOkF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hn, hp⟩, hx⟩, he⟩, hb⟩, hc⟩ := hok
  have hb := stmtsEqb_sound hb
  set s := sh.oq
  have own : ∀ {rd : Reader} {σ : Val}, guestU rd (coreProgram.getD j default).name
      ((coreProgram.getD j default).params.map σ) →
      LoopWalk rd s.pd s.base (σ (.n 3)) (σ (.n 0)) (σ (.n 1)) ∧ σ (.n 0) ≠ σ (.n 1) := by
    intro rd σ h
    have := own_spec h (by rw [hn]; exact he) (by rw [hn]; exact hx)
    rw [hp] at this
    simpa only [XSpec.Holds, getD_range_map (by norm_num : 3 < 10),
      getD_range_map (by norm_num : 0 < 10), getD_range_map (by norm_num : 1 < 10)] using this
  apply oblFn_of_chkX hc
  · intro κ L _ _ C σ _ hpre p hp hl
    obtain ⟨hw, hne⟩ := own hpre
    rw [hb] at hl
    unfold loopFacts at hp
    unfold loopT at hl
    unfold LoopWalk at hw
    by_cases hbase : s.base = 1
    · simp only [hbase, ↓reduceIte] at hp hl hw
      rcases List.mem_append.mp hp with hp | hp
      · rw [fst_of_mem_winFacts hp] at hl
        exact winFacts_holds (oqLoop1T_wins1 le_rfl hl hw hne) hp
      · rw [fst_of_mem_winFacts hp] at hl
        exact winFacts_holds (oqLoop1T_wins2 le_rfl hl hw hne) hp
    · simp only [hbase, ↓reduceIte] at hp hl hw
      rw [fst_of_mem_winFacts hp] at hl
      exact winFacts_holds (oqLoop0T_wins le_rfl hl hw hne) hp
  · intro κ L _ _ C σ _ hpre i hi st ss hd hl
    simp only [List.mem_singleton] at hi
    subst hi
    obtain ⟨hw, hne⟩ := own hpre
    rw [hb] at hd hl
    unfold loopSite loopT at hd hl
    unfold LoopWalk at hw
    by_cases hbase : s.base = 1
    · simp only [hbase, ↓reduceIte] at hd hl hw
      rw [oqLoop1T, List.drop_left, oqNextT_eq] at hd
      obtain ⟨rfl, -⟩ := List.cons.inj hd
      intro hc0 _ sp hsp
      rw [hx] at hsp
      obtain rfl := (Option.some.inj hsp).symm
      simp only [XSpec.Holds, LoopWalk, hbase, ↓reduceIte]
      obtain ⟨e3, e0, e1⟩ := loop_tail_args (σ := σ) (oqG1 s)
      rw [e3, e0, e1]
      have hbk : BlockOkC C L.read σ (oqLoop1A s) :=
        blockOkC_of_take (List.prefix_append _ _) (oqLoop1A_flatC s) le_rfl hl
      exact ⟨oqLoop1T_tail le_rfl hl hw hne,
        guard_ne hbk (fun a h => by unfold oqLoop1A; exact List.mem_append_right _ h) hc0⟩
    · simp only [hbase, ↓reduceIte] at hd hl hw
      rw [oqLoop0T, List.drop_left, oqNextT_eq] at hd
      obtain ⟨rfl, -⟩ := List.cons.inj hd
      intro hc0 _ sp hsp
      rw [hx] at hsp
      obtain rfl := (Option.some.inj hsp).symm
      simp only [XSpec.Holds, LoopWalk, hbase, ↓reduceIte]
      obtain ⟨e3, e0, e1⟩ := loop_tail_args (σ := σ) (oqG0 s)
      rw [e3, e0, e1]
      have hbk : BlockOkC C L.read σ (oqLoop0A s) :=
        blockOkC_of_take (List.prefix_append _ _) (oqLoop0A_flatC s) le_rfl hl
      exact ⟨oqLoop0T_tail le_rfl hl hw hne,
        guard_ne hbk (fun a h => by unfold oqLoop0A; exact List.mem_append_right _ h) hc0⟩

/-! ## The specializations -/

/-- A specialization's statements after its start: the loop call, the chain's end or `0`. -/
def oqMainTl (s : Oq) (loop : String) : List Stmt :=
  let k := oqMK s
  let pos := if s.base = 1 then k - 2 else oqMPos
  let qp := if s.base = 1 then k - 1 else oqMQp
  [.callIf (.n (k + 1)) loop [.n (k + 2), .n oqMN, .n pos, .n qp, .n oqMCap, .n oqMFlags, .n oqMCoefs,
    .n oqMHs, .n 11, .n oqMLamInv]] ++
  (if s.final = 1 then [.atom (.const (.n (k + 3)) (word 0 0)), .ret [.n (k + 3)]]
   else [.atom (.mul (.n (k + 3)) (.n 11) (.n oqMN)), .atom (.load (.n (k + 4)) (.n (k + 3)) 0),
     .atom (.copy (.n (k + 5)) (.n (k + 4))), .ret [.n (k + 5)]])

theorem oqMainT_eq (s : Oq) (loop : String) : oqMainT s loop = oqMainA s ++ oqMainTl s loop := by
  simp only [oqMainT, oqMainTl, List.append_assoc]

theorem oqMainT_one {s : Oq} (hb : s.base = 1) (loop : String) :
    oqMainT s loop =
      oqMainPre ++ .ite (.n 13) oqEvenT (oqOddT s) :: (oqMainPost s ++ oqMainTl s loop) := by
  rw [oqMainT_eq, oqMainA_one hb, List.append_assoc, List.cons_append]

/-- What the analysis assumes of a specialization at its returns: nothing. -/
def mainW : Want := ⟨(List.range 9).map V.n, []⟩

/-- **The level-0 specialization's pieces, analysed**: its start, the even branch, the odd
branch with the facts of its first window pointer, and the rest with the loop call as a site. -/
def main1Ok (s : Oq) (loop : String) : Bool :=
  chkT guestTab mainW [] 0 [] oqMainPre && chkT guestTab mainW [] 0 [] oqEvenT &&
    chkT guestTab mainW (winFacts s.pd 2 16) 0 [] (oqOddT s) &&
    chkTX guestTab mainW [] [(oqMainPost s).length] 0 [] (oqMainPost s ++ oqMainTl s loop)

/-- **A specialization's decided check**: function `g` is named `name`, has nine parameters, its
body is the template calling the loop helper `loop`, its and its loop's table entries the walk at
its path depth, and the analysis accepts it: deeper with its loop call as a site, at level `0` in
pieces (`main1Ok`). -/
def mainOkF (g : Fn) (name : String) (sh : OqShape) (loop : String) : Bool :=
  decide (g.name = name) && decide (g.params = (List.range 9).map V.n) &&
    decide (xSpecOf name = some (.main sh.oq.pd sh.oq.base)) && (guestTab.sig name).ext &&
    decide (xSpecOf loop = some (.loop sh.oq.pd sh.oq.base)) &&
    stmtsEqb g.body (oqMainT sh.oq loop) &&
    (if sh.oq.base = 1 then main1Ok sh.oq loop
     else chkFnX guestTab [] [(oqMainA sh.oq).length] g)

/-- `mainOkF` of function `j`. -/
noncomputable def mainOk (j : ℕ) (name : String) (sh : OqShape) (loop : String) : Bool :=
  mainOkF (coreProgram.getD j default) name sh loop

theorem main_call_args {σ : Val} (k pos qp : ℕ) :
    (([.n (k + 2), .n oqMN, .n pos, .n qp, .n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMHs, .n 11,
      .n oqMLamInv] : List V).map σ).getD 3 0 = σ (.n qp) ∧
    (([.n (k + 2), .n oqMN, .n pos, .n qp, .n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMHs, .n 11,
      .n oqMLamInv] : List V).map σ).getD 0 0 = σ (.n (k + 2)) ∧
    (([.n (k + 2), .n oqMN, .n pos, .n qp, .n oqMCap, .n oqMFlags, .n oqMCoefs, .n oqMHs, .n 11,
      .n oqMLamInv] : List V).map σ).getD 1 0 = σ (.n oqMN) := ⟨rfl, rfl, rfl⟩

/-- The loop call's start `1` and `1 ≠ N`, from the start's constants and the call's condition. -/
theorem main_start {σ : Val} {k : ℕ} (k0 : σ (.n k) = word 1 0)
    (k1 : σ (.n (k + 1)) = σ (.n k) + σ (.n oqMN)) (k2 : σ (.n (k + 2)) = word 1 0)
    (hc : σ (.n (k + 1)) ≠ 0) : σ (.n (k + 2)) = 1 ∧ σ (.n (k + 2)) ≠ σ (.n oqMN) := by
  refine ⟨by rw [k2, B1.word_one], fun he => hc ?_⟩
  rw [k1, k0, ← k2, he, e_add_self]

/-- The odd branch's first window pointer (cell `16`, `qptrs[g^0]`) names path windows. -/
theorem oqOddT_wins {C : CallRel} {rd : Reader} {σ : Val} {s : Oq} {odd : ℕ}
    (hw : OqStartP rd s.pd odd (σ (.n oqMQp)) (σ (.n oqMN)) (σ (.n oqMOdd)))
    (h : Stmt.HoldsList C rd σ ((oqOddT s).take 2) True (fun _ => True)) : WinsP rd s.pd (σ (.n 16)) := by
  have e : (oqOddT s).take 2 = [.atom (.load (.n 15) (.n oqMPos) 0), .atom (.load (.n 16) (.n oqMQp) 0)] :=
    rfl
  rw [e] at h
  have p16 := atom_of_mem rfl h (by simp : Stmt.atom (.load (.n 16) (.n oqMQp) 0) ∈ _)
  simp only [Atom.Holds] at p16
  exact hw.1 _ p16

/-- **A specialization's obligations**, from its decided check. -/
theorem main_obl {j : ℕ} {name : String} {sh : OqShape} {loop : String}
    (hok : mainOk j name sh loop = true) : OblFn (coreProgram.getD j default) := by
  simp only [mainOk, mainOkF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hn, hp⟩, hx⟩, he⟩, hxl⟩, hb⟩, hc⟩ := hok
  have hb := stmtsEqb_sound hb
  set s := sh.oq
  have own : ∀ {rd : Reader} {σ : Val}, guestU rd (coreProgram.getD j default).name
      ((coreProgram.getD j default).params.map σ) →
      MainWalk rd s.pd s.base (σ (.n 6)) (σ (.n 7)) (σ (.n 8)) := by
    intro rd σ h
    have := own_spec h (by rw [hn]; exact he) (by rw [hn]; exact hx)
    rw [hp] at this
    simpa only [XSpec.Holds, getD_range_map (by norm_num : 6 < 9),
      getD_range_map (by norm_num : 7 < 9), getD_range_map (by norm_num : 8 < 9)] using this
  by_cases hbase : s.base = 1
  · simp only [hbase, ↓reduceIte, main1Ok, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨hpre, hev⟩, hodd⟩, hrest⟩ := hc
    intro κ L _ h2 C σ hC hpre'
    obtain ⟨odd, hu, hw⟩ : ∃ odd, σ (.n 8) = gen ^ odd ∧ OqStartP L.read s.pd odd (σ (.n 6))
        (σ (.n 7)) (σ (.n 8)) := by
      have := own hpre'
      simp only [MainWalk, hbase, ↓reduceIte] at this
      exact this
    rw [hb, oqMainT_one hbase, oblList_append]
    have hQ : OblList C (guestU L.read) L.read σ (oqMainPost s ++ oqMainTl s loop) True := by
      refine oblBlockX h2 hC mainW _ _ ?_ hrest trivial
      intro i hi st ss hd hl
      simp only [List.mem_singleton] at hi
      subst hi
      rw [List.drop_left] at hd
      simp only [oqMainTl, hbase, ↓reduceIte, List.cons_append, List.nil_append] at hd
      obtain ⟨rfl, -⟩ := List.cons.inj hd
      rw [List.take_left] at hl
      have hbk := ((holdsList_flatC (flatC_atoms (oqMainPost_atoms s)) _ _).mp hl).1
      have k0 := hbk.atom (by simp [oqMainPost] : Stmt.atom (.const (.n (oqMK s)) (word 1 0)) ∈ _)
      have k1 := hbk.atom
        (by simp [oqMainPost] : Stmt.atom (.add (.n (oqMK s + 1)) (.n (oqMK s)) (.n oqMN)) ∈ _)
      have k2 := hbk.atom
        (by simp [oqMainPost] : Stmt.atom (.const (.n (oqMK s + 2)) (word 1 0)) ∈ _)
      have k4 := hbk.atom
        (by simp [oqMainPost] : Stmt.atom (.mul (.n (oqMK s - 1)) (.n oqMQp) (.n oqMOdd)) ∈ _)
      simp only [Atom.Holds] at k0 k1 k2 k4
      intro hc0 _ sp hsp
      rw [hxl] at hsp
      obtain rfl := (Option.some.inj hsp).symm
      obtain ⟨e3, e0, e1⟩ := main_call_args (σ := σ) (oqMK s) (oqMK s - 2) (oqMK s - 1)
      obtain ⟨x1, xne⟩ := main_start k0 k1 k2 hc0
      simp only [XSpec.Holds, LoopWalk, hbase, ↓reduceIte]
      rw [e3, e0, e1, x1, k4]
      refine ⟨hw.2 hu, ?_⟩
      rw [← x1]
      exact xne
    have hI : Obl C (guestU L.read) L.read σ (.ite (.n 13) oqEvenT (oqOddT s))
        (OblList C (guestU L.read) L.read σ (oqMainPost s ++ oqMainTl s loop) True) :=
      fun _ => ⟨fun _ => oblBlock h2 hC mainW [] _ (fun _ h => absurd h List.not_mem_nil) hev hQ,
        fun _ => oblBlock h2 hC mainW _ _ (fun p hp hl => by
          rw [fst_of_mem_winFacts hp] at hl
          exact winFacts_holds (oqOddT_wins hw hl) hp) hodd hQ⟩
    exact oblBlock h2 hC mainW [] _ (fun _ h => absurd h List.not_mem_nil) hpre hI
  · simp only [hbase, ↓reduceIte] at hc
    have own0 : ∀ {rd : Reader} {σ : Val}, guestU rd (coreProgram.getD j default).name
        ((coreProgram.getD j default).params.map σ) → WinWalkP rd s.pd (σ (.n 6)) 1 (σ (.n 7)) := by
      intro rd σ h
      have := own h
      simp only [MainWalk, hbase, ↓reduceIte] at this
      exact this
    apply oblFn_of_chkX hc (fun _ _ _ _ _ _ _ p hp => absurd hp List.not_mem_nil)
    intro κ L _ _ C σ _ hpre i hi st ss hd hl
    simp only [List.mem_singleton] at hi
    subst hi
    rw [hb, oqMainT_eq] at hd hl
    rw [List.drop_left] at hd
    simp only [oqMainTl, hbase, ↓reduceIte, List.cons_append, List.nil_append] at hd
    obtain ⟨rfl, -⟩ := List.cons.inj hd
    have hbk : BlockOkC C L.read σ (oqMainA s) :=
      blockOkC_of_take (List.prefix_append _ _) (flatC_of_flat (oqMainA_flat hbase)) le_rfl hl
    have k0 := hbk.atom (by simp [oqMainA, hbase] : Stmt.atom (.const (.n (oqMK s)) (word 1 0)) ∈ _)
    have k1 := hbk.atom
      (by simp [oqMainA, hbase] : Stmt.atom (.add (.n (oqMK s + 1)) (.n (oqMK s)) (.n oqMN)) ∈ _)
    have k2 := hbk.atom
      (by simp [oqMainA, hbase] : Stmt.atom (.const (.n (oqMK s + 2)) (word 1 0)) ∈ _)
    simp only [Atom.Holds] at k0 k1 k2
    intro hc0 _ sp hsp
    rw [hxl] at hsp
    obtain rfl := (Option.some.inj hsp).symm
    obtain ⟨e3, e0, e1⟩ := main_call_args (σ := σ) (oqMK s) oqMPos oqMQp
    obtain ⟨x1, xne⟩ := main_start k0 k1 k2 hc0
    simp only [XSpec.Holds, LoopWalk, hbase, ↓reduceIte]
    rw [e3, e0, e1, x1]
    refine ⟨own0 hpre, ?_⟩
    rw [← x1]
    exact xne

end
end LeanVM.Guest.Compiled.Obl
