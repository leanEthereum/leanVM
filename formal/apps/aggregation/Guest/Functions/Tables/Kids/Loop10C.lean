/-
  Guest.Functions.Tables.Kids.Loop10C

  `verify_tables_loop0` (the table sumcheck's rounds) complete and placed: iteration `k` keeps the
  run of the sponge's state after round `k` in its frame and stores its address into record `k + 1`.
-/

module

public import Guest.Functions.KeccakGkr.LoopRuns
public import Guest.Functions.Tables.VerifyTablesComplete.ZDefs
public import Guest.Functions.Tables.VerifyTables.Loop10
public import Guest.Memory.LiftPure
public import Guest.Functions.ForwardEval.Canon
public import Guest.Functions.FiatShamir.LeafPlaced
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import Guest.StmtsAppend
import Mathlib.Tactic.Ring

/-!
# `verify_tables_loop0`, placed

The rounds `0 ..< n` from the state `S0`, the claim `cl0` and the stream words `xs` at `bcur`
(`zcRec`). Record `j` of `zc_rounds` at `rb` (three words at `rb + 3j`) holds a pointer to a run of
round `j`'s state, the cursor `ptr bcur · g^(3j)` and round `j`'s claim (`zcRecW`).

* `l10Ptr`: the records' state pointers for iterations `k` on: the run `a` up to record `k`, then
  iteration `k + i`'s run at `fp + i·fs f + cert f 35`.
* `l10Lin`: what iterations `k ..< n` read: records `k ..= n`, the state at `a`, the stream, the
  challenges `zc_rk` and the running products `zc_cprod`.
* `l10_it`: an iteration's honest valuation on its words.
* `verify_tables_loop0_completeAtFBT`: the loop entered on the run `a`, complete within `n` frames
  and its last tail frame by a tree exact at every node (`l10_exactFree`), returning its iterations'
  runs (`loopOut`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.VerifySub (ptr loopParams loopOut loopBody ptr_add loopRuns_completeAtLR)
open LeanVM.Guest.Functions.ForwardEval (ev ev_spec ev_params Good Side holds_of_good holds_of_pure)
open Common.Parameters Iop
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The records -/

/-- The records' state pointers for iterations `k` on: the run `a` up to record `k`, then iteration
`k + i`'s run at `fp + i·fs f + cert f 35`. -/
noncomputable def l10Ptr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k a fp j : ℕ) : E :=
  if j ≤ k then ptr a else
    ptr (fp + (j - k - 1) * fs fn_idx% «verify_tables_loop0» + cert fn_idx% «verify_tables_loop0» (.n 35))

theorem l10Ptr_next {k a fp j : ℕ} (h : k < j) :
    l10Ptr fs cert (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 35))
        (fp + fs fn_idx% «verify_tables_loop0») j = l10Ptr fs cert k a fp j := by
  unfold l10Ptr
  have hn : ¬ j ≤ k := by omega
  by_cases hj : j ≤ k + 1
  · simp only [hj, hn, ↓reduceIte]
    rw [show j - k - 1 = 0 by omega, Nat.zero_mul, Nat.add_zero]
  · simp only [hj, hn, ↓reduceIte]
    rw [show j - k - 1 = (j - (k + 1) - 1) + 1 by omega]
    congr 1
    ring

/-- Records `lo ..= hi`, three words each. -/
def recsW (tr : ℕ → E) (S0 : KeccakState) (cl0 cur0 : E) (xs : List E) (lo hi : ℕ) : List E :=
  (List.range (hi + 1 - lo)).flatMap fun i ↦ zcRecW tr S0 cl0 cur0 xs (lo + i)

theorem recsW_succ {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} {lo hi : ℕ}
    (h : lo < hi + 1) :
    recsW tr S0 cl0 cur0 xs lo hi = zcRecW tr S0 cl0 cur0 xs lo ++ recsW tr S0 cl0 cur0 xs (lo + 1) hi := by
  unfold recsW
  rw [show hi + 1 - lo = (hi + 1 - (lo + 1)) + 1 by omega, List.range_succ_eq_map, List.flatMap_cons]
  simp only [Nat.add_zero, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [show lo + (i + 1) = lo + 1 + i by omega]

theorem recsW_congr {tr tr' : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} {lo hi : ℕ}
    (h : ∀ j, lo ≤ j → tr' j = tr j) :
    recsW tr' S0 cl0 cur0 xs lo hi = recsW tr S0 cl0 cur0 xs lo hi := by
  unfold recsW zcRecW
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [h _ (by omega)]

theorem recsW_length {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} {lo hi : ℕ} :
    (recsW tr S0 cl0 cur0 xs lo hi).length = 3 * (hi + 1 - lo) := by
  unfold recsW
  rw [List.length_flatMap]
  simp [zcRecW, List.sum_replicate, Nat.mul_comm]

/-- **What iterations `k ..< n` read**, iteration `k`'s frame at `fp` and the run `a` it starts from:
records `k ..= n` at `rb + 3k`, the state of round `k` at `a`, the stream at `bcur`, the challenges at
`bk` and the running products at `bp`. -/
noncomputable def l10Lin (fs : FnId → ℕ) (cert : FnId → V → ℕ) (S0 : KeccakState) (cl0 : E) (xs : List E)
    (n rb bcur bk bp k a fp : ℕ) : Main.Layout :=
  [(rb + 3 * k, recsW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k n),
    (a, cellsList (zcRec S0 cl0 xs k).1), (bcur, xs), (bk, zcRkW S0 cl0 xs n),
    (bp, zcCprodW S0 cl0 xs n)]

theorem readsAt_ptr_append {rd : Reader} {b : ℕ} {xs ys : List E} (h : ReadsAt rd (ptr b) (xs ++ ys)) :
    ReadsAt rd (ptr (b + xs.length)) ys := by
  rw [ptr_add]
  exact (VerifySub.readsAt_append.mp h).2

theorem l10Lin_mem {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp k a fp : ℕ} {rd : Reader}
    (hk : k + 1 < n) (h : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp))
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 35))) (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 35))
      (fp + fs fn_idx% «verify_tables_loop0»)) := by
  intro q hq
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have h0 := h _ (List.mem_cons_self ..)
    rw [recsW_succ (by omega)] at h0
    have := readsAt_ptr_append h0
    rw [show rb + 3 * k + (zcRecW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k).length = rb + 3 * (k + 1) by
      simp only [zcRecW, List.length_cons, List.length_nil]; ring] at this
    rw [recsW_congr fun j hj ↦ l10Ptr_next (by omega)]
    exact this
  · exact hR
  all_goals exact h _ (by simp [l10Lin])

theorem l10Lin_reg {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp k a fp i : ℕ}
    (hk : k + 1 < n)
    (h : RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 35))
      (fp + fs fn_idx% «verify_tables_loop0»)) i) :
    RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
      RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n 35), cellsList (zcRec S0 cl0 xs (k + 1)).1)] i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · refine Or.inl ⟨_, List.mem_cons_self .., by simp only at h1 ⊢; omega, ?_⟩
    simp only [recsW_length] at h2 ⊢
    omega
  · exact Or.inr ⟨_, List.mem_singleton_self _, h1, h2⟩
  all_goals exact Or.inl ⟨_, by simp [l10Lin], h1, h2⟩

/-! ## The loop's facts -/

theorem l10_isLoop : coreProgram.loop fn_idx% «verify_tables_loop0» = true := by decide +kernel

/-- An atom of `l10Atoms` by its index. -/
theorem l10_mem {x : Atom} (i : ℕ) (h : l10Atoms[i]? = some (.atom x)) : Stmt.atom x ∈ l10Atoms :=
  List.mem_of_getElem? h

theorem l10_run : Stmt.atom (.frameAddr (.n 48) (vRun 35 13)) ∈ l10Atoms := l10_mem 30 (by rfl)

theorem l10_kernel : l10Atoms.filterMap Main.Stmt.addrS = [(.n 48, .n 35)] ∧
    l10Atoms.filterMap Main.Stmt.allocSz = [] ∧ l10Atoms.all noLoadIte = true := by
  decide +kernel

theorem l10_body : l10Body = loopBody l10Atoms 66 68 fn_idx% «verify_tables_loop0» := rfl

theorem mem_blockAtoms' {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (mem_blockAtoms' h)

theorem l10_fit (hrf : Lift.RunsFit fs cert) :
    cert fn_idx% «verify_tables_loop0» (.n 35) + 13 ≤ fs fn_idx% «verify_tables_loop0» := by
  obtain ⟨fn, hf, -, hb⟩ := l10Found
  have hm : Atom.frameAddr (.n 48) (.n 35 :: vRun 36 12) ∈ Lift.blockAtoms fn.body := by
    rw [hb]
    refine mem_blockAtoms' (List.mem_append_left _ ?_)
    have := l10_run
    rwa [show vRun 35 13 = .n 35 :: vRun 36 12 by simp [vRun, List.range_succ_eq_map]] at this
  simpa using hrf _ _ hf _ _ _ hm

/-! ## Loads on an evaluated valuation -/

section
variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

private theorem load_val {d p : V} {off : ℕ} (hg : Good rd S w σ (.load d p off))
    (hS : Atom.load d p off ∉ S) {v : E} (h : LoadHolds rd (σ p) off v) : σ d = v := by
  rcases hg with h' | h'
  · exact absurd h' hS
  · rw [h']; unfold ForwardEval.rdAt; rw [h.2]; rfl

private theorem good_mul {d x y : V} (h : x.idx < d.idx ∧ y.idx < d.idx) (hg : Good rd S w σ (.mul d x y)) :
    σ d = σ x * σ y := by
  simp only [Good, h.1, h.2, and_self, ↓reduceIte] at hg
  exact hg

private theorem holds_store {d p : V} {off : ℕ} (hS : Atom.load d p off ∈ S)
    (hg : Good rd S w σ (.load d p off)) (h : LoadHolds rd (σ p) off (σ d)) :
    (Atom.load d p off).Holds rd σ :=
  holds_of_good hg (by simp only [Side, hS, ↓reduceIte]; exact h)

private theorem holds_read {d p : V} {off : ℕ} (hS : Atom.load d p off ∉ S)
    (hg : Good rd S w σ (.load d p off)) {v : E} (h : LoadHolds rd (σ p) off v) :
    (Atom.load d p off).Holds rd σ :=
  holds_of_good hg (by simp only [Side, hS, ↓reduceIte]; exact ⟨h.1, by rw [h.2]; rfl⟩)

end

/-! ## An iteration -/

/-- The loop's stores: the next record's pointer, the challenge, the next record's cursor and claim,
the next running product. -/
def l10S : List Atom :=
  [.load (.n 48) (.n 8) 3, .load (.n 35) (.n 57) 0, .load (.n 59) (.n 8) 4, .load (.n 56) (.n 8) 5,
    .load (.n 62) (.n 63) 1]

theorem l10_chk : ForwardEval.chk 6 l10Atoms = some 69 := by decide +kernel

theorem l10_stores : ForwardEval.storesOf 6 l10Atoms = l10S := by decide +kernel

/-- The loop's loads: the two records, the stream, the state, the challenge, the running products. -/
def l10LoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 8) && decide (q.2 < 6)) || (decide (q.1 = .n 9) && decide (q.2 < 3)) ||
    (decide (q.1 = .n 11) && decide (8 ≤ q.2 ∧ q.2 < 13)) || (decide (q.1 = .n 57) && decide (q.2 = 0)) ||
    (decide (q.1 = .n 60) && decide (q.2 = 0)) || (decide (q.1 = .n 63) && decide (q.2 = 1))

theorem l10C_loads : (l10Atoms.filterMap Stmt.loadS).all l10LoadOk = true := by decide +kernel

theorem ptr_limb' (a off : ℕ) : (ptr a).limb 0 * addressOfIndex off = addressOfIndex (a + off) := by
  simpa using VerifySub.ptr_mul_gen_limb a 0 off

/-- **An iteration of `verify_tables_loop0` on its words**: the honest valuation, the next
iteration's guard and argument, the run's address, its loads within its words and its run. -/
theorem l10_it {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp : ℕ} {tabs : E}
    (hxl : xs.length = 3 * n) {k : ℕ} (hk : k < n) (a fp : ℕ) {rd : Reader}
    (hL : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp))
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 35))) (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ n, ptr rb, tabs, ptr bk, ptr bp] ∧
      (∀ x, Stmt.atom x ∈ l10Atoms → x.Holds rd σ) ∧ σ (.n 66) = gen ^ k * gen + gen ^ n ∧
      σ (.n 68) = gen ^ k * gen ∧ σ (.n 48) = ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 35)) ∧
      ∀ q ∈ l10Atoms.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
          RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n 35), cellsList (zcRec S0 cl0 xs (k + 1)).1)] i) := by
  set q := fp + cert fn_idx% «verify_tables_loop0» (.n 35) with hq
  set Sk := (zcRec S0 cl0 xs k).1 with hSk
  set c0 := xs.getD (3 * k) 0
  set c2 := xs.getD (3 * k + 1) 0
  set c3 := xs.getD (3 * k + 2) 0
  set cl := (zcRec S0 cl0 xs k).2
  -- the words
  have mR : (rb + 3 * k, recsW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k n) ∈
      l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp := List.mem_cons_self ..
  have mA : (a, cellsList Sk) ∈ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp := by simp [l10Lin, hSk]
  have mX : (bcur, xs) ∈ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp := by simp [l10Lin]
  have mK : (bk, zcRkW S0 cl0 xs n) ∈ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp := by simp [l10Lin]
  have mP : (bp, zcCprodW S0 cl0 xs n) ∈ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp := by simp [l10Lin]
  have hrec := hL _ mR
  rw [recsW_succ (by omega), recsW_succ (by omega)] at hrec
  simp only [zcRecW, List.cons_append, List.nil_append] at hrec
  have r0 : LoadHolds rd (ptr (rb + 3 * k)) 0 (ptr a) := by
    have := hrec 0 (by simp); simpa [l10Ptr] using this
  have r1 : LoadHolds rd (ptr (rb + 3 * k)) 1 (ptr bcur * gen ^ (3 * k)) := hrec 1 (by simp)
  have r2 : LoadHolds rd (ptr (rb + 3 * k)) 2 cl := hrec 2 (by simp)
  have r3 : LoadHolds rd (ptr (rb + 3 * k)) 3 (ptr q) := by
    have := hrec 3 (by simp); simpa [l10Ptr, hq] using this
  have r4 : LoadHolds rd (ptr (rb + 3 * k)) 4 (ptr bcur * gen ^ (3 * (k + 1))) := hrec 4 (by simp)
  have r5 : LoadHolds rd (ptr (rb + 3 * k)) 5 (zcRec S0 cl0 xs (k + 1)).2 := hrec 5 (by simp)
  have hxs : ReadsAt rd (ptr bcur) xs := hL _ mX
  have X : ∀ i < 3, LoadHolds rd (ptr bcur * gen ^ (3 * k)) i (xs.getD (3 * k + i) 0) := fun i hi ↦ by
    rw [loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ (by rw [hxl]; omega)]; exact hxs _ (by rw [hxl]; omega)
  have hcap := ptrAt_of_readsCells (hL _ mA)
  have hrk := hL _ mK
  have hcp := hL _ mP
  have lrk : LoadHolds rd (ptr bk * gen ^ k) 0 (zcCh S0 cl0 xs k) := by
    have := hrk k (by simp [zcRkW]; omega)
    rw [loadHolds_mul_gen_pow]; simpa [zcRkW] using this
  have lcp : ∀ j ≤ n, LoadHolds rd (ptr bp) j (((List.range j).map (zcCh S0 cl0 xs)).prod) := fun j hj ↦ by
    have := hcp j (by simp [zcCprodW]; omega)
    simpa [zcCprodW] using this
  -- the honest valuation
  set l : List E := [gen ^ k, gen ^ n, ptr rb, tabs, ptr bk, ptr bp] with hl
  set w : ℕ → E := fun i ↦ if i = 48 then ptr q else 0 with hw
  have g := (ev_spec rd w l10Atoms l l10_chk).2.2
  have pq : ∀ i (hi : i < 6), Val.ofArgs (ev rd w l l10Atoms) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) l10_chk (by simpa [hl] using hi)
  rw [show l.length = 6 from rfl, l10_stores] at g
  generalize Val.ofArgs (ev rd w l l10Atoms) = σ at g pq
  have p0 : σ (.n 0) = gen ^ k := pq 0 (by norm_num)
  have p1 : σ (.n 1) = gen ^ n := pq 1 (by norm_num)
  have p2 : σ (.n 2) = ptr rb := pq 2 (by norm_num)
  have p4 : σ (.n 4) = ptr bk := pq 4 (by norm_num)
  have p5 : σ (.n 5) = ptr bp := pq 5 (by norm_num)
  have gA : ∀ x, Stmt.atom x ∈ l10Atoms → Good rd l10S w σ x := fun x hx ↦ g _ hx
  have M : ∀ x, Stmt.atom x ∈ l10Atoms → Stmt.atom x ∈ l10Atoms := fun _ h ↦ h
  have e6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 0 (by rfl)))
  have e7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 1 (by rfl)))
  have e8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := good_mul (by decide) (gA _ (l10_mem 2 (by rfl)))
  have v8 : σ (.n 8) = ptr (rb + 3 * k) := by rw [e8, e7, e6, p0, p2, ptr_add]; ring
  have v9 : σ (.n 9) = ptr bcur * gen ^ (3 * k) :=
    load_val (gA (.load (.n 9) (.n 8) 1) (l10_mem 3 (by rfl))) (by decide +kernel) (by rw [v8]; exact r1)
  have v10 : σ (.n 10) = cl :=
    load_val (gA (.load (.n 10) (.n 8) 2) (l10_mem 4 (by rfl))) (by decide +kernel) (by rw [v8]; exact r2)
  have v11 : σ (.n 11) = ptr a :=
    load_val (gA (.load (.n 11) (.n 8) 0) (l10_mem 5 (by rfl))) (by decide +kernel) (by rw [v8]; exact r0)
  have v12 : σ (.n 12) = c0 :=
    load_val (gA (.load (.n 12) (.n 9) 0) (l10_mem 6 (by rfl))) (by decide +kernel) (by rw [v9]; exact X 0 (by norm_num))
  have v15 : σ (.n 15) = c2 :=
    load_val (gA (.load (.n 15) (.n 9) 1) (l10_mem 9 (by rfl))) (by decide +kernel) (by rw [v9]; exact X 1 (by norm_num))
  have v18 : σ (.n 18) = c3 :=
    load_val (gA (.load (.n 18) (.n 9) 2) (l10_mem 12 (by rfl))) (by decide +kernel) (by rw [v9]; exact X 2 (by norm_num))
  have v13 : σ (.n 13) = σ (.n 12) := gA (.copy (.n 13) (.n 12)) (l10_mem 7 (by rfl))
  have v16 : σ (.n 16) = σ (.n 15) := gA (.copy (.n 16) (.n 15)) (l10_mem 10 (by rfl))
  have v19 : σ (.n 19) = σ (.n 18) := gA (.copy (.n 19) (.n 18)) (l10_mem 13 (by rfl))
  have v14 : σ (.n 14) = word 0 1 := gA (.const (.n 14) (word 0 1)) (l10_mem 8 (by rfl))
  have v17 : σ (.n 17) = word 0 1 := gA (.const (.n 17) (word 0 1)) (l10_mem 11 (by rfl))
  have v20 : σ (.n 20) = word 0 1 := gA (.const (.n 20) (word 0 1)) (l10_mem 14 (by rfl))
  have vc : ∀ j < 5, σ (.n (21 + j)) = (capOf Sk).getD j 0 := fun j hj ↦
    load_val (gA (.load (.n (21 + j)) (.n 11) (8 + j))
      (l10_mem (15 + j) (by interval_cases j <;> rfl))) (by interval_cases j <;> decide +kernel)
      (by rw [v11]; exact hcap j hj)
  have v26 : σ (.n 26) = σ (.n 19) := gA (.copy (.n 26) (.n 19)) (l10_mem 20 (by rfl))
  have v27 : σ (.n 27) = σ (.n 20) := gA (.copy (.n 27) (.n 20)) (l10_mem 21 (by rfl))
  have v28 : σ (.n 28) = 0 := gA (.const (.n 28) 0) (l10_mem 22 (by rfl))
  have v29 : σ (.n 29) = 0 := gA (.const (.n 29) 0) (l10_mem 23 (by rfl))
  have v31 : σ (.n 31) = 0 := gA (.const (.n 31) 0) (l10_mem 25 (by rfl))
  have v32 : σ (.n 32) = 0 := gA (.const (.n 32) 0) (l10_mem 26 (by rfl))
  -- the permutation
  set ins : List V := rateIns 3 [.n 13, .n 14, .n 16, .n 17, .n 19, .n 20] 26 ++ vRun 21 5 with hins
  have hil : ins.length = 13 := by simp [hins, rateIns, vRun]
  have hcl : (capOf Sk).length = 5 := by simp [capOf]
  have hmap : ins.map σ = [c0, c2, c3].flatMap (fun x ↦ [x, word 0 Common.Transcript.dsObserve]) ++
      List.replicate (8 - 2 * [c0, c2, c3].length) 0 ++ capOf Sk := by
    have hv : (vRun 21 5).map σ = capOf Sk := by
      apply List.ext_getElem (by simp [vRun, hcl])
      intro j h1 h2
      have hj : j < 5 := by simpa [vRun] using h1
      simp only [List.getElem_map, vRun, List.getElem_range]
      rw [vc j hj, List.getD_eq_getElem _ _ h2]
    rw [hins, List.map_append, hv]
    simp [rateIns, v13, v16, v19, v14, v17, v20, v26, v27, v28, v29, v12, v15, v18, Common.Transcript.dsObserve]
  have gk : Good rd l10S w σ (.keccak (ins ++ zeroSlots 31) (vRun 35 13) fsFlags) :=
    gA _ (l10_mem 29 (by rw [hins]; rfl))
  have hk : (Atom.keccak (ins ++ zeroSlots 31) (vRun 35 13) fsFlags).Holds rd σ := by
    have hn : ((ins ++ zeroSlots 31).map σ).length = 17 := by simp [hil, zeroSlots]
    have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots 31).map σ).getD (13 + k.val) 0 = 0 := by
      intro k
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hn]; omega), Option.getD_some,
        List.getElem_map, List.getElem_append_right (by omega)]
      match k with
      | 0 => simpa [hil, zeroSlots] using v31
      | 1 => simpa [hil, zeroSlots] using v32
      | 2 => simpa [hil, zeroSlots] using v31
      | 3 => simpa [hil, zeroSlots] using v32
    obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots 31).map σ)
      (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots 31).map σ)) false))).mpr
      ⟨hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
    refine holds_of_good gk ?_
    simp only [Side, hin]
    simp [vRun, keccakOutCount, KeccakFlagBits.written]
  set s := ((⟨Sk, []⟩ : Fs).absorbAll [c0, c2, c3] Common.Transcript.dsObserve).squeeze with hs
  have hsq : s = (cellsOfState (permOf (ins.map σ)) false 0, ⟨permOf (ins.map σ), []⟩) := by
    rw [hs, ← ((sim_ofWords Sk).absorbAll [c0, c2, c3] Common.Transcript.dsObserve).squeeze,
      ofWords_absorbAll_squeeze _ _ _ (by simp), hmap]
    rfl
  have hz : zcRec S0 cl0 xs (k + 1) = (s.2.state, polyEval [c0, cl + sumE [c2, c3], c2, c3] s.1) := by
    rw [zcRec.eq_2]
  have hch : zcCh S0 cl0 xs k = s.1 := by unfold zcCh; rfl
  have hS1 : (zcRec S0 cl0 xs (k + 1)).1 = permOf (ins.map σ) := by
    rw [hz, hsq]
  have hout : ∀ c (hc : c < 13), σ (.n (35 + c)) = cellsOfState (zcRec S0 cl0 xs (k + 1)).1 false ⟨c, hc⟩ := by
    intro c hc
    have := (keccakHolds_fs.mp hk.2.2).2 ⟨c, hc⟩
    rw [List.map_append, permOf_append (by simp [hil])] at this
    simp only [vRun, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, Function.comp_apply] at this
    rw [hS1]; exact this
  have v35 : σ (.n 35) = zcCh S0 cl0 xs k := by
    have := hout 0 (by norm_num)
    rw [Nat.add_zero, hS1] at this
    rw [this, hch, hsq]
    rfl
  -- the round's arithmetic
  have v48 : σ (.n 48) = ptr q := by
    have := gA (.frameAddr (.n 48) (vRun 35 13)) (l10_mem 30 (by rfl))
    simpa [Good, hw] using this
  have e49 : σ (.n 49) = word 1 0 := gA (.const (.n 49) (word 1 0)) (l10_mem 32 (by rfl))
  have e50 : σ (.n 50) = σ (.n 49) + σ (.n 35) := gA (.add (.n 50) (.n 49) (.n 35)) (l10_mem 33 (by rfl))
  have e51 : σ (.n 51) = σ (.n 50) * σ (.n 18) := good_mul (by decide) (gA _ (l10_mem 34 (by rfl)))
  have e52 : σ (.n 52) = σ (.n 15) + σ (.n 51) := gA (.add (.n 52) (.n 15) (.n 51)) (l10_mem 35 (by rfl))
  have e53 : σ (.n 53) = σ (.n 50) * σ (.n 52) := good_mul (by decide) (gA _ (l10_mem 36 (by rfl)))
  have e54 : σ (.n 54) = σ (.n 10) + σ (.n 53) := gA (.add (.n 54) (.n 10) (.n 53)) (l10_mem 37 (by rfl))
  have e55 : σ (.n 55) = σ (.n 35) * σ (.n 54) := good_mul (by decide) (gA _ (l10_mem 38 (by rfl)))
  have e56 : σ (.n 56) = σ (.n 12) + σ (.n 55) := gA (.add (.n 56) (.n 12) (.n 55)) (l10_mem 39 (by rfl))
  have v56 : σ (.n 56) = (zcRec S0 cl0 xs (k + 1)).2 := by
    rw [e56, e55, e54, e53, e52, e51, e50, e49, word_one, v10, v12, v15, v18, v35, round4_eval, hz, hch]
  have e57 : σ (.n 57) = σ (.n 4) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 40 (by rfl)))
  have v57 : σ (.n 57) = ptr bk * gen ^ k := by rw [e57, p4, p0]
  have e58 : σ (.n 58) = word 8 0 := gA (.const (.n 58) (word 8 0)) (l10_mem 42 (by rfl))
  have e59 : σ (.n 59) = σ (.n 9) * σ (.n 58) := good_mul (by decide) (gA _ (l10_mem 43 (by rfl)))
  have v59 : σ (.n 59) = ptr bcur * gen ^ (3 * (k + 1)) := by rw [e59, e58, word_eight, v9]; ring
  have e60 : σ (.n 60) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 46 (by rfl)))
  have v60 : σ (.n 60) = ptr bp * gen ^ k := by rw [e60, p5, p0]
  have l61 : LoadHolds rd (ptr bp * gen ^ k) 0 (((List.range k).map (zcCh S0 cl0 xs)).prod) := by
    rw [loadHolds_mul_gen_pow]; exact lcp k (by omega)
  have v61 : σ (.n 61) = ((List.range k).map (zcCh S0 cl0 xs)).prod :=
    load_val (gA (.load (.n 61) (.n 60) 0) (l10_mem 47 (by rfl))) (by decide +kernel) (by rw [v60]; exact l61)
  have e62 : σ (.n 62) = σ (.n 61) * σ (.n 35) := good_mul (by decide) (gA _ (l10_mem 48 (by rfl)))
  have e63 : σ (.n 63) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 49 (by rfl)))
  have v63 : σ (.n 63) = ptr bp * gen ^ k := by rw [e63, p5, p0]
  have l62 : LoadHolds rd (σ (.n 63)) 1 (σ (.n 62)) := by
    rw [v63, e62, v61, v35, loadHolds_mul_gen_pow]
    have := lcp (k + 1) (by omega)
    rwa [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
  have e64 : σ (.n 64) = word 2 0 := gA (.const (.n 64) (word 2 0)) (l10_mem 51 (by rfl))
  have e65 : σ (.n 65) = σ (.n 0) * σ (.n 64) := good_mul (by decide) (gA _ (l10_mem 52 (by rfl)))
  have e66 : σ (.n 66) = σ (.n 65) + σ (.n 1) := gA (.add (.n 66) (.n 65) (.n 1)) (l10_mem 53 (by rfl))
  have e67 : σ (.n 67) = word 2 0 := gA (.const (.n 67) (word 2 0)) (l10_mem 54 (by rfl))
  have e68 : σ (.n 68) = σ (.n 0) * σ (.n 67) := good_mul (by decide) (gA _ (l10_mem 55 (by rfl)))
  have hpq : IsInK (ptr q) := (hR 0 (by simp [cellsList])).1
  refine ⟨σ, ?_, ?_, by rw [e66, e65, e64, word_gen, p0, p1], by rw [e68, e67, word_gen, p0], v48, ?_⟩
  · simp [loopParams, p0, p1, p2, p4, p5, pq 3 (by norm_num), hl]
  · intro x hx
    have hm := hx
    simp only [l10Atoms, stLoadT, tail3T, padRunT, permA, addrT, List.cons_append, List.nil_append,
      List.append_assoc, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact holds_of_pure rfl (gA _ hm)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v8]; exact r1)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v8]; exact r2)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v8]; exact r0)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v9]; exact X 0 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v9]; exact X 1 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v9]; exact X 2 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v11]; exact hcap 0 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v11]; exact hcap 1 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v11]; exact hcap 2 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v11]; exact hcap 3 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v11]; exact hcap 4 (by norm_num))
    · exact hk
    · refine ⟨by rw [v48]; exact hpq, fun c hc w' hw' ↦ ?_⟩
      have hc' : c < 13 := by simpa [vRun] using hc
      have := hR c (by simp [cellsList]; omega)
      rw [v48] at hw'
      have e := Option.some.inj (hw'.symm.trans this.2)
      simp only [vRun, List.getElem_map, List.getElem_range]
      rw [hout c hc', e]
      interval_cases c <;> rfl
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v8, v48]; exact r3)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v57, v35]; exact lrk)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v8, v59]; exact r4)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v8, v56]; exact r5)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v60]; exact l61)
    · exact holds_store (by decide +kernel) (gA _ hm) l62
  · intro p hp
    have hg := List.all_eq_true.mp l10C_loads p hp
    obtain ⟨v, off⟩ := p
    simp only [l10LoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hrl : (recsW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k n).length = 3 * (n + 1 - k) :=
      recsW_length
    rcases hg with (((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩)
    · rw [v8]
      exact ⟨_, ptr_limb' _ _, Or.inl ⟨_, mR, by simp only; omega, by simp only [hrl]; omega⟩⟩
    · rw [v9]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mX, by simp only; omega, by simp only [hxl]; omega⟩⟩
    · rw [v11]
      exact ⟨_, ptr_limb' _ _, Or.inl ⟨_, mA, by simp only; omega, by simp only [VerifySub.cellsList_length]; omega⟩⟩
    · rw [v57, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mK, by simp only; omega, by simp [zcRkW]; omega⟩⟩
    · rw [v60, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mP, by simp only; omega, by simp [zcCprodW]; omega⟩⟩
    · rw [v63, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mP, by simp only; omega, by simp [zcCprodW]; omega⟩⟩

/-! ## The loop -/

/-- `verify_tables_loop0` has no computed hint and calls only itself. -/
theorem l10_exactFree : ExactFreeG fn_idx% «verify_tables_loop0» :=
  exactFreeG_of (j := idx% «verify_tables_loop0») (by decide +kernel)

/-- **`verify_tables_loop0` entered on the run `a`** of the rounds' first state: within `n` frames
and its last tail frame, by a tree exact at every node, returning its iterations' runs, iteration
`k`'s holding round `k + 1`'s state. -/
theorem verify_tables_loop0_completeAtFBT (hrf : Lift.RunsFit fs cert) (κ : ℕ) (S0 : KeccakState) (cl0 : E)
    (xs : List E) {n : ℕ} (hxl : xs.length = 3 * n) (hn0 : 0 < n) (hn : n < 2 ^ 64 - 1)
    (rb bcur bk bp a : ℕ) (tabs : E) :
    CompleteAtFBT fs cert κ fn_idx% «verify_tables_loop0»
      (fun fp ↦ l10Lin fs cert S0 cl0 xs n rb bcur bk bp 0 a fp)
      [1, gen ^ n, ptr rb, tabs, ptr bk, ptr bp]
      (fun fp rets Lout ↦ rets = [] ∧
        Lout = loopOut fs cert fn_idx% «verify_tables_loop0» 35 (fun k ↦ (zcRec S0 cl0 xs k).1) n 0 fp)
      exT (n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0»)) := by
  obtain ⟨fn, hf, hpar, hb⟩ := l10Found
  obtain ⟨ha, hal, hnl⟩ := l10_kernel
  have H := loopRuns_completeAtLR (fs := fs) (cert := cert) hf l10_isLoop κ (c0 := 66) (cx := 68)
    (by rw [hb, l10_body]) (by rw [hpar]; rfl) l10_atoms l10_run ha hal hnl (l10_fit hrf) hn
    (ptr rb) tabs (ptr bk) (ptr bp) (fun k ↦ (zcRec S0 cl0 xs k).1)
    (fun k a fp ↦ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp)
    (fun k hk a fp _ hL hR ↦ l10_it hxl hk a fp hL hR)
    (fun k hk a fp _ hL hR ↦ l10Lin_mem hk hL hR)
    (fun k hk a fp i hi ↦ l10Lin_reg hk hi) 0 hn0 a
  rw [pow_zero, Nat.sub_zero] at H
  exact VerifySub.CompleteAtFBT.toE (CompleteAtDem.toFBT (completeAt_ofLRDem H fun _ hx ↦ hx)) (.free l10_exactFree)

end
end LeanVM.Guest.Functions.Tables
