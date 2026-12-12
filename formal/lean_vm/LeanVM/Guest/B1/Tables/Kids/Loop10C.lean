/-
  LeanVM.Guest.B1.Tables.Kids.Loop10C

  `verify_tables_loop0` (the table sumcheck's rounds) complete and placed: iteration `k` keeps the
  run of the sponge's state after round `k` in its frame and stores its address into record `k + 1`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LoopRuns
public import LeanVM.Guest.B1.Tables.VtC.ZDefs
public import LeanVM.Guest.B1.Tables.Vt.Loop10
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Guest.B1.Fwd.Canon
public import LeanVM.Guest.B1.Fs.LeafPlaced
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.Common.Vc
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.Ring

/-!
# `verify_tables_loop0`, placed

The rounds `0 ..< n` from the state `S0`, the claim `cl0` and the stream words `xs` at `bcur`
(`zcRec`). Record `j` of `zc_rounds` at `rb` (three words at `rb + 3j`) holds a pointer to a run of
round `j`'s state, the cursor `ptr bcur · g^(3j)` and round `j`'s claim (`zcRecW`).

* `l10Ptr`: the records' state pointers for iterations `k` on: the run `a` up to record `k`, then
  iteration `k + i`'s run at `fp + i·fs f + cert f 52`.
* `l10Lin`: what iterations `k ..< n` read: records `k ..= n`, the state at `a`, the stream, the
  challenges `zc_rk` and the running products `zc_cprod`.
* `l10_it`: an iteration's honest valuation on its words.
* `verify_tables_loop0_completeAtFBT`: the loop entered on the run `a`, complete within `n` frames
  and its last tail frame by a tree exact at every node (`l10_exactFree`), returning its iterations'
  runs (`loopOut`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopParams loopOut loopBody ptr_add loopRuns_completeAtLR)
open LeanVM.Guest.B1.Fwd (ev ev_spec ev_params Good Side holds_of_good holds_of_pure)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The records -/

/-- The records' state pointers for iterations `k` on: the run `a` up to record `k`, then iteration
`k + i`'s run at `fp + i·fs f + cert f 52`. -/
noncomputable def l10Ptr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k a fp j : ℕ) : E :=
  if j ≤ k then ptr a else
    ptr (fp + (j - k - 1) * fs fn_idx% «verify_tables_loop0» + cert fn_idx% «verify_tables_loop0» (.n 52))

theorem l10Ptr_next {k a fp j : ℕ} (h : k < j) :
    l10Ptr fs cert (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 52))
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
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 52))) (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 52))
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
    (h : RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n 52))
      (fp + fs fn_idx% «verify_tables_loop0»)) i) :
    RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
      RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n 52), cellsList (zcRec S0 cl0 xs (k + 1)).1)] i := by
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

theorem l10_run : Stmt.atom (.frameAddr (.n 68) (vRun 52 13)) ∈ l10Atoms := l10_mem 54 (by rfl)

theorem l10_kernel : l10Atoms.filterMap Main.Stmt.addrS = [(.n 68, .n 52)] ∧
    l10Atoms.filterMap Main.Stmt.allocSz = [] ∧ l10Atoms.all noLoadIte = true := by
  decide +kernel

theorem l10_body : l10Body = loopBody l10Atoms 86 88 fn_idx% «verify_tables_loop0» := rfl

/-- A slice of `l10Atoms` read by the kernel. -/
theorem l10_slice {n : ℕ} {blk : List Stmt} (h : stmtsEqb blk ((l10Atoms.drop n).take blk.length) = true) :
    ∀ s ∈ blk, s ∈ l10Atoms := fun s hs ↦ by
  rw [stmtsEqb_sound h] at hs
  exact List.mem_of_mem_drop (List.mem_of_mem_take hs)

theorem mem_blockAtoms' {a : Atom} : ∀ {ss : List Stmt}, Stmt.atom a ∈ ss → a ∈ Lift.blockAtoms ss
  | [], h => by cases h
  | s :: ss, h => by
    rw [Lift.blockAtoms, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [Lift.stmtAtoms])
    · exact Or.inr (mem_blockAtoms' h)

theorem l10_fit (hrf : Lift.RunsFit fs cert) :
    cert fn_idx% «verify_tables_loop0» (.n 52) + 13 ≤ fs fn_idx% «verify_tables_loop0» := by
  obtain ⟨fn, hf, -, hb⟩ := l10Found
  have hm : Atom.frameAddr (.n 68) (.n 52 :: vRun 53 12) ∈ Lift.blockAtoms fn.body := by
    rw [hb]
    refine mem_blockAtoms' (List.mem_append_left _ ?_)
    have := l10_run
    rwa [show vRun 52 13 = .n 52 :: vRun 53 12 by simp [vRun, List.range_succ_eq_map]] at this
  simpa using hrf _ _ hf _ _ _ hm

/-! ## Loads on an evaluated valuation -/

section
variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

private theorem load_val {d p : V} {off : ℕ} (hg : Good rd S w σ (.load d p off))
    (hS : Atom.load d p off ∉ S) {v : E} (h : LoadHolds rd (σ p) off v) : σ d = v := by
  rcases hg with h' | h'
  · exact absurd h' hS
  · rw [h']; unfold Fwd.rdAt; rw [h.2]; rfl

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
  [.load (.n 68) (.n 7) 3, .load (.n 67) (.n 77) 0, .load (.n 79) (.n 7) 4, .load (.n 76) (.n 7) 5,
    .load (.n 82) (.n 83) 1]

theorem l10_chk : Fwd.chk 5 l10Atoms = some 89 := by decide +kernel

theorem l10_stores : Fwd.storesOf 5 l10Atoms = l10S := by decide +kernel

/-- The loop's loads: the two records, the stream, the state, the challenge, the running products. -/
def l10LoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 7) && decide (q.2 < 6)) || (decide (q.1 = .n 8) && decide (q.2 < 3)) ||
    (decide (q.1 = .n 10) && decide (8 ≤ q.2 ∧ q.2 < 13)) || (decide (q.1 = .n 77) && decide (q.2 = 0)) ||
    (decide (q.1 = .n 80) && decide (q.2 = 0)) || (decide (q.1 = .n 83) && decide (q.2 = 1))

theorem l10C_loads : (l10Atoms.filterMap Stmt.loadS).all l10LoadOk = true := by decide +kernel

theorem l10_c0 : stmtsEqb (fsNextT (.n 8) 0 11) ((l10Atoms.drop 6).take 10) = true := by decide +kernel
theorem l10_c2 : stmtsEqb (fsNextT (.n 8) 1 20) ((l10Atoms.drop 16).take 10) = true := by decide +kernel
theorem l10_c3 : stmtsEqb (fsNextT (.n 8) 2 29) ((l10Atoms.drop 26).take 10) = true := by decide +kernel

theorem ptr_limb' (a off : ℕ) : (ptr a).limb 0 * addressOfIndex off = addressOfIndex (a + off) := by
  simpa using VerifySub.ptr_mul_gen_limb a 0 off

/-- **An iteration of `verify_tables_loop0` on its words**: the honest valuation, the next
iteration's guard and argument, the run's address, its loads within its words and its run. -/
theorem l10_it {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp : ℕ}
    (hxl : xs.length = 3 * n) {k : ℕ} (hk : k < n) (a fp : ℕ) {rd : Reader}
    (hL : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp))
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 52))) (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ n, ptr rb, ptr bk, ptr bp] ∧
      (∀ x, Stmt.atom x ∈ l10Atoms → x.Holds rd σ) ∧ σ (.n 86) = gen ^ k * gen + gen ^ n ∧
      σ (.n 88) = gen ^ k * gen ∧ σ (.n 68) = ptr (fp + cert fn_idx% «verify_tables_loop0» (.n 52)) ∧
      ∀ q ∈ l10Atoms.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
          RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n 52), cellsList (zcRec S0 cl0 xs (k + 1)).1)] i) := by
  set q := fp + cert fn_idx% «verify_tables_loop0» (.n 52) with hq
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
  set l : List E := [gen ^ k, gen ^ n, ptr rb, ptr bk, ptr bp] with hl
  set w : ℕ → E := fun i ↦ if i = 68 then ptr q else 0 with hw
  have g := (ev_spec rd w l10Atoms l l10_chk).2.2
  have pq : ∀ i (hi : i < 5), Val.ofArgs (ev rd w l l10Atoms) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) l10_chk (by simpa [hl] using hi)
  rw [show l.length = 5 from rfl, l10_stores] at g
  generalize Val.ofArgs (ev rd w l l10Atoms) = σ at g pq
  have p0 : σ (.n 0) = gen ^ k := pq 0 (by norm_num)
  have p1 : σ (.n 1) = gen ^ n := pq 1 (by norm_num)
  have p2 : σ (.n 2) = ptr rb := pq 2 (by norm_num)
  have p3 : σ (.n 3) = ptr bk := pq 3 (by norm_num)
  have p4 : σ (.n 4) = ptr bp := pq 4 (by norm_num)
  have gA : ∀ x, Stmt.atom x ∈ l10Atoms → Good rd l10S w σ x := fun x hx ↦ g _ hx
  have e5 : σ (.n 5) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 0 (by rfl)))
  have e6 : σ (.n 6) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 1 (by rfl)))
  have e7 : σ (.n 7) = σ (.n 2) * σ (.n 6) := good_mul (by decide) (gA _ (l10_mem 2 (by rfl)))
  have v7 : σ (.n 7) = ptr (rb + 3 * k) := by rw [e7, e6, e5, p0, p2, ptr_add]; ring
  have v8 : σ (.n 8) = ptr bcur * gen ^ (3 * k) :=
    load_val (gA (.load (.n 8) (.n 7) 1) (l10_mem 3 (by rfl))) (by decide +kernel) (by rw [v7]; exact r1)
  have v9 : σ (.n 9) = cl :=
    load_val (gA (.load (.n 9) (.n 7) 2) (l10_mem 4 (by rfl))) (by decide +kernel) (by rw [v7]; exact r2)
  have v10 : σ (.n 10) = ptr a :=
    load_val (gA (.load (.n 10) (.n 7) 0) (l10_mem 5 (by rfl))) (by decide +kernel) (by rw [v7]; exact r0)
  -- the three stream words, packed
  obtain ⟨v11, k0, h0⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c0 s hs)) (by decide +kernel) (by rw [v8]; exact X 0 (by norm_num))
  obtain ⟨v20, k1, h1⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c2 s hs)) (by decide +kernel) (by rw [v8]; exact X 1 (by norm_num))
  obtain ⟨v29, k2, h2⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c3 s hs)) (by decide +kernel) (by rw [v8]; exact X 2 (by norm_num))
  have v11c : σ (.n 11) = c0 := v11
  have H0 := h0 (next := True) (kret := fun _ ↦ True) trivial
  have H1 := h1 (next := True) (kret := fun _ ↦ True) trivial
  have H2 := h2 (next := True) (kret := fun _ ↦ True) trivial
  simp only [fsNextT, fsPackT, Stmt.HoldsList, Stmt.Holds, and_true] at H0 H1 H2
  have vc : ∀ j < 5, σ (.n (38 + j)) = (capOf Sk).getD j 0 := fun j hj ↦
    load_val (gA (.load (.n (38 + j)) (.n 10) (8 + j))
      (l10_mem (36 + j) (by interval_cases j <;> rfl))) (by interval_cases j <;> decide +kernel)
      (by rw [v10]; exact hcap j hj)
  have v43 : σ (.n 43) = σ (.n 35) := gA (.copy (.n 43) (.n 35)) (l10_mem 41 (by rfl))
  have v44 : σ (.n 44) = σ (.n 37) := gA (.copy (.n 44) (.n 37)) (l10_mem 42 (by rfl))
  have v45 : σ (.n 45) = 0 := gA (.const (.n 45) 0) (l10_mem 43 (by rfl))
  have v46 : σ (.n 46) = 0 := gA (.const (.n 46) 0) (l10_mem 44 (by rfl))
  have v48 : σ (.n 48) = 0 := gA (.const (.n 48) 0) (l10_mem 46 (by rfl))
  have v49 : σ (.n 49) = 0 := gA (.const (.n 49) 0) (l10_mem 47 (by rfl))
  -- the permutation
  set ins : List V := rateIns 3 [.n 17, .n 19, .n 26, .n 28, .n 35, .n 37] 43 ++ vRun 38 5 with hins
  have hil : ins.length = 13 := by simp [hins, rateIns, vRun]
  have hcl : (capOf Sk).length = 5 := by simp [capOf]
  have hv : (vRun 38 5).map σ = capOf Sk := by
    apply List.ext_getElem (by simp [vRun, hcl])
    intro j h1 h2
    have hj : j < 5 := by simpa [vRun] using h1
    simp only [List.getElem_map, vRun, List.getElem_range]
    rw [vc j hj, List.getD_eq_getElem _ _ h2]
  have e0 := Prod.ext_iff.mp k0
  have e1 := Prod.ext_iff.mp k1
  have e2 := Prod.ext_iff.mp k2
  have c17 : σ (.n 17) = (Keccak.scalarCells c0 Compile.dsObserve).1 := e0.1
  have c19 : σ (.n 19) = (Keccak.scalarCells c0 Compile.dsObserve).2 := e0.2
  have c26 : σ (.n 26) = (Keccak.scalarCells c2 Compile.dsObserve).1 := e1.1
  have c28 : σ (.n 28) = (Keccak.scalarCells c2 Compile.dsObserve).2 := e1.2
  have c35 : σ (.n 35) = (Keccak.scalarCells c3 Compile.dsObserve).1 := e2.1
  have c37 : σ (.n 37) = (Keccak.scalarCells c3 Compile.dsObserve).2 := e2.2
  have hmap : ins.map σ = pendCells ([c0, c2, c3].map (·, Compile.dsObserve)) ++
      List.replicate (8 - 2 * [c0, c2, c3].length) 0 ++ capOf Sk := by
    rw [hins, List.map_append, hv]
    simp only [rateIns, List.take, List.map_cons, List.map_nil, List.cons_append, List.nil_append, v43, v44,
      v45, v46, c17, c19, c26, c28, c35, c37, pendCells, List.flatMap_cons, List.flatMap_nil, List.length_cons,
      List.length_nil]
    rfl
  have hlimb : ∀ v ∈ ins, (σ v).limb 2 = 0 := by
    intro v hv'
    simp only [hins, rateIns, vRun, List.take, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_map, List.mem_range] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · rw [c17]; exact (scalarCells_limb2 _ _).1
    · rw [c19]; exact (scalarCells_limb2 _ _).2
    · rw [c26]; exact (scalarCells_limb2 _ _).1
    · rw [c28]; exact (scalarCells_limb2 _ _).2
    · rw [v43, c35]; exact (scalarCells_limb2 _ _).1
    · rw [v44, c37]; exact (scalarCells_limb2 _ _).2
    · rw [v45]; exact limb_zero 2
    · rw [v46]; exact limb_zero 2
    · rw [vc j hj]
      interval_cases j
      exacts [cellsOfState_limb2 Sk false 8, cellsOfState_limb2 Sk false 9, cellsOfState_limb2 Sk false 10,
        cellsOfState_limb2 Sk false 11, cellsOfState_limb2 Sk false 12]
  have gk : Good rd l10S w σ (.keccak (ins ++ zeroSlots 48) (vRun 52 13) fsFlags) :=
    gA _ (l10_mem 50 (by rw [hins]; rfl))
  have hk : (Atom.keccak (ins ++ zeroSlots 48) (vRun 52 13) fsFlags).Holds rd σ :=
    VerifySub.keccakA_complete hil (by simp [vRun]) gk ⟨v48, v49⟩ hlimb
  set s := ((⟨Sk, []⟩ : Fs).absorbAll [c0, c2, c3] Compile.dsObserve).squeeze with hs
  have hsq : s = (Compile.challengeOf (permOf (ins.map σ)), ⟨permOf (ins.map σ), []⟩) := by
    rw [hs, ← ((sim_ofWords Sk).absorbAll [c0, c2, c3] Compile.dsObserve).squeeze,
      ofWords_absorbAll_squeeze _ _ _ (by simp), hmap]
    rfl
  have hz : zcRec S0 cl0 xs (k + 1) = (s.2.state, polyEval [c0, cl + sumE [c2, c3], c2, c3] s.1) := by
    rw [zcRec.eq_2]
  have hch : zcCh S0 cl0 xs k = s.1 := by unfold zcCh; rfl
  have hS1 : (zcRec S0 cl0 xs (k + 1)).1 = permOf (ins.map σ) := by
    rw [hz, hsq]
  have hout : ∀ c (hc : c < 13), σ (.n (52 + c)) = cellsOfState (zcRec S0 cl0 xs (k + 1)).1 false ⟨c, hc⟩ := by
    intro c hc
    have := (keccakHolds_fs.mp hk.2.2).2.2 ⟨c, hc⟩
    rw [List.map_append, permOf_append (by simp [hil])] at this
    simp only [vRun, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, Function.comp_apply] at this
    rw [hS1]; exact this
  -- the challenge
  have e65 : σ (.n 65) = word 0 0 1 := gA (.const (.n 65) (word 0 0 1)) (l10_mem 51 (by rfl))
  have e66 : σ (.n 66) = σ (.n 65) * σ (.n 53) := good_mul (by decide) (gA _ (l10_mem 52 (by rfl)))
  have e67 : σ (.n 67) = σ (.n 52) + σ (.n 66) := gA (.add (.n 67) (.n 52) (.n 66)) (l10_mem 53 (by rfl))
  have v67 : σ (.n 67) = zcCh S0 cl0 xs k := by
    have := challengeT_value (σ := σ) (s0 := .n 52) (s1 := .n 53) (b := 65) ⟨e65, e66, e67⟩
      (hout 0 (by norm_num)) (hout 1 (by norm_num))
    rw [this, hch, hsq, hS1]
  -- the round's arithmetic
  have v68 : σ (.n 68) = ptr q := by
    have := gA (.frameAddr (.n 68) (vRun 52 13)) (l10_mem 54 (by rfl))
    simpa [Good, hw] using this
  have e69 : σ (.n 69) = word 1 0 := gA (.const (.n 69) (word 1 0)) (l10_mem 56 (by rfl))
  have e70 : σ (.n 70) = σ (.n 69) + σ (.n 67) := gA (.add (.n 70) (.n 69) (.n 67)) (l10_mem 57 (by rfl))
  have e71 : σ (.n 71) = σ (.n 70) * σ (.n 29) := good_mul (by decide) (gA _ (l10_mem 58 (by rfl)))
  have e72 : σ (.n 72) = σ (.n 20) + σ (.n 71) := gA (.add (.n 72) (.n 20) (.n 71)) (l10_mem 59 (by rfl))
  have e73 : σ (.n 73) = σ (.n 70) * σ (.n 72) := good_mul (by decide) (gA _ (l10_mem 60 (by rfl)))
  have e74 : σ (.n 74) = σ (.n 9) + σ (.n 73) := gA (.add (.n 74) (.n 9) (.n 73)) (l10_mem 61 (by rfl))
  have e75 : σ (.n 75) = σ (.n 67) * σ (.n 74) := good_mul (by decide) (gA _ (l10_mem 62 (by rfl)))
  have e76 : σ (.n 76) = σ (.n 11) + σ (.n 75) := gA (.add (.n 76) (.n 11) (.n 75)) (l10_mem 63 (by rfl))
  have v76 : σ (.n 76) = (zcRec S0 cl0 xs (k + 1)).2 := by
    rw [e76, e75, e74, e73, e72, e71, e70, e69, word_one, v9, v11c, v20, v29, v67, round4_eval, hz, hch]
  have e77 : σ (.n 77) = σ (.n 3) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 64 (by rfl)))
  have v77 : σ (.n 77) = ptr bk * gen ^ k := by rw [e77, p3, p0]
  have e78 : σ (.n 78) = word 8 0 := gA (.const (.n 78) (word 8 0)) (l10_mem 66 (by rfl))
  have e79 : σ (.n 79) = σ (.n 8) * σ (.n 78) := good_mul (by decide) (gA _ (l10_mem 67 (by rfl)))
  have v79 : σ (.n 79) = ptr bcur * gen ^ (3 * (k + 1)) := by rw [e79, e78, word_eight, v8]; ring
  have e80 : σ (.n 80) = σ (.n 4) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 70 (by rfl)))
  have v80 : σ (.n 80) = ptr bp * gen ^ k := by rw [e80, p4, p0]
  have l81 : LoadHolds rd (ptr bp * gen ^ k) 0 (((List.range k).map (zcCh S0 cl0 xs)).prod) := by
    rw [loadHolds_mul_gen_pow]; exact lcp k (by omega)
  have v81 : σ (.n 81) = ((List.range k).map (zcCh S0 cl0 xs)).prod :=
    load_val (gA (.load (.n 81) (.n 80) 0) (l10_mem 71 (by rfl))) (by decide +kernel) (by rw [v80]; exact l81)
  have e82 : σ (.n 82) = σ (.n 81) * σ (.n 67) := good_mul (by decide) (gA _ (l10_mem 72 (by rfl)))
  have e83 : σ (.n 83) = σ (.n 4) * σ (.n 0) := good_mul (by decide) (gA _ (l10_mem 73 (by rfl)))
  have v83 : σ (.n 83) = ptr bp * gen ^ k := by rw [e83, p4, p0]
  have l82 : LoadHolds rd (σ (.n 83)) 1 (σ (.n 82)) := by
    rw [v83, e82, v81, v67, loadHolds_mul_gen_pow]
    have := lcp (k + 1) (by omega)
    rwa [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
  have e84 : σ (.n 84) = word 2 0 := gA (.const (.n 84) (word 2 0)) (l10_mem 75 (by rfl))
  have e85 : σ (.n 85) = σ (.n 0) * σ (.n 84) := good_mul (by decide) (gA _ (l10_mem 76 (by rfl)))
  have e86 : σ (.n 86) = σ (.n 85) + σ (.n 1) := gA (.add (.n 86) (.n 85) (.n 1)) (l10_mem 77 (by rfl))
  have e87 : σ (.n 87) = word 2 0 := gA (.const (.n 87) (word 2 0)) (l10_mem 78 (by rfl))
  have e88 : σ (.n 88) = σ (.n 0) * σ (.n 87) := good_mul (by decide) (gA _ (l10_mem 79 (by rfl)))
  have hpq : IsInK (ptr q) := (hR 0 (by simp [cellsList])).1
  refine ⟨σ, ?_, ?_, by rw [e86, e85, e84, word_gen, p0, p1], by rw [e88, e87, word_gen, p0], v68, ?_⟩
  · simp [loopParams, p0, p1, p2, p3, p4, hl]
  · intro x hx
    have hm := hx
    simp only [l10Atoms, fsNextT, fsPackT, stLoadT, tail3T, padRunT, permA, challengeT, addrT,
      List.cons_append, List.nil_append, List.append_assoc, List.mem_cons, List.not_mem_nil, or_false,
      Stmt.atom.injEq] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact holds_of_pure rfl (gA _ hm)
    all_goals try exact True.intro
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r1)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r2)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r0)
    · exact H0.1
    · exact H0.2.2.2.2.1
    · exact H1.1
    · exact H1.2.2.2.2.1
    · exact H2.1
    · exact H2.2.2.2.2.1
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 0 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 1 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 2 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 3 (by norm_num))
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 4 (by norm_num))
    · exact hk
    · refine ⟨by rw [v68]; exact hpq, fun c hc w' hw' ↦ ?_⟩
      have hc' : c < 13 := by simpa [vRun] using hc
      have := hR c (by simp [cellsList]; omega)
      rw [v68] at hw'
      have e := Option.some.inj (hw'.symm.trans this.2)
      simp only [vRun, List.getElem_map, List.getElem_range]
      rw [hout c hc', e]
      interval_cases c <;> rfl
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v68]; exact r3)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v77, v67]; exact lrk)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v79]; exact r4)
    · exact holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v76]; exact r5)
    · exact holds_read (by decide +kernel) (gA _ hm) (by rw [v80]; exact l81)
    · exact holds_store (by decide +kernel) (gA _ hm) l82
  · intro p hp
    have hg := List.all_eq_true.mp l10C_loads p hp
    obtain ⟨v, off⟩ := p
    simp only [l10LoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hrl : (recsW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k n).length = 3 * (n + 1 - k) :=
      recsW_length
    rcases hg with (((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩)
    · rw [v7]
      exact ⟨_, ptr_limb' _ _, Or.inl ⟨_, mR, by simp only; omega, by simp only [hrl]; omega⟩⟩
    · rw [v8]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mX, by simp only; omega, by simp only [hxl]; omega⟩⟩
    · rw [v10]
      exact ⟨_, ptr_limb' _ _, Or.inl ⟨_, mA, by simp only; omega, by simp only [VerifySub.cellsList_length]; omega⟩⟩
    · rw [v77, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mK, by simp only; omega, by simp [zcRkW]; omega⟩⟩
    · rw [v80, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mP, by simp only; omega, by simp [zcCprodW]; omega⟩⟩
    · rw [v83, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mP, by simp only; omega, by simp [zcCprodW]; omega⟩⟩

/-! ## The loop -/

/-- `verify_tables_loop0`'s computed hints are pinned locally and it calls only itself. -/
theorem l10_exactFree : ExactFreeG fn_idx% «verify_tables_loop0» :=
  exactFreeG_of (j := idx% «verify_tables_loop0») (by decide +kernel)

/-- **`verify_tables_loop0` entered on the run `a`** of the rounds' first state: within `n` frames
and its last tail frame, by a tree exact at every node, returning its iterations' runs, iteration
`k`'s holding round `k + 1`'s state. -/
theorem verify_tables_loop0_completeAtFBT (hrf : Lift.RunsFit fs cert) (κ : ℕ) (S0 : KeccakState) (cl0 : E)
    (xs : List E) {n : ℕ} (hxl : xs.length = 3 * n) (hn0 : 0 < n) (hn : n < 2 ^ 64 - 1)
    (rb bcur bk bp a : ℕ) :
    CompleteAtFBT fs cert κ fn_idx% «verify_tables_loop0»
      (fun fp ↦ l10Lin fs cert S0 cl0 xs n rb bcur bk bp 0 a fp)
      [1, gen ^ n, ptr rb, ptr bk, ptr bp]
      (fun fp rets Lout ↦ rets = [] ∧
        Lout = loopOut fs cert fn_idx% «verify_tables_loop0» 52 (fun k ↦ (zcRec S0 cl0 xs k).1) n 0 fp)
      exT (n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0»)) := by
  obtain ⟨fn, hf, hpar, hb⟩ := l10Found
  obtain ⟨ha, hal, hnl⟩ := l10_kernel
  have H := loopRuns_completeAtLR (fs := fs) (cert := cert) hf l10_isLoop κ (c0 := 86) (cx := 88)
    (by rw [hb, l10_body]) (by rw [hpar]; rfl) l10_atoms l10_run ha hal hnl (l10_fit hrf) hn
    (ptr rb) (ptr bk) (ptr bp) (fun k ↦ (zcRec S0 cl0 xs k).1)
    (fun k a fp ↦ l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp)
    (fun k hk a fp _ hL hR ↦ l10_it hxl hk a fp hL hR)
    (fun k hk a fp _ hL hR ↦ l10Lin_mem hk hL hR)
    (fun k hk a fp i hi ↦ l10Lin_reg hk hi) 0 hn0 a
  rw [pow_zero, Nat.sub_zero] at H
  exact VerifySub.CompleteAtFBT.toE (CompleteAtDem.toFBT (completeAt_ofLRDem H fun _ hx ↦ hx)) (.free l10_exactFree)

end
end LeanVM.Guest.B1.Tables
