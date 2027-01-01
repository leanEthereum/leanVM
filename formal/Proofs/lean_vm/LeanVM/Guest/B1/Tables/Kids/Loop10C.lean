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
import LeanVM.Core.StmtsAppend
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Core.Memory.Atoms
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables_loop0»

/-!
# `verify_tables_loop0`, placed

The rounds `0 ..< n` from the state `S0`, the claim `cl0` and the stream words `xs` at `bcur`
(`zcRec`). Record `j` of `zc_rounds` at `rb` (three words at `rb + 3j`) holds a pointer to a run of
round `j`'s state, the cursor `ptr bcur · g^(3j)` and round `j`'s claim (`zcRecW`).

* `l10Ptr`: the records' state pointers for iterations `k` on: the run `a` up to record `k`, then
  iteration `k + i`'s run at `fp + i·fs f + cert f run`.
* `l10Lin`: what iterations `k ..< n` read: records `k ..= n`, the state at `a`, the stream, the
  challenges `zc_rk` and the running products `zc_cprod`.
* `l10_it`: an iteration's honest valuation on its words.
* `verify_tables_loop0_completeAtFBT`: the loop entered on the run `a`, complete within `n` frames
  and its last tail frame by a tree exact at every node (`l10_exactFree`), returning its iterations'
  runs (`loopOut`).
-/

namespace LeanVM.Guest.B1.Tables

set_option guest.valFn "verify_tables_loop0"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr loopParams loopOut loopBody ptr_add loopRuns_completeAtLR)
open LeanVM.Guest.B1.Fwd (ev ev_spec ev_params Good Side holds_of_good holds_of_pure)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The records -/

/-- The records' state pointers for iterations `k` on: the run `a` up to record `k`, then iteration
`k + i`'s run at `fp + i·fs f + cert f run`. -/
noncomputable def l10Ptr (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k a fp j : ℕ) : E :=
  if j ≤ k then ptr a else
    ptr (fp + (j - k - 1) * fs fn_idx% «verify_tables_loop0» + cert fn_idx% «verify_tables_loop0» (.n v% "run"))

theorem l10Ptr_next {k a fp j : ℕ} (h : k < j) :
    l10Ptr fs cert (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run"))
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
  exact (readsAt_append.mp h).2

theorem l10Lin_mem {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp k a fp : ℕ} {rd : Reader}
    (hk : k + 1 < n) (h : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp))
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run")))
        (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1) (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run"))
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
    (h : RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp (k + 1)
        (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run"))
      (fp + fs fn_idx% «verify_tables_loop0»)) i) :
    RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
      RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n v% "run"), cellsList (zcRec S0 cl0 xs (k + 1)).1)] i := by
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

theorem l10_run : Stmt.atom (.frameAddr (.n v% "run_addr") (vRun v% "run" 13)) ∈ l10Atoms := l10_mem 50 (by rfl)

theorem l10_kernel : l10Atoms.filterMap Main.Stmt.addrS = [(.n v% "run_addr", .n v% "run")] ∧
    l10Atoms.filterMap Main.Stmt.allocSz = [] ∧ l10Atoms.all noLoadIte = true := by
  decide +kernel

theorem l10_body : l10Body = loopBody l10Atoms v% "more" v% "next_x" fn_idx% «verify_tables_loop0» := rfl

/-- A slice of `l10Atoms` read by the kernel. -/
theorem l10_slice {n : ℕ} {blk : List Stmt} (h : stmtsEqb blk ((l10Atoms.drop n).take blk.length) = true) :
    ∀ s ∈ blk, s ∈ l10Atoms := fun s hs ↦ by
  rw [stmtsEqb_sound h] at hs
  exact List.mem_of_mem_drop (List.mem_of_mem_take hs)

theorem l10_fit (hrf : Lift.RunsFit fs cert) :
    cert fn_idx% «verify_tables_loop0» (.n v% "run") + 13 ≤ fs fn_idx% «verify_tables_loop0» := by
  obtain ⟨fn, hf, -, hb⟩ := l10Found
  have hm : Atom.frameAddr (.n v% "run_addr") (.n v% "run" :: vRun v% "run[1]" 12) ∈ blockAtoms fn.body := by
    rw [hb]
    refine mem_blockAtoms (List.mem_append_left _ ?_)
    have := l10_run
    rwa [show vRun v% "run" 13 = .n v% "run" :: vRun v% "run[1]" 12 by simp [vRun, List.range_succ_eq_map]] at this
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

end

/-! ## An iteration -/

/-- The loop's stores: the next record's pointer, the challenge, the next record's cursor and claim,
the next running product. -/
def l10S : List Atom :=
  [.load (.n v% "run_addr") (.n v% "rec") 3, .load (.n v% "r") (.n v% "rk_at") 0,
    .load (.n v% "next_cursor") (.n v% "rec") 4, .load (.n v% "next") (.n v% "rec") 5,
    .load (.n v% "next_cprod") (.n v% "cprod_at@2") 1]

theorem l10_chk : Fwd.chk 5 l10Atoms = some 85 := by decide +kernel

theorem l10_stores : Fwd.storesOf 5 l10Atoms = l10S := by decide +kernel

/-- The loop's loads: the two records, the stream, the state, the challenge, the running products. -/
def l10LoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n v% "rec") && decide (q.2 < 6)) || (decide (q.1 = .n v% "cursor") && decide (q.2 < 3)) ||
    (decide (q.1 = .n v% "fs0") && decide (8 ≤ q.2 ∧ q.2 < 13)) || (decide (q.1 = .n v% "rk_at") && decide (q.2 = 0)) ||
    (decide (q.1 = .n v% "cprod_at") && decide (q.2 = 0)) || (decide (q.1 = .n v% "cprod_at@2") && decide (q.2 = 1))

theorem l10C_loads : (l10Atoms.filterMap Stmt.loadS).all l10LoadOk = true := by decide +kernel

theorem l10_c0 : stmtsEqb (fsNextT (.n v% "cursor") 0 v% "c0") ((l10Atoms.drop 6).take 10) = true := by decide +kernel
theorem l10_c2 : stmtsEqb (fsNextT (.n v% "cursor") 1 v% "c2") ((l10Atoms.drop 16).take 10) = true := by decide +kernel
theorem l10_c3 : stmtsEqb (fsNextT (.n v% "cursor") 2 v% "c3") ((l10Atoms.drop 26).take 10) = true := by decide +kernel

/-- **An iteration of `verify_tables_loop0` on its words**: the honest valuation, the next
iteration's guard and argument, the run's address, its loads within its words and its run. -/
theorem l10_it {S0 : KeccakState} {cl0 : E} {xs : List E} {n rb bcur bk bp : ℕ}
    (hxl : xs.length = 3 * n) {k : ℕ} (hk : k < n) (a fp : ℕ) {rd : Reader}
    (hL : MemL rd (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp))
    (hR : ReadsAt rd (ptr (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run")))
        (cellsList (zcRec S0 cl0 xs (k + 1)).1)) :
    ∃ σ : Val, loopParams.map σ = [gen ^ k, gen ^ n, ptr rb, ptr bk, ptr bp] ∧
      (∀ x, Stmt.atom x ∈ l10Atoms → x.Holds rd σ) ∧ σ (.n v% "more") = gen ^ k * gen + gen ^ n ∧
      σ (.n v% "next_x") = gen ^ k * gen ∧ σ (.n v% "run_addr") = ptr
          (fp + cert fn_idx% «verify_tables_loop0» (.n v% "run")) ∧
      ∀ q ∈ l10Atoms.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL (l10Lin fs cert S0 cl0 xs n rb bcur bk bp k a fp) i ∨
          RegionL [(fp + cert fn_idx% «verify_tables_loop0» (.n v% "run"), cellsList (zcRec S0 cl0 xs (k + 1)).1)]
              i) := by
  set q := fp + cert fn_idx% «verify_tables_loop0» (.n v% "run") with hq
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
  have hcap := ptrAt_of_reads (hL _ mA)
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
  set w : ℕ → E := fun i ↦ if i = v% "run_addr" then ptr q else 0 with hw
  have g := (ev_spec rd w l10Atoms l l10_chk).2.2
  have pq : ∀ i (hi : i < 5), Val.ofArgs (ev rd w l l10Atoms) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) l10_chk (by simpa [hl] using hi)
  rw [show l.length = 5 from rfl, l10_stores] at g
  generalize Val.ofArgs (ev rd w l l10Atoms) = σ at g pq
  have p0 : σ (.n v% "xk") = gen ^ k := pq 0 (by norm_num)
  have p1 : σ (.n v% "bound") = gen ^ n := pq 1 (by norm_num)
  have p2 : σ (.n v% "zc_rounds") = ptr rb := pq 2 (by norm_num)
  have p3 : σ (.n v% "zc_rk") = ptr bk := pq 3 (by norm_num)
  have p4 : σ (.n v% "zc_cprod") = ptr bp := pq 4 (by norm_num)
  have gA : ∀ x, Stmt.atom x ∈ l10Atoms → Good rd l10S w σ x := fun x hx ↦ g _ hx
  have e5 : σ (.n v% "x3~0") = σ (.n v% "xk") * σ (.n v% "xk") := good_mul (by decide) (gA _ (l10_mem 0 (by rfl)))
  have e6 : σ (.n v% "x3") = σ (.n v% "x3~0") * σ (.n v% "xk") := good_mul (by decide) (gA _ (l10_mem 1 (by rfl)))
  have e7 : σ (.n v% "rec") = σ (.n v% "zc_rounds") * σ (.n v% "x3") := good_mul (by decide) (gA _ (l10_mem 2 (by rfl)))
  have v7 : σ (.n v% "rec") = ptr (rb + 3 * k) := by rw [e7, e6, e5, p0, p2, ptr_add]; ring
  have v8 : σ (.n v% "cursor") = ptr bcur * gen ^ (3 * k) :=
    load_val (gA (.load (.n v% "cursor") (.n v% "rec") 1) (l10_mem 3 (by rfl))) (by decide +kernel)
        (by rw [v7]; exact r1)
  have v9 : σ (.n v% "claim") = cl :=
    load_val (gA (.load (.n v% "claim") (.n v% "rec") 2) (l10_mem 4 (by rfl))) (by decide +kernel)
        (by rw [v7]; exact r2)
  have v10 : σ (.n v% "fs0") = ptr a :=
    load_val (gA (.load (.n v% "fs0") (.n v% "rec") 0) (l10_mem 5 (by rfl))) (by decide +kernel) (by rw [v7]; exact r0)
  -- the three stream words, packed
  obtain ⟨v11, k0, h0⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c0 s hs)) (by decide +kernel) (by rw [v8]; exact X 0 (by norm_num))
  obtain ⟨v20, k1, h1⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c2 s hs)) (by decide +kernel) (by rw [v8]; exact X 1 (by norm_num))
  obtain ⟨v29, k2, h2⟩ := VerifySub.fsNext_complete (C := coreProgram.Rel rd)
    (fun s hs ↦ g s (l10_slice l10_c3 s hs)) (by decide +kernel) (by rw [v8]; exact X 2 (by norm_num))
  have v11c : σ (.n v% "c0") = c0 := v11
  have H0 := h0 (next := True) (kret := fun _ ↦ True) trivial
  have H1 := h1 (next := True) (kret := fun _ ↦ True) trivial
  have H2 := h2 (next := True) (kret := fun _ ↦ True) trivial
  simp only [fsNextT, fsPackT, Stmt.HoldsList, Stmt.Holds, and_true] at H0 H1 H2
  have vc : ∀ j < 5, σ (.n (38 + j)) = (capOf Sk).getD j 0 := fun j hj ↦
    load_val (gA (.load (.n (38 + j)) (.n v% "fs0") (8 + j))
      (l10_mem (36 + j) (by interval_cases j <;> rfl))) (by interval_cases j <;> decide +kernel)
      (by rw [v10]; exact hcap j hj)
  have v44 : σ (.n v% "zero") = 0 := gA (.const (.n v% "zero") 0) (l10_mem 42 (by rfl))
  -- the permutation
  set rate : List V := rateIns 3 [.n v% "c0_cell[0]", .n v% "c0_cell[1]", .n v% "c2_cell[0]", .n v% "c2_cell[1]",
      .n v% "c3_cell[0]", .n v% "c3_cell[1]"] 44 with hrate
  have hcl : (capOf Sk).length = 5 := by simp [capOf]
  have hv : (vRun v% "cap" 5).map σ = capOf Sk := by
    apply List.ext_getElem (by simp [vRun, hcl])
    intro j h1 h2
    have hj : j < 5 := by simpa [vRun] using h1
    simp only [List.getElem_map, vRun, List.getElem_range]
    rw [vc j hj, List.getD_eq_getElem _ _ h2]
  have e0 := Prod.ext_iff.mp k0
  have e1 := Prod.ext_iff.mp k1
  have e2 := Prod.ext_iff.mp k2
  have c17 : σ (.n v% "c0_cell[0]") = (Keccak.scalarCells c0 Compile.dsObserve).1 := e0.1
  have c19 : σ (.n v% "c0_cell[1]") = (Keccak.scalarCells c0 Compile.dsObserve).2 := e0.2
  have c26 : σ (.n v% "c2_cell[0]") = (Keccak.scalarCells c2 Compile.dsObserve).1 := e1.1
  have c28 : σ (.n v% "c2_cell[1]") = (Keccak.scalarCells c2 Compile.dsObserve).2 := e1.2
  have c35 : σ (.n v% "c3_cell[0]") = (Keccak.scalarCells c3 Compile.dsObserve).1 := e2.1
  have c37 : σ (.n v% "c3_cell[1]") = (Keccak.scalarCells c3 Compile.dsObserve).2 := e2.2
  have hmap : (rate ++ vRun v% "cap" 5).map σ = pendCells ([c0, c2, c3].map (·, Compile.dsObserve)) ++
      List.replicate (8 - 2 * [c0, c2, c3].length) 0 ++ capOf Sk := by
    rw [hrate, List.map_append, hv]
    simp only [rateIns, List.take, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.replicate, Nat.reduceMul, Nat.reduceSub, v44, c17, c19, c26, c28, c35, c37, pendCells, List.flatMap_cons,
          List.flatMap_nil, List.length_cons,
      List.length_nil]
  have hlimb : ∀ v ∈ rate, (σ v).limb 2 = 0 := by
    intro v hv'
    rcases mem_rateIns hv' with h | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [c17]; exact (scalarCells_limb2 _ _).1
      · rw [c19]; exact (scalarCells_limb2 _ _).2
      · rw [c26]; exact (scalarCells_limb2 _ _).1
      · rw [c28]; exact (scalarCells_limb2 _ _).2
      · rw [c35]; exact (scalarCells_limb2 _ _).1
      · rw [c37]; exact (scalarCells_limb2 _ _).2
    · rw [v44]; exact limb_zero 2
  have gk : Good rd l10S w σ (.keccak (rate ++ vRun v% "cap" 5) (vRun v% "run" 13) fsFlags) :=
    gA _ (l10_mem 46 (by rw [hrate]; rfl))
  have hk : (Atom.keccak (rate ++ vRun v% "cap" 5) (vRun v% "run" 13) fsFlags).Holds rd σ :=
    VerifySub.keccakA_complete (by simp [hrate, rateIns]) (by simp [vRun]) gk
      (VerifySub.evenCells_of (by simp [hrate, rateIns]) hlimb hv)
  set s := ((⟨Sk, []⟩ : Fs).absorbAll [c0, c2, c3] Compile.dsObserve).squeeze with hs
  have hsq : s = (Compile.challengeOf (permOf ((rate ++ vRun v% "cap" 5).map σ)),
      ⟨permOf ((rate ++ vRun v% "cap" 5).map σ), []⟩) := by
    rw [hs, ← ((sim_ofWords Sk).absorbAll [c0, c2, c3] Compile.dsObserve).squeeze,
      ofWords_absorbAll_squeeze _ _ _ (by simp), hmap]
    rfl
  have hz : zcRec S0 cl0 xs (k + 1) = (s.2.state, polyEval [c0, cl + sumE [c2, c3], c2, c3] s.1) := by
    rw [zcRec.eq_2]
  have hch : zcCh S0 cl0 xs k = s.1 := by unfold zcCh; rfl
  have hS1 : (zcRec S0 cl0 xs (k + 1)).1 = permOf ((rate ++ vRun v% "cap" 5).map σ) := by
    rw [hz, hsq]
  have hout : ∀ c (hc : c < 13), σ (.n (v% "run" + c)) = cellsOfState (zcRec S0 cl0 xs (k + 1)).1 false ⟨c, hc⟩ := by
    intro c hc
    have := (keccakHolds_fs.mp hk.2.2).2 ⟨c, hc⟩
    simp only [vRun, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hc, Option.map_some, Option.getD_some, Function.comp_apply] at this
    rw [hS1]; exact this
  -- the challenge
  have e61 : σ (.n v% "r~0") = word 0 0 1 := gA (.const (.n v% "r~0") (word 0 0 1)) (l10_mem 47 (by rfl))
  have e62 : σ (.n v% "r~1") = σ (.n v% "r~0") * σ (.n v% "run[1]") := good_mul (by decide) (gA _ (l10_mem 48 (by rfl)))
  have e63 : σ (.n v% "r") = σ (.n v% "run") + σ (.n v% "r~1") := gA (.add (.n v% "r") (.n v% "run") (.n v% "r~1"))
      (l10_mem 49 (by rfl))
  have v63 : σ (.n v% "r") = zcCh S0 cl0 xs k := by
    have := challengeT_value (σ := σ) (s0 := .n v% "run") (s1 := .n v% "run[1]") (b := v% "r~0") ⟨e61, e62, e63⟩
      (hout 0 (by norm_num)) (hout 1 (by norm_num))
    rw [this, hch, hsq, hS1]
  -- the round's arithmetic
  have v64 : σ (.n v% "run_addr") = ptr q := by
    have := gA (.frameAddr (.n v% "run_addr") (vRun v% "run" 13)) (l10_mem 50 (by rfl))
    simpa [Good, hw] using this
  have e65 : σ (.n v% "r_neg~0") = word 1 0 := gA (.const (.n v% "r_neg~0") (word 1 0)) (l10_mem 52 (by rfl))
  have e66 : σ (.n v% "r_neg") = σ (.n v% "r_neg~0") + σ (.n v% "r") := gA
      (.add (.n v% "r_neg") (.n v% "r_neg~0") (.n v% "r")) (l10_mem 53 (by rfl))
  have e67 : σ (.n v% "next~0") = σ (.n v% "r_neg") * σ (.n v% "c3") := good_mul (by decide)
      (gA _ (l10_mem 54 (by rfl)))
  have e68 : σ (.n v% "next~1") = σ (.n v% "c2") + σ (.n v% "next~0") := gA
      (.add (.n v% "next~1") (.n v% "c2") (.n v% "next~0")) (l10_mem 55 (by rfl))
  have e69 : σ (.n v% "next~2") = σ (.n v% "r_neg") * σ (.n v% "next~1") := good_mul (by decide)
      (gA _ (l10_mem 56 (by rfl)))
  have e70 : σ (.n v% "next~3") = σ (.n v% "claim") + σ (.n v% "next~2") := gA
      (.add (.n v% "next~3") (.n v% "claim") (.n v% "next~2")) (l10_mem 57 (by rfl))
  have e71 : σ (.n v% "next~4") = σ (.n v% "r") * σ (.n v% "next~3") := good_mul (by decide)
      (gA _ (l10_mem 58 (by rfl)))
  have e72 : σ (.n v% "next") = σ (.n v% "c0") + σ (.n v% "next~4") := gA
      (.add (.n v% "next") (.n v% "c0") (.n v% "next~4")) (l10_mem 59 (by rfl))
  have v72 : σ (.n v% "next") = (zcRec S0 cl0 xs (k + 1)).2 := by
    rw [e72, e71, e70, e69, e68, e67, e66, e65, word_one, v9, v11c, v20, v29, v63, round4_eval, hz, hch]
  have e73 : σ (.n v% "rk_at") = σ (.n v% "zc_rk") * σ (.n v% "xk") := good_mul (by decide) (gA _ (l10_mem 60 (by rfl)))
  have v73 : σ (.n v% "rk_at") = ptr bk * gen ^ k := by rw [e73, p3, p0]
  have e74 : σ (.n v% "next_cursor~0") = word 8 0 := gA (.const (.n v% "next_cursor~0") (word 8 0))
      (l10_mem 62 (by rfl))
  have e75 : σ (.n v% "next_cursor") = σ (.n v% "cursor") * σ (.n v% "next_cursor~0") := good_mul (by decide)
      (gA _ (l10_mem 63 (by rfl)))
  have v75 : σ (.n v% "next_cursor") = ptr bcur * gen ^ (3 * (k + 1)) := by rw [e75, e74, word_eight, v8]; ring
  have e76 : σ (.n v% "cprod_at") = σ (.n v% "zc_cprod") * σ (.n v% "xk") := good_mul (by decide)
      (gA _ (l10_mem 66 (by rfl)))
  have v76 : σ (.n v% "cprod_at") = ptr bp * gen ^ k := by rw [e76, p4, p0]
  have l77 : LoadHolds rd (ptr bp * gen ^ k) 0 (((List.range k).map (zcCh S0 cl0 xs)).prod) := by
    rw [loadHolds_mul_gen_pow]; exact lcp k (by omega)
  have v77 : σ (.n v% "cprod") = ((List.range k).map (zcCh S0 cl0 xs)).prod :=
    load_val (gA (.load (.n v% "cprod") (.n v% "cprod_at") 0) (l10_mem 67 (by rfl))) (by decide +kernel)
        (by rw [v76]; exact l77)
  have e78 : σ (.n v% "next_cprod") = σ (.n v% "cprod") * σ (.n v% "r") := good_mul (by decide)
      (gA _ (l10_mem 68 (by rfl)))
  have e79 : σ (.n v% "cprod_at@2") = σ (.n v% "zc_cprod") * σ (.n v% "xk") := good_mul (by decide)
      (gA _ (l10_mem 69 (by rfl)))
  have v79 : σ (.n v% "cprod_at@2") = ptr bp * gen ^ k := by rw [e79, p4, p0]
  have l78 : LoadHolds rd (σ (.n v% "cprod_at@2")) 1 (σ (.n v% "next_cprod")) := by
    rw [v79, e78, v77, v63, loadHolds_mul_gen_pow]
    have := lcp (k + 1) (by omega)
    rwa [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at this
  have e80 : σ (.n v% "more~0") = word 2 0 := gA (.const (.n v% "more~0") (word 2 0)) (l10_mem 71 (by rfl))
  have e81 : σ (.n v% "more~1") = σ (.n v% "xk") * σ (.n v% "more~0") := good_mul (by decide)
      (gA _ (l10_mem 72 (by rfl)))
  have e82 : σ (.n v% "more") = σ (.n v% "more~1") + σ (.n v% "bound") := gA
      (.add (.n v% "more") (.n v% "more~1") (.n v% "bound")) (l10_mem 73 (by rfl))
  have e83 : σ (.n v% "next_x~0") = word 2 0 := gA (.const (.n v% "next_x~0") (word 2 0)) (l10_mem 74 (by rfl))
  have e84 : σ (.n v% "next_x") = σ (.n v% "xk") * σ (.n v% "next_x~0") := good_mul (by decide)
      (gA _ (l10_mem 75 (by rfl)))
  have hpq : IsInK (ptr q) := (hR 0 (by simp [cellsList])).1
  refine ⟨σ, ?_, ?_, by rw [e82, e81, e80, word_gen, p0, p1], by rw [e84, e83, word_gen, p0], v64, ?_⟩
  · simp [loopParams, p0, p1, p2, p3, p4, hl]
  · intro x hx
    have hm := hx
    simp only [l10Atoms, fsNextT, fsPackT, stLoadT, padRunT, permA, challengeT, addrT,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Stmt.atom.injEq] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact holds_of_pure rfl (gA _ hm)
    all_goals try exact True.intro
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r1)
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r2)
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v7]; exact r0)
    · exact H0.1
    · exact H0.2.2.2.2.1
    · exact H1.1
    · exact H1.2.2.2.2.1
    · exact H2.1
    · exact H2.2.2.2.2.1
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 0 (by norm_num))
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 1 (by norm_num))
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 2 (by norm_num))
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 3 (by norm_num))
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v10]; exact hcap 4 (by norm_num))
    · exact hk
    · refine ⟨by rw [v64]; exact hpq, fun c hc w' hw' ↦ ?_⟩
      have hc' : c < 13 := by simpa [vRun] using hc
      have := hR c (by simp [cellsList]; omega)
      rw [v64] at hw'
      have e := Option.some.inj (hw'.symm.trans this.2)
      simp only [vRun, List.getElem_map, List.getElem_range]
      rw [hout c hc', e]
      interval_cases c <;> rfl
    · exact VerifySub.holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v64]; exact r3)
    · exact VerifySub.holds_store (by decide +kernel) (gA _ hm) (by rw [v73, v63]; exact lrk)
    · exact VerifySub.holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v75]; exact r4)
    · exact VerifySub.holds_store (by decide +kernel) (gA _ hm) (by rw [v7, v72]; exact r5)
    · exact VerifySub.holds_read (by decide +kernel) (gA _ hm) (by rw [v76]; exact l77)
    · exact VerifySub.holds_store (by decide +kernel) (gA _ hm) l78
  · intro p hp
    have hg := List.all_eq_true.mp l10C_loads p hp
    obtain ⟨v, off⟩ := p
    simp only [l10LoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hrl : (recsW (l10Ptr fs cert k a fp) S0 cl0 (ptr bcur) xs k n).length = 3 * (n + 1 - k) :=
      recsW_length
    rcases hg with (((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩)
    · rw [v7]
      exact ⟨_, VerifySub.ptr_limb _ _, Or.inl ⟨_, mR, by simp only; omega, by simp only [hrl]; omega⟩⟩
    · rw [v8]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mX, by simp only; omega, by simp only [hxl]; omega⟩⟩
    · rw [v10]
      exact ⟨_, VerifySub.ptr_limb _ _, Or.inl ⟨_, mA, by simp only; omega,
          by simp only [VerifySub.cellsList_length]; omega⟩⟩
    · rw [v73, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mK, by simp only; omega, by simp [zcRkW]; omega⟩⟩
    · rw [v76, h]
      exact ⟨_, VerifySub.ptr_mul_gen_limb _ _ _, Or.inl ⟨_, mP, by simp only; omega, by simp [zcCprodW]; omega⟩⟩
    · rw [v79, h]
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
        Lout = loopOut fs cert fn_idx% «verify_tables_loop0» v% "run" (fun k ↦ (zcRec S0 cl0 xs k).1) n 0 fp)
      exT (n * fs fn_idx% «verify_tables_loop0» + fs (tailKey fn_idx% «verify_tables_loop0»)) := by
  obtain ⟨fn, hf, hpar, hb⟩ := l10Found
  obtain ⟨ha, hal, hnl⟩ := l10_kernel
  have H := loopRuns_completeAtLR (fs := fs) (cert := cert) hf l10_isLoop κ (c0 := v% "more") (cx := v% "next_x")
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
