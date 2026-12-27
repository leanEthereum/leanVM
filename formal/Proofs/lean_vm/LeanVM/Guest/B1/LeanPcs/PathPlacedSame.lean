/-
  LeanVM.Guest.B1.LeanPcs.PathPlacedSame

  `lean_pcs_path`, placed, at the tie at one position: what every tie's placed lemma shares, and the
  tie with no callee.
-/

module

public import LeanVM.Guest.B1.LeanPcs.QueriesPlaced
public import LeanVM.Guest.B1.LeanPcs.PathReachComplete
public import LeanVM.Guest.B1.Common.DemandsO
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Exact.Free

/-!
# `lean_pcs_path`, placed: the tie at one position

`lean_pcs_path`'s placed lemma is `PathPlacedHyp` (`QueriesPlacedDefs.lean`): on a layout that holds
what path `j` reads (`PathIn`), the call at the path's tie returns `0` and its shake calls' runs,
demands the record's run pointers, pops the path's entries and is exact.

* `leanPcsPath_notLoop`: no specialisation of `lean_pcs_path` is a loop;
* `blockNextOk_of_all`: a body whose statements each pass has no unpinned computed hint;
* `pathStB`, `quietB`, `dispOf`: the statements of `lean_pcs_path`'s shapes, those that set up no frame
  and pop nothing, and a dispatch's parts, with what the placed framework asks of them (`st_*`,
  `quiet_*`);
* `ppSamePre_quiet`: the statements of `lean_pcs_same` set up no frame and pop nothing;
* `ppSameLoads_in`: on a memory that holds the layout, each of `lean_pcs_same`'s loads holds and reads
  the layout's region;
* **`ppSame_placed`**: the tie at one position, which calls nothing: within the function's frame,
  no layout returned, no word demanded, nothing popped; `ppSame_placed_of_ok`: from the path's
  checks.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## Every tie -/

theorem leanPcsPathNames_notLoop : (leanPcsPathNames.all fun f ↦ !coreProgram.loop f) = true := by
  decide +kernel

/-- No specialisation of `lean_pcs_path` is a loop. -/
theorem leanPcsPath_notLoop {c w : ℕ} (hw1 : 1 ≤ w) (hw4 : w ≤ 4) (hc : c < 3 + 6 * w) :
    coreProgram.loop (leanPcsPathName c w) = false := by
  obtain ⟨hi, -⟩ := ppPlace_shape w hw1 hw4 c hc
  have hlen : ppPlace c w < leanPcsPathNames.length := hi
  have h := List.all_eq_true.mp leanPcsPathNames_notLoop (leanPcsPathNames[ppPlace c w])
    (List.getElem_mem hlen)
  rw [leanPcsPathName, List.getD_eq_getElem _ _ hlen]
  simpa using h

/-- A body whose statements each pass, whatever follows them, has no unpinned computed hint. -/
theorem blockNextOk_of_all {p : Atom → Bool} {q : Atom → Atom → Bool} :
    ∀ {l : List Stmt}, (∀ s ∈ l, ∀ rest, Stmt.nextOk p q s rest = true) →
      Stmt.blockNextOk p q l = true
  | [], _ => rfl
  | s :: l, h => by
    rw [Stmt.blockNextOk, h s (List.Mem.head _) l,
      blockNextOk_of_all fun t ht ↦ h t (List.Mem.tail _ ht)]
    rfl

/-! ## The statements of `lean_pcs_path`'s shapes -/

/-- A statement of `lean_pcs_path`'s shapes: a load, a check, a constant, a product, a range check, a
witness hint, a dispatch or a call. -/
def pathStB : Stmt → Bool
  | .atom (.load _ _ _) => true
  | .atom (.assertEq _ _) => true
  | .atom (.const _ _) => true
  | .atom (.mul _ _ _) => true
  | .atom (.rangeCheck _ _ _ _ _) => true
  | .atom (.hint (.witness _ _)) => true
  | .dispatch _ _ _ _ => true
  | .call _ _ _ => true
  | _ => false

/-- An atom that is no computed hint passes, whatever follows it. -/
theorem nextOk_of_not_computed {a : Atom} (h : isComputed a = false) (rest : List Stmt) :
    Stmt.nextOk isComputed pinsInverse (.atom a) rest = true := by
  cases rest with
  | nil => simp [Stmt.nextOk, Stmt.headOk, h]
  | cons t _ => cases t <;> simp [Stmt.nextOk, Stmt.headOk, h]

/-- **What the placed framework asks of every statement of `lean_pcs_path`'s shapes**: it is flat,
allocates nothing, names no run and is no computed hint. -/
theorem pathStB_facts : ∀ s : Stmt, pathStB s = true →
    Stmt.flat s = true ∧ noLoadIte s = true ∧ flatND s = true ∧ Main.Stmt.allocSz s = none ∧
      Main.Stmt.addrS s = none ∧ ∀ rest, Stmt.nextOk isComputed pinsInverse s rest = true := by
  intro s h
  cases s with
  | atom a =>
    cases a with
    | hint x =>
      cases x with
      | witness _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, nextOk_of_not_computed rfl⟩
      | _ => exact absurd h (by simp [pathStB])
    | _ =>
      first
        | exact ⟨rfl, rfl, rfl, rfl, rfl, nextOk_of_not_computed rfl⟩
        | exact absurd h (by simp [pathStB])
  | dispatch _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | call _ _ _ => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  | _ => exact absurd h (by simp [pathStB])

/-- A dispatch's selector, callees, arguments and results. -/
def dispOf : Stmt → Option (V × List FnId × List V × List V)
  | .dispatch x fs args rets => some (x, fs, args, rets)
  | _ => none

/-- A statement that sets up no frame and pops nothing: a load, a check, a constant, a product or
a range check. -/
def quietB : Stmt → Bool
  | .atom (.load _ _ _) => true
  | .atom (.assertEq _ _) => true
  | .atom (.const _ _) => true
  | .atom (.mul _ _ _) => true
  | .atom (.rangeCheck _ _ _ _ _) => true
  | _ => false

theorem quietB_facts : ∀ s : Stmt, quietB s = true →
    pathStB s = true ∧ popSD s = none ∧ dispOf s = none ∧ ∀ σ : Val, Stmt.callSF σ s = none := by
  intro s h
  cases s with
  | atom a =>
    cases a <;> first
      | exact ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩
      | exact absurd h (by simp [quietB])
  | _ => exact absurd h (by simp [quietB])

section Quiet

variable {l : List Stmt}

theorem quiet_st (h : l.all quietB = true) : l.all pathStB = true :=
  List.all_eq_true.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).1

theorem quiet_popSD (h : l.all quietB = true) : l.filterMap popSD = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.1

theorem quiet_dispOf (h : l.all quietB = true) : l.filterMap dispOf = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.2.1

theorem quiet_callSF (h : l.all quietB = true) (σ : Val) : l.filterMap (Stmt.callSF σ) = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ (quietB_facts s (List.all_eq_true.mp h s hs)).2.2.2 σ

end Quiet

section Static

variable {l : List Stmt} (h : l.all pathStB = true)
include h

theorem st_flat : l.all Stmt.flat = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).1

theorem st_noLoadIte : l.all noLoadIte = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).2.1

theorem st_flatND : l.all flatND = true :=
  List.all_eq_true.mpr fun s hs ↦ (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.1

theorem st_allocSz : l.filterMap Main.Stmt.allocSz = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦
    (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.1

theorem st_addrS : l.filterMap Main.Stmt.addrS = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦
    (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.2.1

/-- A body of such statements and its return has no unpinned computed hint. -/
theorem st_pinned (vs : List V) :
    Stmt.blockNextOk isComputed pinsInverse (l ⧺ [.ret vs]) = true := by
  refine blockNextOk_of_all fun s hs rest ↦ ?_
  rcases List.mem_append.mp hs with hs | hs
  · exact (pathStB_facts s (List.all_eq_true.mp h s hs)).2.2.2.2.2 rest
  · rw [List.mem_singleton.mp hs]
    rfl

end Static

/-- Every dispatch of a body picks a callee, where each one's selector is a power of `g` naming
one. -/
theorem dispOk_of {σ : Val} {l : List Stmt}
    (h : ∀ q ∈ l.filterMap dispOf, ∃ j < q.2.1.length, j < 2 ^ 64 - 1 ∧
      σ q.1 = ofK (addressOfIndex j)) : ∀ s ∈ l, DispOk σ s := by
  intro s hs
  cases s with
  | dispatch x fs a r => exact h (x, fs, a, r) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
  | _ => trivial

/-- A body that sets up no frame has no dispatch to pick. -/
private theorem quiet_disp {l : List Stmt} (h : l.all quietB = true) (σ : Val) :
    ∀ s ∈ l, DispOk σ s :=
  dispOk_of (by rw [quiet_dispOf h]; exact fun _ hq ↦ absurd hq List.not_mem_nil)

/-- A body that sets up no frame calls nothing. -/
private theorem quiet_calls {l : List Stmt} (h : l.all quietB = true) (σ : Val) : flatCalls l σ = [] := by
  rw [flatCalls, quiet_callSF h σ]
  rfl

/-! ## The statements of `lean_pcs_same` -/

/-- `lean_pcs_path`'s statements before its return, at the tie at one position. -/
def ppSamePre (w : ℕ) : List Stmt :=
  leanPcsPathA 2 w ⧺ [.atom (.const (.n (ppRet 2 w)) (word 0 0))]

theorem leanPcsPathA_same (w : ℕ) : leanPcsPathA 2 w = ppSameT w := by
  unfold leanPcsPathA
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem ppSamePre_quiet (w : ℕ) : (ppSamePre w).all quietB = true := by
  rw [ppSamePre, leanPcsPathA_same]
  simp [ppSameT, quietB]

/-! ## The loads, in the layout -/

variable {X : Lvl} {A : Adr} {P : Pos} {L : Main.Layout}

theorem getElem_winsWords (w cd q : ℕ) {i : ℕ} (hi : i < (winsWords w cd q).length) :
    (winsWords w cd q)[i] = gen ^ qwVal (qw * w + cd) cd q i := by
  simp [winsWords]

theorem length_winsWords (w cd q : ℕ) : (winsWords w cd q).length = w + 1 := by
  simp [winsWords]

/-- **`lean_pcs_same`'s loads hold and read the layout**, path `k + 1` at the position and with the
leaf's node and the fold of path `k`: on a memory that holds a layout holding what the path
reads. -/
theorem ppSameLoads_in {k : ℕ} (hL : PathIn L X A P (k + 1)) (hh : X.hashed (k + 1) = 0)
    (hpos : (X.path k).leafIndex = (X.path (k + 1)).leafIndex)
    (hnode : (X.path k).nodes.getD 0 default = (X.path (k + 1)).nodes.getD 0 default)
    (hfold : X.folds.getD (k + 1) 0 = X.folds.getD k 0) {rd : Reader} (hm : MemL rd L) :
    ∀ x ∈ ppSameLoads X.w (ptr (P.leafE (k + 1))) (ptr (A.recE (k + 1)))
        (ptr (A.linksE + leanPcsRec * (k + 1))) (ptr (A.winsE (k + 1))) (ptr (A.winsE k))
        (X.folds.getD (k + 1) 0) (ptr (P.leafE k))
        (fun i ↦ gen ^ qwVal (qw * X.w + X.cd) X.cd (X.path (k + 1)).leafIndex i)
        ((X.path (k + 1)).nodes.getD 0 default),
      LoadHolds rd x.1 x.2.1 x.2.2 ∧
        ∃ i, x.1.limb 0 * addressOfIndex x.2.1 = addressOfIndex i ∧ RegionL L i := by
  obtain ⟨e1, e2, e3, -⟩ := rec_layout
  have tj := hL.tail (k + 1) le_rfl
  have tk := hL.tail k (Nat.le_succ k)
  have wj := hL.wins (k + 1) le_rfl
  have wk := hL.wins k (Nat.le_succ k)
  rw [hpos] at wk
  have lj := hL.leaf (k + 1) le_rfl
  have lk := hL.leaf k (Nat.le_succ k)
  rw [hnode] at lk
  have hT : ∀ B : Pos, ∀ m, (X.recTail A B m).length = 4 := fun _ _ ↦ rfl
  intro x hx
  rcases mem_ppSameLoads.mp hx with h | h | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact tj.loadAt hm (k := 0) (by rw [hT]; omega) (e := A.recE (k + 1)) (off := recWins) rfl
    · exact tk.loadAt hm (k := 0) (by rw [hT]; omega) (e := A.linksE + leanPcsRec * (k + 1))
        (off := recWins) rfl
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    have hlen : i < (winsWords X.w X.cd (X.path (k + 1)).leafIndex).length := by
      rw [length_winsWords]
      exact hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have h1 := wj.loadAt hm (k := i) hlen (e := A.winsE (k + 1)) (off := i) rfl
      rw [getElem_winsWords] at h1
      exact h1
    · have h1 := wk.loadAt hm (k := i) hlen (e := A.winsE k) (off := i) rfl
      rw [getElem_winsWords] at h1
      exact h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact tj.loadAt hm (k := 1) (by rw [hT]; omega) (e := A.recE (k + 1)) (off := recFold)
        (by omega)
    · have h1 := tk.loadAt hm (k := 1) (by rw [hT]; omega) (e := A.linksE + leanPcsRec * (k + 1))
        (off := recFold) (by rw [Adr.recE]; omega)
      have e : (X.recTail A P k)[1]'(by rw [hT]; omega) = X.folds.getD (k + 1) 0 := hfold.symm
      rw [e] at h1
      exact h1
    · exact tk.loadAt hm (k := 2) (by rw [hT]; omega) (e := A.linksE + leanPcsRec * (k + 1))
        (off := recLeaf) (by rw [Adr.recE]; omega)
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    have hlen : i < (digestOdd ((X.path (k + 1)).nodes.getD 0 default)).length := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have h1 := lj.loadAt hm (k := i) hlen (e := P.leafE (k + 1)) (off := i) rfl
      rw [← List.getD_eq_getElem _ 0 hlen] at h1
      exact h1
    · have h1 := lk.loadAt hm (k := i) hlen (e := P.leafE k) (off := i) rfl
      rw [← List.getD_eq_getElem _ 0 hlen] at h1
      exact h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    have h1 := tj.loadAt hm (k := 3) (by rw [hT]; omega) (e := A.recE (k + 1)) (off := recRest)
      (by omega)
    have e : (X.recTail A P (k + 1))[3]'(by rw [hT]; omega) = gen ^ (qw * X.w) := by
      show gen ^ (qw * X.w - X.hashed (k + 1)) = _
      rw [hh, Nat.sub_zero]
    rw [e] at h1
    exact h1

/-! ## The tie at one position -/

/-- **`lean_pcs_path` placed, at the tie at one position**: path `k + 1` at the position, with the
leaf's node and the fold of path `k`, hashing nothing. The call reads the layout only: within the
function's frame it returns `0`, no layout and no demand, pops nothing and is exact. -/
theorem ppSame_placed (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4) {k : ℕ}
    (htie : (X.path (k + 1)).tie = .same) (hsibs : (X.path (k + 1)).siblings = [])
    (hpos : (X.path k).leafIndex = (X.path (k + 1)).leafIndex)
    (hnode : (X.path k).nodes.getD 0 default = (X.path (k + 1)).nodes.getD 0 default)
    (hfold : X.folds.getD (k + 1) 0 = X.folds.getD k 0) (hL : PathIn L X A P (k + 1)) :
    CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (leanPcsPathName 2 X.w) (fun _ ↦ L)
      (pathArgs A P (k + 1)) (PathOut X A (k + 1)) (PopsExact (pathPops (X.path (k + 1))))
      (LeanVM.Guest.Deployed.fs (leanPcsPathName 2 X.w)) := by
  obtain ⟨fn, hf, hp, hb⟩ := leanPcsPath_shape hw1 hw4 (c := 2) (by omega)
  have hl := leanPcsPath_notLoop hw1 hw4 (c := 2) (by omega)
  have hw : qw * X.w < 64 := by
    rw [qw_eq]
    omega
  have hh : X.hashed (k + 1) = 0 := by
    rw [Lvl.hashed, htie]
    rfl
  have hruns : X.runs (k + 1) = 0 := by
    rw [Lvl.runs, hh]
    rfl
  have hbody : fn.body = ppSamePre X.w ⧺ [.ret [.n (ppRet 2 X.w)]] := by
    rw [hb]
    exact leanPcsPathT_eq 2 X.w
  have hpops : pathPops (X.path (k + 1)) = [] := by
    rw [pathPops, htie, hsibs]
    rfl
  have hq := ppSamePre_quiet X.w
  have hst := quiet_st hq
  have hstep := completeAt_flatDemO (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    hf hl 16 (fun _ ↦ L) (pathArgs A P (k + 1)) (pre := ppSamePre X.w)
    (vs := [.n (ppRet 2 X.w)]) hbody (st_flat hst) (st_noLoadIte hst) []
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun _ _ ↦ List.Pairwise.nil) (fun _ ↦ []) [] 0
    (fun rd t ↦ t.Every (ExactAt coreProgram rd)) (fun _ ↦ trivial) (fun _ ↦ le_rfl)
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ List.Forall₂.nil) (fun _ _ _ _ ↦ [0])
    (fun _ _ _ _ ↦ [(A.recE (k + 1), [])]) (PathOut X A (k + 1)) (fun _ _ _ _ ↦ True) ?_
  · refine CompleteAtDem.monoN hstep (by simp) fun rd t rets _ hv hT ↦ ?_
    obtain ⟨_, _, σ, ks, ht, -, -⟩ := hT
    subst ht
    have hwk : walk σ fn.body = .ret ((ppSamePre X.w).flatMap (flEvs σ)) [.n (ppRet 2 X.w)] := by
      rw [hbody]
      exact walk_flat σ _ _ (st_flat hst) (quiet_disp hq σ)
    have hc : calls ((ppSamePre X.w).flatMap (flEvs σ)) = [] := by
      rw [(flat_parts σ _ (st_flat hst)).2.2.2.1]
      exact quiet_calls hq σ
    have hv' := hv
    obtain ⟨fn', hf', -, es, vs, hwv, -, hes, -⟩ := hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hwk, Out.ret.injEq] at hwv
    obtain ⟨rfl, rfl⟩ := hwv
    refine ⟨?_, every_node_of_exact (Ts := []) hf hwk
      (exact_of_pinned (by rw [hbody]; exact st_pinned hst _) hwk hes rd) hv
      (by rw [hc]; exact le_rfl) (fun T hT ↦ absurd hT List.not_mem_nil) (by rw [hc]; trivial)⟩
    rw [hpops, Tree.pops_node hf hwk, splice_flatND _ (st_flatND hst), quiet_popSD hq]
    exact SameStreams.of_eq rfl
  -- the valuation
  intro fp fps outs dems hfps houts hdems _ _ _
  obtain rfl : fps = [] := List.length_eq_zero_iff.mp hfps
  obtain rfl : outs = [] := List.length_eq_zero_iff.mp houts
  obtain rfl : dems = [] := List.length_eq_zero_iff.mp hdems
  refine ⟨⟨rfl, fun _ ↦ 0, by rw [hruns]; rfl, by rw [hruns]; rfl⟩,
    fun rd _ _ _ hLin _ _ ↦ ?_⟩
  have hld := ppSameLoads_in hL hh hpos hnode hfold hLin
  refine ⟨fun _ h ↦ absurd h List.not_mem_nil, trivial,
    ppSameVal X.w (ptr (P.leafE (k + 1))) (ptr (A.recE (k + 1)))
      (ptr (A.linksE + leanPcsRec * (k + 1))) (ptr A.linksE) (gen ^ (k + 1))
      (ptr A.sqE * gen ^ winTabAt) (ptr A.capE) (ptr A.flagsE) (ptr (A.winsE (k + 1)))
      (ptr (A.winsE k)) (X.folds.getD (k + 1) 0) (ptr (P.leafE k))
      (fun i ↦ gen ^ qwVal (qw * X.w + X.cd) X.cd (X.path (k + 1)).leafIndex i)
      ((X.path (k + 1)).nodes.getD 0 default), ?_, quiet_disp hq _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, trivial⟩
  · rw [hp]
    exact ppSameVal_params _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · rw [hb]
    exact ppSame_holds hw fun x hx ↦ (hld x hx).1
  · rw [st_allocSz hst]
    rfl
  · rw [st_allocSz hst]
    rfl
  · rw [st_addrS hst]
    exact fun q hq ↦ absurd hq List.not_mem_nil
  · exact fun i ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  · rw [quiet_calls hq]
    trivial
  · intro y hy
    obtain ⟨v, hv⟩ := ppSame_loadS hw y hy
    obtain ⟨-, i, hi, hr⟩ := hld _ hv
    exact ⟨i, hi, Or.inl hr⟩

/-- **`lean_pcs_path` placed, at the tie at one position, from the path's checks**: the `j`-th walked
path passes the guest's checks under the tie at one position, and its fold is the fold of the
path before. -/
theorem ppSame_placed_of_ok (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4) {j : ℕ} {capf : ℕ → ℕ → Digest320}
    {flagf : ℕ → ℕ → Prop}
    (hok : (X.path j).Ok treeHash capf flagf (qw * X.w) (qw * X.w + X.cd) X.ws j)
    (htie : (X.path j).tie = .same)
    (hfold : ∀ k, j = k + 1 → X.folds.getD j 0 = X.folds.getD k 0) (hL : PathIn L X A P j) :
    CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (leanPcsPathName 2 X.w) (fun _ ↦ L)
      (pathArgs A P j) (PathOut X A j) (PopsExact (pathPops (X.path j)))
      (LeanVM.Guest.Deployed.fs (leanPcsPathName 2 X.w)) := by
  have hT := hok.tie
  rw [htie] at hT
  obtain ⟨p', hbef, hpos, hnode⟩ := hT
  rcases j with _ | k
  · exact absurd hbef (by simp [walkedBefore])
  · have hbef' : X.ws[k]? = some p' := hbef
    have hpk : X.path k = p' := by
      rw [Lvl.path, List.getD_eq_getElem?_getD, hbef']
      rfl
    have hs : (X.path (k + 1)).siblings = [] := List.length_eq_zero_iff.mp (by
      rw [hok.siblings, htie]
      rfl)
    rw [← hpk] at hpos hnode
    exact ppSame_placed hw1 hw4 htie hs hpos hnode (hfold k rfl) hL

end
end LeanVM.Guest.B1.LeanPcs
