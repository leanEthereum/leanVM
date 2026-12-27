/-
  LeanVM.Guest.B1.LeanPcs.PathPlacedReach

  `lean_pcs_path`, placed, at the ties that reach the cap: the first tie and the cap tie.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathPlacedWalk
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Exact.Free

/-!
# `lean_pcs_path`, placed: a path that reaches the cap

At the first tie and at the cap tie `lean_pcs_path` hashes its path whole: a `shake_window` call a
window, then the cap leaf's flag and node. Its placed lemma (`PathPlacedHyp`'s text at these ties)
returns the windows' runs and demands the record's cells that hold their addresses.

* `ppReachHead`, `ppReachTail`, `ppReachPre`: the body before its return, around its walk, and
  what the placed framework asks of its statements;
* `ppReachLoads_in`: on a memory that holds the layout, the demand and the node above the last
  window, each of `lean_pcs_reach`'s loads holds and reads one of them;
* **`ppReach_placed`**: the first tie and the cap tie.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND spliceS_nones)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The statements -/

/-- `lean_pcs_reach`'s statements before its walk. -/
def ppReachHead (c w : ℕ) : List Stmt :=
  [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppWins w)] ⧺
  (if c = 0 then [.atom (.const (.n (ppF + 1)) (word 1 0)), .atom (.assertEq ppXi (.n (ppF + 1)))]
    else [.atom (.load (.n (ppF + 1)) ppPrev recWins), .atom (.const (.n (ppF + 2)) oqGInv),
      .atom (.mul (.n (ppF + 3)) (.n ppF) (.n (ppF + 2))),
      .atom (.load (.n (ppF + 4)) (.n (ppF + 1)) w),
      .atom (.rangeCheck (.n (ppF + 4)) (.n (ppF + 5)) (.n (ppF + 6)) (.n (ppF + 7))
        (.n (ppF + 3)))])

/-- `lean_pcs_reach`'s statements after its walk, and the returned constant. -/
def ppReachTail (c w : ℕ) : List Stmt :=
  [.atom (.mul (.n (ppReachE c w)) ppFlags (.n ppF)),
    .atom (.const (.n (ppReachE c w + 1)) (word 1 0)),
    .atom (.load (.n (ppReachE c w + 1)) (.n (ppReachE c w)) 0),
    .atom (.mul (.n (ppReachE c w + 2)) (.n ppF) (.n ppF)),
    .atom (.mul (.n (ppReachE c w + 3)) (.n (ppReachE c w + 2)) (.n ppF)),
    .atom (.mul (.n (ppReachE c w + 4)) ppCap (.n (ppReachE c w + 3)))] ⧺
  ((List.range 3).map fun j ↦ ([
    .atom (.load (.n (ppReachE c w + 5 + j)) (pwTopV ppLeaf (ppReachK c) w) (pwTopOff w + j)),
    .atom (.load (.n (ppReachE c w + 5 + j)) (.n (ppReachE c w + 4)) j)] : List Stmt)).flatten ⧺
  [.atom (.const (.n (ppReachE c w + 8)) (word 1 0)),
    .atom (.load (.n (ppReachE c w + 8)) ppRec recRest)] ⧺
  [.atom (.const (.n (ppReachE c w + 9)) (word 0 0))]

/-- **`lean_pcs_path`'s statements before its return, at a tie that reaches the cap**: around the
walk. -/
def ppReachPre (c w : ℕ) : List Stmt :=
  ppReachHead c w ⧺ (leanPcsWalkT ppLeaf ppWins ppRec w (ppReachK c) ⧺ ppReachTail c w)

theorem ppReachPre_eq {c w : ℕ} (hc : c < 2) :
    leanPcsPathA c w ⧺ [.atom (.const (.n (ppRet c w)) (word 0 0))] = ppReachPre c w := by
  have e1 : leanPcsPathA c w = ppReachT c w := by
    unfold leanPcsPathA
    rw [ite_eq_left hc]
  have e2 : ppRet c w = ppReachE c w + 9 := by
    unfold ppRet
    rw [ite_eq_left hc]
  rw [e1, e2]
  unfold ppReachPre ppReachT ppReachHead ppReachTail
  simp only [List.append_assoc]

section ReachStatic

variable (c w : ℕ)

theorem ppReachHead_quiet : (ppReachHead c w).all quietB = true := by
  unfold ppReachHead
  by_cases h : c = 0
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    rfl

theorem ppReachTail_quiet : (ppReachTail c w).all quietB = true := rfl

theorem ppReachPre_st : (ppReachPre c w).all pathStB = true := by
  unfold ppReachPre
  simp only [List.all_append, quiet_st (ppReachHead_quiet c w), leanPcsWalkT_st,
    quiet_st (ppReachTail_quiet c w), Bool.and_self]

/-- The body's skeleton: a frame a window. -/
theorem ppReachPre_popSD : (ppReachPre c w).filterMap popSD = List.replicate w none := by
  rw [ppReachPre, filterMap_around popSD _ (quiet_popSD (ppReachHead_quiet c w))
    (quiet_popSD (ppReachTail_quiet c w)), leanPcsWalkT_popSD]

theorem ppReachPre_dispOf : (ppReachPre c w).filterMap dispOf =
    (leanPcsWalkT ppLeaf ppWins ppRec w (ppReachK c)).filterMap dispOf := by
  rw [ppReachPre, filterMap_around dispOf _ (quiet_dispOf (ppReachHead_quiet c w))
    (quiet_dispOf (ppReachTail_quiet c w))]

/-- The body's frames are its walk's. -/
theorem ppReachPre_calls (σ : Val) :
    flatCalls (ppReachPre c w) σ = flatCalls (leanPcsWalkT ppLeaf ppWins ppRec w (ppReachK c)) σ := by
  rw [flatCalls, flatCalls, ppReachPre, filterMap_around (Stmt.callSF σ) _
    (quiet_callSF (ppReachHead_quiet c w) σ) (quiet_callSF (ppReachTail_quiet c w) σ)]

end ReachStatic

/-- A path that reaches the cap pops its siblings only. -/
theorem pathPops_reach {p : Walked} {c : ℕ} (hc : c < 2) (htie : p.tie = Tie.ofCode c) :
    pathPops p = shakePops p.siblings := by
  rw [pathPops, htie]
  interval_cases c <;> rfl

/-! ## The loads, in the layout -/

variable {X : Lvl} {A : Adr} {P : Pos} {L : Main.Layout}

/-- **`lean_pcs_reach`'s loads hold and read the layout, the demand or the last window's run**: on a
memory that holds a layout holding what the path reads, the record's run pointers `r` and the node
above the last window in its run. -/
theorem ppReachLoads_in {c j : ℕ} (hw1 : 1 ≤ X.w) (hc : c < 2)
    (htie : (X.path j).tie = Tie.ofCode c)
    (hq : (X.path j).leafIndex < 2 ^ (qw * X.w + X.cd)) (hL : PathIn L X A P j) {pwins : E}
    {px : ℕ}
    (hprev : c ≠ 0 → ∃ k, j = k + 1 ∧ pwins = ptr (A.winsE k) ∧
      px = (X.path k).leafIndex / 2 ^ (qw * X.w) ∧
      (X.path k).leafIndex < 2 ^ (qw * X.w + X.cd))
    {rd : Reader} (hm : MemL rd L) {r : ℕ → ℕ}
    (hDem : MemL rd [(A.recE j, (List.range X.w).map fun v ↦ ptr (r v))])
    (htop : NodeAt rd (ptr (r (X.w - 1)) * gen ^ leanPcsTop)
      ((X.path j).nodes.getD (qw * X.w) default)) :
    ∀ x ∈ ppReachLoads c X.w (X.path j).leafIndex (capIdx X.w (X.path j).leafIndex)
        (ptr (P.leafE j)) (ptr (A.recE j)) (ptr (A.linksE + leanPcsRec * j)) (ptr A.capE)
        (ptr A.flagsE) (ptr (A.winsE j)) pwins px (fun v ↦ ptr (r v))
        ((X.path j).nodes.getD (qw * X.w) default),
      LoadHolds rd x.1 x.2.1 x.2.2 ∧
        ∃ i, x.1.limb 0 * addressOfIndex x.2.1 = addressOfIndex i ∧
          (RegionL L i ∨ RegionL [(A.recE j, (List.range X.w).map fun v ↦ ptr (r v))] i ∨
            (r (X.w - 1) ≤ i ∧ i < r (X.w - 1) + 133)) := by
  obtain ⟨-, -, e3, -⟩ := rec_layout
  have hw0 : ¬ X.w = 0 := by omega
  have hreach : tieReaches (X.path j).tie := by
    rw [htie]
    interval_cases c <;> trivial
  have hh : X.hashed j = qw * X.w := by
    rw [Lvl.hashed, htie]
    interval_cases c <;> rfl
  have hT : ∀ B : Pos, ∀ m, (X.recTail A B m).length = 4 := fun _ _ ↦ rfl
  have inL : ∀ {y : E × ℕ × E} {D : Main.Layout} {S : ℕ → Prop},
      (LoadHolds rd y.1 y.2.1 y.2.2 ∧
        ∃ i, y.1.limb 0 * addressOfIndex y.2.1 = addressOfIndex i ∧ RegionL L i) →
      LoadHolds rd y.1 y.2.1 y.2.2 ∧
        ∃ i, y.1.limb 0 * addressOfIndex y.2.1 = addressOfIndex i ∧
          (RegionL L i ∨ RegionL D i ∨ S i) :=
    fun ⟨a, i, b, c'⟩ ↦ ⟨a, i, b, Or.inl c'⟩
  intro x hx
  rcases mem_ppReachLoads.mp hx with h | h | h | h | h | h
  · have tj := hL.tail j le_rfl
    have wj := hL.wins j le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine inL ?_
      exact tj.loadAt hm (k := 0) (by rw [hT]; omega) (e := A.recE j) (off := recWins) rfl
    · refine inL ?_
      have h1 := wj.loadAt hm (k := X.w) (by rw [length_winsWords]; omega) (e := A.winsE j)
        (off := X.w) rfl
      rw [getElem_winsWords, qwVal_capIndex hq] at h1
      exact h1
  · by_cases h0 : c = 0
    · rw [ite_eq_left h0] at h
      exact absurd h List.not_mem_nil
    · rw [ite_eq_right h0] at h
      obtain ⟨k, rfl, rfl, rfl, hqk⟩ := hprev h0
      have tk := hL.tail k (Nat.le_succ k)
      have wk := hL.wins k (Nat.le_succ k)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · refine inL ?_
        exact tk.loadAt hm (k := 0) (by rw [hT]; omega) (e := A.linksE + leanPcsRec * (k + 1))
          (off := recWins) rfl
      · refine inL ?_
        have h1 := wk.loadAt hm (k := X.w) (by rw [length_winsWords]; omega) (e := A.winsE k)
          (off := X.w) rfl
        rw [getElem_winsWords, qwVal_capIndex hqk] at h1
        exact h1
  · have wj := hL.wins j le_rfl
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    have hv := List.mem_range.mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · refine inL ?_
      have h1 := wj.loadAt hm (k := v) (by rw [length_winsWords]; omega) (e := A.winsE j)
        (off := v) rfl
      rw [getElem_winsWords, qwVal_window X.cd hv] at h1
      exact h1
    · have dMem : InRun [(A.recE j, (List.range X.w).map fun v ↦ ptr (r v))] (A.recE j,
          (List.range X.w).map fun v ↦ ptr (r v)) := InRun.self (List.mem_singleton_self _)
      have hlen : v < ((List.range X.w).map fun v ↦ ptr (r v)).length := by simpa using hv
      obtain ⟨a, i, b, c'⟩ := dMem.loadAt hDem (k := v) hlen (e := A.recE j) (off := v) rfl
      have e : ((List.range X.w).map fun v ↦ ptr (r v))[v] = ptr (r v) := by simp
      rw [e] at a
      exact ⟨a, i, b, Or.inr (Or.inl c')⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    refine inL ?_
    have h1 := (hL.cap hreach).2.loadAt hm (k := 0) (by simp)
      (e := A.flagsE + capIdx X.w (X.path j).leafIndex) (off := 0) rfl
    rw [VerifySub.ptr_add] at h1
    exact h1
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [ite_eq_right hw0, show pwTopOff X.w = leanPcsTop from ite_eq_right hw0]
      exact ⟨htop.load_add hi, r (X.w - 1) + (leanPcsTop + i), VerifySub.ptr_limb _ _,
        Or.inr (Or.inr ⟨by omega, by have := leanPcsTop_in_run; omega⟩)⟩
    · refine inL ?_
      have hlen : i < (digestOdd ((X.path j).nodes.getD (qw * X.w) default)).length := hi
      have h1 := (hL.cap hreach).1.loadAt hm (k := i) hlen
        (e := A.capE + 3 * capIdx X.w (X.path j).leafIndex) (off := i) rfl
      rw [VerifySub.ptr_add, ← List.getD_eq_getElem _ 0 hlen] at h1
      exact h1
  · have tj := hL.tail j le_rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    refine inL ?_
    have h1 := tj.loadAt hm (k := 3) (by rw [hT]; omega) (e := A.recE j) (off := recRest)
      (by omega)
    have e : (X.recTail A P j)[3]'(by rw [hT]; omega) = 1 := by
      show gen ^ (qw * X.w - X.hashed j) = 1
      rw [hh, Nat.sub_self, pow_zero]
    rw [e] at h1
    exact h1

/-! ## The ties that reach the cap -/

/-- **`lean_pcs_path` placed, at the first tie and at the cap tie**: path `j` of a walk that passes the
guest's checks, hashed whole. On a layout that holds what the path reads, the call returns `0` and
its windows' runs, demands the record's cells that hold their addresses, pops the path's siblings
and is exact, within its frame and its windows' calls' frames. -/
theorem ppReach_placed (hR : B1.VerifySub.DeployedRuns cert) (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    (hcd : X.cd ≤ 8)
    {capf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flag (qw * X.w) (qw * X.w + X.cd) X.ws) {j : ℕ}
    (hj : j < X.ws.length) {c : ℕ} (hc : c < 2) (htie : (X.path j).tie = Tie.ofCode c)
    (hL : PathIn L X A P j) :
    CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (leanPcsPathName c X.w) (fun _ ↦ L)
      (pathArgs A P j) (PathOut X A j) (PopsExact (pathPops (X.path j)))
      (LeanVM.Guest.Deployed.fs (leanPcsPathName c X.w) + walkWords (X.path j).leafIndex X.w) := by
  obtain ⟨fn, hf, hp, hb⟩ := leanPcsPath_shape hw1 hw4 (c := c) (by omega)
  have hl := leanPcsPath_notLoop hw1 hw4 (c := c) (by omega)
  have hok := hwalk j (X.path j) (X.path_get hj)
  have hq := hok.lt
  have hst := ppReachPre_st c X.w
  have hbody : fn.body = ppReachPre c X.w ⧺ [.ret [.n (ppRet c X.w)]] := by
    rw [hb, leanPcsPathT_eq, ppReachPre_eq hc]
  have hh : (X.path j).tie.hashed (qw * X.w) = qw * X.w := by
    rw [htie]
    interval_cases c <;> rfl
  have hsl : (X.path j).siblings.length = qw * X.w := hok.siblings.trans hh
  have hwin : ∀ v < X.w, qw * v + qw ≤ (X.path j).siblings.length := fun v hv ↦ by
    have h1 : qw * (v + 1) ≤ qw * X.w := Nat.mul_le_mul_left qw hv
    rw [Nat.mul_succ] at h1
    omega
  have hruns : X.runs j = X.w := by
    rw [Lvl.runs, Lvl.hashed, hh, runsOfHashed, qw_eq]
    omega
  have hx : capIdx X.w (X.path j).leafIndex ≤ 2 ^ 16 :=
    le_trans (capIndex_lt hq hcd).le (by decide)
  -- the tie
  have key : (c = 0 → gen ^ j = (1 : E)) ∧ (c ≠ 0 → ∃ k, j = k + 1 ∧
      (X.path k).leafIndex / 2 ^ (qw * X.w) < (X.path j).leafIndex / 2 ^ (qw * X.w) ∧
      (X.path k).leafIndex < 2 ^ (qw * X.w + X.cd)) := by
    have hT := hok.tie
    rw [htie] at hT
    interval_cases c
    · obtain ⟨hj0, -⟩ := hT
      exact ⟨fun _ ↦ by rw [hj0, pow_zero], fun h ↦ absurd rfl h⟩
    · obtain ⟨⟨p', hbef, hlt⟩, -⟩ := hT
      refine ⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩
      rcases j with _ | k
      · exact absurd hbef (by simp [walkedBefore])
      · have hbef' : X.ws[k]? = some p' := hbef
        have e : X.path k = p' := by
          rw [Lvl.path, List.getD_eq_getElem?_getD, hbef']
          rfl
        rw [← e] at hlt hbef'
        exact ⟨k, rfl, hlt, (hwalk k (X.path k) hbef').lt⟩
  obtain ⟨hfirst, hcapT⟩ := key
  obtain ⟨pwins, hpwins⟩ : ∃ pwins : E, pwins = ptr (A.winsE (j - 1)) := ⟨_, rfl⟩
  obtain ⟨px, hpxd⟩ : ∃ px : ℕ, px = (X.path (j - 1)).leafIndex / 2 ^ (qw * X.w) := ⟨_, rfl⟩
  have hprev : c ≠ 0 → ∃ k, j = k + 1 ∧ pwins = ptr (A.winsE k) ∧
      px = (X.path k).leafIndex / 2 ^ (qw * X.w) ∧
      (X.path k).leafIndex < 2 ^ (qw * X.w + X.cd) := fun h0 ↦ by
    obtain ⟨k, hk, -, hqk⟩ := hcapT h0
    refine ⟨k, hk, ?_, ?_, hqk⟩
    · rw [hpwins, hk, Nat.add_sub_cancel]
    · rw [hpxd, hk, Nat.add_sub_cancel]
  have hpx : c ≠ 0 → px < capIdx X.w (X.path j).leafIndex := fun h0 ↦ by
    obtain ⟨k, hk, hlt, -⟩ := hcapT h0
    rw [hpxd, hk, Nat.add_sub_cancel]
    rw [hk] at hlt
    exact hlt
  -- the honest frame, the windows' runs at the calls' frames
  obtain ⟨val, hval⟩ : ∃ val : Reader → List ℕ → Val, val = fun rd fps ↦
      ppReachVal rd c X.w (X.path j).leafIndex (capIdx X.w (X.path j).leafIndex) (ptr (P.leafE j))
        (ptr (A.recE j)) (ptr (A.linksE + leanPcsRec * j)) (ptr A.linksE) (gen ^ j)
        (ptr A.sqE * gen ^ winTabAt) (ptr A.capE) (ptr A.flagsE) (ptr (A.winsE j)) pwins px
        (winRunP cert (X.path j).leafIndex fps) ((X.path j).nodes.getD (qw * X.w) default) :=
          ⟨_, rfl⟩
  have hat : ∀ rd fps, PpReachAt rd (val rd fps) c X.w (X.path j).leafIndex
      (capIdx X.w (X.path j).leafIndex) (ptr (P.leafE j)) (ptr (A.recE j))
      (ptr (A.linksE + leanPcsRec * j)) (gen ^ j) (ptr A.capE) (ptr A.flagsE) (ptr (A.winsE j)) pwins
      px (winRunP cert (X.path j).leafIndex fps) ((X.path j).nodes.getD (qw * X.w) default) :=
    fun rd fps ↦ by
      rw [hval]
      exact ppReachVal_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hstep := completeAt_flatDemO (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    hf hl 16 (fun _ ↦ L) (pathArgs A P j) (pre := ppReachPre c X.w)
    (vs := [.n (ppRet c X.w)]) hbody (st_flat hst) (st_noLoadIte hst) []
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun _ _ ↦ List.Pairwise.nil)
    (fun _ ↦ (List.range X.w).map (winKid cert (X.path j) (P.leafE j)))
    ((List.range X.w).map fun v ↦ LeanVM.Guest.Deployed.fs
      (shakeWindowNames.getD (pathWindow (X.path j).leafIndex v) 0))
    (walkWords (X.path j).leafIndex X.w)
    (fun rd t ↦ t.Every (ExactAt coreProgram rd))
    (fun _ ↦ kidsDemO_map _ _ _ fun v hv _ ps os ds ↦
      winKid_dem hR (X.path j) (P.leafE j) (length_windowSibs (hwin v (List.mem_range.mp hv))) ps os
        ds)
    (fun _ ↦ le_of_eq (kidsOBound_map _ _ _ fun _ _ ↦ rfl))
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ List.Forall₂.nil) (fun _ _ _ _ ↦ [0])
    (fun _ fps _ _ ↦ [(A.recE j, (List.range X.w).map fun v ↦
      winRunP cert (X.path j).leafIndex fps v)])
    (PathOut X A j)
    (fun _ fps rd σ ↦ σ = val rd fps ∧
      ∀ v < X.w, ReadsAt rd (winRunP cert (X.path j).leafIndex fps v) (winRunW (X.path j) v)) ?_
  · -- the node
    refine CompleteAtDem.monoN hstep (by simp)
      fun rd t rets _ hv ⟨_, fps, σ, ks, ht, ⟨hσ, hrunsH⟩, hK⟩ ↦ ?_
    subst ht
    have hA := hat rd fps
    rw [← hσ] at hA
    have hwk : walk σ fn.body =
        .ret ((ppReachPre c X.w).flatMap (flEvs σ)) [.n (ppRet c X.w)] := by
      rw [hbody]
      exact walk_flat σ _ _ (st_flat hst)
        (dispOk_of (by rw [ppReachPre_dispOf]; exact leanPcsWalkT_disp hA.walk _ _ _))
    have hfc := (flat_parts σ _ (st_flat hst)).2.2.2.1
    have hc' : calls ((ppReachPre c X.w).flatMap (flEvs σ)) =
        (List.range' 0 X.w).map (winCall ppLeaf (ppReachK c) (X.path j).leafIndex) := by
      rw [hfc]
      exact (ppReachPre_calls c X.w σ).trans (leanPcsWalkT_calls hA.walk _ _ _)
    have hv' := hv
    obtain ⟨fn', hf', -, es, vs, hwv, -, hes, hkv⟩ := hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hwk, Out.ret.injEq] at hwv
    obtain ⟨rfl, rfl⟩ := hwv
    rw [hc'] at hkv
    have hkl : ks.length = X.w := by
      rw [kidsValid_length hkv]
      simp
    have hks := trees_range ks σ
    rw [hkl] at hks
    rw [hks] at hkv
    have hkid := kidsValid_range' _ _ X.w 0 hkv
    -- each window's call pops its siblings
    have hpk : ∀ v < X.w, (ks.getD v (.phantom 0 σ)).pops coreProgram rd =
        shakePops (((X.path j).siblings.drop (qw * v)).take qw) := fun v hv ↦ by
      obtain ⟨hn, hvv⟩ := hkid v (Nat.zero_le _) (by omega)
      have hvv' : (ks.getD v (.phantom 0 σ)).Valid coreProgram rd
          [σ (pwUp ppLeaf (ppReachK c) v)] [σ (.n (pwRun (ppReachK c) v))] := hvv rfl
      rw [hA.walk.run_eq hv] at hvv'
      exact shake_window_pops_of_valid (pathWindow_lt _ v) hn hvv'
        (length_windowSibs (hwin v hv)) (hrunsH v hv)
    have hpopsN : (Memory.Tree.node (leanPcsPathName c X.w) σ [] ks).pops coreProgram rd =
        shakePops (X.path j).siblings := by
      rw [Tree.pops_node hf hwk, splice_flatND _ (st_flatND hst), ppReachPre_popSD, spliceS_nones]
      have e : ((List.range X.w).map fun i ↦ (Tree.popsKids coreProgram rd ks).getD i []) =
          (List.range X.w).map fun v ↦
            shakePops (((X.path j).siblings.drop (qw * v)).take qw) :=
        List.map_congr_left fun v hv ↦ by
          have hv' := List.mem_range.mp hv
          rw [getD_popsKids (.phantom 0 σ) ks v (by omega), hpk v hv']
      rw [e, shakePops_windows, List.take_of_length_le (le_of_eq hsl)]
    refine ⟨SameStreams.of_eq (by rw [hpopsN, pathPops_reach hc htie]), ?_⟩
    refine every_node_of_exact
      (Ts := ((List.range X.w).map (winKid cert (X.path j) (P.leafE j))).map fun _ ↦
        fun t ↦ t.Every (ExactAt coreProgram rd)) hf hwk
      (exact_of_pinned (by rw [hbody]; exact st_pinned hst _) hwk hes rd) hv
      (by rw [hc']; simp) (fun T hT t hTt ↦ ?_) (by rw [hfc]; exact hK)
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact hTt
  -- the valuation
  intro fp fps outs dems hfps houts hdems _ hok' _
  have h4 : fps.length = X.w := by simpa using hfps
  have h5 : outs.length = X.w := by simpa using houts
  have h6 : dems.length = X.w := by simpa using hdems
  have hout : ∀ v < X.w, outs.getD v ([], []) = ([winRunP cert (X.path j).leafIndex fps v],
      [(winRunE cert (X.path j).leafIndex v (fps.getD v 0), winRunW (X.path j) v)]) ∧
      dems.getD v [] = [] := fun v hv ↦ by
    obtain ⟨a, b, c'⟩ :=
        winKid_out (outsOk_atR (winKid cert (X.path j) (P.leafE j)) h4 h5 h6 hok' hv rfl)
    exact ⟨Prod.ext a b, c'⟩
  have hto : takenOuts (atAllO [] [] [] ((List.range X.w).map (winKid cert (X.path j)
      (P.leafE j))) fps
      outs dems) outs = (List.range X.w).map fun v ↦
        (winRunE cert (X.path j).leafIndex v (fps.getD v 0), winRunW (X.path j) v) := by
    rw [takenOuts_at _ h4 h5 h6, ← flatMap_single]
    exact flatMap_congr_mem fun v hv ↦ by
      rw [(hout v (List.mem_range.mp hv)).1]
      rfl
  have hRes : PathOut X A j fp [0]
      (takenOuts (atAllO [] [] [] ((List.range X.w).map (winKid cert (X.path j)
          (P.leafE j))) fps outs
        dems) outs)
      [(A.recE j, (List.range X.w).map fun v ↦ winRunP cert (X.path j).leafIndex fps v)] := by
    refine ⟨rfl, fun v ↦ winRunE cert (X.path j).leafIndex v (fps.getD v 0), ?_, ?_⟩
    · rw [hto, hruns]
      exact List.map_congr_left fun v hv ↦ by
        rw [runW_win X (by
          have h1 : qw * (v + 1) ≤ qw * X.w := Nat.mul_le_mul_left qw (List.mem_range.mp hv)
          rw [Lvl.hashed, hh]
          exact h1)]
    · rw [hruns]
      rfl
  refine ⟨hRes, fun rd hlow _ _ hLin hDem hto' ↦ ?_⟩
  rw [hto] at hto'
  have hrunsH : ∀ v < X.w, ReadsAt rd (winRunP cert (X.path j).leafIndex fps v)
      (winRunW (X.path j) v) := fun v hv ↦
    hto' (winRunE cert (X.path j).leafIndex v (fps.getD v 0), winRunW (X.path j) v)
      (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  have hleafN : NodeAt rd (ptr (P.leafE j)) ((X.path j).nodes.getD 0 default) :=
    (hL.leaf j le_rfl).reads hLin
  have hnode : ∀ v ≤ X.w, NodeAt rd
      (ptr (winNodeE cert (X.path j).leafIndex (P.leafE j) v (fps.getD (v - 1) 0)))
      ((X.path j).nodes.getD (qw * v) default) := fun v hv ↦
    winNode_held hok (n := X.w) (le_of_eq hh.symm) hleafN hrunsH hv
  have htop : NodeAt rd (ptr (winRunE cert (X.path j).leafIndex (X.w - 1) (fps.getD (X.w - 1) 0)) *
      gen ^ leanPcsTop) ((X.path j).nodes.getD (qw * X.w) default) := by
    have hw0 : ¬ X.w = 0 := by omega
    have h := hnode X.w le_rfl
    rw [winNode_ptr, ite_eq_right hw0] at h
    exact h
  have hld := ppReachLoads_in hw1 hc htie hq hL hprev hLin
    (r := fun v ↦ winRunE cert (X.path j).leafIndex v (fps.getD v 0)) hDem htop
  have hA := hat rd fps
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = val rd fps := ⟨_, rfl⟩
  rw [← hσ] at hA
  have hheld : LoadsHeld rd (ppReachLoads c X.w (X.path j).leafIndex
      (capIdx X.w (X.path j).leafIndex) (ptr (P.leafE j)) (ptr (A.recE j))
      (ptr (A.linksE + leanPcsRec * j)) (ptr A.capE) (ptr A.flagsE) (ptr (A.winsE j)) pwins px
      (winRunP cert (X.path j).leafIndex fps) ((X.path j).nodes.getD (qw * X.w) default)) :=
    fun y hy ↦ (hld y hy).1
  have hls : ∀ y ∈ (ppReachPre c X.w).filterMap Stmt.loadS, ∃ v, (σ y.1, y.2, v) ∈
      ppReachLoads c X.w (X.path j).leafIndex (capIdx X.w (X.path j).leafIndex) (ptr (P.leafE j))
        (ptr (A.recE j)) (ptr (A.linksE + leanPcsRec * j)) (ptr A.capE) (ptr A.flagsE)
        (ptr (A.winsE j)) pwins px (winRunP cert (X.path j).leafIndex fps)
        ((X.path j).nodes.getD (qw * X.w) default) := by
    rw [hσ, hval, ← ppReachPre_eq hc]
    exact ppReach_loadS (by decide) hlow hc hx hfirst hpx
  refine ⟨?_, ?_, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hσ, hrunsH⟩
  · -- the callees' words are held
    refine memL_lins_at _ h4 h5 h6 fun v hv ↦ ?_
    rw [winKid_lin, (hout v hv).2, List.append_nil]
    exact memL_cons.mpr ⟨hnode v hv.le, memL_nil⟩
  · -- each window reads the leaf's node or the run before
    refine regionsOk_at _ h4 h5 h6 fun v hv _ i hi ↦ ?_
    rw [winKid_lin, (hout v hv).2, List.append_nil] at hi
    by_cases h0 : v = 0
    · subst h0
      obtain ⟨_, hq', a, b⟩ := hi
      obtain rfl := List.mem_singleton.mp hq'
      exact Or.inl (Or.inl ((hL.leaf j le_rfl).region a b))
    · refine Or.inr (Or.inr ⟨v - 1, by omega, rfl, ?_⟩)
      rw [(hout (v - 1) (by omega)).1]
      exact winNode_region h0 hi
  · rw [hp, hσ, hval]
    exact ppReachVal_params _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact dispOk_of (by rw [ppReachPre_dispOf]; exact leanPcsWalkT_disp hA.walk _ _ _)
  · rw [hb, hσ, hval]
    exact ppReach_holds (by decide) hlow hc hx hfirst hpx (fun _ _ ↦ trivial) hheld
  · rw [st_allocSz hst]
    rfl
  · rw [st_allocSz hst]
    rfl
  · rw [st_addrS hst]
    exact fun q hq ↦ absurd hq List.not_mem_nil
  · exact fun i ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  · -- the calls
    rw [ppReachPre_calls, leanPcsWalkT_calls hA.walk]
    refine callsMatch_at _ _ h4 h5 h6 fun v hv ↦ ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [winKid_args, winNode_ptr]
      show [σ (pwUp ppLeaf (ppReachK c) v)] = _
      rw [hA.walk.up_eq ppLeaf hv, hA.leaf_eq]
    · exact (congrArg (fun x ↦ [x]) (hA.walk.run_eq hv)).trans
        (congrArg Prod.fst (hout v hv).1).symm
  · -- the loads
    intro y hy
    obtain ⟨v, hv⟩ := hls y hy
    obtain ⟨-, i, hi, hr⟩ := hld _ hv
    refine ⟨i, hi, ?_⟩
    rcases hr with h | h | ⟨a, b⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (outRegion_atR _ h4 h5 h6 (v := X.w - 1) (by omega) rfl
        ?_))))
      rw [(hout (X.w - 1) (by omega)).1]
      have hl : (winRunW (X.path j) (X.w - 1)).length = 133 := length_shakeRunW
      refine ⟨_, List.mem_singleton_self _, a, ?_⟩
      show i < winRunE cert (X.path j).leafIndex (X.w - 1) (fps.getD (X.w - 1) 0) +
        (winRunW (X.path j) (X.w - 1)).length
      rw [hl]
      exact b

end
end LeanVM.Guest.B1.LeanPcs
