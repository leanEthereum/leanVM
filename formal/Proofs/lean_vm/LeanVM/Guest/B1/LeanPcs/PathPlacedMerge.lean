/-
  LeanVM.Guest.B1.LeanPcs.PathPlacedMerge

  `lean_pcs_path`, placed, at a tie that parts below the cap.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathPlacedMergeParts
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Exact.Free

/-!
# `lean_pcs_path`, placed: a path that parts below the cap

At a tie `3 + d` the call hashes the whole windows below the level where the path parts from the
path before, then the part of the window that holds the level, and checks its node there against
its owner's sibling. Its placed lemma (`PathPlacedHyp`'s text at these ties) returns the runs of
its `shake_window` and `shake_part` calls and demands the record's cells that hold their
addresses.

* `mRunE`, `mergeMf`: where the call's runs lie, its callees' frames at `fps`, and the honest call
  there;
* `kidsT_range'`: the predicate of an entered callee's tree, call by call;
* **`ppMerge_placed`**: the tie.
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

/-- Where run `v` of a merged path lies, its callees' frames at `fps`: a whole window's below
window `n`, then the part's, on the arm `a`. -/
def mRunE (cert : FnId → V → ℕ) (q n a : ℕ) (fps : List ℕ) (v : ℕ) : ℕ :=
  if v < n then winRunE cert q v (fps.getD v 0) else partRunE cert a (fps.getD v 0)

/-- The honest call of path `j` at a tie `3 + d`, its callees' frames at `fps`. -/
def mergeMf (cert : FnId → V → ℕ) (X : Lvl) (A : Adr) (P : Pos) (j d : ℕ) (tabs : E) (a : ℕ)
    (fps : List ℕ) : MergeV :=
  mergeM X A P j (j - 1) d tabs (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps)

/-- The predicate of an entered callee's tree, call by call. -/
theorem kidsT_range' (C : ℕ → Call) (T : Tree → Prop) (t : ℕ → Tree) (n : ℕ) : ∀ s : ℕ,
    KidsT ((List.range' s n).map C) ((List.range' s n).map fun _ ↦ T)
      ((List.range' s n).map t) →
    ∀ v, s ≤ v → v < s + n → (C v).taken = true → T (t v) := by
  induction n with
  | zero =>
    intro s _ v h1 h2
    omega
  | succ n ih =>
    intro s h v h1 h2 ht
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons] at h
    obtain ⟨h0, hs⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
    · exact h0 ht
    · exact ih (s + 1) hs v h1' (by omega) ht

/-- A path that parts below the cap pops its owner, then its siblings. -/
theorem pathPops_level {p : Walked} {d : ℕ} (h : p.tie = .level d) :
    pathPops p = ("lean_pcs_owners", [gen ^ p.owner]) :: shakePops p.siblings := by
  rw [pathPops, h]
  rfl

variable {X : Lvl} {A : Adr} {P : Pos} {L : Main.Layout}

/-- **`lean_pcs_path` placed, at a tie that parts below the cap**: path `j` of a walk that passes the
guest's checks, parting `d` levels below the cap's leaves. On a layout that holds what the path
reads, the call returns `0` and its windows' and its part's runs, demands the record's cells that
hold their addresses, pops its owner and its siblings and is exact, within its frame and its
callees' frames. -/
theorem ppMerge_placed (hR : B1.VerifySub.DeployedRuns cert) (hsame : SameDigestPlacedHyp cert)
    (hw1 : 1 ≤ X.w) (hw4 : X.w ≤ 4)
    {capf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flag (qw * X.w) (qw * X.w + X.cd) X.ws) {j : ℕ}
    (hj : j < X.ws.length) (hj16 : j ≤ 2 ^ 16) {d : ℕ} (htie : (X.path j).tie = .level d)
    (hL : PathIn L X A P j) :
    CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (leanPcsPathName (3 + d) X.w)
      (fun _ ↦ L) (pathArgs A P j) (PathOut X A j) (PopsExact (pathPops (X.path j)))
      (LeanVM.Guest.Deployed.fs (leanPcsPathName (3 + d) X.w) +
        mergeWords (X.path j).leafIndex (ppI X.w d) (X.runs j)
          (partArmOf (ppB d) (pathWindow (X.path j).leafIndex (ppI X.w d)))) := by
  obtain ⟨hd, hj1, hpartsP, hoj, hhashO, -, -⟩ := mergeTie hwalk hj htie
  have hjp : j = j - 1 + 1 := by omega
  obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
  have hbq6 : ppB d < 6 := hbq
  have hc : 3 + d < 3 + 6 * X.w := by
    rw [qw_eq] at hd
    omega
  obtain ⟨fn, hf, hp, hb⟩ := leanPcsPath_shape hw1 hw4 hc
  have hl := leanPcsPath_notLoop hw1 hw4 hc
  have hok := hwalk j (X.path j) (X.path_get hj)
  have hst := mergePre_st d X.w
  have hbody : fn.body = mergePre d X.w ⧺ [.ret [.n (ppRet (3 + d) X.w)]] := by
    rw [hb, leanPcsPathT_eq, mergePre_eq]
  have hh : X.hashed j = qw * ppI X.w d + ppB d := by
    rw [Lvl.hashed, htie]
    exact hlev.symm
  have hh' : (X.path j).tie.hashed (qw * X.w) = qw * ppI X.w d + ppB d := hh
  have hsl : (X.path j).siblings.length = qw * ppI X.w d + ppB d := hok.siblings.trans hh'
  have hruns : X.runs j = if ppB d = 0 then ppI X.w d else ppI X.w d + 1 := by
    rw [Lvl.runs, hh]
    exact runsOfHashed_merge hbq
  have hnle : ppI X.w d ≤ X.runs j := by
    rw [hruns]
    split_ifs <;> omega
  have hb0_of : ppI X.w d < X.runs j → ppB d ≠ 0 := fun h h0 ↦ by
    rw [hruns, ite_eq_left h0] at h
    exact lt_irrefl _ h
  have hcase : ∀ v < X.runs j + 1,
      v < ppI X.w d ∨ (v = ppI X.w d ∧ ppI X.w d < X.runs j) ∨ v = X.runs j := fun v hv ↦ by
    rw [hruns] at hv ⊢
    split_ifs at hv ⊢ <;> omega
  have hbit : pathWindow (X.path j).leafIndex (ppI X.w d) / 2 ^ ppB d % 2 = 1 :=
    (partsAt_window hbq (show PartsAt (qw * ppI X.w d + ppB d) (X.path (j - 1)).leafIndex
      (X.path j).leafIndex by rw [hlev]; exact hpartsP)).1
  have hrest : qw * X.w - X.hashed (X.path j).owner ≤ d := by omega
  have hwinl : ∀ v < ppI X.w d, qw * v + qw ≤ (X.path j).siblings.length := fun v hv ↦ by
    have h1 : qw * (v + 1) ≤ qw * ppI X.w d := Nat.mul_le_mul_left qw hv
    rw [Nat.mul_succ] at h1
    omega
  have hlenP : ((X.path j).siblings.drop (qw * ppI X.w d)).length = ppB d := by
    rw [List.length_drop, hsl]
    omega
  obtain ⟨tabs, htabs⟩ : ∃ tabs : E, tabs = ptr A.sqE * gen ^ winTabAt := ⟨_, rfl⟩
  -- the part's arm
  obtain ⟨a, ha⟩ : ∃ a, a = partArmOf (ppB d) (pathWindow (X.path j).leafIndex (ppI X.w d)) :=
    ⟨_, rfl⟩
  rw [← ha]
  have hpa : ppB d ≠ 0 → a < 62 ∧ partLevels a = ppB d ∧
      partBits a = pathWindow (X.path j).leafIndex (ppI X.w d) % 2 ^ ppB d := fun hb0 ↦ by
    rw [ha]
    exact partArmOf_part hb0 hbq6 hbit
  have ha64 : a < 2 ^ 64 - 1 := by
    have h1 := Nat.mod_lt (pathWindow (X.path j).leafIndex (ppI X.w d))
      (Nat.two_pow_pos (ppB d + 1))
    have h2 : 2 ^ (ppB d + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ha, partArmOf]
    omega
  have hRW : ∀ v < ppI X.w d, X.runW j v = winRunW (X.path j) v := fun v hv ↦
    runW_win X (by
      have h1 : qw * (v + 1) ≤ qw * ppI X.w d := Nat.mul_le_mul_left qw hv
      omega)
  have hRP : ppB d ≠ 0 → X.runW j (ppI X.w d) = partRunW (X.path j) (ppI X.w d) a := fun hb0 ↦ by
    obtain ⟨-, hlv, hbits⟩ := hpa hb0
    rw [runW_part X hh hbq, partRunW, hlv, hbits]
  -- the calls
  obtain ⟨kid, hkidE⟩ : ∃ kid : ℕ → KidO, kid = mergeKid cert (X.path j) (P.leafE j) (ppI X.w d)
      (X.runs j) a ((X.path j).nodes.getD (qw * ppI X.w d + ppB d) default) := ⟨_, rfl⟩
  have htk : ∀ v, (kid v).taken = true := fun v ↦ by
    rw [hkidE]
    exact mergeKid_taken _ _ _ _ _ _ v
  have hk1 : ∀ v < ppI X.w d, kid v = winKid cert (X.path j) (P.leafE j) v := fun v h ↦ by
    rw [hkidE]
    exact ite_eq_left h
  have hk2 : ppI X.w d < X.runs j →
      kid (ppI X.w d) = partKid cert (X.path j) (P.leafE j) (ppI X.w d) a := fun h ↦ by
    rw [hkidE]
    exact (ite_eq_right (lt_irrefl _)).trans (ite_eq_left h)
  have hk3 : kid (X.runs j) =
      sameKid ((X.path j).nodes.getD (qw * ppI X.w d + ppB d) default) := by
    rw [hkidE]
    exact (ite_eq_right (not_lt.mpr hnle)).trans (ite_eq_right (lt_irrefl _))
  obtain ⟨C, hCE⟩ : ∃ C : ℕ → Call,
      C = mergeCall d X.w (X.path j).leafIndex a (X.runs j) := ⟨_, rfl⟩
  have hc1 : ∀ v < ppI X.w d, C v = winCall ppLeaf (ppMergeK d) (X.path j).leafIndex v :=
    fun v h ↦ by
      rw [hCE]
      exact ite_eq_left h
  have hc2 : ppI X.w d < X.runs j → C (ppI X.w d) = partCall d X.w a := fun h ↦ by
    rw [hCE]
    exact (ite_eq_right (lt_irrefl _)).trans (ite_eq_left h)
  have hc3 : C (X.runs j) = sameCall d X.w := by
    rw [hCE]
    exact (ite_eq_right (not_lt.mpr hnle)).trans (ite_eq_right (lt_irrefl _))
  have hm1 : ∀ (fps : List ℕ), ∀ v < ppI X.w d,
      mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v =
        winRunE cert (X.path j).leafIndex v (fps.getD v 0) := fun _ v h ↦ ite_eq_left h
  have hm2 : ∀ fps : List ℕ, mRunE cert (X.path j).leafIndex (ppI X.w d) a fps (ppI X.w d) =
      partRunE cert a (fps.getD (ppI X.w d) 0) := fun _ ↦ ite_eq_right (lt_irrefl _)
  -- the honest values, read off the frame
  have hfacts : ∀ (rd : Reader) (fps : List ℕ) (σ : Val),
      PpMergeAt rd σ (mergeMf cert X A P j d tabs a fps) →
      PwHonest rd σ (ppMergeK d) (ppI X.w d) (X.path j).leafIndex
        (fun v ↦ ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v)) ∧
      σ (.n (ppOwner d)) = gen ^ (X.path j).owner ∧ σ ppLeaf = ptr (P.leafE j) ∧
      (ppB d ≠ 0 → σ (.n (ppRunV (ppI X.w d) (ppB d) (ppMergeX d X.w))) =
        ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps (ppI X.w d))) ∧
      [σ (.n (ppMergeY d X.w + 1)), σ (.n (ppMergeY d X.w + 2)), σ (.n (ppMergeY d X.w + 3)),
        σ (.n (ppMergeY d X.w + 4)), σ (.n (ppMergeY d X.w + 5)), σ (.n (ppMergeY d X.w + 6))] =
        digestOdd ((X.path j).nodes.getD (qw * ppI X.w d + ppB d) default) ++
          digestEven ((X.path j).nodes.getD (qw * ppI X.w d + ppB d) default) ∧
      (ppB d ≠ 0 → σ (ppPartArg d X.w) = ptr (winNodeE cert (X.path j).leafIndex (P.leafE j)
        (ppI X.w d) (fps.getD (ppI X.w d - 1) 0))) ∧
      (∀ s ∈ mergePre d X.w, DispOk σ s) ∧
      flatCalls (mergePre d X.w) σ = (List.range' 0 (X.runs j + 1)).map C := by
    intro rd fps σ hA
    have hleafE : σ ppLeaf = ptr (P.leafE j) := hA.leaf_eq
    refine ⟨hA.walk, hA.owner_eq, hleafE, fun hb0 ↦ hA.prun_eq hb0, hA.same_eq, fun hb0 ↦ ?_,
      mergePre_disp hA fun hb0 ↦ ?_, ?_⟩
    · unfold ppPartArg
      rw [winNode_ptr]
      by_cases hi0 : ppI X.w d = 0
      · rw [ite_eq_left hi0, ite_eq_left hi0, hleafE]
      · rw [ite_eq_right hi0, ite_eq_right hi0]
        have h1 : σ (.n (ppPartV (ppB d) (ppMergeX d X.w) + 6)) =
            (mergeMf cert X A P j d tabs a fps).top := by
          have hO := ppOwner_eq d
          have hK := ppMergeK_eq d
          have hX := ppMergeX_eq d X.w
          have hP := ppPartV_add (ppB d) (ppMergeX d X.w)
          exact (hA.vals (ppPartV (ppB d) (ppMergeX d X.w) + 6) (by omega)).trans
            (MergeV.val_partTail (mergeMf cert X A P j d tabs a fps) rd hb0 (k := 6) (by omega)
              (by
                show 6 ≤ 5 + if ppI X.w d = 0 then 0 else 2
                rw [ite_eq_right hi0]
                exact Nat.le_succ 6))
        rw [h1]
        show (if ppI X.w d = 0 then ptr (P.leafE j)
          else ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps (ppI X.w d - 1)) *
            gen ^ leanPcsTop) = _
        rw [ite_eq_right hi0, hm1 fps (ppI X.w d - 1) (by omega)]
        rfl
    · have h1 := (hpa hb0).1
      rw [ha] at h1
      exact h1
    · rw [hCE]
      exact mergePre_calls hA ha ha64 hruns
  have hstep := completeAt_flatDemO (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    hf hl 16 (fun _ ↦ L) (pathArgs A P j) (pre := mergePre d X.w)
    (vs := [.n (ppRet (3 + d) X.w)]) hbody (st_flat hst) (st_noLoadIte hst) []
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun _ _ ↦ List.Pairwise.nil)
    (fun _ ↦ (List.range (X.runs j + 1)).map kid)
    ((List.range (X.runs j + 1)).map (mergeB (X.path j).leafIndex (ppI X.w d) (X.runs j) a))
    (mergeWords (X.path j).leafIndex (ppI X.w d) (X.runs j) a) MergeT
    (fun _ ↦ kidsDemO_map _ _ _ fun v _ _ ps os ds ↦ by
      rw [hkidE]
      exact mergeKid_dem hR hsame (X.path j) (P.leafE j) _
        (fun u hu ↦ length_windowSibs (hwinl u hu))
        (fun hn ↦ ⟨(hpa (hb0_of hn)).1, by rw [(hpa (hb0_of hn)).2.1]; exact hlenP⟩) v ps os ds)
    (fun _ ↦ le_of_eq (kidsOBound_map _ _ _ fun v _ ↦ htk v))
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ List.Forall₂.nil) (fun _ _ _ _ ↦ [0])
    (fun _ fps _ _ ↦ [(A.recE j, (List.range (X.runs j)).map fun v ↦
      ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v))])
    (PathOut X A j)
    (fun _ fps rd σ ↦ σ = ppMergeVal rd (mergeMf cert X A P j d tabs a fps) ∧
      ∀ v < X.runs j, ReadsAt rd (ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v))
        (X.runW j v)) ?_
  · -- the node
    refine CompleteAtDem.monoN hstep (by simp)
      fun rd t rets _ hv ⟨_, fps, σ, ks, ht, ⟨hσ, hR⟩, hK⟩ ↦ ?_
    subst ht
    have hA : PpMergeAt rd σ (mergeMf cert X A P j d tabs a fps) := by
      rw [hσ]
      exact ppMergeVal_at rd _
    obtain ⟨hW, hown, -, hprunE, -, -, hdisp, hcalls⟩ := hfacts rd fps σ hA
    have hwk : walk σ fn.body =
        .ret ((mergePre d X.w).flatMap (flEvs σ)) [.n (ppRet (3 + d) X.w)] := by
      rw [hbody]
      exact walk_flat σ _ _ (st_flat hst) hdisp
    have hfc := (flat_parts σ _ (st_flat hst)).2.2.2.1
    have hc' : calls ((mergePre d X.w).flatMap (flEvs σ)) =
        (List.range' 0 (X.runs j + 1)).map C := by
      rw [hfc]
      exact hcalls
    have hv' := hv
    obtain ⟨fn', hf', -, es, vs, hwv, -, hes, hkv⟩ := hv'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hwk, Out.ret.injEq] at hwv
    obtain ⟨rfl, rfl⟩ := hwv
    rw [hc'] at hkv
    have hkl : ks.length = X.runs j + 1 := by
      rw [kidsValid_length hkv]
      simp
    have hks := trees_range ks σ
    rw [hkl] at hks
    have hK' : KidsT ((List.range' 0 (X.runs j + 1)).map C)
        ((List.range' 0 (X.runs j + 1)).map fun _ ↦ MergeT rd)
        ((List.range' 0 (X.runs j + 1)).map fun v ↦ ks.getD v (.phantom 0 σ)) := by
      have e : ((List.range (X.runs j + 1)).map kid).map (fun _ ↦ MergeT rd) =
          (List.range' 0 (X.runs j + 1)).map fun _ ↦ MergeT rd := by
        simp only [List.map_map, Function.comp_def, List.range_eq_range']
      rw [← hks, ← e, ← hcalls]
      exact hK
    rw [hks] at hkv
    have hkid := kidsValid_range' _ _ (X.runs j + 1) 0 hkv
    have hkT := kidsT_range' _ _ _ (X.runs j + 1) 0 hK'
    -- each callee's pops
    have hpw : ∀ v < ppI X.w d, (Tree.popsKids coreProgram rd ks).getD v [] =
        shakePops (((X.path j).siblings.drop (qw * v)).take qw) := fun v hv ↦ by
      obtain ⟨hn, hvv⟩ := hkid v (Nat.zero_le _) (by omega)
      rw [hc1 v hv] at hn hvv
      have hvv' : (ks.getD v (.phantom 0 σ)).Valid coreProgram rd
          [σ (pwUp ppLeaf (ppMergeK d) v)] [σ (.n (pwRun (ppMergeK d) v))] := hvv rfl
      rw [hW.run_eq hv] at hvv'
      have h1 := hR v (by omega)
      rw [hRW v hv] at h1
      rw [getD_popsKids (.phantom 0 σ) ks v (by omega)]
      exact shake_window_pops_of_valid (pathWindow_lt _ v) hn hvv'
        (length_windowSibs (hwinl v hv)) h1
    have hpp : ppB d ≠ 0 → (Tree.popsKids coreProgram rd ks).getD (ppI X.w d) [] =
        shakePops ((X.path j).siblings.drop (qw * ppI X.w d)) := fun hb0 ↦ by
      have hn2 : ppI X.w d < X.runs j := by
        rw [hruns, ite_eq_right hb0]
        exact Nat.lt_succ_self _
      obtain ⟨hn, hvv⟩ := hkid (ppI X.w d) (Nat.zero_le _) (by omega)
      rw [hc2 hn2] at hn hvv
      have hvv' : (ks.getD (ppI X.w d) (.phantom 0 σ)).Valid coreProgram rd
          [σ (ppPartArg d X.w)] [σ (.n (ppRunV (ppI X.w d) (ppB d) (ppMergeX d X.w)))] := hvv rfl
      rw [hprunE hb0] at hvv'
      have h1 := hR (ppI X.w d) hn2
      rw [hRP hb0] at h1
      obtain ⟨ha62, hlv, -⟩ := hpa hb0
      rw [getD_popsKids (.phantom 0 σ) ks _ (by omega)]
      exact shake_part_pops_of_valid ha62 hn hvv' (by rw [hlv]; exact hlenP) h1
    have hps : (Tree.popsKids coreProgram rd ks).getD (X.runs j) [] = [] := by
      obtain ⟨hn, -⟩ := hkid (X.runs j) (Nat.zero_le _) (by omega)
      rw [hc3] at hn
      rw [getD_popsKids (.phantom 0 σ) ks _ (by omega)]
      exact (hkT (X.runs j) (Nat.zero_le _) (by omega) (by rw [hc3]; rfl)).2 hn
    have hsk : List.replicate (ppI X.w d) (none : Option (String × Dest)) ++
        ((if ppB d = 0 then [] else [none]) ++ [none]) =
        List.replicate (X.runs j + 1) none := by
      rw [hruns]
      by_cases hb0 : ppB d = 0
      · rw [ite_eq_left hb0, ite_eq_left hb0, List.nil_append, List.replicate_succ']
      · rw [ite_eq_right hb0, ite_eq_right hb0, List.replicate_succ', List.replicate_succ',
          List.append_assoc]
    have e1 : (Dest.stack [V.n (ppOwner d)]).words rd σ = [gen ^ (X.path j).owner] :=
      congrArg (fun x ↦ [x]) hown
    have hpopsN : (Memory.Tree.node (leanPcsPathName (3 + d) X.w) σ [] ks).pops coreProgram rd =
        ("lean_pcs_owners", [gen ^ (X.path j).owner]) :: shakePops (X.path j).siblings := by
      rw [Tree.pops_node hf hwk, splice_flatND _ (st_flatND hst), mergePre_popSD, hsk, spliceS,
        spliceS_nones, e1,
        flatten_merge_pops (PKf := fun i ↦ (Tree.popsKids coreProgram rd ks).getD i []) hsl hruns
          hpw hpp hps]
    refine ⟨SameStreams.of_eq (by rw [hpopsN, pathPops_level htie]), ?_⟩
    refine every_node_of_exact
      (Ts := ((List.range (X.runs j + 1)).map kid).map fun _ ↦ MergeT rd) hf hwk
      (exact_of_pinned (by rw [hbody]; exact st_pinned hst _) hwk hes rd) hv
      (by rw [hc']; simp) (fun T hT t hTt ↦ ?_) (by rw [hfc]; exact hK)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hT
    exact hTt.1
  -- the valuation
  intro fp fps outs dems hfps houts hdems _ hok' _
  have h4 : fps.length = X.runs j + 1 := by simpa using hfps
  have h5 : outs.length = X.runs j + 1 := by simpa using houts
  have h6 : dems.length = X.runs j + 1 := by simpa using hdems
  have hout : ∀ v < X.runs j, outs.getD v ([], []) =
      ([ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v)],
        [(mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v)]) ∧
      dems.getD v [] = [] := fun v hv ↦ by
    have ho := outsOk_atR kid h4 h5 h6 hok' (v := v) (by omega) (htk v)
    rcases hcase v (by omega) with h1 | ⟨rfl, h2⟩ | rfl
    · rw [hk1 v h1] at ho
      obtain ⟨a1, b1, c1⟩ := winKid_out ho
      rw [hm1 fps v h1, hRW v h1]
      exact ⟨Prod.ext a1 b1, c1⟩
    · rw [hk2 h2] at ho
      obtain ⟨a1, b1, c1⟩ := partKid_out ho
      rw [hm2 fps, hRP (hb0_of h2)]
      exact ⟨Prod.ext a1 b1, c1⟩
    · exact absurd hv (lt_irrefl _)
  have hlast : outs.getD (X.runs j) ([], []) = ([], []) ∧ dems.getD (X.runs j) [] = [] := by
    have ho := outsOk_atR kid h4 h5 h6 hok' (v := X.runs j) (by omega) (htk _)
    rw [hk3] at ho
    exact ⟨Prod.ext ho.1.1 ho.1.2, ho.2⟩
  have hto : takenOuts (atAllO [] [] [] ((List.range (X.runs j + 1)).map kid) fps outs dems) outs =
      (List.range (X.runs j)).map fun v ↦
        (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v) := by
    have e1 : ((List.range (X.runs j)).flatMap fun v ↦
        if (kid v).taken then (outs.getD v ([], [])).2 else []) =
        (List.range (X.runs j)).map fun v ↦
          (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v) := by
      rw [← flatMap_single]
      exact flatMap_congr_mem fun v hv ↦
        (ite_eq_left (htk v)).trans (congrArg Prod.snd (hout v (List.mem_range.mp hv)).1)
    have e2 : (if (kid (X.runs j)).taken then (outs.getD (X.runs j) ([], [])).2 else []) = [] :=
      (ite_eq_left (htk _)).trans (congrArg Prod.snd hlast.1)
    rw [takenOuts_at _ h4 h5 h6, List.range_succ, List.flatMap_append, e1]
    simp only [List.flatMap_cons, List.flatMap_nil, e2, List.append_nil]
  have hRes : PathOut X A j fp [0]
      (takenOuts (atAllO [] [] [] ((List.range (X.runs j + 1)).map kid) fps outs dems) outs)
      [(A.recE j, (List.range (X.runs j)).map fun v ↦
        ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v))] :=
    ⟨rfl, mRunE cert (X.path j).leafIndex (ppI X.w d) a fps, hto, rfl⟩
  refine ⟨hRes, fun rd hlow _ _ hLin hDem hto' ↦ ?_⟩
  rw [hto] at hto'
  have hR : ∀ v < X.runs j, ReadsAt rd (ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v))
      (X.runW j v) := fun v hv ↦
    hto' (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v)
      (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
  have hrunsH : ∀ v < ppI X.w d, ReadsAt rd (winRunP cert (X.path j).leafIndex fps v)
      (winRunW (X.path j) v) := fun v hv ↦ by
    have h1 := hR v (by omega)
    rw [hm1 fps v hv, hRW v hv] at h1
    exact h1
  have hleafN : NodeAt rd (ptr (P.leafE j)) ((X.path j).nodes.getD 0 default) :=
    (hL.leaf j le_rfl).reads hLin
  have hnode : ∀ v ≤ ppI X.w d, NodeAt rd
      (ptr (winNodeE cert (X.path j).leafIndex (P.leafE j) v (fps.getD (v - 1) 0)))
      ((X.path j).nodes.getD (qw * v) default) := fun v hv ↦
    winNode_held hok (n := ppI X.w d) (by omega) hleafN hrunsH hv
  -- where a callee's node lies
  have hnodeReg : ∀ v ≤ ppI X.w d, ∀ i,
      RegionL [(winNodeE cert (X.path j).leafIndex (P.leafE j) v (fps.getD (v - 1) 0),
        digestOdd ((X.path j).nodes.getD (qw * v) default))] i →
      RegionL L i ∨ ∃ u < v, RegionL (outs.getD u ([], [])).2 i := fun v hv i hi ↦ by
    by_cases h0 : v = 0
    · subst h0
      obtain ⟨_, hq', a1, b1⟩ := hi
      obtain rfl := List.mem_singleton.mp hq'
      exact Or.inl ((hL.leaf j le_rfl).region a1 b1)
    · refine Or.inr ⟨v - 1, by omega, ?_⟩
      have h1 := winNode_region h0 hi
      rw [(hout (v - 1) (by omega)).1, hm1 fps (v - 1) (by omega), hRW (v - 1) (by omega)]
      exact h1
  -- the loads
  have hheld := mergeLoads_held hwalk hjp hj htie hL htabs hLin hDem hR
  have hreg := loads_in_region
    (Lall := L ++ ([(A.recE j, (List.range (X.runs j)).map fun v ↦
      ptr (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v))] ++
      (List.range (X.runs j)).map fun v ↦
        (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v)))
    (fun rd' hm' ↦ mergeLoads_held hwalk hjp hj htie hL htabs (Main.memL_append.mp hm').1
      (Main.memL_append.mp (Main.memL_append.mp hm').2).1 fun v hv ↦
        (Main.memL_append.mp (Main.memL_append.mp hm').2).2
          (mRunE cert (X.path j).leafIndex (ppI X.w d) a fps v, X.runW j v)
          (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))
    (Main.memL_append.mpr ⟨hLin, Main.memL_append.mpr ⟨hDem, hto'⟩⟩)
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = ppMergeVal rd (mergeMf cert X A P j d tabs a fps) := ⟨_, rfl⟩
  have hA : PpMergeAt rd σ (mergeMf cert X A P j d tabs a fps) := by
    rw [hσ]
    exact ppMergeVal_at rd _
  obtain ⟨hW, -, hleafE, hprunE, hsameE, hargE, hdisp, hcalls⟩ := hfacts rd fps σ hA
  have hls : ∀ y ∈ (mergePre d X.w).filterMap Stmt.loadS, ∃ v, (σ y.1, y.2, v) ∈
      ppMergeLoads (mergeMf cert X A P j d tabs a fps) := by
    rw [← mergePre_eq]
    exact (ppMerge_pre_in (C := fun _ _ _ ↦ True) (by decide) hlow hA hd hw4 hoj hj16 hrest hbit
      (fun _ _ ↦ trivial) (fun _ ↦ trivial) trivial).loadS
  refine ⟨?_, ?_, σ, ?_, hdisp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hσ, hR⟩
  · -- the callees' words are held
    refine memL_lins_at _ h4 h5 h6 fun v hv ↦ ?_
    rcases hcase v hv with h1 | ⟨rfl, h2⟩ | rfl
    · rw [hk1 v h1, winKid_lin, (hout v (by omega)).2, List.append_nil]
      exact memL_cons.mpr ⟨hnode v h1.le, memL_nil⟩
    · rw [hk2 h2, partKid_lin, (hout _ h2).2, List.append_nil]
      exact memL_cons.mpr ⟨hnode _ le_rfl, memL_nil⟩
    · rw [hk3, hlast.2]
      exact memL_nil
  · -- each callee reads the leaf's node or the run before
    refine regionsOk_at _ h4 h5 h6 fun v hv _ i hi ↦ ?_
    rcases hcase v hv with h1 | ⟨rfl, h2⟩ | rfl
    · rw [hk1 v h1, winKid_lin, (hout v (by omega)).2, List.append_nil] at hi
      rcases hnodeReg v h1.le i hi with h | ⟨u, hu, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr ⟨u, hu, htk u, h⟩)
    · rw [hk2 h2, partKid_lin, (hout _ h2).2, List.append_nil] at hi
      rcases hnodeReg _ le_rfl i hi with h | ⟨u, hu, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr ⟨u, hu, htk u, h⟩)
    · rw [hk3, hlast.2] at hi
      exact absurd hi regionL_nil
  · rw [hp, hσ, pathArgs, ← htabs]
    exact ppMergeVal_params rd _
  · rw [hb]
    exact ppMerge_holds (by decide) hlow hA hd hw4 hoj hj16 hrest hbit (fun _ _ ↦ trivial)
      (fun _ ↦ trivial) trivial hheld
  · rw [st_allocSz hst]
    rfl
  · rw [st_allocSz hst]
    rfl
  · rw [st_addrS hst]
    exact fun q hq ↦ absurd hq List.not_mem_nil
  · exact fun i ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  · -- the calls
    rw [hcalls]
    refine callsMatch_at _ _ h4 h5 h6 fun v hv ↦ ?_
    rcases hcase v hv with h1 | ⟨rfl, h2⟩ | rfl
    · rw [hk1 v h1, hc1 v h1]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [winKid_args, winNode_ptr]
        show [σ (pwUp ppLeaf (ppMergeK d) v)] = _
        rw [hW.up_eq ppLeaf h1, hleafE]
        by_cases h0 : v = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0]
          exact congrArg (fun x ↦ [ptr x * gen ^ leanPcsTop]) (hm1 fps (v - 1) (by omega))
      · exact (congrArg (fun x ↦ [x]) (hW.run_eq h1)).trans
          (congrArg Prod.fst (hout v (by omega)).1).symm
    · rw [hk2 h2, hc2 h2]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [partKid_args]
        exact congrArg (fun x ↦ [x]) (hargE (hb0_of h2))
      · exact (congrArg (fun x ↦ [x]) (hprunE (hb0_of h2))).trans
          (congrArg Prod.fst (hout _ h2).1).symm
    · rw [hk3, hc3]
      exact ⟨rfl, rfl, fun _ ↦ ⟨hsameE, (congrArg Prod.fst hlast.1).symm⟩⟩
  · -- the loads
    intro y hy
    obtain ⟨v, hv⟩ := hls y hy
    obtain ⟨i, hi, hr⟩ := hreg _ hv
    refine ⟨i, hi, ?_⟩
    rcases regionL_append.mp hr with h | h
    · exact Or.inl h
    · rcases regionL_append.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (regionL_takenOuts (by rw [hto]; exact h)))))

end
end LeanVM.Guest.B1.LeanPcs
