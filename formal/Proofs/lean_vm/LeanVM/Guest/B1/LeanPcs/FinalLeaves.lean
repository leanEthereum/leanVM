/-
  LeanVM.Guest.B1.LeanPcs.FinalLeaves

  Two callees of `lean_pcs_final`, placed, each a leaf of the final level's shape.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FinalStatic
public import LeanVM.Guest.B1.LeanPcs.GluedLeaves
public import LeanVM.Guest.B1.LeanPcs.RoundsPlaced
public import LeanVM.Guest.Budget.LeanPcsShape
public import LeanVM.Guest.Count.StaticV
public import LeanVM.Guest.Count.Fast
public import LeanVM.Guest.B1.Place.FfAt
public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.B1.Place.ArmPtrs
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Common.NoWitMute
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.CHonFields5
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# Two callees of `lean_pcs_final`, placed

At the final level of `2^n` words, `Y = residualVars n`, on the accepted level `H`
(`FinalHonest`), each of these callees of `lean_pcs_final` is complete, placed, at its leaf of
`finalShp`, popping nothing and exact at every node:

* `opening_message_placed`: `opening_message__L{2^Y}_L1` reads the final polynomial and the query
  nonce at the cursor, copies the polynomial and returns a pointer to the run of the state the
  positions are drawn from;
* `lean_pcs_final_folds_placed`: `lean_pcs_final_folds__L{Y}` writes the polynomial's scaled copy in its own
  buffer and checks each query's fold against it, a node of the `final_folds` it calls.

The message's frame, and the checks' frame, buffer and `final_folds`' frames, are compared with
their leaves' bounds by the kernel (`messageOk_all`, `finalFoldsOk_all`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_limb)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The arms -/

/-- The message's arm of `Y` variables is `opening_message__L{2^Y}_L1`, a deployed message. -/
theorem messageArm_eq {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    messageArms.getD (Y - 1) 0 = omName (2 ^ Y, 1) ∧ (2 ^ Y, 1) ∈ omDeployed := by
  interval_cases Y <;> exact ⟨rfl, by decide⟩

/-- The `final_folds` that the checks' arm of `Y` variables calls. -/
def finalFoldsOf (Y : ℕ) : FnId := (finalFoldsTable.map (·.2.2)).getD (Y - 1) 0

/-- A `final_folds`' loop, by its name in `ffTable`. -/
def ffLoopOf (ff : FnId) : FnId := ((ffTable.find? fun t ↦ t.1 == ff).map (·.2.2)).getD 0

/-- The checks' arm of `Y` variables, its `final_folds` and that one's loop. -/
theorem finalFoldsArm_mem {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    (Y, (finalFoldsTable.map (·.2.1)).getD (Y - 1) 0, finalFoldsOf Y) ∈ finalFoldsTable ∧
      (finalFoldsOf Y, Y, ffLoopOf (finalFoldsOf Y)) ∈ ffTable := by
  interval_cases Y <;> decide +kernel

/-! ## No witness entry, exact at every node -/

theorem message_noWit : ∀ g ∈ messageArms, NoWitG g := by
  have h : (messageArms.all fun g ↦ noWitCallee (idx% «lean_pcs_final») g) = true := by
    decide +kernel
  exact fun g hg ↦ noWitG_of_callee (List.all_eq_true.mp h g hg)

theorem message_exactOk : ∀ g ∈ messageArms, ExactOk g := by
  have h : (messageArms.all fun g ↦ exactCallee (idx% «lean_pcs_final») g) = true := by
    decide +kernel
  exact fun g hg ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h g hg))

theorem finalFolds_noWit : ∀ e ∈ finalFoldsTable, NoWitG e.2.1 := by
  have h : (finalFoldsTable.all fun e ↦ noWitCallee (idx% «lean_pcs_final») e.2.1) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

theorem finalFolds_exactOk : ∀ e ∈ finalFoldsTable, ExactOk e.2.1 := by
  have h : (finalFoldsTable.all fun e ↦ exactCallee (idx% «lean_pcs_final») e.2.1) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

/-! ## The words -/

/-- **The message at the selector `y` is counted**: its frame is within its leaf's bound. -/
def messageOkG (cert : FnId → Cert) (fs : FnId → ℕ) (y : ℕ) : Bool :=
  match (armShp leanPcsMessageArms y []).eval true cert fs with
  | some v => Nat.ble (fs (leanPcsMessageArms.getD y 0)) v
  | none => false

/-- Every selector's message is counted, at the certificates and the frame sizes by index. -/
theorem messageOk_all : (List.range 5).all (messageOkG wcertFast fsFast) = true := by
  decide +kernel

theorem messageOk {y : ℕ} (hy : y < 5) : messageOkG wcertOf Deployed.fs y = true := by
  have h := List.all_eq_true.mp messageOk_all y (List.mem_range.mpr hy)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-- **The checks of the final level of `2^n` words are counted**: its queries are among its
squeezes' positions and below `2^20`, and the checks' frame, the copy's buffer and its
`final_folds`' frames are within its leaf's bound. -/
def finalFoldsOkG (cert : FnId → Cert) (fs : FnId → ℕ) (n : ℕ) : Bool :=
  decide (levelQueries n (levelCount n - 1) ≤
      levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1))) &&
    decide (levelQueries n (levelCount n - 1) < 2 ^ 20) &&
    match (armShp leanPcsFinalFoldsArms (residualVars n - 1)
      [(2, levelQueries n (levelCount n - 1))]).eval true cert fs with
    | some v => Nat.ble (fs (leanPcsFinalFoldsArms.getD (residualVars n - 1) 0) +
        2 ^ residualVars n +
        ffN fs (finalFoldsOf (residualVars n)) (ffLoopOf (finalFoldsOf (residualVars n)))
          (levelQueries n (levelCount n - 1))) v
    | none => false

/-- Every size's checks are counted, at the certificates and the frame sizes by index. -/
theorem finalFoldsOk_all : sizes.all (finalFoldsOkG wcertFast fsFast) = true := by decide +kernel

theorem finalFoldsOk {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    finalFoldsOkG wcertOf Deployed.fs n = true := by
  have h := List.all_eq_true.mp finalFoldsOk_all n (mem_sizes h16 h32)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-! ## The final polynomial's message -/

/-- **A callee returning its one run at its frame pointer, on fixed words, returns a run.** -/
theorem completeAtDTBR_of_runOutAt {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {R : ℕ} {S : KeccakState} {pre post : List E}
    {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f (fun _ ↦ Lin) args (RunOutAt cert f R S pre post) T B) :
    CompleteAtDTBR fs cert κ f Lin args (RunOut S pre post) T B := fun fp ↦ by
  obtain ⟨m, Lown, rets, Lout, Ldem, hm, ⟨hr, hLo, rfl⟩, hw, hd, hrel⟩ := h fp
  refine ⟨m, Lown, rets, Lout, hm, ⟨_, hr, hLo⟩, hw, hd, fun rd hl hM ↦ ?_⟩
  have := hrel rd hl (by simpa using hM)
  rwa [region_or_nil] at this

/-- **`opening_message__L{2^Y}_L1`, placed**: on the sponge after the fold rounds at `t1E`, the
final polynomial and the query nonce at the cursor `cur1E`, and the polynomial at `fmsgE`, it
returns the positions' first word, the grind's lane, a pointer to the run of the state the
positions are drawn from, and the cursor past the nonce. -/
theorem opening_message_placed (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (H : FinalHonest) (hok : H.Ok n) {Lin : Layout} {t1E cur1E fmsgE : ℕ}
    (ht1 : (t1E, cellsList H.S1) ∈ Lin) (hcur : (cur1E, H.fold ++ [H.nn]) ∈ Lin)
    (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert (messageArms.getD (residualVars n - 1) 0) Lin [ptr t1E, ptr cur1E, ptr fmsgE]
      (RunOut H.Q [challengeOf H.Q, powLane H.Q] [ptr (cur1E + (2 ^ residualVars n + 1))])
      (armShp leanPcsMessageArms (residualVars n - 1) []) [] := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  obtain ⟨hname, hdep⟩ := messageArm_eq hY1 hY5
  have hg : messageArms.getD (residualVars n - 1) 0 ∈ messageArms :=
    mem_getD (by rw [show messageArms.length = 5 from rfl]; omega)
  have hc := messageOk (y := residualVars n - 1) (by omega)
  unfold messageOkG at hc
  rw [armShp, messageArms_eq] at hc ⊢
  split at hc
  swap
  · exact absurd hc Bool.false_ne_true
  next v hv =>
  have hle := Nat.le_of_ble_eq_true hc
  have h := om_completeAtDem (fs := Deployed.fs) (cert := cert) hR.fit 16 hdep H.S1 H.fold
    hok.fold H.nn (ptr t1E) (ptr cur1E) (ptr fmsgE) (fun _ ↦ Lin)
    fun _ rd _ hL ↦ ⟨runHeld_of_memL hL ht1, hL _ hcur, hL _ hmsg⟩
  rw [← hname] at h
  have e : ptr cur1E * gen ^ (2 ^ residualVars n + 1) = ptr (cur1E + (2 ^ residualVars n + 1)) :=
    ofK_addr_mul_gen_pow _ _
  rw [e] at h
  exact placedAt_of_leaf hv hle (fun _ h ↦ absurd h List.not_mem_nil)
    (CompleteAtDTBR.static (message_noWit _ hg) (message_exactOk _ hg)
      (completeAtDTBR_of_runOutAt h))

/-! ## The queries' checks -/

section Static

variable (yr : ℕ) (ff : FnId)

theorem finalFoldsPre_cflat : (finalFoldsPre yr ff).all Core.Stmt.flat = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
      ⟨x, a, b, rfl⟩ <;> rfl

theorem finalFoldsPre_noLoadIte : (finalFoldsPre yr ff).all noLoadIte = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
      ⟨x, a, b, rfl⟩ <;> rfl

/-- The body takes no pointer to its frame. -/
theorem finalFoldsPre_addrs : (finalFoldsPre yr ff).filterMap Main.Stmt.addrS = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
      ⟨x, a, b, rfl⟩ <;> rfl

/-- The body has no dispatch. -/
theorem finalFoldsPre_disp {σ : Val} : ∀ s ∈ finalFoldsPre yr ff, DispOk σ s := fun s hs ↦ by
  rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
    ⟨x, a, b, rfl⟩ <;> trivial

/-- A list of scaling steps holds no statement that `f` keeps, where `f` keeps no load, constant
or product. -/
theorem scaledSteps_filterMap {α : Type} {f : Stmt → Option α}
    (hl : ∀ x p j, f (.atom (.load x p j)) = none) (hc : ∀ x w, f (.atom (.const x w)) = none)
    (hm : ∀ x a b, f (.atom (.mul x a b)) = none) (vo n c k : ℕ) :
    (scaledSteps vo yr n c k).filterMap f = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    rcases mem_scaledSteps hs with ⟨x, j, -, -, rfl | rfl⟩ | ⟨x, w, rfl⟩ | ⟨x, a, b, rfl⟩
    exacts [hl _ _ _, hl _ _ _, hc _ _, hm _ _ _]

/-- The body's one `HeapBuf`: the scaled copy's. -/
theorem finalFoldsPre_allocs :
    (finalFoldsPre yr ff).filterMap Main.Stmt.allocSz = [(.n 3, .inl (2 ^ yr))] := by
  rw [finalFoldsPre, List.filterMap_append,
    List.filterMap_cons_some (f := Main.Stmt.allocSz) (b := (.n 3, .inl (2 ^ yr))) rfl,
    scaledSteps_filterMap yr (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rfl

/-- The frame the body sets up: its `final_folds`' on the copy. -/
theorem finalFoldsPre_calls (σ : Val) :
    flatCalls (finalFoldsPre yr ff) σ = [⟨ff, [.n 0, .n 3, .n 2], [], true⟩] := by
  rw [flatCalls, finalFoldsPre, List.filterMap_append,
    List.filterMap_cons_none (f := Stmt.callSF σ) rfl,
    scaledSteps_filterMap yr (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rfl

/-- The body's loads read the polynomial's coefficients and the copy's. -/
theorem mem_finalFoldsPre_loads {q : V × ℕ}
    (h : q ∈ (finalFoldsPre yr ff).filterMap Stmt.loadS) :
    ∃ j < 2 ^ yr, q = (.n 1, j) ∨ q = (.n 3, j) := by
  obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp h
  rcases mem_finalFoldsPre hs with rfl | rfl | ⟨x, j, hj, rfl | rfl⟩ | ⟨x, w, rfl⟩ |
    ⟨x, a, b, rfl⟩
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)
  · exact ⟨j, hj, Or.inl (Option.some.inj hq).symm⟩
  · exact ⟨j, hj, Or.inr (Option.some.inj hq).symm⟩
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)

end Static

private theorem finalFolds_notLoop :
    finalFoldsTable.all (fun e ↦ !coreProgram.loop e.2.1) = true := by decide +kernel

/-- **`lean_pcs_final_folds__L{Y}` is complete, placed, within its frame, the copy's buffer and its
`final_folds`' frames**, at `Q` queries: on the caller's words holding the polynomial `fold` at
`msgE`, every query's position at `queriesE` and, in each query's fold cell, the scaled
polynomial's value at its position, by a tree that pops nothing and is exact at every node. -/
theorem finalFolds_completeAt {Y Q : ℕ} (hY1 : 1 ≤ Y) (hY5 : Y ≤ 5) (hQ : Q < 2 ^ 34)
    {Lin : Layout} {queriesE msgE : ℕ} {fold pos folds : List E} (hfl : fold.length = 2 ^ Y)
    (hpl : pos.length = Q) (hfsl : folds.length = Q)
    (hfv : ∀ s < Q, folds.getD s 0 = ffVal Y (scaledW Y fold) (pos.getD s 0))
    (hpos : (queriesE, pos) ∈ Lin) (hfolds : (queriesE + qFold, folds) ∈ Lin)
    (hmsg : (msgE, fold) ∈ Lin) :
    CompleteAtDTBR Deployed.fs cert 16 ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0) Lin
      [ptr queriesE, ptr msgE, gen ^ Q] (Returns [0])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (Deployed.fs ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0) + 2 ^ Y +
        ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q) := by
  obtain ⟨hmem1, hmem2⟩ := finalFoldsArm_mem hY1 hY5
  obtain ⟨fn, hfind, hps, hbody⟩ := finalFoldsTable_ok _ hmem1
  generalize hfd : (finalFoldsTable.map (·.2.1)).getD (Y - 1) 0 = f at hmem1 hfind ⊢
  have hl : coreProgram.loop f = false := by
    have := List.all_eq_true.mp finalFolds_notLoop _ hmem1
    simpa using this
  have hwl := length_scaledW Y fold
  -- the callee on the copy, within its frames
  have hkid : ∀ fp, CompleteAtDTBR Deployed.fs cert 16 (finalFoldsOf Y)
      ((fp + Deployed.fs f, scaledW Y fold) :: Lin)
      [ptr queriesE, ptr (fp + Deployed.fs f), gen ^ Q] (Returns [])
      (fun _ _ ↦ True) (ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q) := fun fp ↦
    (((final_folds_completeAtEP Deployed.fs cert (κ := 16) (mu := Y) (ffTable_ok _ hmem2).1
      (ffTable_ok _ hmem2).2 hY1 hQ hwl (Pos := fun s ↦ pos.getD s 0)
      (fun rd _ hL ↦ ⟨fun s hs ↦
          load_of_memL hL (List.mem_cons_of_mem _ hpos) (by rw [hpl]; exact hs) rfl,
        fun s hs ↦ load_of_memL_add hL (List.mem_cons_of_mem _ hfolds) (by rw [hfsl]; exact hs)
          (hfv s hs),
        fun c hc ↦ load_of_memL hL List.mem_cons_self (by rw [hwl]; exact hc) rfl⟩)
      ⟨fun s hs ↦ ⟨regionL_of_mem (List.mem_cons_of_mem _ hpos) (Nat.le_add_right _ _)
            (by rw [hpl]; omega),
          regionL_of_mem (List.mem_cons_of_mem _ hfolds) (by omega) (by rw [hfsl]; omega)⟩,
        fun c hc ↦ regionL_of_mem List.mem_cons_self (Nat.le_add_right _ _)
          (by rw [hwl]; omega)⟩).toOP
      (Bd := some _) fun B hB ↦ by cases hB; exact le_rfl).toDTBR).mono le_rfl fun _ _ _ ↦ trivial
  refine CompleteAtDTBR.static (finalFolds_noWit _ hmem1) (finalFolds_exactOk _ hmem1)
    ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hfind hl 16 Lin
      [ptr queriesE, ptr msgE, gen ^ Q] [0]
      (pre := finalFoldsPre Y (finalFoldsOf Y)) (vs := [.n (finalFoldsRet Y)])
      (finalFoldsPre_cflat _ _) (finalFoldsPre_addrs _ _) [2 ^ Y] (fun _ ↦ [scaledW Y fold])
      (fun _ ↦ .cons (le_of_eq hwl) .nil)
      (fun fp ↦ [⟨finalFoldsOf Y, true,
        [ptr queriesE, ptr (fp + Deployed.fs f), gen ^ Q],
        (fp + Deployed.fs f, scaledW Y fold) :: Lin, Returns []⟩])
      (fun _ _ ↦ True) (fun _ ↦ [fun _ ↦ True])
      [ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q]
      (ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q)
      (fun fp ↦ ⟨fun _ ↦ hkid fp, trivial⟩) (fun _ ↦ by simp [kidsBoundL])
      (fun _ _ ↦ le_rfl)
      (fun fp k hk' _ i hi ↦ by
        rw [List.mem_singleton.mp hk'] at hi
        obtain ⟨q, hq, h⟩ := hi
        rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr ⟨_, List.mem_cons_self, h⟩
        · exact Or.inl ⟨q, hq, h⟩)
      (fun fp rd hB hLin k hk' ↦ by
        rw [List.mem_singleton.mp hk']
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hB _ List.mem_cons_self
        · exact hLin q hq)
      (fun fp outs ho rd _ hB hLin hKF ↦ ?_)).mono
        (by simp only [List.sum_cons, List.sum_nil, Nat.add_zero]; exact le_rfl) fun _ _ h ↦ h)
  match outs, ho with
  | [o], ⟨h0, _⟩ =>
  have hBm : (fp + Deployed.fs f, scaledW Y fold) ∈
      bufL (fp + Deployed.fs f) [2 ^ Y] [scaledW Y fold] := List.mem_cons_self
  let σ : Val := finalFoldsVal Y (ptr queriesE) (ptr msgE) (gen ^ Q) (ptr (fp + Deployed.fs f))
    fun c ↦ fold.getD c 0
  have hcm : CallsMatch σ (flatCalls (finalFoldsPre Y (finalFoldsOf Y)) σ)
      [⟨finalFoldsOf Y, true, [ptr queriesE, ptr (fp + Deployed.fs f), gen ^ Q],
        (fp + Deployed.fs f, scaledW Y fold) :: Lin, Returns []⟩] [o] := by
    rw [finalFoldsPre_calls]
    exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, trivial⟩
  obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
  have hrel := kidsFromInT_rel hkf ⟨finalFoldsOf Y, [.n 0, .n 3, .n 2], [], true⟩
    (by rw [finalFoldsPre_calls]; exact List.mem_cons_self) rfl
  obtain ⟨hall, hret⟩ := finalFoldsPre_complete (C := coreProgram.Rel rd) (rd := rd) hY5
    (ff := finalFoldsOf Y) (queries := ptr queriesE) (msg := ptr msgE) (ng := gen ^ Q)
    (hs := ptr (fp + Deployed.fs f)) (fun c ↦ fold.getD c 0)
    (fun c hc ↦ ⟨load_of_memL hLin hmsg (by rw [hfl]; exact hc) rfl,
      load_of_memL hB hBm (by rw [hwl]; exact hc) (scaledW_getD Y fold hc)⟩) hrel
  refine ⟨σ, by rw [hps]; rfl, ?_, ?_, ?_, ?_, hcm, fun q hq ↦ ?_, trivial⟩
  · rw [hbody]
    exact walk_flat _ _ _ (finalFoldsPre_cflat _ _) (finalFoldsPre_disp _ _)
  · rw [hbody]
    exact (holdsList_flat_ret _ (finalFoldsPre_flat _ _) _ _).mpr
      ⟨hall, congrArg (fun x : E ↦ [x]) hret⟩
  · rw [finalFoldsPre_allocs]
    rfl
  · rw [finalFoldsPre_allocs]
    rfl
  · rw [flatMap_loadsEv _ _ (finalFoldsPre_noLoadIte _ _)] at hq
    obtain ⟨j, hj, rfl | rfl⟩ := mem_finalFoldsPre_loads _ _ hq
    · exact ⟨msgE + j, ptr_limb msgE j,
        Or.inl ⟨(msgE, fold), hmsg, Nat.le_add_right _ _, by rw [hfl]; omega⟩⟩
    · exact ⟨fp + Deployed.fs f + j, ptr_limb _ j,
        Or.inr ⟨_, hBm, Nat.le_add_right _ _, by rw [hwl]; omega⟩⟩

/-- **`lean_pcs_final_folds__L{Y}`, placed**: on the queries' positions at `queriesE`, their folds in
their fold cells and the final polynomial at `fmsgE`, it returns `0`. -/
theorem lean_pcs_final_folds_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest)
    (hok : H.Ok n) {Lin : Layout} {queriesE fmsgE : ℕ}
    (hq : (queriesE, (levelPosW H.Q n (levelCount n - 1)).take
      (levelQueries n (levelCount n - 1))) ∈ Lin)
    (hf : (queriesE + qFold, levelFoldsW (levelCount n - 1) H.alphas H.openings) ∈ Lin)
    (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert ((finalFoldsTable.map (·.2.1)).getD (residualVars n - 1) 0) Lin
      [ptr queriesE, ptr fmsgE, gen ^ levelQueries n (levelCount n - 1)] (Returns [0])
      (armShp leanPcsFinalFoldsArms (residualVars n - 1) [(2, levelQueries n (levelCount n - 1))])
      [] := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have hc := finalFoldsOk h16 h32
  simp only [finalFoldsOkG, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hQsq, hQ20⟩, hc⟩ := hc
  rw [armShp, finalFoldsArms_eq] at hc ⊢
  split at hc
  swap
  · exact absurd hc Bool.false_ne_true
  next v hv =>
  have hposl : ((levelPosW H.Q n (levelCount n - 1)).take
      (levelQueries n (levelCount n - 1))).length =
      levelQueries n (levelCount n - 1) := by
    rw [List.length_take, levelPosW, List.length_map, List.length_range]
    exact Nat.min_eq_left hQsq
  have hfl : (levelFoldsW (levelCount n - 1) H.alphas H.openings).length =
      levelQueries n (levelCount n - 1) := by
    rw [levelFoldsW, List.length_map, hok.queries]
  have hvan := vanish_cols (residualVars n) (by omega)
  have hvals : ∀ j < residualVars n, (osVals (lrVo (residualVars n)) (residualVars n)).getD j 0 =
      ofK ((subspaceRoots (residualVars n)).getD j 0) :=
    fun j hj ↦ by rw [osVals_getD hj, word0_ofK, vanish_val hvan j hj.le]
  refine placedAt_of_leaf hv (Nat.le_of_ble_eq_true hc) (fun q hq' ↦ ?_)
    (finalFolds_completeAt hY1 hY5 (lt_trans hQ20 (by norm_num)) hok.fold hposl hfl
      (fun s hs ↦ ?_) hq hf hmsg)
  · rw [List.mem_singleton.mp hq']
    exact gen_pow_eq_ofK _
  · have hso : s < H.openings.length := by rw [hok.queries]; exact hs
    have hsp : s < (levelPosW H.Q n (levelCount n - 1)).length := by
      rw [levelPosW, List.length_map, List.length_range]
      exact lt_of_lt_of_le hs hQsq
    have epos : ((levelPosW H.Q n (levelCount n - 1)).take
        (levelQueries n (levelCount n - 1))).getD s 0 =
        eOfNat (sqPos H.Q (levelDepth n (levelCount n - 1)) s) := by
      rw [List.getD_eq_getElem _ _ (by rw [hposl]; exact hs), List.getElem_take]
      simp only [levelPosW, List.getElem_map, List.getElem_range]
    rw [epos, levelFoldsW, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hso),
      List.getElem_map]
    have hch := hok.check s hs
    rw [List.getD_eq_getElem _ _ hso, ← lanesOf_base] at hch
    rw [show levelBase (levelCount n - 1) = (if levelCount n - 1 = 0 then 1 else 0) from rfl, hch]
    exact (ffVal_eq_novelEval (by omega) _ H.fold (scaledW (residualVars n) H.fold) hvals hok.fold
      (by rw [length_scaledW, hok.fold]) fun c hc' ↦
        scaledW_getD _ _ (by rw [← hok.fold]; exact hc')).symm

end
end LeanVM.Guest.B1.LeanPcs
