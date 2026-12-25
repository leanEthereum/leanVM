/-
  LeanVM.Guest.B1.Pcs.FinalLeaves

  Four callees of `pcs_final`, placed, each a leaf of the final level's shape.
-/

module

public import LeanVM.Guest.B1.Pcs.FinalStatic
public import LeanVM.Guest.B1.Pcs.GluedLeaves
public import LeanVM.Guest.B1.Pcs.RoundsPlaced
public import LeanVM.Guest.Budget.PcsCount
public import LeanVM.Guest.B1.Place.FfAt
public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.B1.Place.ArmPtrs
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Eq.FoldFinal
public import LeanVM.Guest.B1.Common.NoWitMute
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.B1.Whir.CHonFields5
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# Four callees of `pcs_final`, placed

At the final level of `2^n` words, `Y = residualVars n`, on the accepted level `H`
(`FinalHonest`), each of these callees of `pcs_final` is complete, placed, at its leaf of
`finalShp`, popping nothing and exact at every node:

* `opening_message_placed`: `opening_message__L{2^Y}_L1` reads the final polynomial and the query
  nonce at the cursor, copies the polynomial and returns a pointer to the run of the state the
  positions are drawn from;
* `pcs_final_scaled_placed`: `pcs_final_scaled__L{Y}` writes the polynomial's scaled copy;
* `pcs_final_folds_placed`: `pcs_final_folds__L{Y}` checks each query's fold against the scaled
  copy, a node of the `final_folds` it calls;
* `fold_final_msg_placed`: `fold_final_msg__L{Y}` returns the polynomial at the closing
  challenges.

The two pure ones and `fold_final_msg` take their words from the leaf's bound. The message's
frame and the checks' frames are compared with their leaves' bounds by the kernel
(`finalLeavesOk_all`, `finalFoldsOk_all`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve challengeOf)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The arms -/

/-- The scaled copy's arm of `Y` variables. -/
theorem scaledArm_mem {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    (Y, (scaledTable.map (·.2)).getD (Y - 1) 0) ∈ scaledTable := by
  interval_cases Y <;> decide

/-- The polynomial's evaluation's arm of `Y` variables. -/
theorem foldMsgArm_mem {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    ((foldFinalMsgNames.map (·.1)).getD (Y - 1) 0, Y) ∈ foldFinalMsgNames := by
  interval_cases Y <;> decide

/-- The message's arm of `Y` variables is `opening_message__L{2^Y}_L1`, a deployed message. -/
theorem messageArm_eq {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    messageArms.getD (Y - 1) 0 = omName (2 ^ Y, 1) ∧ (2 ^ Y, 1) ∈ omDeployed := by
  interval_cases Y <;> exact ⟨rfl, by decide⟩

/-- The `final_folds` that the checks' arm of `Y` variables calls. -/
def finalFoldsOf (Y : ℕ) : FnId := (finalFoldsTable.map (·.2.2)).getD (Y - 1) 0

/-- A `final_folds`' loop, by its name in the stock table. -/
def ffLoopOf (ff : FnId) : FnId := ((ffTable.find? fun t ↦ t.1 == ff).map (·.2.2)).getD 0

/-- The checks' arm of `Y` variables, its `final_folds` and that one's loop. -/
theorem finalFoldsArm_mem {Y : ℕ} (h1 : 1 ≤ Y) (h5 : Y ≤ 5) :
    (Y, (finalFoldsTable.map (·.2.1)).getD (Y - 1) 0, finalFoldsOf Y) ∈ finalFoldsTable ∧
      (finalFoldsOf Y, Y, ffLoopOf (finalFoldsOf Y)) ∈ ffTable := by
  interval_cases Y <;> decide +kernel

/-! ## No witness entry, exact at every node -/

theorem scaled_noWit : ∀ e ∈ scaledTable, NoWitG e.2 := by
  have h : (scaledTable.all fun e ↦ noWitCallee (idx% «pcs_final») e.2) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

theorem scaled_exactOk : ∀ e ∈ scaledTable, ExactOk e.2 := by
  have h : (scaledTable.all fun e ↦ exactCallee (idx% «pcs_final») e.2) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

theorem foldMsg_noWit : ∀ e ∈ foldFinalMsgNames, NoWitG e.1 := by
  have h : (foldFinalMsgNames.all fun e ↦ noWitCallee (idx% «pcs_final») e.1) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

theorem foldMsg_exactOk : ∀ e ∈ foldFinalMsgNames, ExactOk e.1 := by
  have h : (foldFinalMsgNames.all fun e ↦ exactCallee (idx% «pcs_final») e.1) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

theorem message_noWit : ∀ g ∈ messageArms, NoWitG g := by
  have h : (messageArms.all fun g ↦ noWitCallee (idx% «pcs_final») g) = true := by
    decide +kernel
  exact fun g hg ↦ noWitG_of_callee (List.all_eq_true.mp h g hg)

theorem message_exactOk : ∀ g ∈ messageArms, ExactOk g := by
  have h : (messageArms.all fun g ↦ exactCallee (idx% «pcs_final») g) = true := by
    decide +kernel
  exact fun g hg ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h g hg))

theorem finalFolds_noWit : ∀ e ∈ finalFoldsTable, NoWitG e.2.1 := by
  have h : (finalFoldsTable.all fun e ↦ noWitCallee (idx% «pcs_final») e.2.1) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

theorem finalFolds_exactOk : ∀ e ∈ finalFoldsTable, ExactOk e.2.1 := by
  have h : (finalFoldsTable.all fun e ↦ exactCallee (idx% «pcs_final») e.2.1) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

theorem scaled_pure : coreProgram.PureIn (scaledTable.map (·.2)) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem foldMsg_pure : coreProgram.PureIn (foldFinalMsgNames.map (·.1)) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-! ## The words -/

/-- **The leaves at the selector `y` are counted**: the scaled copy and the evaluation have a
words bound, and the message's frame is within its leaf's. -/
def finalLeavesOkG (cert : FnId → Cert) (fs : FnId → ℕ) (y : ℕ) : Bool :=
  ((armShp pcsScaledArms y []).eval true cert fs).isSome &&
    ((armShp pcsFoldMsgArms y []).eval true cert fs).isSome &&
    match (armShp pcsMessageArms y []).eval true cert fs with
    | some v => Nat.ble (fs (pcsMessageArms.getD y 0)) v
    | none => false

/-- Every selector's leaves are counted, at the certificates and the frame sizes by index. -/
theorem finalLeavesOk_all : (List.range 5).all (finalLeavesOkG wcertFast fsFast) = true := by
  decide +kernel

theorem finalLeavesOk {y : ℕ} (hy : y < 5) : finalLeavesOkG wcertOf Deployed.fs y = true := by
  have h := List.all_eq_true.mp finalLeavesOk_all y (List.mem_range.mpr hy)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-- **The checks of the final level of `2^n` words are counted**: its queries are among its
squeezes' positions and below `2^20`, and the checks' frame with its `final_folds`' frames is
within its leaf's bound. -/
def finalFoldsOkG (cert : FnId → Cert) (fs : FnId → ℕ) (n : ℕ) : Bool :=
  decide (levelQueries n (levelCount n - 1) ≤
      levelSqueezes n (levelCount n - 1) * (192 / levelDepth n (levelCount n - 1))) &&
    decide (levelQueries n (levelCount n - 1) < 2 ^ 20) &&
    match (armShp pcsFinalFoldsArms (residualVars n - 1)
      [(2, levelQueries n (levelCount n - 1))]).eval true cert fs with
    | some v => Nat.ble (fs (pcsFinalFoldsArms.getD (residualVars n - 1) 0) +
        ffN fs (finalFoldsOf (residualVars n)) (ffLoopOf (finalFoldsOf (residualVars n)))
          (levelQueries n (levelCount n - 1))) v
    | none => false

/-- Every size's checks are counted, at the certificates and the frame sizes by index. -/
theorem finalFoldsOk_all : (List.range' 16 17).all (finalFoldsOkG wcertFast fsFast) = true := by
  decide +kernel

theorem finalFoldsOk {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) :
    finalFoldsOkG wcertOf Deployed.fs n = true := by
  have h := List.all_eq_true.mp finalFoldsOk_all n (List.mem_range'_1.mpr ⟨h16, by omega⟩)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-! ## The scaled copy -/

/-- **`pcs_final_scaled__L{Y}`, placed**: on the final polynomial at `fmsgE` and its scaled copy
at `hsE`, it returns `0`. -/
theorem pcs_final_scaled_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest)
    (hok : H.Ok n) {Lin : Layout} {fmsgE hsE : ℕ} (hmsg : (fmsgE, H.fold) ∈ Lin)
    (hhs : (hsE, finalHsW H n) ∈ Lin) :
    PlacedAt cert ((scaledTable.map (·.2)).getD (residualVars n - 1) 0) Lin [ptr fmsgE, ptr hsE]
      (Returns [0]) (armShp pcsScaledArms (residualVars n - 1) []) [] := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have hmem := scaledArm_mem hY1 hY5
  have hc := finalLeavesOk (y := residualVars n - 1) (by omega)
  simp only [finalLeavesOkG, Bool.and_eq_true] at hc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc.1.1
  rw [armShp, scaledArms_eq] at hv ⊢
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (CompleteAtDTBR.static (scaled_noWit _ hmem) (scaled_exactOk _ hmem)
      (CompleteAtDTB.toR (T := fun _ ↦ True) ?_))
  exact (completeAt_of_rel_pureBat scaled_pure (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    (fun rd hL ↦ pcs_final_scaled_complete _ hmem rd (fun c ↦ H.fold.getD c 0) fun c hc ↦
      ⟨load_of_memL hL hmsg (by rw [hok.fold]; exact hc) rfl,
        load_of_memL hL hhs (by rw [finalHsW, List.length_map, List.length_range]; exact hc)
          (getD_map_range _ hc)⟩) 16
    fun rd t hn hv' hb ↦ Shp.leaf_total_le Deployed.fs_tailKey_le w_checked w_handOk hv hn hv' hb
      fun _ h ↦ absurd h List.not_mem_nil).toDTB

/-! ## The polynomial at the closing challenges -/

/-- **`fold_final_msg__L{Y}`, placed**: on the final polynomial at `fmsgE` and the closing
challenges at `tlE`, it returns the polynomial at them. -/
theorem fold_final_msg_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest)
    (hok : H.Ok n) {Lin : Layout} {fmsgE tlE : ℕ} (hmsg : (fmsgE, H.fold) ∈ Lin)
    (htl : (tlE, H.tail) ∈ Lin) :
    PlacedAt cert ((foldFinalMsgNames.map (·.1)).getD (residualVars n - 1) 0) Lin
      [ptr fmsgE, ptr tlE] (Returns [multilinearEval H.fold H.tail])
      (armShp pcsFoldMsgArms (residualVars n - 1) []) [] := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  have hmem := foldMsgArm_mem hY1 hY5
  have hc := finalLeavesOk (y := residualVars n - 1) (by omega)
  simp only [finalLeavesOkG, Bool.and_eq_true] at hc
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc.1.2
  have htail : H.tail.length = residualVars n := (length_foldRun hok.close).trans hok.crounds
  rw [armShp, foldMsgArms_eq] at hv ⊢
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (CompleteAtDTBR.static (foldMsg_noWit _ hmem) (foldMsg_exactOk _ hmem)
      (CompleteAtDTB.toR (T := fun _ ↦ True) ?_))
  refine (completeAt_of_rel_pureBat foldMsg_pure (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    (fun rd hL ↦ (fold_final_msg_holds _ hmem rd _ _).mpr ?_) 16
    fun rd t hn hv' hb ↦ Shp.leaf_total_le Deployed.fs_tailKey_le w_checked w_handOk hv hn hv' hb
      fun _ h ↦ absurd h List.not_mem_nil).toDTB
  exact ⟨H.fold, H.tail, hok.fold, htail, hL _ hmsg, hL _ htl, rfl⟩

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
theorem opening_message_placed (hR : B1.VerifySub.DeployedRuns cert) {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (H : FinalHonest)
    (hok : H.Ok n) {Lin : Layout} {t1E cur1E fmsgE : ℕ} (ht1 : (t1E, cellsList H.S1) ∈ Lin)
    (hcur : (cur1E, H.fold ++ [H.nn]) ∈ Lin) (hmsg : (fmsgE, H.fold) ∈ Lin) :
    PlacedAt cert (messageArms.getD (residualVars n - 1) 0) Lin [ptr t1E, ptr cur1E, ptr fmsgE]
      (RunOut H.Q [challengeOf H.Q, powLane H.Q] [ptr (cur1E + (2 ^ residualVars n + 1))])
      (armShp pcsMessageArms (residualVars n - 1) []) [] := by
  obtain ⟨-, hY1, hY5⟩ := levelVars_last h16 h32
  obtain ⟨hname, hdep⟩ := messageArm_eq hY1 hY5
  have hg : messageArms.getD (residualVars n - 1) 0 ∈ messageArms :=
    mem_getD (by rw [show messageArms.length = 5 from rfl]; omega)
  have hc := finalLeavesOk (y := residualVars n - 1) (by omega)
  simp only [finalLeavesOkG, Bool.and_eq_true] at hc
  obtain ⟨-, hc⟩ := hc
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

/-- `pcs_final_folds`' body before its `ret`. -/
def finalFoldsPre (ff : FnId) : List Stmt :=
  [.call ff [.n 0, .n 1, .n 2] [], .atom (.const (.n 3) (word 0 0))]

theorem finalFoldsBody_eq (ff : FnId) : finalFoldsBody ff = finalFoldsPre ff ⧺ [.ret [.n 3]] :=
  rfl

/-- The frame `pcs_final_folds` sets up. -/
theorem finalFoldsPre_calls (ff : FnId) (σ : Val) :
    flatCalls (finalFoldsPre ff) σ = [⟨ff, [.n 0, .n 1, .n 2], [], true⟩] := rfl

private theorem finalFolds_notLoop :
    finalFoldsTable.all (fun e ↦ !coreProgram.loop e.2.1) = true := by decide +kernel

/-- **`pcs_final_folds__L{Y}` is complete, placed, within its frame and its `final_folds`'
frames**, at `Q` queries: on memories holding every query's position `Pos s` at `queriesE`, the
scaled copy `hsv` at `hsE` and, in each query's fold cell, the polynomial at its position, by a
tree that pops nothing and is exact at every node. -/
theorem finalFolds_completeAt {Y Q : ℕ} (hY1 : 1 ≤ Y) (hY5 : Y ≤ 5) (hQ : Q < 2 ^ 34)
    {Lin : Layout} {queriesE hsE : ℕ} {hsv : List E} {Pos : ℕ → E} (hlen : hsv.length = 2 ^ Y)
    (hmem : ∀ rd, LowDef 16 rd → MemL rd Lin →
      (∀ s < Q, LoadHolds rd (ofK (addressOfIndex queriesE)) s (Pos s)) ∧
      (∀ s < Q, LoadHolds rd (ofK (addressOfIndex queriesE)) (qFold + s)
        (ffVal Y hsv (Pos s))) ∧
      ∀ c < 2 ^ Y, LoadHolds rd (ofK (addressOfIndex hsE)) c (hsv.getD c 0))
    (hreg : FfReg (RegionL Lin) queriesE hsE Q Y) :
    CompleteAtDTBR Deployed.fs cert 16 ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0) Lin
      [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q] (Returns [0])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (Deployed.fs ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0) +
        ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q) := by
  obtain ⟨hmem1, hmem2⟩ := finalFoldsArm_mem hY1 hY5
  obtain ⟨fn, hfind, hps, hbody⟩ := finalFoldsTable_ok _ hmem1
  have hl : coreProgram.loop ((finalFoldsTable.map (·.2.1)).getD (Y - 1) 0) = false := by
    have := List.all_eq_true.mp finalFolds_notLoop _ hmem1
    simpa using this
  -- the callee, within its frames
  have hk := final_folds_completeAtEP Deployed.fs cert (κ := 16) (ffTable_ok _ hmem2).1
    (ffTable_ok _ hmem2).2 hY1 hQ hlen hmem hreg
  have hkid : CompleteAtDTBR Deployed.fs cert 16 (finalFoldsOf Y) Lin
      [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q] (Returns [])
      (fun _ _ ↦ True) (ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q) :=
    ((hk.toOP (Bd := some _) fun B hB ↦ by cases hB; exact le_rfl).toDTBR).mono le_rfl
      fun _ _ _ ↦ trivial
  refine CompleteAtDTBR.static (finalFolds_noWit _ hmem1) (finalFolds_exactOk _ hmem1)
    ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hfind hl 16 Lin
      [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q] [0]
      (pre := finalFoldsPre (finalFoldsOf Y)) (vs := [.n 3]) rfl rfl []
      (fun _ ↦ []) (fun _ ↦ .nil)
      (fun _ ↦ [⟨finalFoldsOf Y, true,
        [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q], Lin, Returns []⟩])
      (fun _ _ ↦ True) (fun _ ↦ [fun _ ↦ True])
      [ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q]
      (ffN Deployed.fs (finalFoldsOf Y) (ffLoopOf (finalFoldsOf Y)) Q)
      (fun _ ↦ ⟨fun _ ↦ hkid, trivial⟩) (fun _ ↦ by simp [kidsBoundL])
      (fun _ _ ↦ le_rfl)
      (fun _ k hk' _ i hi ↦ by
        rw [List.mem_singleton.mp hk'] at hi
        exact Or.inl hi)
      (fun _ rd _ hLin k hk' ↦ by
        rw [List.mem_singleton.mp hk']
        exact hLin)
      (fun fp outs ho rd _ _ hLin hKF ↦ ?_)).mono (by simp only [List.sum_nil]; omega)
        fun _ _ h ↦ h)
  match outs, ho with
  | [o], ⟨h0, _⟩ =>
  let σ : Val := Val.ofArgs
    [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q, 0]
  have hcm : CallsMatch σ (flatCalls (finalFoldsPre (finalFoldsOf Y)) σ)
      [⟨finalFoldsOf Y, true,
        [ofK (addressOfIndex queriesE), ofK (addressOfIndex hsE), gen ^ Q], Lin, Returns []⟩]
      [o] := by
    rw [finalFoldsPre_calls]
    exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, trivial⟩
  obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
  have hrel := kidsFromInT_rel hkf ⟨finalFoldsOf Y, [.n 0, .n 1, .n 2], [], true⟩
    (by rw [finalFoldsPre_calls]; exact List.mem_cons_self) rfl
  refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq ↦ ?_, trivial⟩
  · rw [hbody, finalFoldsBody_eq]
    exact walk_flat _ _ _ rfl (dispOk_of_dispatches fun y fs a r hm' ↦ by
      simp [finalFoldsPre] at hm')
  · rw [hbody, finalFoldsBody_eq]
    refine (holdsList_flat_ret (finalFoldsPre _) rfl _ _).mpr ⟨?_, rfl⟩
    simp only [finalFoldsPre, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
      List.map_nil]
    exact ⟨hrel, word_zero.symm⟩
  · rw [flatMap_loadsEv _ _ rfl] at hq
    exact absurd hq List.not_mem_nil

/-- **`pcs_final_folds__L{Y}`, placed**: on the queries' positions at `queriesE`, their folds in
their fold cells and the final polynomial's scaled copy at `hsE`, it returns `0`. -/
theorem pcs_final_folds_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest)
    (hok : H.Ok n) {Lin : Layout} {queriesE hsE : ℕ}
    (hq : (queriesE, (finalPosW H n).take (levelQueries n (levelCount n - 1))) ∈ Lin)
    (hf : (queriesE + qFold, H.folds (levelCount n - 1)) ∈ Lin)
    (hhs : (hsE, finalHsW H n) ∈ Lin) :
    PlacedAt cert ((finalFoldsTable.map (·.2.1)).getD (residualVars n - 1) 0) Lin
      [ptr queriesE, ptr hsE, gen ^ levelQueries n (levelCount n - 1)] (Returns [0])
      (armShp pcsFinalFoldsArms (residualVars n - 1) [(2, levelQueries n (levelCount n - 1))])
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
  have hle := Nat.le_of_ble_eq_true hc
  have hhsl : (finalHsW H n).length = 2 ^ residualVars n := by
    rw [finalHsW, List.length_map, List.length_range]
  have hposl : ((finalPosW H n).take (levelQueries n (levelCount n - 1))).length =
      levelQueries n (levelCount n - 1) := by
    rw [List.length_take, finalPosW, List.length_map, List.length_range]
    exact Nat.min_eq_left hQsq
  have hfl : (H.folds (levelCount n - 1)).length = levelQueries n (levelCount n - 1) := by
    rw [FinalHonest.folds, List.length_map, hok.queries]
  have hvan := vanish_cols (residualVars n) (by omega)
  have hvals : ∀ j < residualVars n, (osVals (lrVo (residualVars n)) (residualVars n)).getD j 0 =
      ofK ((subspaceRoots (residualVars n)).getD j 0) :=
    fun j hj ↦ by rw [osVals_getD hj, word0_ofK, vanish_val hvan j hj.le]
  refine placedAt_of_leaf hv hle (fun q hq' ↦ ?_)
    (finalFolds_completeAt hY1 hY5 (lt_trans hQ20 (by norm_num)) (hsv := finalHsW H n)
      (Pos := fun s ↦ eOfNat (H.pos (levelDepth n (levelCount n - 1)) s)) hhsl
      (fun rd _ hL ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun c hc' ↦ ?_⟩) ⟨fun s hs ↦ ⟨?_, ?_⟩,
        fun c hc' ↦ ?_⟩)
  · rw [List.mem_singleton.mp hq']
    exact gen_pow_eq_ofK _
  · refine load_of_memL hL hq (by rw [hposl]; exact hs) ?_
    rw [List.getD_eq_getElem _ _ (by rw [hposl]; exact hs), List.getElem_take]
    simp only [finalPosW, List.getElem_map, List.getElem_range]
  · refine load_of_memL_add hL hf (by rw [hfl]; exact hs) ?_
    have hso : s < H.openings.length := by rw [hok.queries]; exact hs
    rw [FinalHonest.folds, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hso),
      List.getElem_map]
    have hch := hok.check s hs
    rw [List.getD_eq_getElem _ _ hso, ← lanesOf_base] at hch
    rw [show levelBase (levelCount n - 1) = (if levelCount n - 1 = 0 then 1 else 0) from rfl, hch]
    exact (ffVal_eq_novelEval (by omega) _ H.fold (finalHsW H n) hvals hok.fold
      (by rw [hhsl, hok.fold]) fun c hc' ↦ getD_map_range _ (by rw [← hok.fold]; exact hc')).symm
  · exact load_of_memL hL hhs (by rw [hhsl]; exact hc') rfl
  · exact regionL_entry hq (Nat.le_add_right _ _) (by rw [hposl]; omega)
  · exact regionL_entry hf (by omega) (by rw [hfl]; omega)
  · exact regionL_entry hhs (Nat.le_add_right _ _) (by rw [hhsl]; omega)

end
end LeanVM.Guest.B1.Pcs
