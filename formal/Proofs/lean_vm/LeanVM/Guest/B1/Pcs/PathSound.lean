/-
  LeanVM.Guest.B1.Pcs.PathSound

  `pcs_path` is sound: its meaning, and its walked path read off the frames.
-/

module

public import LeanVM.Guest.B1.Pcs.PathSpec
public import LeanVM.Guest.B1.Pcs.PathCommon
import LeanVM.Guest.B1.Pcs.PathReach
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.SameDigest

/-!
# `pcs_path` is sound

* `pcsPathT_holds`: `pcs_path`'s body holds exactly when its statements before the return do, and
  it returns `0`;
* `ppMerge_at`: `pcs_merge` with its part's dispatch, the part's run a hypothesis;
* **`pcsPath_meaning`**: `pcs_path`'s body has its meaning (`MeaningPcsPath`), where the window
  walk, `shake_part` and `pcs_same_digest` have theirs;
* `WalkSibs`, `PartSibs`: the siblings of a window walk and of a `shake_part` call, read off the
  callees' frames;
* `pathWitnessOf`: the walked path read off a frame of `pcs_path`, the siblings of the levels it
  hashes those of its calls, its owner the exponent of the hinted word;
* **`pcsPath_bodySound`**: `pcs_path` is sound at a frame with that walked path
  (`PathBodySound`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The body -/

theorem ppPartedT_flat (owins : V) (i above b n : ℕ) :
    (ppPartedT owins i above b n).all flatCb = true := by
  simp [ppPartedT, flatCb]

theorem ppReachT_flat (c w : ℕ) : (ppReachT c w).all flatCb = true := by
  unfold ppReachT
  split <;> simp [flatCb, pcsWalkT_flat]

theorem ppSameT_flat (w : ℕ) : (ppSameT w).all flatCb = true := by
  simp [ppSameT, flatCb]

theorem ppOwnerT_flat (d w : ℕ) : (ppOwnerT d w).all flatCb = true := by
  simp [ppOwnerT, flatCb, ppPartedT_flat]

theorem ppPartT_flat (d w : ℕ) : (ppPartT d w).all flatCb = true := by
  unfold ppPartT
  split_ifs <;> simp [flatCb]

theorem ppMergeT_flat (d w : ℕ) : (ppMergeT d w).all flatCb = true := by
  simp [ppMergeT, flatCb, ppPartedT_flat, ppOwnerT_flat, pcsWalkT_flat, ppPartT_flat]

theorem pcsPathA_flat (c w : ℕ) : FlatC (pcsPathA c w) := by
  refine flatC_of_all ?_
  unfold pcsPathA
  split_ifs
  · exact ppReachT_flat c w
  · exact ppSameT_flat w
  · exact ppMergeT_flat (c - 3) w

/-- **`pcs_path`'s body**: its statements before the return hold, and it returns `0`. -/
theorem pcsPathT_holds {c w : ℕ} {rets : List E}
    (h : Stmt.HoldsList C rd σ (pcsPathT c w) False (fun rs ↦ rs = rets)) :
    BlockOkC C rd σ (pcsPathA c w) ∧ rets = [0] := by
  unfold pcsPathT at h
  rw [holdsList_append, holdsList_flatC (pcsPathA_flat c w)] at h
  obtain ⟨hB, h0, hr⟩ := h
  have h0' : σ (.n (ppRet c w)) = word 0 0 := h0
  have hr' : [σ (.n (ppRet c w))] = rets := hr
  rw [← hr', h0', word_zero]
  exact ⟨hB, rfl⟩

/-! ## A path that parts below the cap, with its part -/

/-- **`pcs_merge` with its part's dispatch.** The owner is an earlier path, `g^o` the hinted word.
The walk reads the windows it hashes. From the window walk along `s1`: at bit `0` the path of the
siblings `s1`; else the part's dispatch calls `shake_part`'s arm `a` of `b` levels, at the window's
bits below `b`, on the pointer to the node above the walked windows, `g^a` the selector, and from
its run along `s2` the path of the siblings `s1 ++ s2`. -/
theorem ppMerge_at (hκ : κ ≤ 32) (hrd : rd = L.read) {d w cd : ℕ} (hw4 : w ≤ 4)
    (hd : d < qw * w) (hcd8 : cd ≤ 8)
    (hsame : ∀ args rets, C fn_idx% «pcs_same_digest» args rets → MeaningPcsSameDigest args rets)
    (hB : BlockOkC C rd σ (ppMergeT d w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) :
    ∃ o < j, σ (.n (ppOwner d)) = gen ^ o ∧
      (∀ i < ppI w d, LoadHolds rd (σ ppWins) i (gen ^ pathWindow q i)) ∧
      ∀ s1 : List Digest320,
        WalkedIf rd (ppI w d) (leafDigest row) q (σ ppRec)
          (pwTop σ ppLeaf (ppMergeK d) (ppI w d)) s1 →
        (ppB d = 0 → PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold
          (pathOf w (3 + d) o q row (s1 ++ []))) ∧
        (ppB d ≠ 0 → ∃ a < 62, σ (.n (ppPartV (ppB d) (ppMergeX d w))) = gen ^ a ∧
          partLevels a = ppB d ∧ partBits a = pathWindow q (ppI w d) % 2 ^ ppB d ∧
          C (shakePartNames.getD a 0)
            [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
            [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))] ∧
          NodeIf rd (σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)))
            (climbNode (leafDigest row) q s1 (qw * ppI w d)) ∧
          ∀ s2 : List Digest320, s2.length = ppB d →
            RunIf rd (σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))))
              (climbNode (leafDigest row) q s1 (qw * ppI w d)) (partBits a) s2 →
            PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold
              (pathOf w (3 + d) o q row (s1 ++ s2))) := by
  obtain ⟨o, hT⟩ := ppMerge_ties hκ hrd hw4 hd hcd8 hB hpre
  obtain ⟨-, -, -, hWk, hPart⟩ := ppMerge_parts hB
  obtain ⟨-, hiw, -, -⟩ := tieLevel' hd
  refine ⟨o, hT.lt, hT.owner, walk_wins hWk hT.wins hiw.le, fun s1 hW1 ↦
    ⟨fun hb0 ↦ ?_, fun hb0 ↦ ?_⟩⟩
  · exact ppMerge_sound hw4 hd hsame hB hpre hT hW1 (by rw [hb0]; rfl) (fun h ↦ absurd hb0 h)
  · obtain ⟨a, ha, hsel, hlv, hbits, hcall, hnode⟩ :=
      ppPart_arm hd hb0 hPart hT.wins hT.upper hT.bit
    refine ⟨a, ha, hsel, hlv, hbits, hcall, by rw [hnode]; exact hW1.2.1, fun s2 hl2 hr2 ↦ ?_⟩
    exact ppMerge_sound hw4 hd hsame hB hpre hT hW1 hl2 (fun _ ↦ by rw [← hbits]; exact hr2)

/-! ## The meaning -/

/-- **`pcs_path`'s body has its meaning**, where the window walk, `shake_part` and
`pcs_same_digest` have theirs. -/
theorem pcsPath_meaning (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hw4 : w ≤ 4)
    (hc : c < 3 + 6 * w) (hcd8 : cd ≤ 8)
    (hwalk : ∀ {leaf wins rec : V} {n k : ℕ}, BlockOkC C rd σ (pcsWalkT leaf wins rec n k) →
      MeaningPcsWalkIf n rd (σ leaf) (σ wins) (σ rec) (pwTop σ leaf k n))
    (hpart : ∀ a < 62, ∀ args rets, C (shakePartNames.getD a 0) args rets →
      MeaningShakeLevelsIf (partLevels a) (partBits a) rd args rets)
    (hsame : ∀ args rets, C fn_idx% «pcs_same_digest» args rets → MeaningPcsSameDigest args rets)
    {rets : List E} (h : Stmt.HoldsList C rd σ (pcsPathT c w) False (fun rs ↦ rs = rets)) :
    MeaningPcsPath c w cd rd (ppParams.map σ) rets := by
  obtain ⟨hB, hr⟩ := pcsPathT_holds h
  refine ⟨hr, fun j ws folds q row wins fold hpre ↦ ?_⟩
  unfold pcsPathA at hB
  by_cases h2 : c < 2
  · rw [ite_eq_left h2] at hB
    obtain ⟨hWk, hwins⟩ := ppReach_walk hB hpre
    obtain ⟨sibs, hW⟩ := hwalk hWk _ q hpre.node hwins
    exact ⟨_, rfl, rfl, rfl, ppReach_sound hκ hrd h2 hw4 hcd8 hB hpre hW 0⟩
  · rw [ite_eq_right h2] at hB
    by_cases h3 : c = 2
    · subst h3
      rw [ite_eq_left rfl] at hB
      exact ⟨_, rfl, rfl, rfl, ppSame_sound hrd hw4 hcd8 hB hpre 0⟩
    · rw [ite_eq_right h3] at hB
      obtain ⟨d, rfl⟩ : ∃ d, c = 3 + d := ⟨c - 3, by omega⟩
      rw [Nat.add_sub_cancel_left] at hB
      have hd : d < qw * w := by rw [qw_eq]; omega
      obtain ⟨o, -, -, hwins, hk⟩ := ppMerge_at hκ hrd hw4 hd hcd8 hsame hB hpre
      obtain ⟨s1, hW1⟩ := hwalk (ppMerge_parts hB).2.2.2.1 _ q hpre.node hwins
      obtain ⟨h0, h1⟩ := hk s1 hW1
      by_cases hb0 : ppB d = 0
      · exact ⟨_, rfl, rfl, rfl, h0 hb0⟩
      · obtain ⟨a, ha, -, hlv, -, hcall, hnode, hfin⟩ := h1 hb0
        obtain ⟨run, hrun, hm⟩ := hpart a ha _ _ hcall
        obtain ⟨s2, hl2, hr2⟩ := hm _ hnode
        cases hrun
        exact ⟨_, rfl, rfl, rfl, hfin s2 (hl2.trans hlv) hr2⟩

/-! ## The walked path, off the frames -/

/-- **The siblings of a window walk are `wsibs`'s**, read off the frames of its calls: under a call
relation unfolding at the frame map `F`, the walk's statements walk a path's windows along
`wsibs F σ leaf c w`. -/
def WalkSibs (wsibs : FrameMap → Val → V → ℕ → ℕ → List Digest320) : Prop :=
  ∀ {C : CallRel} {rd : Reader} {σ : Val} {F : FrameMap}, UnfoldsVP coreProgram rd C F →
    ∀ {leaf wins rec : V} {w c : ℕ}, BlockOkC C rd σ (pcsWalkT leaf wins rec w c) →
    ∀ {d : Digest320} {q : ℕ}, NodeIf rd (σ leaf) d →
      (∀ i < w, LoadHolds rd (σ wins) i (gen ^ pathWindow q i)) →
      WalkedIf rd w d q (σ rec) (pwTop σ leaf c w) (wsibs F σ leaf c w)

/-- **The siblings of a `shake_part` call are `psibs`'s**, read off its frame: there are as many as
its levels, and under a call relation unfolding at the frame map `V` the returned pointer reads a
run of them. -/
def PartSibs (psibs : ℕ → ℕ → Val → List Digest320) : Prop :=
  (∀ (k levels : ℕ) (σ : Val), (psibs k levels σ).length = levels) ∧
    ∀ {rd : Reader} {C : CallRel} {V : FrameMap}, UnfoldsVP coreProgram rd C V →
      ∀ {a : ℕ}, a < 62 → ∀ {args rets : List E}, C (shakePartNames.getD a 0) args rets →
      ∃ node run : E, args = [node] ∧ rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
        RunIf rd run d (partBits a)
          (psibs (partBits a) (partLevels a) (V (shakePartNames.getD a 0) args rets))

section Witness

variable (wsibs : FrameMap → Val → V → ℕ → ℕ → List Digest320)
  (psibs : ℕ → ℕ → Val → List Digest320)

/-- The arm of the part's dispatch, at a tie `d` levels below the cap's leaves: the exponent of its
selector. -/
noncomputable def partArm (d w : ℕ) (σ : Val) : ℕ :=
  genLog (σ (.n (ppPartV (ppB d) (ppMergeX d w))))

/-- The siblings of the part of the window where the paths part, off the frame of its `shake_part`
call: none at bit `0`. -/
noncomputable def partSibs (d w : ℕ) (V : FrameMap) (σ : Val) : List Digest320 :=
  if ppB d = 0 then []
  else psibs (partBits (partArm d w σ)) (partLevels (partArm d w σ))
    (V (shakePartNames.getD (partArm d w σ) 0)
      [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
      [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))])

/-- The siblings of the levels a path of tie `c` hashes, off the frames of its calls. -/
noncomputable def pathSibs (c w : ℕ) (V : FrameMap) (σ : Val) : List Digest320 :=
  if c < 2 then wsibs V σ ppLeaf (ppReachK c) w
  else if c = 2 then []
  else wsibs V σ ppLeaf (ppMergeK (c - 3)) (ppI w (c - 3)) ++ partSibs psibs (c - 3) w V σ

/-- **The walked path read off a frame of `pcs_path`**: the walked path of the guest's cells
(`pathOf`), its siblings those of its calls, its owner the exponent of the hinted word. -/
noncomputable def pathWitnessOf (c w : ℕ) (_rd : Reader) (V : FrameMap) (σ : Val) (q : ℕ)
    (row : List K) : Walked :=
  pathOf w c (genLog (σ (.n (ppOwner (c - 3))))) q row (pathSibs wsibs psibs c w V σ)

variable {wsibs psibs}

/-- **`pcs_path` is sound at a frame**, its walked path read off the frames. -/
theorem pcsPath_bodySound (hWS : WalkSibs wsibs) (hPS : PartSibs psibs) :
    PathBodySound (pathWitnessOf wsibs psibs) := by
  intro c w cd _ hw4 hc _ hcd8 κ L hκ rd hrd C V hU hLe σ rets h
  have hsame : ∀ args rets, C fn_idx% «pcs_same_digest» args rets →
      MeaningPcsSameDigest args rets := fun args rets hc ↦ pcs_same_digest_holds (hLe _ _ _ hc)
  obtain ⟨hB, hr⟩ := pcsPathT_holds h
  refine ⟨hr, fun j ws folds q row wins fold hpre ↦ ⟨rfl, rfl, rfl, ?_⟩⟩
  unfold pathWitnessOf pathSibs
  unfold pcsPathA at hB
  by_cases h2 : c < 2
  · rw [ite_eq_left h2] at hB ⊢
    obtain ⟨hWk, hwins⟩ := ppReach_walk hB hpre
    exact ppReach_sound hκ hrd h2 hw4 hcd8 hB hpre (hWS hU hWk hpre.node hwins) _
  · rw [ite_eq_right h2] at hB ⊢
    by_cases h3 : c = 2
    · subst h3
      rw [ite_eq_left rfl] at hB ⊢
      exact ppSame_sound hrd hw4 hcd8 hB hpre _
    · rw [ite_eq_right h3] at hB ⊢
      obtain ⟨d, rfl⟩ : ∃ d, c = 3 + d := ⟨c - 3, by omega⟩
      rw [Nat.add_sub_cancel_left] at hB ⊢
      have hd : d < qw * w := by rw [qw_eq]; omega
      obtain ⟨o, hoj, hown, hwins, hk⟩ := ppMerge_at hκ hrd hw4 hd hcd8 hsame hB hpre
      rw [hown, genLog_gen_pow (hoj.trans hpre.lt)]
      obtain ⟨h0, h1⟩ := hk _ (hWS hU (ppMerge_parts hB).2.2.2.1 hpre.node hwins)
      unfold partSibs
      by_cases hb0 : ppB d = 0
      · rw [ite_eq_left hb0]
        exact h0 hb0
      · rw [ite_eq_right hb0]
        obtain ⟨a, ha, hsel, hlv, -, hcall, hnode, hfin⟩ := h1 hb0
        have ea : partArm d w σ = a := by
          rw [partArm, hsel, genLog_gen_pow (by unfold ordG; omega)]
        rw [ea]
        obtain ⟨node, run, hargs, hrets, hrunS⟩ := hPS.2 hU ha hcall
        cases hargs
        cases hrets
        exact hfin _ (by rw [hPS.1, hlv]) (hrunS _ hnode)

end Witness

end

end LeanVM.Guest.B1.Pcs
