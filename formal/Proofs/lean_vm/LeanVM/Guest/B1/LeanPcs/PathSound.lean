/-
  LeanVM.Guest.B1.LeanPcs.PathSound

  `lean_pcs_path`'s soundness, what its shapes share: the body, and a path that parts below the cap.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathCommon
import LeanVM.Guest.B1.LeanPcs.PathMerge

/-!
# `lean_pcs_path`'s body, and a path that parts below the cap

* `leanPcsPathT_holds`: `lean_pcs_path`'s body holds exactly when its statements before the return do, and
  it returns `0`;
* `ppMerge_at`: `lean_pcs_merge` with its part's dispatch, the part's run a hypothesis.

`pathBodySound` (`PathWitness.lean`) is the function's soundness, at the walked path the witness
reads off the frames.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The body -/

theorem ppPartedT_flat (owins : V) (i above b n : ℕ) :
    (ppPartedT owins i above b n).all flatCb = true := by
  simp [ppPartedT, flatCb]

theorem ppReachT_flat (c w : ℕ) : (ppReachT c w).all flatCb = true := by
  unfold ppReachT
  split <;> simp [flatCb, leanPcsWalkT_flat]

theorem ppSameT_flat (w : ℕ) : (ppSameT w).all flatCb = true := by
  simp [ppSameT, flatCb]

theorem ppOwnerT_flat (d w : ℕ) : (ppOwnerT d w).all flatCb = true := by
  simp [ppOwnerT, ppOwnerHint, ppOwnerA, flatCb, ppPartedT_flat]

theorem ppPartT_flat (d w : ℕ) : (ppPartT d w).all flatCb = true := by
  unfold ppPartT ppPartQ ppPartD ppPartArg
  split_ifs <;> simp [flatCb]

theorem ppMergeT_flat (d w : ℕ) : (ppMergeT d w).all flatCb = true := by
  simp [ppMergeT, flatCb, ppPartedT_flat, ppOwnerT_flat, leanPcsWalkT_flat, ppPartT_flat]

theorem leanPcsPathA_flat (c w : ℕ) : FlatC (leanPcsPathA c w) := by
  refine flatC_of_all ?_
  unfold leanPcsPathA
  split_ifs
  · exact ppReachT_flat c w
  · exact ppSameT_flat w
  · exact ppMergeT_flat (c - 3) w

/-- **`lean_pcs_path`'s body**: its statements before the return hold, and it returns `0`. -/
theorem leanPcsPathT_holds {c w : ℕ} {rets : List E}
    (h : Stmt.HoldsList C rd σ (leanPcsPathT c w) False (fun rs ↦ rs = rets)) :
    BlockOkC C rd σ (leanPcsPathA c w) ∧ rets = [0] := by
  unfold leanPcsPathT at h
  rw [holdsList_append, holdsList_flatC (leanPcsPathA_flat c w)] at h
  obtain ⟨hB, h0, hr⟩ := h
  have h0' : σ (.n (ppRet c w)) = word 0 0 := h0
  have hr' : [σ (.n (ppRet c w))] = rets := hr
  rw [← hr', h0', word_zero]
  exact ⟨hB, rfl⟩

/-! ## A path that parts below the cap, with its part -/

/-- **`lean_pcs_merge` with its part's dispatch.** The owner is an earlier path, `g^o` the hinted word.
The walk reads the windows it hashes. From the window walk along `s1`: at bit `0` the path of the
siblings `s1`; else the part's dispatch calls `shake_part`'s arm `a` of `b` levels, at the window's
bits below `b`, on the pointer to the node above the walked windows, `g^a` the selector, and from
its run along `s2` the path of the siblings `s1 ++ s2`. -/
theorem ppMerge_at (hκ : κ ≤ 32) (hrd : rd = L.read) {d w cd : ℕ} (hw4 : w ≤ 4)
    (hd : d < qw * w) (hcd8 : cd ≤ 8)
    (hsame : ∀ args rets, C fn_idx% «lean_pcs_same_digest» args rets → MeaningLeanPcsSameDigest args rets)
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

end

end LeanVM.Guest.B1.LeanPcs
