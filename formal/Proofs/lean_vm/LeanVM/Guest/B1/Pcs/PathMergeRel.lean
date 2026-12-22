/-
  LeanVM.Guest.B1.Pcs.PathMergeRel

  `pcs_path` on the relation, for a path that parts from the path before below the cap.
-/

module

public import LeanVM.Guest.B1.Pcs.PathMergeComplete2
public import LeanVM.Guest.B1.Pcs.PathReachRel
import LeanVM.Guest.B1.Pcs.PathMerge
import LeanVM.Guest.B1.Pcs.ShakeBody
import LeanVM.Guest.B1.Pcs.ShakeComplete
import LeanVM.Guest.B1.Pcs.SameDigest
import LeanVM.Guest.Value.Bits

/-!
# A merged path, on the relation

* `ppMerge_rel_of`: `pcs_path` at a tie `3 + d` has its call on the relation, at the honest frame
  (`ppMergeVal`), where the memory holds the call's loads and the `shake` calls are on the
  relation; `pcs_same_digest`'s is (`pcs_same_digest_complete`);
* `partRun_node`: the node above the part's levels lies in the part's run;
* **`ppMerge_rel`**: so does it for the `j`-th walked path of a walk that passes the guest's
  checks (`WalkOk`), on a memory that holds the record chain (`ChainHeld`), the runs of the path's
  own call (`OwnRunsHeld`) and the split tables. The tie's check gives the path before and the
  owner, earlier paths from which the position parts at the tie's level; the owner hashes that
  level, so its record holds the run of the parting window and its sibling there, which is the
  path's node (`Walked.TieOk`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {rd : Reader}

/-- **`pcs_path` at a tie `3 + d`, on the relation, from its loads and its `shake` calls**, at its
honest frame. -/
theorem ppMerge_rel_of {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {M : MergeV} (hw1 : 1 ≤ M.w)
    (hw4 : M.w ≤ 4) (hd : M.d < qw * M.w) (hoj : M.o < M.j) (hj : M.j ≤ 2 ^ κ)
    (hrest : M.rest ≤ M.d) (hbit : pathWindow M.q (ppI M.w M.d) / 2 ^ ppB M.d % 2 = 1)
    (hwalk : ∀ v < ppI M.w M.d, coreProgram.Rel rd
      (shakeWindowNames.getD (pathWindow M.q v) 0)
      [if v = 0 then M.leaf else M.run (v - 1) * gen ^ pcsTop] [M.run v])
    (hpart : ppB M.d ≠ 0 → coreProgram.Rel rd
      (shakePartNames.getD (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) 0) [M.top]
      [M.prun])
    (hL : LoadsHeld rd (ppMergeLoads M)) :
    coreProgram.Rel rd (pcsPathName (3 + M.d) M.w) M.args [0] := by
  obtain ⟨f, hf, hp, hb⟩ := pcsPath_shape hw1 hw4 (c := 3 + M.d) (by
    rw [qw_eq] at hd
    omega)
  refine (rel_iff_sem hf _ _).mpr ⟨ppMergeVal rd M, ?_, ?_⟩
  · rw [hp]
    exact ppMergeVal_params rd M
  · rw [hb]
    exact ppMerge_holds hκ hlow (ppMergeVal_at rd M) hd hw4 hoj hj hrest hbit hwalk hpart
      (pcs_same_digest_complete rd M.node) hL

/-- **The node above a part's levels lies in the part's run**: for a walked path that hashes `b`
levels of window `v`, `b < QW`, its node there lies `PCS_BLK · b` cells into the run of the part's
call. -/
theorem partRun_node {cap : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop} {depth height j : ℕ}
    {ws : List Walked} {p : Walked} (hok : p.Ok treeHash cap flag depth height ws j) {v b : ℕ}
    (hb : b < qw) (hlen : p.siblings.length = qw * v + b) {run : E}
    (hrun : ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v % 2 ^ b) b
      (p.nodes.getD (qw * v) default) (p.siblings.drop (qw * v)))) :
    NodeAt rd (run * gen ^ (pcsBlk * b)) (p.nodes.getD (qw * v + b) default) := by
  have hb6 : b ≤ 6 := Nat.le_of_lt hb
  have hl : (p.siblings.drop (qw * v)).length = b := by
    rw [List.length_drop, hlen]
    omega
  have h := (runAt_shakeRunW hl hb6 hrun).1 b (le_of_eq hl.symm)
  rw [hok.window_node (v := v) (r := b) (by rw [← hok.siblings, hlen]) hb.le,
    List.take_of_length_le (by rw [hl]; exact hb.le),
    climbNode_low _ _ (le_refl b) (Nat.mod_mod _ _).symm]
  exact h

/-- **`pcs_path` at a tie `3 + d`**, the `j`-th walked path `p` of a level of `w` windows: on a
memory defined below `2^κ`, `6 ≤ κ`, `j ≤ 2^κ`, that holds the record chain, the runs of the
path's own call and the split tables. -/
theorem ppMerge_rel {κ w cd j d : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) (hw1 : 1 ≤ w)
    (hw4 : w ≤ 4) {links tabs cap flags leaf : E} {ws : List Walked} {folds : List E}
    {p : Walked} (hp : ws[j]? = some p) (hchain : ChainHeld rd w cd links ws folds)
    {capf : ℕ → ℕ → Digest320} {flagf : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flagf (qw * w) (qw * w + cd) ws)
    (hown : OwnRunsHeld rd (pathRecPtr links j) p)
    (hleaf : LoadHolds rd (pathRecPtr links j) recLeaf leaf) (hsplit : SplitTabs rd tabs)
    (hj : j ≤ 2 ^ κ) (htie : p.tie = .level d) :
    coreProgram.Rel rd (pcsPathName (3 + d) w)
      [leaf, pathRecPtr links j, links * gen ^ (pcsRec * j), links, gen ^ j, tabs, cap, flags]
      [0] := by
  have hok := hwalk j p hp
  obtain ⟨wins, hrec, hsl, hwinsH, hleafN⟩ := ownRecord hchain hp hleaf
  -- the tie: the path before and the owner
  have hT := hok.tie
  rw [htie] at hT
  obtain ⟨hd, pp, po, hbef, hpartsP, hoj, hpo, hhashO, hpartsO, hsibO⟩ := hT
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := by
    rcases j with _ | k
    · cases (show (none : Option Walked) = some pp from hbef)
    · exact ⟨k, rfl⟩
  have hbef' : ws[k]? = some pp := hbef
  obtain ⟨pwins, pleaf, hprec, -, hpw, -⟩ := chainHeld_at hchain hbef'
  obtain ⟨owins, oleaf, horec, hslO, how, -⟩ := chainHeld_at hchain hpo
  obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
  have hbq6 : ppB d < 6 := hbq
  have hh0 : p.tie.hashed (qw * w) = qw * w - 1 - d := by
    rw [htie]
    rfl
  have hh : p.tie.hashed (qw * w) = qw * ppI w d + ppB d := hh0.trans hlev.symm
  have hslen : p.siblings.length = qw * ppI w d + ppB d := hsl.trans hh
  rw [← hlev] at hsibO hhashO
  have hbit := (partsAt_window hbq
    (show PartsAt (qw * ppI w d + ppB d) pp.leafIndex p.leafIndex by
      rw [hlev]
      exact hpartsP)).1
  -- the owner's run of the parting window, and its sibling there: the path's node
  have hlO : qw * ppI w d + ppB d < po.siblings.length := by
    rw [hslO]
    exact hhashO
  obtain ⟨orun, horun, hsibR⟩ := horec.sibAt_merge hlO hbq
  rw [← List.getD_eq_getElem _ default hlO, hsibO] at hsibR
  have hrestO : qw * w - po.siblings.length ≤ d := by omega
  have hrestP : qw * w - p.siblings.length = d + 1 := by omega
  have hrestL := hrec.rest
  rw [hrestP] at hrestL
  -- the walked windows' runs
  have H : ∀ v, ∃ run : E, v < ppI w d → LoadHolds rd (pathRecPtr links (k + 1)) v run ∧
      ReadsAt rd run (shakeRunW (pathWindow p.leafIndex v) qw (p.nodes.getD (qw * v) default)
        ((p.siblings.drop (qw * v)).take qw)) := fun v ↦ by
    by_cases hv : v < ppI w d
    · obtain ⟨run, h1, h2⟩ := hown.1 v (by
        have h1 : qw * (v + 1) ≤ qw * ppI w d := Nat.mul_le_mul_left qw hv
        rw [Nat.mul_succ] at h1
        omega)
      exact ⟨run, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hv⟩
  choose run hrun using H
  obtain ⟨htop, hcall⟩ := ownWalk hok (n := ppI w d) (by omega) hleafN
    fun v hv ↦ (hrun v hv).2
  -- the part's run
  obtain ⟨prun, hprun⟩ : ∃ prun : E, ppB d ≠ 0 →
      LoadHolds rd (pathRecPtr links (k + 1)) (ppI w d) prun ∧
      ReadsAt rd prun (shakeRunW (pathWindow p.leafIndex (ppI w d) % 2 ^ ppB d) (ppB d)
        (p.nodes.getD (qw * ppI w d) default) (p.siblings.drop (qw * ppI w d))) := by
    by_cases hb : ppB d = 0
    · exact ⟨0, fun h ↦ absurd hb h⟩
    · obtain ⟨prun, h1, h2⟩ := hown.2 (ppI w d) (ppB d) (Nat.pos_of_ne_zero hb) hbq hslen
      exact ⟨prun, fun _ ↦ ⟨h1, h2⟩⟩
  have hlenP : (p.siblings.drop (qw * ppI w d)).length = ppB d := by
    rw [List.length_drop, hslen]
    omega
  -- the part's call
  have hpartC : ppB d ≠ 0 → coreProgram.Rel rd
      (shakePartNames.getD (partArmOf (ppB d) (pathWindow p.leafIndex (ppI w d))) 0)
      [if ppI w d = 0 then leaf else run (ppI w d - 1) * gen ^ pcsTop] [prun] := fun hb ↦ by
    obtain ⟨ha62, hlv, hbits⟩ := partArmOf_part hb hbq6 hbit
    obtain ⟨f, hf, hp', hb'⟩ := shake_part_fn ha62
    have hrunW := (hprun hb).2
    have hK : IsInK prun := (hrunW 0 (by rw [length_shakeRunW]; decide)).1
    rw [hlv, hbits] at hb'
    exact shakeLevels_rel hf hp' hb' hlenP (htop (ppI w d) le_rfl)
      (frameAddr_of_readsAt (Nat.pos_of_ne_zero hb) hbq6.le hrunW hK)
  -- the path's node at the parting level, behind its pointer
  have hnode : ∀ t < 3, LoadHolds rd
      (if ppB d = 0 then (if ppI w d = 0 then leaf else run (ppI w d - 1)) else prun)
      (ppNodeOff d w + t)
      ((digestOdd (p.nodes.getD (qw * ppI w d + ppB d) default)).getD t 0) := fun t ht ↦ by
    unfold ppNodeOff
    by_cases hb : ppB d = 0
    · have hN := htop (ppI w d) le_rfl
      rw [ite_eq_left hb, ite_eq_left hb, hb, Nat.add_zero]
      unfold pwTopOff
      by_cases hi0 : ppI w d = 0
      · rw [ite_eq_left hi0] at hN
        rw [ite_eq_left hi0, ite_eq_left hi0, Nat.zero_add]
        exact hN.load ht
      · rw [ite_eq_right hi0] at hN
        rw [ite_eq_right hi0, ite_eq_right hi0]
        exact hN.load_add ht
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact (partRun_node hok hbq hslen (hprun hb).2).load_add ht
  exact ppMerge_rel_of hκ hlow
    (M := {
      d := d, w := w, cd := cd, j := k + 1, o := p.owner,
      rest := qw * w - po.siblings.length, q := p.leafIndex, qp := pp.leafIndex,
      qo := po.leafIndex, leaf := leaf, rc := pathRecPtr links (k + 1),
      prev := links * gen ^ (pcsRec * (k + 1)), links := links, tabs := tabs, cap := cap,
      flags := flags, wins := wins, pwins := pwins, owins := owins, orun := orun,
      node := p.nodes.getD (qw * ppI w d + ppB d) default, run := run, prun := prun })
    hw1 hw4 hd hoj hj hrestO hbit hcall hpartC
    (ppMergeLoads_held hd hok.lt (hwalk k pp hbef').lt (hwalk p.owner po hpo).lt hpartsP hpartsO
      hsplit hrec.wins hwinsH hprec.wins hpw horec.rest horec.wins how
      (fun v hv ↦ (hrun v hv).1) (fun hb ↦ (hprun hb).1) horun hnode hsibR hrestL)

end

end LeanVM.Guest.B1.Pcs
