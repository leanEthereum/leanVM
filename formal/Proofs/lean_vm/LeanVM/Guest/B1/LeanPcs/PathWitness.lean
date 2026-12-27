/-
  LeanVM.Guest.B1.LeanPcs.PathWitness

  `lean_pcs_path` is sound at the walked path the witness reads off its frame.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathSpec
public import LeanVM.Guest.B1.LeanPcs.Witness
import LeanVM.Guest.B1.LeanPcs.PathSound
import LeanVM.Guest.B1.LeanPcs.PathReach
import LeanVM.Guest.B1.LeanPcs.PathMerge
import LeanVM.Guest.B1.LeanPcs.SameDigest
import LeanVM.Guest.B1.LeanPcs.Walk
import LeanVM.Guest.B1.LeanPcs.Shake
import LeanVM.Guest.B1.Opening.QueriesFlat

/-!
# `lean_pcs_path`, sound at the witness's walked path

The witness reads a walked path off `lean_pcs_path`'s frame and the frames of its `shake_window` and
`shake_part` calls (`pathWitness`). Under the body's statements and `PathPre` it is the walked path
of the guest's cells (`pathOf`) that `lean_pcs_same`, `lean_pcs_reach` and `lean_pcs_merge` are sound at:

* `FramesAlong d q fs sibs`: the frames `fs` hash a path from the node `d` at the position `q`
  along `sibs`. Their hinted siblings are `sibs`, the nodes above their levels are the path's, and
  the first frame starts from `d`. `FramesAlong.snoc` adds a frame whose nodes are a climb from the
  node above the frames before.
* `walkFrames_along`: the frames of a window walk, along the walk's siblings (`pwSibs`).
* `pathWitness_eq`: the witness's path is `pathOf` at an owner and siblings, where its frames are
  along the siblings and its leaf's node is the row's when it hashes no level.
* **`pathBodySound`**: `PathBodySound pathWitness`. The owner's exponent is read by `idxLog`,
  right below `512` (`PathPre.small`), and each dispatch's arm by `logGT`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.Fast (logGT)
open _root_.LeanPcs

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-! ## Frames along a path -/

/-- **The frames `fs` hash a path from the node `d` at the position `q` along `sibs`**: their
hinted siblings are `sibs`, the nodes above their levels are the path's, and the first frame starts
from `d`. -/
def FramesAlong (d : Digest320) (q : ℕ) (fs : List (ℕ × ℕ × Val)) (sibs : List Digest320) :
    Prop :=
  fs.flatMap (fun f ↦ frameSibs f.1 f.2.1 f.2.2) = sibs ∧
    fs.flatMap (fun f ↦ frameNodes f.1 f.2.1 f.2.2) =
      (List.range sibs.length).map (fun l ↦ climbNode d q sibs (l + 1)) ∧
    ∀ f ∈ fs.head?, frameNodeIn f.2.2 = d

theorem FramesAlong.nil (d : Digest320) (q : ℕ) : FramesAlong d q [] [] :=
  ⟨rfl, rfl, fun f hf ↦ absurd hf (Option.not_mem_none f)⟩

/-- **A frame more**: a frame of `levels` levels at the bits `k`, whose nodes are a climb from the
node above the frames before along its own siblings, `k` the position's bits from there on. -/
theorem FramesAlong.snoc {d : Digest320} {q : ℕ} {fs : List (ℕ × ℕ × Val)}
    {s1 : List Digest320} (h : FramesAlong d q fs s1) {k levels : ℕ} {τ : Val}
    (hn : ∀ r ≤ levels, shakeNodeIn k r τ =
      climbNode (climbNode d q s1 s1.length) k (frameSibs k levels τ) r)
    (hk : k % 2 ^ levels = q / 2 ^ s1.length % 2 ^ levels) :
    FramesAlong d q (fs ++ [(k, levels, τ)]) (s1 ++ frameSibs k levels τ) := by
  obtain ⟨hS, hN, hF⟩ := h
  refine ⟨?_, ?_, fun f hf ↦ ?_⟩
  · rw [List.flatMap_append, hS, List.flatMap_singleton]
  · rw [List.flatMap_append, hN, List.flatMap_singleton, frameNodes_eq, List.length_append,
      length_frameSibs, List.range_add, List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun l hl ↦ ?_)
      (List.map_congr_left fun r hr ↦ ?_)
    · exact (climbNode_prefix d q s1 _ (List.mem_range.mp hl)).symm
    · show shakeNodeIn k (r + 1) τ =
        climbNode d q (s1 ++ frameSibs k levels τ) (s1.length + (r + 1))
      exact (hn (r + 1) (List.mem_range.mp hr)).trans
        (climbNode_split d q s1 _ (List.mem_range.mp hr) hk).symm
  · cases fs with
    | nil =>
      obtain rfl : s1 = [] := hS.symm
      have hf' : some (k, levels, τ) = some f := hf
      obtain rfl := Option.some.inj hf'
      show frameNodeIn τ = d
      rw [frameNodeIn_eq k τ, hn 0 (Nat.zero_le _)]
      exact (climbNode_zero _ k _).trans (climbNode_zero d q [])
    | cons g t => exact hF f hf

/-! ## The frames of a window walk -/

/-- A window of a walk, at a position whose window lies at `wins`: the word it dispatches on is the
window's, in the exponent, and it calls that arm of `shake_window`. -/
theorem pwWin_call {leaf wins rec : V} {c v q : ℕ}
    (hW : BlockOkC C rd σ (pwWinT leaf wins rec c v))
    (hw : LoadHolds rd (σ wins) v (gen ^ pathWindow q v)) :
    σ (.n (pwAt c v)) = gen ^ pathWindow q v ∧
      C (shakeWindowNames.getD (pathWindow q v) 0) [σ (pwUp leaf c v)] [σ (.n (pwRun c v))] := by
  have hl : LoadHolds rd (σ wins) v (σ (.n (pwAt c v))) :=
    hW.atom (a := .load _ _ _) (by simp [pwWinT])
  have hx := loadHolds_unique hl hw
  obtain ⟨j, hj, hxj, hcall⟩ := hW.dispatch (x := .n (pwAt c v)) (fs := shakeWindowNames)
    (args := [pwUp leaf c v]) (rets := [.n (pwRun c v)]) (by simp [pwWinT])
  have hj64 : j < 64 := hj
  obtain rfl : j = pathWindow q v :=
    match_arm_of_gen_pow (by omega) (by have := pathWindow_lt q v; omega) hxj hx
  rw [← List.getD_eq_getElem _ 0 hj] at hcall
  exact ⟨hx, hcall⟩

/-- **The frames of a window walk are along its siblings**: under a call relation unfolding at the
frame map `F`, a walk of `w` windows from the node `d` read through the leaf's pointer, at a
position `q` whose windows lie at `wins`. -/
theorem walkFrames_along {F : FrameMap} (hU : UnfoldsVP coreProgram rd C F) {wins rec : V} {c : ℕ}
    {d : Digest320} {q : ℕ} (hd : NodeIf rd (σ ppLeaf) d) :
    ∀ {w : ℕ}, BlockOkC C rd σ (leanPcsWalkT ppLeaf wins rec w c) →
      (∀ i < w, LoadHolds rd (σ wins) i (gen ^ pathWindow q i)) →
      FramesAlong d q (walkFrames F σ c w) (pwSibs F σ ppLeaf c w)
  | 0, _, _ => FramesAlong.nil d q
  | w + 1, h, hwins => by
    have hw' : BlockOkC C rd σ (leanPcsWalkT ppLeaf wins rec w c) := h.mono fun s hs ↦ by
      obtain ⟨_, hl, hs⟩ := List.mem_flatten.mp hs
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
      exact mem_leanPcsWalkT (Nat.lt_succ_of_lt (List.mem_range.mp hv)) hs
    have hwins' : ∀ i < w, LoadHolds rd (σ wins) i (gen ^ pathWindow q i) :=
      fun i hi ↦ hwins i (Nat.lt_succ_of_lt hi)
    have hW : BlockOkC C rd σ (pwWinT ppLeaf wins rec c w) :=
      h.mono fun s hs ↦ mem_leanPcsWalkT (Nat.lt_succ_self w) hs
    obtain ⟨hlen, htop, -⟩ := leanPcsWalk_walked hU hw' hd hwins'
    obtain ⟨hx, hcall⟩ := pwWin_call hW (hwins w (Nat.lt_succ_self w))
    have hk := pathWindow_lt q w
    obtain ⟨node, hargs, hN⟩ := shake_window_nodes hU hk hcall
    cases hargs
    have hl1 : logGT (σ (.n (pwAt c w))) (2 ^ qw) = pathWindow q w := by
      rw [hx]
      exact logGT_gen_pow hk (by decide)
    have hl2 : logGT (σ (.n (pwAt c w))) 64 = pathWindow q w := hl1
    have e1 : walkFrames F σ c (w + 1) = walkFrames F σ c w ++
        [(logGT (σ (.n (pwAt c w))) (2 ^ qw), qw,
          F (shakeWindowNames.getD (logGT (σ (.n (pwAt c w))) (2 ^ qw)) 0) [σ (pwUp ppLeaf c w)]
            [σ (.n (pwRun c w))])] := by
      simp only [walkFrames, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have e2 : pwSibs F σ ppLeaf c (w + 1) = pwSibs F σ ppLeaf c w ++
        frameSibs (logGT (σ (.n (pwAt c w))) 64) 6
          (F (shakeWindowNames.getD (logGT (σ (.n (pwAt c w))) 64) 0) [σ (pwUp ppLeaf c w)]
            [σ (.n (pwRun c w))]) := by
      simp only [pwSibs, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
    rw [e1, e2]
    simp only [hl1, hl2]
    refine (walkFrames_along hU hd hw' hwins').snoc (levels := qw) (fun r hr ↦ ?_) ?_
    · rw [hlen]
      exact hN _ (by rw [pwUp_eq hW]; exact htop) r hr
    · rw [hlen, pathWindow, Nat.mod_mod]

/-! ## The witness's path is the path of the guest's cells -/

theorem map_range_succ {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range (n + 1)).map f = f 0 :: (List.range n).map fun l ↦ f (l + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- **The walked path of the guest's cells, written out**: its siblings are those given, and its
nodes are its leaf's then the path's node above each level. -/
theorem pathOf_eq {w c o q : ℕ} {row : List K} {sibs : List Digest320}
    (hs : sibs.length = (Tie.ofCode c).hashed (qw * w)) :
    pathOf w c o q row sibs = ⟨q, row, Tie.ofCode c, o, sibs, leafDigest row ::
      (List.range sibs.length).map (fun l ↦ climbNode (leafDigest row) q sibs (l + 1))⟩ := by
  have hn : ∀ k ≤ sibs.length,
      LeanPcs.ownAt treeHash ⟨q, row, sibs⟩ k = climbNode (leafDigest row) q sibs k :=
    fun k hk ↦ ownAt_eq_climb treeHash ⟨q, row, sibs⟩ k hk
  have hl :
      ((List.range sibs.length).map fun l ↦ LeanPcs.ownAt treeHash ⟨q, row, sibs⟩ (l + 1)) =
        (List.range sibs.length).map (fun l ↦ climbNode (leafDigest row) q sibs (l + 1)) :=
    List.map_congr_left fun l hl ↦ hn (l + 1) (List.mem_range.mp hl)
  show (⟨q, row, Tie.ofCode c, o, sibs.take ((Tie.ofCode c).hashed (qw * w)),
    (List.range ((Tie.ofCode c).hashed (qw * w) + 1)).map
      (LeanPcs.ownAt treeHash ⟨q, row, sibs⟩)⟩ : Walked) = _
  rw [← hs, List.take_length, map_range_succ, hl, hn 0 (Nat.zero_le _), climbNode_zero]

/-- **The witness's path is the walked path of the guest's cells**, at the owner `o` and the
siblings `sibs`: where the hinted owner's exponent is `o`, the path's frames are along `sibs` from
the row's leaf, and, when it hashes no level, the cells the body loads are the leaf's node's. -/
theorem pathWitness_eq {c w : ℕ} {V : FrameMap} {q o : ℕ} {row : List K}
    {sibs : List Digest320} (hs : sibs.length = (Tie.ofCode c).hashed (qw * w))
    (ho : (if 3 ≤ c then idxLog (σ (.n (ppOwner (c - 3)))) else 0) = o)
    (hfs : FramesAlong (leafDigest row) q (pathFrames V σ c w) sibs)
    (h0 : sibs = [] → pathLeafNode σ c w = leafDigest row) :
    pathWitness c w rd V σ q row = pathOf w c o q row sibs := by
  obtain ⟨hS, hN, hF⟩ := hfs
  rw [pathOf_eq hs, ← hN]
  subst hS ho
  simp only [pathWitness]
  generalize pathFrames V σ c w = fs at hF h0 ⊢
  cases fs with
  | nil => rw [← h0 rfl]
  | cons f t => rw [← hF f (by simp)]

/-! ## The cells the body loads where it hashes no level -/

/-- `lean_pcs_same` loads the leaf's node's cells through the leaf's pointer. -/
theorem ppSame_leaf {w : ℕ} (hB : BlockOkC C rd σ (ppSameT w)) :
    ∀ i < 3, LoadHolds rd (σ ppLeaf) i (σ (.n (ppSameA w + 3 + 2 * i))) := by
  unfold ppSameT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨-, hleaf⟩, -⟩ := hB
  exact fun i hi ↦ hleaf.atom (a := .load (.n (ppSameA w + 3 + 2 * i)) ppLeaf i)
    (mem_range_blocks hi (by simp))

/-- `lean_pcs_merge` loads the cells of the path's node at the parting level. -/
theorem ppMerge_node {d w : ℕ} (hB : BlockOkC C rd σ (ppMergeT d w)) :
    ∀ i < 3, LoadHolds rd (σ (ppNodeV d w)) (ppNodeOff d w + i)
      (σ (.n (ppMergeY d w + 1 + i))) := by
  unfold ppMergeT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨-, hNodes⟩, -⟩ := hB
  exact fun i hi ↦ hNodes.atom
    (a := .load (.n (ppMergeY d w + 1 + i)) (ppNodeV d w) (ppNodeOff d w + i))
    (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-! ## The statement -/

/-- **`lean_pcs_path` is sound at a frame, at the walked path the witness reads off it.** -/
public theorem pathBodySound : PathBodySound pathWitness := by
  intro c w cd hw1 hw4 hc _ hcd8 κ L hκ rd hrd C V hU hLe σ rets h
  have hsame : ∀ args rets, C fn_idx% «lean_pcs_same_digest» args rets →
      MeaningLeanPcsSameDigest args rets := fun args rets hc ↦ lean_pcs_same_digest_holds (hLe _ _ _ hc)
  obtain ⟨hB, hr⟩ := leanPcsPathT_holds h
  refine ⟨hr, fun j ws folds q row wins fold hpre ↦ ⟨rfl, rfl, rfl, ?_⟩⟩
  unfold leanPcsPathA at hB
  by_cases h2 : c < 2
  · -- a path hashed whole: its windows' frames
    rw [ite_eq_left h2] at hB
    obtain ⟨hWk, hwins⟩ := ppReach_walk hB hpre
    have hW := leanPcsWalk_walked hU hWk hpre.node hwins
    have hh : (Tie.ofCode c).hashed (qw * w) = qw * w := by
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · rfl
      · rfl
    have e := pathWitness_eq (rd := rd) (o := 0) (hW.1.trans hh.symm) (ite_eq_right (by omega))
      (by rw [pathFrames, ite_eq_left h2]; exact walkFrames_along hU hpre.node hWk hwins)
      (fun he ↦ by
        have hl := hW.1
        rw [he, List.length_nil, qw_eq] at hl
        exfalso
        omega)
    rw [e]
    exact ppReach_sound hκ hrd h2 hw4 hcd8 hB hpre hW 0
  · rw [ite_eq_right h2] at hB
    by_cases h3 : c = 2
    · -- the position of the path before: no frame, the leaf's cells loaded
      subst h3
      rw [ite_eq_left rfl] at hB
      have hl := ppSame_leaf hB
      have e := pathWitness_eq (rd := rd) (V := V) (σ := σ) (c := 2) (w := w) (o := 0) (q := q)
        (row := row) (sibs := []) rfl (ite_eq_right (by decide))
        (show FramesAlong (leafDigest row) q [] [] from FramesAlong.nil _ _)
        (fun _ ↦ by
          rw [pathLeafNode, ite_eq_left rfl]
          exact nodeOfCells_eq (hpre.node.cells (hl 0 (by decide)) (hl 1 (by decide))
            (hl 2 (by decide))))
      rw [e]
      exact ppSame_sound hrd hw4 hcd8 hB hpre 0
    · -- a path that parts below the cap: its walked windows' frames, then the part's
      rw [ite_eq_right h3] at hB
      obtain ⟨d, rfl⟩ : ∃ d, c = 3 + d := ⟨c - 3, by omega⟩
      rw [Nat.add_sub_cancel_left] at hB
      have hd : d < qw * w := by rw [qw_eq]; omega
      obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
      have hh : (Tie.ofCode (3 + d)).hashed (qw * w) = qw * w - 1 - d := by
        rw [Nat.add_comm]
        rfl
      obtain ⟨o, hoj, hown, hwins, hk⟩ := ppMerge_at hκ hrd hw4 hd hcd8 hsame hB hpre
      have hWk := (ppMerge_parts hB).2.2.2.1
      have hW1 := leanPcsWalk_walked hU hWk hpre.node hwins
      have hF1 := walkFrames_along hU hpre.node hWk hwins
      obtain ⟨hno, hpt⟩ := hk _ hW1
      have ho512 : o < 512 := lt_trans hoj hpre.small
      have hg : Main.gLog (gen ^ o) = o := Main.gLog_gen_pow (lt_trans ho512 (by decide))
      have ho : (if 3 ≤ 3 + d then idxLog (σ (.n (ppOwner (3 + d - 3)))) else 0) = o := by
        rw [ite_eq_left (Nat.le_add_right 3 d), Nat.add_sub_cancel_left, hown,
          idxLog_eq_gLog (by rw [hg]; exact ho512), hg]
      have hpf : pathFrames V σ (3 + d) w =
          walkFrames V σ (ppMergeK d) (ppI w d) ++ partFrame V σ d w := by
        rw [pathFrames, ite_eq_right h2, ite_eq_right h3, Nat.add_sub_cancel_left]
      by_cases hb0 : ppB d = 0
      · -- at bit `0`: no part
        have e := pathWitness_eq (rd := rd) (o := o)
          (sibs := pwSibs V σ ppLeaf (ppMergeK d) (ppI w d) ++ [])
          (by rw [List.length_append, hW1.1, List.length_nil, hh, ← hlev, hb0]) ho
          (by
            rw [hpf]
            unfold partFrame
            rw [ite_eq_left hb0]
            simp only [List.append_nil]
            exact hF1)
          (fun he ↦ by
            rw [List.append_nil] at he
            have hz : qw * ppI w d = 0 := by rw [← hW1.1, he, List.length_nil]
            have htop := hW1.2.1
            rw [hz, climbNode_zero] at htop
            have hl := ppMerge_node hB
            unfold ppNodeV ppNodeOff at hl
            rw [ite_eq_left hb0, ite_eq_left hb0] at hl
            rw [pathLeafNode, ite_eq_right h3, Nat.add_sub_cancel_left]
            exact nodeOfCells_eq (htop.cells (pwTop_load (hl 0 (by decide)))
              (pwTop_load (hl 1 (by decide))) (pwTop_load (hl 2 (by decide)))))
        rw [e]
        exact hno hb0
      · -- the part of the window where the paths part
        obtain ⟨a, ha, hsel, hlv, hbits, hcall, hnode, hfin⟩ := hpt hb0
        have hlog : logGT (σ (.n (ppPartV (ppB d) (ppMergeX d w)))) leanPcsPartArms = a := by
          rw [hsel]
          exact logGT_gen_pow ha (by decide)
        obtain ⟨_, _, hargs, hrets, hrun⟩ := shake_part_call hU ha hcall
        cases hargs
        cases hrets
        obtain ⟨_, hargs, hN⟩ := shake_part_nodes hU ha hcall
        cases hargs
        have hpart : partFrame V σ d w = [(partBits a, partLevels a,
            V (shakePartNames.getD a 0)
              [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
              [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))])] := by
          unfold partFrame
          rw [ite_eq_right hb0]
          simp only [hlog, apply_ite σ]
        generalize V (shakePartNames.getD a 0)
          [σ (if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6))]
          [σ (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w)))] = τ at hrun hN hpart
        have hs2 : (frameSibs (partBits a) (partLevels a) τ).length = ppB d := by
          rw [length_frameSibs, hlv]
        have hF := hF1.snoc (k := partBits a) (levels := partLevels a) (τ := τ)
          (fun r hr ↦ by rw [hW1.1]; exact hN _ hnode r hr)
          (by rw [hW1.1, hbits, hlv, pathWindow, Nat.mod_mod,
            Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hbq.le)])
        have e := pathWitness_eq (rd := rd) (o := o)
          (sibs := pwSibs V σ ppLeaf (ppMergeK d) (ppI w d) ++
            frameSibs (partBits a) (partLevels a) τ)
          (by rw [List.length_append, hW1.1, hs2, hh, hlev]) ho
          (by rw [hpf, hpart]; exact hF)
          (fun he ↦ by
            have hl := congrArg List.length he
            rw [List.length_append, hs2, List.length_nil] at hl
            exfalso
            omega)
        rw [e]
        exact hfin _ hs2 (hrun _ hnode)

end LeanVM.Guest.B1.LeanPcs
