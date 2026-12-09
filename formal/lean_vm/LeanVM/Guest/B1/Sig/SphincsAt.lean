/-
  LeanVM.Guest.B1.Sig.SphincsAt

  Each slot of `verify_lean_sphincs` at its `KECCAK` atom, of `main_loop3` or of `sp_layer`: where
  the atom is, and that its words are its command's.
-/

module

public import LeanVM.Guest.B1.Sig.XmssAt
public import LeanVM.Guest.B1.Sig.SphincsLinks
public import LeanVM.Guest.B1.Sig.SpLayerLinks
public import LeanVM.Guest.Fast.Sphincs
import LeanVM.Guest.B1.Sig.SphincsLinks0
import LeanVM.Guest.B1.Sig.SphincsLinks1
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import Mathlib.Tactic.IntervalCases

/-!
# leanSPHINCS's slots at their atoms

As for leanXMSS (`XmssAt.lean`), the links answer key statements with key commands in order. In
`sphSeg` (`main_loop3`): FORS tree `ch`'s low and high windows' `match`es are key commands
`3 + 2 ch` and `4 + 2 ch`, the top window's `match` is `11 + 2 SP_FORS_TREES`; in a low arm the
secret's row and the nodes' rows come first, in a high arm the nodes' rows, in a top arm the two
nodes' rows. In `sp_layer`'s body: the encoding's row is key command `0`, digit group `g`'s `match`
`1 + g`, the window's `match` `29`; inside, the chains' rows as in leanXMSS and node `z + 1`'s row at
`z`. `sph_slot_atom`, `sl_slot_atom`: each slot's statement at its path (`spPathS`, `slPathS`)
answers its command.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## Commands -/

theorem filter_key_prefix {X : Type} {A B : List (Cmd X)} (hA : ∀ c ∈ A, cmdKey c = true)
    (hB : ∀ c ∈ B, cmdKey c = false) : (A ++ B).filter cmdKey = A := by
  rw [List.filter_append, List.filter_eq_self.mpr hA, List.filter_eq_nil_iff.mpr fun c hc => by simp [hB c hc],
    List.append_nil]

theorem spAccCmds_key (s k : ℕ) : ∀ c ∈ spAccCmds s k, cmdKey c = false := by
  intro c hc
  simp only [spAccCmds, List.mem_filterMap, List.mem_range] at hc
  obtain ⟨q, -, hq⟩ := hc
  split at hq
  · cases hq; rfl
  · cases hq

theorem key_get {X : Type} {A B : List (Cmd X)} (hA : ∀ c ∈ A, cmdKey c = true)
    (hB : ∀ c ∈ B, cmdKey c = false) {n : ℕ} (hn : n < A.length) (d : Cmd X) :
    ((A ++ B).filter cmdKey)[n]? = some ((A ++ B).getD n d) := by
  rw [filter_key_prefix hA hB, List.getD_eq_getElem?_getD, List.getElem?_append_left hn,
    List.getElem?_eq_getElem hn, Option.getD_some]

/-- **A low arm's rows** come first: the secret's, then the nodes'. -/
theorem spForsLow_key (ch k : ℕ) {n : ℕ} (hn : n ≤ spHalf) (d : Cmd SphName) :
    ((spForsLow ch k).filter cmdKey)[n]? = some ((spForsLow ch k).getD n d) := by
  simp only [spForsLow]
  refine key_get ?_ (spAccCmds_key _ _) (by simp; omega) d
  simp only [List.mem_cons, List.mem_map, List.mem_range']
  rintro c (rfl | ⟨z, -, rfl⟩) <;> rfl

/-- **A high arm's rows** come first. -/
theorem spForsHigh_key (ch h : ℕ) {n : ℕ} (hn : n < spHalf) (d : Cmd SphName) :
    ((spForsHigh ch h).filter cmdKey)[n]? = some ((spForsHigh ch h).getD n d) := by
  simp only [spForsHigh]
  refine key_get ?_ ?_ (by simp; omega) d
  · simp only [List.mem_map, List.mem_range']
    rintro c ⟨z, -, rfl⟩
    split_ifs <;> rfl
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · rfl
    · exact spAccCmds_key _ _ c hc

/-- **A top arm's two rows** come first. -/
theorem spTopArm_key (h : ℕ) {n : ℕ} (hn : n < 2) (d : Cmd SphName) :
    ((spTopArm h).filter cmdKey)[n]? = some ((spTopArm h).getD n d) := by
  interval_cases n <;> rfl

/-- **Node `z + 1`'s row** is a window arm's key command `z`. -/
theorem spNodesArm_key (b : ℕ) {z : ℕ} (hz : z < 8) :
    ((spNodesArm b).filter cmdKey)[z]? = some (spNode b (z + 1)) := by
  have e : (spNodesArm b).filter cmdKey = (List.range' 1 8).map (spNode b) := by
    simp only [spNodesArm, unroll_def, List.filter_append, List.filter_flatMap]
    have : ∀ r, [spNode b r].filter cmdKey = [spNode b r] := fun _ => rfl
    simp only [this, flatMap_single]
    simp [cmdKey]
  rw [e]
  simp [hz, Nat.add_comm]

/-! ## `sp_layer`'s key commands -/

theorem spGroups_key : spGroups.filter cmdKey =
    (List.range' 0 18).map (fun g => .match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) := by
  simp only [spGroups, unroll_def, List.filter_append, flatMap_single]
  simp [cmdKey]

theorem spLayerRef_key : spLayerRef.body.filter cmdKey =
    spEncCmd :: ((List.range' 0 18).map (fun g => .match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) ++
      xLeaf ++ [.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)]) := by
  have hL : xLeaf.filter cmdKey = xLeaf := by
    apply List.filter_eq_self.mpr
    intro c hc
    simp only [xLeaf, List.mem_cons, List.mem_map, List.mem_range'] at hc
    rcases hc with rfl | ⟨b, -, rfl⟩ <;> rfl
  have hr : ∀ g, [Cmd.range (.v (XName.grp g)) (.v (.rc g 0)) (.v (.rc g 1)) (.v (.rc g 2)) (.const xBound)].filter
      cmdKey = [] := fun _ => rfl
  simp only [spLayerRef, List.filter_cons, List.filter_append, unroll_def, List.filter_flatMap, hr,
    spGroups_key, hL]
  simp [cmdKey, spEncCmd, List.append_assoc]

theorem spLayerRef_key_ctr : (spLayerRef.body.filter cmdKey)[0]? = some spEncCmd := by
  rw [spLayerRef_key]; rfl

theorem spLayerRef_key_grp {g : ℕ} (hg : g < 18) :
    (spLayerRef.body.filter cmdKey)[1 + g]? = some (.match_ (.v (.grp g)) ((List.range 256).map (lxGroup g))) := by
  rw [spLayerRef_key, Nat.add_comm, List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_left (by simp; omega)]
  simp [hg]

theorem spLayerRef_key_win :
    (spLayerRef.body.filter cmdKey)[29]? = some (.match_ (.v (.win 0)) ((List.range 256).map spNodesArm)) := by
  rw [spLayerRef_key, List.getElem?_cons_succ, List.getElem?_append_right (by simp [xLeaf_length])]
  simp [xLeaf_length]

/-! ## `main_loop3`'s key commands -/

theorem spForsKey_key : spForsKey.filter cmdKey = spForsKey := by
  apply List.filter_eq_self.mpr
  intro c hc
  simp only [spForsKey, List.mem_cons, List.mem_append, List.mem_map, List.mem_range', List.not_mem_nil,
    or_false] at hc
  rcases hc with (rfl | ⟨b, -, rfl⟩) | rfl <;> rfl

theorem spForsKey_length : spForsKey.length = 5 := rfl

theorem spPrologue_key_length : (spPrologue.filter cmdKey).length = 3 := by decide +kernel

theorem sphincsRef_key : sphincsRef.filter cmdKey =
    spPrologue.filter cmdKey ++ (List.range spTrees).flatMap spForsTree ++ spForsKey ++
      spLayers.filter cmdKey ++ spTop := by
  have hT : ∀ ch, (spForsTree ch).filter cmdKey = spForsTree ch := fun _ => rfl
  have hD : spDigest.filter cmdKey = [] := rfl
  have hP : spTop.filter cmdKey = spTop := rfl
  simp only [sphincsRef, unroll_def, List.filter_append, List.filter_flatMap, hT, spForsKey_key, hD, hP,
    List.append_nil, List.range_eq_range', Nat.sub_zero]

theorem spLayers_key : spLayers.filter cmdKey =
    [.call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), .v (.c 1), .v (.hx spK0), spLayerCell spT0, .v (.fk 6), .v (.win 0)] [.v (.t 0), .v (.b 0)],
    .call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), spC1, .v (.hx spK1), spLayerCell spT1, .v (.t 0), .v (.win 1)] [.v (.t 1), .v (.b 1)],
    .call fn_idx% «sp_layer» spLayerR
      [.v (.c 0), spC2, .v (.hx spT1), .add (nc spTreeType) (.mul (yShl 8) (.v (.hx spH3))), .v (.t 1),
        .v (.win 2)] [.v (.t 2), .v (.b 2)]] := rfl

theorem spForsTree_length (ch : ℕ) : (spForsTree ch).length = 2 := rfl

theorem sum_range_two (j : ℕ) : ((List.range j).map fun j' => (spForsTree j').length).sum = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [spForsTree_length]; ring

theorem flatMap_spForsTree_length : ((List.range spTrees).flatMap spForsTree).length = 2 * spTrees := by
  rw [List.length_flatMap, sum_range_two]

theorem sphincsRef_key_fors {ch : ℕ} (hch : ch < spTrees) {k : ℕ} (hk : k < 2) :
    (sphincsRef.filter cmdKey)[3 + (2 * ch + k)]? = (spForsTree ch)[k]? := by
  rw [sphincsRef_key, List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [spPrologue_key_length]; omega), spPrologue_key_length,
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [flatMap_spForsTree_length]; omega), ← sum_range_two]
  exact flatMap_range_getElem? spForsTree spTrees ch k hch (by rw [spForsTree_length]; exact hk)

theorem sphincsRef_key_layer {l : ℕ} (hl : l < 3) :
    (sphincsRef.filter cmdKey)[3 + 2 * spTrees + 5 + l]? = (spLayers.filter cmdKey)[l]? := by
  rw [sphincsRef_key, List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [spPrologue_key_length]; omega), spPrologue_key_length,
    List.getElem?_append_right (by rw [flatMap_spForsTree_length]; omega), flatMap_spForsTree_length,
    List.getElem?_append_right (by rw [spForsKey_length]; omega), spForsKey_length,
    List.getElem?_append_left (by rw [spLayers_key]; simp; omega)]
  congr 1
  omega

theorem sphincsRef_key_top :
    (sphincsRef.filter cmdKey)[3 + 2 * spTrees + 8]? = some (.match_ (.v (.win 3)) ((List.range 256).map spTopArm)) := by
  rw [sphincsRef_key, List.getElem?_append_right (by
      simp only [List.length_append, spPrologue_key_length, flatMap_spForsTree_length, spForsKey_length,
        spLayers_key, List.length_cons, List.length_nil]; omega)]
  simp only [List.length_append, spPrologue_key_length, flatMap_spForsTree_length, spForsKey_length,
    spLayers_key, List.length_cons, List.length_nil]
  rw [show 3 + 2 * spTrees + 8 - (3 + 2 * spTrees + 5 + (0 + 1 + 1 + 1)) = 0 by omega]
  rfl

/-! ## A slot in a `match`'s arm, generically -/

theorem getD_zero_eq_headD {α : Type} (l : List α) (d : α) : l.getD 0 d = l.headD d := by
  cases l <;> rfl

theorem getD_map_range {α : Type} (f : ℕ → α) {B j : ℕ} (hj : j < B) (d : α) :
    ((List.range B).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

section

variable {X : Type} [DecidableEq X] {m : Map X} {C : CallRel} {rd : Reader} {σ : Val}
  {kret : List E → Prop}

/-- **A slot in the arm of a key `match` on a name**: the arm the name's word takes (its exponent
below the arms' count `B`), and each key command of that arm answered by the statement at its path. -/
theorem slot_at_arm {ss : List Stmt} {rs : List (Cmd X)}
    (hL : LinkAtN (KeyLink m C rd σ kret) (ss.filter stmtKey) (rs.filter cmdKey)) {N B : ℕ} {x : X}
    {armF : ℕ → List (Cmd X)}
    (hN : (rs.filter cmdKey)[N]? = some (.match_ (.v x) ((List.range B).map armF)))
    (hm : isMatchS ((ss.filter stmtKey)[N]?) = true) (hB : B ≤ 2 ^ 64 - 1) :
    ∀ (n : ℕ) (c : Cmd X), ((armF (logG (m.rho σ x) B)).filter cmdKey)[n]? = some c →
      ∃ st, SlotStmt ss σ (nthPos stmtKey ss N) (logG (m.rho σ x) B)
          (nthPos stmtKey (armOf ss (nthPos stmtKey ss N) (logG (m.rho σ x) B)) n) st ∧
        KeyLink m C rd σ kret st c := by
  obtain ⟨s0, hs0, hk⟩ := hL N _ hN
  rw [hs0] at hm
  obtain ⟨x', arms, rfl, hx, j, hj, hxj, H⟩ := slot_in_arm hs0 hm hk
  have hjB : j < B := by simpa using hj
  have harm : logG (m.rho σ x) B = j := logG_eq hjB hB (by rw [← hxj, hx]; rfl)
  intro n c hc
  rw [harm] at hc ⊢
  exact H n c (by rw [getD_map_range _ hjB]; exact hc)

end

/-! ## `main_loop3`'s slots -/

theorem sph_piece_seg {i : ℕ} (hi : i < sphN) :
    sphMap.segOk (if i = 0 then sphK0 else sphKc) sphKc ((cutAt sphCuts sphSeg).getD i [])
      ((cutAt sphRefCuts sphincsRef).getD i []) = true := by
  have h : sphPiece i = true := by
    interval_cases i
    exacts [sph_piece_0, sph_piece_1, sph_piece_2, sph_piece_3, sph_piece_4, sph_piece_5, sph_piece_6,
      sph_piece_7, sph_piece_8, sph_piece_9, sph_piece_10]
  exact h

/-- **`sphSeg`'s key statements answer `sphincsRef`'s key commands**, wherever the segment holds. -/
theorem sphSeg_link {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) :
    LinkAtN (KeyLink sphMap C rd σ kret) (sphSeg.filter stmtKey) (sphincsRef.filter cmdKey) := by
  have hK0 : sphMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := sphMap) sph_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := sphMap) sph_pre.1 hK0
  rw [← flatten_cutAt sphCuts sphSeg] at hb
  have f := segs_link sphK0 _ _ (segsLink_of sphN _ _ _ (by rw [length_cutAt]; rfl)
    (by rw [length_cutAt]; rfl) fun _ hi => sph_piece_seg hi) hK hb
  rw [flatten_cutAt, flatten_cutAt] at f
  exact linkAtN_of f

/-- The segment's key statements at the FORS windows and the top window are `match`es. -/
theorem sphSeg_key_matches :
    ((List.range (2 * spTrees)).all fun k => isMatchS ((sphSeg.filter stmtKey)[3 + k]?)) &&
      isMatchS ((sphSeg.filter stmtKey)[3 + 2 * spTrees + 8]?) = true := by
  decide +kernel

theorem sphSeg_match {k : ℕ} (hk : k < 2 * spTrees) : isMatchS ((sphSeg.filter stmtKey)[3 + k]?) = true := by
  have h := sphSeg_key_matches
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact h.1 k hk

theorem sphSeg_match_top : isMatchS ((sphSeg.filter stmtKey)[3 + 2 * spTrees + 8]?) = true := by
  have h := sphSeg_key_matches
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- A FORS value's path in `sphSeg` at arm `k`: its window's `match` (key `3 + w`), the row's key
command `n` in the arm. -/
noncomputable def sphPathAt (w n k : ℕ) : ℕ × ℕ × ℕ :=
  let t := nthPos stmtKey sphSeg (3 + w)
  (t, k, nthPos stmtKey (armOf sphSeg t k) n)

theorem sph_fors_arm {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) {ch k : ℕ}
    (hch : ch < spTrees) (hk : k < 2) :
    ∀ (n : ℕ) (c : Cmd SphName),
      ((((List.range spArms).map (if k = 0 then spForsLow ch else spForsHigh ch)).getD
        (logG (sphMap.rho σ (.fw (2 * ch + k))) spArms) []).filter cmdKey)[n]? = some c →
      ∃ st, SlotStmt sphSeg σ (sphPathAt (2 * ch + k) n (logG (sphMap.rho σ (.fw (2 * ch + k))) spArms)).1
          (sphPathAt (2 * ch + k) n (logG (sphMap.rho σ (.fw (2 * ch + k))) spArms)).2.1
          (sphPathAt (2 * ch + k) n (logG (sphMap.rho σ (.fw (2 * ch + k))) spArms)).2.2 st ∧
        KeyLink sphMap C rd σ kret st c := by
  have hN : (sphincsRef.filter cmdKey)[3 + (2 * ch + k)]? =
      some (.match_ (.v (.fw (2 * ch + k))) ((List.range spArms).map (if k = 0 then spForsLow ch else spForsHigh ch))) := by
    rw [sphincsRef_key_fors hch hk]
    interval_cases k <;> rfl
  have H := slot_at_arm (m := sphMap) (C := C) (rd := rd) (σ := σ) (kret := kret) (sphSeg_link hb)
    (N := 3 + (2 * ch + k)) (B := spArms) (x := .fw (2 * ch + k))
    (armF := if k = 0 then spForsLow ch else spForsHigh ch) hN (sphSeg_match (by omega)) (by norm_num)
  intro n c hc
  have hlt := logG_lt (sphMap.rho σ (.fw (2 * ch + k))) (bound := spArms) (by norm_num)
  rw [getD_map_range _ hlt] at hc
  simp only [sphPathAt]
  exact H n c hc

/-- **FORS tree `ch`'s secret** at its path, in its low window's arm. -/
theorem sph_secret_atom {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) {ch : ℕ}
    (hch : ch < spTrees) :
    ∃ st, SlotStmt sphSeg σ (sphPathAt (2 * ch + 0) 0 (spFw (sphMap.rho σ) (2 * ch))).1
        (sphPathAt (2 * ch + 0) 0 (spFw (sphMap.rho σ) (2 * ch))).2.1
        (sphPathAt (2 * ch + 0) 0 (spFw (sphMap.rho σ) (2 * ch))).2.2 st ∧
      KeyLink sphMap C rd σ kret st (spSecretCmd (sphMap.rho σ) ch) := by
  have H := sph_fors_arm hb hch (k := 0) (by omega)
  have hlt := logG_lt (sphMap.rho σ (.fw (2 * ch + 0))) (bound := spArms) (by norm_num)
  have hc := spForsLow_key ch (logG (sphMap.rho σ (.fw (2 * ch + 0))) spArms) (n := 0) (Nat.zero_le _)
    (.eq (nc 0) (nc 0))
  rw [getD_zero_eq_headD] at hc
  unfold spSecretCmd spFw
  exact H 0 _ (by rw [getD_map_range _ hlt]; exact hc)

/-- **FORS tree `ch`'s sibling `z`** at its path, in its low (`z < SP_FORS_HALF`) or high window's
arm. -/
theorem sph_sib_atom {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) {ch z : ℕ}
    (hch : ch < spTrees) (hz : z < spHeight) :
    let k := if z < spHalf then 0 else 1
    let n := if z < spHalf then z + 1 else z - spHalf
    ∃ st, SlotStmt sphSeg σ (sphPathAt (2 * ch + k) n (Fast.spSibArm (sphMap.rho σ) ch z)).1
        (sphPathAt (2 * ch + k) n (Fast.spSibArm (sphMap.rho σ) ch z)).2.1
        (sphPathAt (2 * ch + k) n (Fast.spSibArm (sphMap.rho σ) ch z)).2.2 st ∧
      KeyLink sphMap C rd σ kret st (spForsSibCmd (sphMap.rho σ) ch z) := by
  have hH : spHeight = 2 * spHalf := rfl
  intro k n
  by_cases hz2 : z < spHalf
  · have H := sph_fors_arm hb hch (k := 0) (by omega)
    have hlt := logG_lt (sphMap.rho σ (.fw (2 * ch + 0))) (bound := spArms) (by norm_num)
    have hc := spForsLow_key ch (logG (sphMap.rho σ (.fw (2 * ch + 0))) spArms) (n := z + 1) (by omega)
      (.eq (nc 0) (nc 0))
    simp only [k, n, hz2, ↓reduceIte, Fast.spSibArm, spForsSibCmd, spFw]
    exact H (z + 1) _ (by rw [getD_map_range _ hlt]; exact hc)
  · have H := sph_fors_arm hb hch (k := 1) (by omega)
    have hlt := logG_lt (sphMap.rho σ (.fw (2 * ch + 1))) (bound := spArms) (by norm_num)
    have hc := spForsHigh_key ch (logG (sphMap.rho σ (.fw (2 * ch + 1))) spArms) (n := z - spHalf) (by omega)
      (.eq (nc 0) (nc 0))
    simp only [k, n, hz2, ↓reduceIte, Fast.spSibArm, spForsSibCmd, spFw]
    exact H (z - spHalf) _ (by rw [getD_map_range _ hlt]; exact hc)

/-- **The top layer's sibling `8 + z`** at its path, in the top window's arm. -/
theorem sph_top_atom {C : CallRel} {rd : Reader} {σ : Val} {rest : List Stmt} {next : Prop}
    {kret : List E → Prop} (hb : Stmt.HoldsList C rd σ (sphSeg ++ rest) next kret) {z : ℕ} (hz : z < 2) :
    ∃ st, SlotStmt sphSeg σ (nthPos stmtKey sphSeg (3 + 2 * spTrees + 8)) (spTopH (sphMap.rho σ))
        (nthPos stmtKey (armOf sphSeg (nthPos stmtKey sphSeg (3 + 2 * spTrees + 8)) (spTopH (sphMap.rho σ))) z) st ∧
      KeyLink sphMap C rd σ kret st (spTopSibCmd (sphMap.rho σ) z) := by
  have H := slot_at_arm (m := sphMap) (C := C) (rd := rd) (σ := σ) (kret := kret) (sphSeg_link hb)
    (N := 3 + 2 * spTrees + 8) (B := 256) (x := .win 3) (armF := spTopArm) sphincsRef_key_top
    sphSeg_match_top (by norm_num)
  unfold spTopSibCmd spTopH
  exact H z _ (spTopArm_key _ hz (.eq (nc 0) (nc 0)))

/-! ## `sp_layer`'s slots -/

/-- **`sp_layer`'s key statements answer its reference function's key commands**, on a run of its
body. -/
theorem sl_link {C : CallRel} {rd : Reader} {τ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd τ Fn.«sp_layer».core.body False kret) :
    LinkAtN (KeyLink slMap C rd τ kret) (Fn.«sp_layer».core.body.filter stmtKey)
      (spLayerRef.body.filter cmdKey) := by
  have hK0 : slMap.Known τ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := slMap) sl_distinct τ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := slMap) sl_params.1 hK0
  rw [← flatten_cutAt slCuts Fn.«sp_layer».core.body] at hb
  obtain ⟨a, b, hab, f⟩ := pieces_link slK0 _ _ sl_pieces hK hb
  rw [flatten_cutAt] at hab f
  exact linkAtN_prefix hab f

/-- The body's key statements at the digit groups and the window are `match`es. -/
theorem sl_key_matches :
    ((List.range 18).all fun g => isMatchS ((Fn.«sp_layer».core.body.filter stmtKey)[1 + g]?)) &&
      isMatchS ((Fn.«sp_layer».core.body.filter stmtKey)[29]?) = true := by
  decide +kernel

/-- **A layer's counter row** at its path. -/
theorem sl_ctr_atom {C : CallRel} {rd : Reader} {τ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd τ Fn.«sp_layer».core.body False kret) :
    ∃ st, SlotStmt Fn.«sp_layer».core.body τ (nthPos stmtKey Fn.«sp_layer».core.body 0) 0 0 st ∧
      KeyLink slMap C rd τ kret st spEncCmd := by
  obtain ⟨st, hst, hk⟩ := sl_link hb 0 _ spLayerRef_key_ctr
  exact ⟨st, .inl ⟨rfl, rfl, getElem?_nthPos stmtKey _ 0 hst⟩, hk⟩

/-- **A layer's chain `i`'s first row** at its path, in its group's arm. -/
theorem sl_chain_atom {C : CallRel} {rd : Reader} {τ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd τ Fn.«sp_layer».core.body False kret) {i : ℕ} (hi : i < 72)
    (h3 : xDigit (slMap.rho τ) i ≠ 3) :
    ∃ st, SlotStmt Fn.«sp_layer».core.body τ (nthPos stmtKey Fn.«sp_layer».core.body (1 + i / 4))
        (xArm (slMap.rho τ) (i / 4))
        (nthPos stmtKey (armOf Fn.«sp_layer».core.body (nthPos stmtKey Fn.«sp_layer».core.body (1 + i / 4))
          (xArm (slMap.rho τ) (i / 4))) (xChainN (xArm (slMap.rho τ) (i / 4)) (i % 4))) st ∧
      KeyLink slMap C rd τ kret st (xChainCmd (slMap.rho τ) i) := by
  have hm := sl_key_matches
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hm
  have H := slot_at_arm (m := slMap) (C := C) (rd := rd) (σ := τ) (kret := kret) (sl_link hb)
    (N := 1 + i / 4) (B := 256) (x := .grp (i / 4)) (armF := lxGroup (i / 4))
    (spLayerRef_key_grp (g := i / 4) (by omega)) (hm.1 _ (by omega)) (by norm_num)
  have hc := lxGroup_key_chain (i / 4) (xArm (slMap.rho τ) (i / 4)) (i % 4) (Nat.mod_lt _ (by decide)) h3
  rw [show 4 * (i / 4) + i % 4 = i by omega] at hc
  have hne : lxChain (i / 4) (xArm (slMap.rho τ) (i / 4)) (tokStart (xArm (slMap.rho τ) (i / 4)) (i % 4)) i
      (byteDigit (xArm (slMap.rho τ) (i / 4)) (i % 4)) ≠ [] := by
    rw [← List.length_pos_iff, lxChain_length _ _ _ _ _ (byteDigit_lt _ _)]
    have := byteDigit_lt (xArm (slMap.rho τ) (i / 4)) (i % 4)
    unfold xDigit at h3
    omega
  obtain ⟨c0, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
  rw [hcs, List.head?_cons] at hc
  obtain ⟨st, hst, hk⟩ := H _ _ (by unfold xArm at hc; exact hc)
  refine ⟨st, by unfold xArm; exact hst, ?_⟩
  simp only [xChainCmd, hcs, List.headD_cons]
  exact hk

/-- **A layer's node `z + 1`'s row** at its path, in the window's arm. -/
theorem sl_sib_atom {C : CallRel} {rd : Reader} {τ : Val} {kret : List E → Prop}
    (hb : Stmt.HoldsList C rd τ Fn.«sp_layer».core.body False kret) {z : ℕ} (hz : z < 8) :
    ∃ st, SlotStmt Fn.«sp_layer».core.body τ (nthPos stmtKey Fn.«sp_layer».core.body 29) (xWin (slMap.rho τ) 0)
        (nthPos stmtKey (armOf Fn.«sp_layer».core.body (nthPos stmtKey Fn.«sp_layer».core.body 29)
          (xWin (slMap.rho τ) 0)) z) st ∧
      KeyLink slMap C rd τ kret st (spNode (xWin (slMap.rho τ) 0) (z + 1)) := by
  have hm := sl_key_matches
  simp only [Bool.and_eq_true] at hm
  have H := slot_at_arm (m := slMap) (C := C) (rd := rd) (σ := τ) (kret := kret) (sl_link hb)
    (N := 29) (B := 256) (x := .win 0) (armF := spNodesArm) spLayerRef_key_win hm.2 (by norm_num)
  unfold xWin
  exact H z _ (spNodesArm_key _ hz)

end
end LeanVM.Guest.B1.Sig
