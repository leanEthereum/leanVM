module

public import X86Bridge.PinChildHintsMhLevel

/-!
# C13: a level's cap, and the level

`formal/`'s `levelHints` writes the cap's nodes and active flags into arrays (`set!`); read as lists they are the
functions `rootsD`, `nodesD` and `mhAct` over the cap's range (`toList_setFn`, `toList_nodes`, `toList_roots`,
`toList_act`), so `levelHints_eq` restates `levelHints` over them. `level_eq`: on paths related to the openings
(`OpRel`), `NewCall0CModel.level` pushes `levelHints` (`opens_fold`, then the cap's two pushes).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open LeanVM.Protocol.Compile (Opening)
open X86.Pilot.NewCall0CModel (CP opens level dep cd pl nSib)
open X86.Pilot.ADCallees (Strm hPush)
open X86.Pilot.NewCall0XModel (nm)
open X86Bridge.Wit (strmE pushFrom hPushE strmE_hPush pushFrom_append)
open X86Bridge.BatchAD (vE)

/-! ## Arrays as functions -/

theorem toList_setFn {α : Type} {N : Nat} {a : Array α} {f : Nat → α} (h : a.toList = (List.range N).map f)
    (i : Nat) (v : α) : (a.set! i v).toList = (List.range N).map fun q => if q = i then v else f q := by
  rw [Array.toList_set!, h]
  apply List.ext_getElem (by simp)
  intro q h1 h2
  rw [List.getElem_set]
  simp only [List.getElem_map, List.getElem_range]
  by_cases hq : q = i
  · simp [hq]
  · simp [hq, Ne.symm hq]

theorem toList_replicate {α : Type} (N : Nat) (z : α) :
    (Array.replicate N z).toList = (List.range N).map fun _ => z := by
  rw [Array.toList_replicate]
  apply List.ext_getElem (by simp)
  intro q h1 h2
  simp

theorem toList_nodes {N : Nat} : ∀ (cs : List (Nat × Digest × Digest)) (a : Array Digest) (G : Nat → Digest),
    a.toList = (List.range N).map G →
      (cs.foldl (fun a st => (a.set! st.1 st.2.1).set! (st.1 ^^^ 1) st.2.2) a).toList =
        (List.range N).map (nodesD G cs)
  | [], _, _, h => h
  | st :: cs, a, G, h => by
    rw [List.foldl_cons]
    exact toList_nodes cs _ _ (toList_setFn (toList_setFn h _ _) _ _)

theorem toList_roots (D : Nat) {N : Nat} : ∀ (ph : List Opening) (a : Array Digest) (G : Nat → Digest),
    a.toList = (List.range N).map G →
      (ph.foldl (fun a o => a.set! 1 (clOf D o).2) a).toList = (List.range N).map (rootsD D G ph)
  | [], _, _, h => h
  | o :: ph, a, G, h => by
    rw [List.foldl_cons]
    exact toList_roots D ph _ _ (toList_setFn h _ _)

theorem toList_act {N : Nat} : ∀ (cs : List (Nat × Digest × Digest)) (a : Array E) (A : Nat → Bool),
    a.toList = (List.range N).map (fun q => if A q then 1 else 0) →
      (cs.foldl (fun a st => a.set! (st.1 / 2) 1) a).toList =
        (List.range N).map fun q => if mhAct A cs q then 1 else 0
  | [], _, _, h => h
  | st :: cs, a, A, h => by
    rw [List.foldl_cons]
    refine toList_act cs _ (fun q => if q = st.1 / 2 then true else A q) ((toList_setFn h _ _).trans ?_)
    refine congrArg (List.map · _) (funext fun q => ?_)
    by_cases hq : q = st.1 / 2 <;> simp [hq]

/-! ## `levelHints` over functions -/

/-- **`levelHints`** with the cap's arrays as functions. -/
theorem levelHints_eq (first : Bool) (D : Nat) (ph : List Opening) {cdp pd : Nat}
    (hcd : capDepthOf ph.length D = cdp) (hpd : D - cdp = pd) :
    levelHints first D ph.length ph =
      ph.flatMap (fun o => [("merkle_leaf_rows", leafCells first o.leaf),
        ("merkle_children", ((clOf D o).1.take pd).flatMap stepSibling)]) ++
      [("merkle_caps", ((List.range (2 * 2 ^ cdp)).map (rootsD D (nodesD (fun _ => Vector.replicate 4 0)
          (ph.flatMap fun o => (clOf D o).1.drop pd)) ph)).flatMap digestCells),
        ("merkle_cap_active", (List.range (2 ^ cdp)).map fun q =>
          if mhAct (fun _ => false) (ph.flatMap fun o => (clOf D o).1.drop pd) q then 1 else 0)] := by
  unfold levelHints
  dsimp only []
  rw [hcd, hpd]
  have hn := toList_nodes (ph.flatMap fun o => (clOf D o).1.drop pd)
    (Array.replicate (2 * 2 ^ cdp) (Vector.replicate 4 0)) _ (toList_replicate _ _)
  have hr := toList_roots D ph _ _ hn
  have ha := toList_act (ph.flatMap fun o => (clOf D o).1.drop pd) (Array.replicate (2 ^ cdp) (0 : E))
    (fun _ => false) (N := 2 ^ cdp) (by rw [toList_replicate]; simp)
  conv_lhs => simp only [List.flatMap_map, List.foldl_map]
  refine congrArg₂ (· ++ ·) rfl (congrArg₂ List.cons (congrArg (Prod.mk _) ?_)
    (congrArg₂ List.cons (congrArg (Prod.mk _) ?_) rfl))
  · exact congrArg (List.flatMap digestCells) hr
  · exact ha

/-! ## The level -/

theorem vE_oneV : vE 1 = 1 := by
  rw [show (1 : BitVec 128) = 0#64 ++ 1#64 by decide, X86Bridge.Wit.vE_app]
  exact X86Bridge.Field.ofLimbs_one

theorem dep_eq {P : CP} {l : Nat} {ph : List Opening} (hpl : pl P l = ph.length)
    (hop : ∀ j (hj : j < ph.length), OpRel P l j ph[j]) : dep P l = (ph.head?.map (·.path.length)).getD 0 := by
  unfold dep
  cases ph with
  | nil => simp [hpl]
  | cons o ph => simp [hpl, (hop 0 (by simp)).len]

/-- **Level `l`'s pushes** are `formal/`'s `levelHints`, on paths related to the openings `ph`. -/
theorem level_eq (P : CP) (l : Nat) (ph : List Opening) (hpl : pl P l = ph.length)
    (hop : ∀ j (hj : j < ph.length), OpRel P l j ph[j]) (hs : List Strm) :
    strmE (level P hs l) =
      pushFrom (strmE hs) (levelHints (decide (l = 0)) ((ph.head?.map (·.path.length)).getD 0) ph.length ph) := by
  rw [← dep_eq hpl hop, levelHints_eq (cdp := cd P l) _ _ _ (by unfold cd; rw [capDepth_eq, hpl]) rfl]
  obtain ⟨h1, h2, h3⟩ := opens_fold P l ph hs hop ph.length le_rfl
  rw [List.take_length] at h1 h2
  unfold level
  rw [hpl]
  generalize (List.range ph.length).foldl (opens P l) (hs, fun _ => List.replicate 32 0, fun _ => false) = r
    at h1 h2 h3 ⊢
  rw [strmE_hPush, strmE_hPush, h1, pushFrom_append, h2, h3]
  have hc : ((List.range (2 * 2 ^ cd P l)).flatMap fun q => X86.Pilot.NewCall0CModel.h2s (digestBytes
      (rootsD (dep P l) (nodesD (fun _ => Vector.replicate 4 0) (capSt P l ph ph.length)) ph q))).map vE =
      ((List.range (2 * 2 ^ cd P l)).map (rootsD (dep P l) (nodesD (fun _ => Vector.replicate 4 0)
        (ph.flatMap fun o => (clOf (dep P l) o).1.drop (dep P l - cd P l))) ph)).flatMap digestCells := by
    rw [List.map_flatMap, List.flatMap_map]
    unfold capSt
    rw [List.take_length]
    exact List.flatMap_congr fun q _ => h2s_cells _
  have ha : ((List.range (2 ^ cd P l)).map fun q =>
      if mhAct (fun _ => false) (capSt P l ph ph.length) q then (1 : X86.Model.V) else 0).map vE =
      (List.range (2 ^ cd P l)).map fun q =>
        if mhAct (fun _ => false) (ph.flatMap fun o => (clOf (dep P l) o).1.drop (dep P l - cd P l)) q then 1
        else 0 := by
    rw [List.map_map]
    unfold capSt
    rw [List.take_length]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp_apply]
    split
    · exact vE_oneV
    · exact BatchAD.vE_zero
  rw [hc, ha]
  rfl

end X86Bridge.Pin

end
