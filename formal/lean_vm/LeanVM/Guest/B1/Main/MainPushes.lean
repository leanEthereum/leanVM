/-
  LeanVM.Guest.B1.Main.MainPushes

  On an honest run, `main`'s entries (`mainOwnPops`) are `Hints.honestPushes`', stream by stream, given its callees' entries against their segments.
-/

module

public import LeanVM.Guest.B1.Main.MainPops
public import LeanVM.Guest.B1.Main.MainHonestFit
public import LeanVM.Guest.B1.Main.MainGoalsG
public import LeanVM.Guest.B1.Main.RawAtSP
public import LeanVM.Guest.B1.Main.RawAt
public import LeanVM.Guest.B1.Main.CompleteP
public import LeanVM.Guest.B1.Sig.XmssSigPops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»
public import LeanVM.Guest.Data.NameStrings

/-!
# The raw loops' entries against the honest pushes

* `sameStreams_flatMap`: stream-by-stream equality, pointwise under a `flatMap`;
* `flatMap_range_getD`: a `flatMap` over a zip as one over the indices;
* `rawXD_slot`, `rawSD_slot`: raw signature `i`'s slot is `coveragePlan`'s `directSlots[i]`;
* `rawX_pops_sameStreams`: `main_loop2`'s entries from the counter `1` (`rawX_loopP`) are `honestPushes`' segment `(rawX.zip xr.directSlots).flatMap …`, stream by stream;
* `rawS_pops_sameStreams`: `main_loop3`'s (`rawS_loopP`) are `(rawS.zip sr.directSlots).flatMap …`.
-/

/-!
# `main_loop2`, placed with its pops

`RawAt`'s proof of `rawX_step` with the trees: the body's walk at the completing valuation of `Sig.verify_lean_xmss_complete_pops` is the prelude's atoms, the check (`FallPops`), the epilogue's atoms and the self-call, so `relAtInP_of_walk_loop` places it, the loop placing nothing (`raw3_pure`).

* `l2Pops D i`: iteration `i`'s entries, its raw index `g^(slot i)` then the check's;
* `rawX_stepP`: an iteration, its tail's entries after its own;
* `rawX_loopP`: the loop from the counter `g^i` pops iterations `i ..< nrx`' entries in order.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDP Returns disj_nil)

@[expose] public section

/-- **Iteration `i`'s entries**: its raw index, then its signature's check's. -/
def l2Pops {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (i : ℕ) : List Pop :=
  ("raw_index", [gen ^ D.slot i]) :: Sig.xSegPops (D.pk i) (D.msg i) (D.sig i)

theorem main_loop2_loop : coreProgram.loop fn_idx% «main_loop2» = true := by
  rw [Program.loop_of_find? find_loop2, Fn.loop, Sig.loop2_split, List.reverse_append, List.reverse_append,
    Da.fn_name_of_find find_loop2]
  simp only [Sig.l2Post, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rfl

/-- `main_loop2`'s epilogue before its self-call. -/
def l2PostA : List Stmt := Sig.l2Post.take 5

/-- `main_loop2`'s self-call. -/
def l2Call : Stmt :=
  .callIf (.n (val% «main_loop2» "s5#2")) fn_idx% «main_loop2» (.n (val% «main_loop2» "s5#4") :: (List.range 55).map fun j => V.n (j + (val% «main_loop2» "bound")))

theorem l2_body_split : (fn% «main_loop2»).body = (Sig.l2Pre ++ Sig.xSeg ++ l2PostA) ++ [l2Call, .ret []] := by
  rw [Sig.loop2_split, List.append_assoc, List.append_assoc]
  rfl

theorem l2Pre_atoms : Sig.atomsOnly Sig.l2Pre = true := rfl
theorem l2PostA_atoms : Sig.atomsOnly l2PostA = true := rfl

theorem l2Pre_pops (rd : Reader) (σ : Val) : Sig.atomsPops rd σ Sig.l2Pre = [("raw_index", [σ (.n (val% «main_loop2» "idx@1"))])] := rfl
theorem l2PostA_pops (rd : Reader) (σ : Val) : Sig.atomsPops rd σ l2PostA = [] := rfl

/-- **One iteration of `main_loop2`, placed, with its pops**: its raw index and its check's, then its tail's `pt`
(`[]` after the last). -/
theorem rawX_stepP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx) {fp c Bt m : ℕ} {pt : List Pop}
    (htail : if i + 1 < nrx then
        RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) (fp + fs fn_idx% «main_loop2») c Bt m
          fn_idx% «main_loop2» (l2ArgsAt (i + 1) nrx X cv tb) [] pt
      else Bt = fs (tailKey fn_idx% «main_loop2») ∧ m = 0 ∧ pt = []) :
    RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c (fs fn_idx% «main_loop2» + Bt) m
      fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) [] (l2Pops D i ++ pt) := by
  have hs := D.slot_lt i hi
  set T : CallRel := fun _ _ _ => True with hT
  have htag : Sig.LxTagsHold (fun j => l2σ rd i nrx X cv tb (D.slot i) (Sig.sTagParam j)) := by
    intro j hj hcj
    obtain ⟨h1, h2⟩ := Sig.lxTagSlot_spec j hj hcj
    have e : l2σ rd i nrx X cv tb (D.slot i) (Sig.sTagParam (Sig.lxTagSlot j - 1)) =
        lxTagWords.getD (Sig.lxTagSlot j - 1) 0 := by
      have e1 : ((Sig.sTagParam (Sig.lxTagSlot j - 1)).idx < 5) = False :=
        eq_false (by simp only [Sig.sTagParam]; omega)
      have e2 : ((Sig.sTagParam (Sig.lxTagSlot j - 1)).idx < 56) = True :=
        eq_true (by simp only [Sig.sTagParam]; omega)
      unfold l2σ
      rw [ite_eq_right_of_eq_false _ _ e1, ite_eq_left_of_eq_true _ _ e2]
      congr 1
      simp only [Sig.sTagParam]; omega
    exact e.trans (lxTagWords_hold j hj hcj)
  have h65 : l2σ rd i nrx X cv tb (D.slot i) Sig.sSigner = gen ^ (tb + 4 * D.slot i) := by
    show gen ^ tb * (gen ^ D.slot i * gen ^ D.slot i * (gen ^ D.slot i * gen ^ D.slot i)) = _
    rw [gen4, ← pow_add]
  obtain ⟨σ', hext, hpops, hseg⟩ := Sig.verify_lean_xmss_complete_pops T rd _ (D.pk i) (D.msg i)
    (D.sig i) (fun j hj => hl j (by omega)) htag (h65 ▸ D.claim rd hl hL i hi) (D.verify i hi)
  have hoff : ∀ ss, offSeg ss = true →
      ∀ v ∈ Stmt.valsList ss, l2σ rd i nrx X cv tb (D.slot i) v = σ' v := by
    intro ss h v hv
    have := List.all_eq_true.mp h v hv
    refine (hext v fun k h1 h2 e => ?_).symm
    subst e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Sig.xEnd] at h1 h2
    omega
  have hpar : (fn% «main_loop2»).params.map σ' = l2ArgsAt i nrx X cv tb := by
    rw [← l2σ_params rd i nrx X cv tb (D.slot i), show (fn% «main_loop2»).params = l2Fn.params from rfl,
      l2Fn_params]
    simp only [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply]
    exact hext.apply (Or.inl (by simp at hk; omega))
  -- the body holds
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Post_holds (C := T) (rd := rd) (X := X) (cv := cv) (tb := tb) (s := D.slot i) hnrx hi fun _ => trivial)
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Pre_holds (C := T) D hX hl hL hi
      (next := Stmt.HoldsList T rd σ' (Sig.xSeg ++ Sig.l2Post) False (fun rs => rs = []))
      (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList T rd σ' (fn% «main_loop2»).body False (fun rs => rs = []) :=
    (congrArg (fun b => Stmt.HoldsList T rd σ' b False (fun rs => rs = [])) Sig.loop2_split).mpr
      ((holdsList_append _ _ _ _).mpr hpre)
  -- the path
  have hF : FallPops rd σ' (Sig.l2Pre ++ Sig.xSeg ++ l2PostA)
      (Sig.atomsPops rd σ' Sig.l2Pre ++ Sig.xSegPops (D.pk i) (D.msg i) (D.sig i) ++ []) := by
    rw [← l2PostA_pops rd σ']
    exact ((Sig.fallPops_atoms σ' l2Pre_atoms).append (hpops σ' fun _ _ => rfl).1).append
      (Sig.fallPops_atoms σ' l2PostA_atoms)
  obtain ⟨es1, hw1, hc1, hp1⟩ := hF
  set ct : Ev := if σ' (.n (val% «main_loop2» "s5#2")) = 0 then .skip fn_idx% «main_loop2» (.n (val% «main_loop2» "s5#4") :: (List.range 55).map fun j => V.n (j + (val% «main_loop2» "bound")))
    else .call fn_idx% «main_loop2» (.n (val% «main_loop2» "s5#4") :: (List.range 55).map fun j => V.n (j + (val% «main_loop2» "bound"))) [] with hct
  have hw : walk σ' (fn% «main_loop2»).body = .ret (es1 ++ [.inK (.n (val% «main_loop2» "s5#2")), ct]) [] := by
    rw [l2_body_split, walk_append_fall' _ hw1]
    simp [walk, walk1, Out.seq, Out.pre, l2Call, hct]
  set es := es1 ++ [.inK (.n (val% «main_loop2» "s5#2")), ct] with hes
  have hsat := walk_sat (P := coreProgram) (fn% «main_loop2»).body
    (coreProgram_wf _ (List.mem_of_find?_eq_some find_loop2)) hbody
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ') (fn% «main_loop2»).body (raw3_pure _ (List.mem_singleton_self _) _ find_loop2)
  rw [hw] at hpure
  have hal : allocs σ' es = [] := allocs_pure hpure
  -- the guard
  have e66 : σ' (.n (val% «main_loop2» "s5#2")) = gen ^ i * word 2 0 + gen ^ nrx := by
    rw [hext.apply (by simp only [Sig.xEnd]; omega)]; rfl
  have htk : decide (σ' (.n (val% «main_loop2» "s5#2")) ≠ 0) = decide (i + 1 < nrx) := by
    rw [e66, guard_taken hnrx (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hcalls : calls es = [] ++ [⟨fn_idx% «main_loop2», .n (val% «main_loop2» "s5#4") :: (List.range 55).map fun j => V.n (j + (val% «main_loop2» "bound")), [],
      decide (i + 1 < nrx)⟩] := by
    rw [hes, calls_append', hc1, ← htk, hct]
    by_cases h0 : σ' (.n (val% «main_loop2» "s5#2")) = 0
    · rw [ite_eq_left h0, decide_eq_false (not_not.mpr h0)]; rfl
    · rw [ite_eq_right h0, decide_eq_true h0]; rfl
  have hargs : (V.n (val% «main_loop2» "s5#4") :: (List.range 55).map fun j => V.n (j + (val% «main_loop2» "bound"))).map σ' = l2ArgsAt (i + 1) nrx X cv tb := by
    have e68 : σ' (.n (val% «main_loop2» "s5#4")) = gen ^ (i + 1) := by
      rw [hext.apply (by simp only [Sig.xEnd]; omega)]
      show gen ^ i * word 2 0 = _
      rw [word_gen, gen_pow_mul_gen]
    rw [List.map_cons, e68, l2ArgsAt, List.cons_append, List.map_map, ← l2σ_tail rd i nrx X cv tb (D.slot i)]
    exact congrArg _ (List.map_congr_left fun k hk => hext.apply (Or.inl (by simp at hk; omega)))
  -- the pops
  have hps : splice rd σ' es ([] ++ [pt]) = l2Pops D i ++ pt := by
    have e56 : σ' (.n (val% «main_loop2» "idx@1")) = gen ^ D.slot i := by rw [hext.apply (by omega)]; rfl
    rw [hes, splice_append_of_calls_nil _ _ hc1, hp1, l2Pre_pops, e56, List.append_nil]
    have : splice rd σ' [.inK (.n (val% «main_loop2» "s5#2")), ct] [pt] = pt := by
      rw [hct]; split <;> simp [splice]
    rw [List.nil_append, this]
    rfl
  have h := relAtInP_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ') (rd := rd)
    coreProgram_wf (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (Rt := RegionL Lin)
    (Dt := RegionL []) (fp := fp) (c := c) (Bt := Bt) (m := m) (N := 0) (pss := []) (pt := pt)
    find_loop2 main_loop2_loop hpar hw rfl (fun e he => (hsat.1 e he).1) hcalls ?_
    (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    ⟨rfl, fun _ h => h⟩ (fun j hj => Or.inl hj) ?_ (fun j hj => by simp [RegionL] at hj) hps
  · simp only [hal, List.sum_nil, Nat.zero_add, List.map_nil] at h; exact h
  · rw [hal, List.sum_nil, Nat.add_zero, Nat.add_zero, hargs]
    by_cases hn : i + 1 < nrx
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_true, ↓reduceIte, List.map_nil]
      exact htail
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact htail
  · intro A hA
    have hld := l2_loads (Lin := Lin) (σ := σ') (c := cv + D.slot i) (p := tb + 4 * D.slot i)
      (by rw [hext.apply (by omega)]; show gen ^ cv * gen ^ D.slot i = _; rw [← pow_add])
      (by rw [hext.apply (by omega)]; exact h65) (D.regCover i hi) (D.regClaim i hi)
    rw [hw] at hld
    obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    obtain ⟨k, hk, hr⟩ := hld e he A hea
    exact ⟨k, hk, Or.inr (Or.inl hr)⟩

/-- **`main_loop2` from the counter `g^i`, placed, with its pops**: iterations `i ..< nrx`' entries in order. -/
theorem rawX_loopP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ i < nrx, ∀ fp c, RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) 0 fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) []
      ((List.range' i (nrx - i)).flatMap (l2Pops D)) := by
  suffices key : ∀ t i, i + 1 + t = nrx → ∀ fp c, RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) 0 fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) []
      ((List.range' i (nrx - i)).flatMap (l2Pops D)) from
    fun i hi => key (nrx - i - 1) i (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi fp c
    have h := rawX_stepP fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (Bt := fs (tailKey fn_idx% «main_loop2»))
      (m := 0) (pt := []) (by omega) (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact ⟨rfl, rfl, rfl⟩)
    rw [show nrx - i = 1 by omega, List.range'_one, List.flatMap_singleton, show 1 * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») =
      fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») by ring]
    rw [List.append_nil] at h
    exact h
  | succ t ih =>
    intro i hi fp c
    have h := rawX_stepP fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (by omega)
      (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact ih (i + 1) (by omega) (fp + fs fn_idx% «main_loop2») c)
    rw [show nrx - i = nrx - (i + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
      show (nrx - (i + 1) + 1) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») =
        fs fn_idx% «main_loop2» + ((nrx - (i + 1)) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) by ring]
    exact h

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Coverage (coveragePlan)

@[expose] public section

theorem sameStreams_flatMap {α : Type} {f g : α → List Pop} :
    ∀ {l : List α}, (∀ x ∈ l, SameStreams (f x) (g x)) → SameStreams (l.flatMap f) (l.flatMap g)
  | [], _ => SameStreams.refl _
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h x List.mem_cons_self).append (sameStreams_flatMap fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem flatMap_range_getD {α β γ : Type} (l : List α) (ds : List β) (a0 : α) (b0 : β) (G : α × β → List γ)
    (hd : l.length ≤ ds.length) :
    (l.zip ds).flatMap G = (List.range l.length).flatMap fun i => G (l.getD i a0, ds.getD i b0) := by
  have e : l.zip ds = (List.range l.length).map fun i => (l.getD i a0, ds.getD i b0) := by
    refine List.ext_getElem (by simp [hd]) fun k h1 h2 => ?_
    have hk : k < l.length := by simpa using h2
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (lt_of_lt_of_le hk hd)]
  rw [e, List.flatMap_map]

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **Raw signature `i`'s slot is `coveragePlan`'s direct slot.** -/
theorem rawXD_slot {i : ℕ} (hi : i < (hRawX s w).length) :
    (slotsOf (xPlan s w)).getD i 0 = (xPlan s w).directSlots.getD i 0 := by
  obtain ⟨hk', hs, e, -⟩ := plan_raw s.claims.xmss ((hRawX s w).map (·.1))
    (w.children.map (·.statement.claims.xmss)) (k := i) (by simpa using hi)
  exact (List.getD_eq_getElem _ _ hs).trans (e.trans (List.getD_eq_getElem _ _ hk').symm)

/-- **`main_loop2`'s entries are the honest pushes' raw leanXMSS segment**, stream by stream. -/
theorem rawX_pops_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (d0 : LeanXmssClaim × LeanXmss.Signature) :
    SameStreams ((List.range' 0 ((hRawX s w).length - 0)).flatMap (l2Pops (rawXD fs fp hn d0)))
      ((w.xmssSignatures.zip (coveragePlan s.claims.xmss (w.xmssSignatures.map (·.1))
          (w.children.map (·.statement.claims.xmss))).directSlots).flatMap
        (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) :: Hints.xmssHints c.1.1 c.1.2 c.2)) := by
  have hlen := plan_raw_length s.claims.xmss (w.xmssSignatures.map (·.1)) (w.children.map (·.statement.claims.xmss))
  rw [List.length_map] at hlen
  rw [flatMap_range_getD _ _ d0 0 _ hlen.ge, Nat.sub_zero, ← List.range_eq_range']
  refine sameStreams_flatMap fun i hi => ?_
  have hi : i < (hRawX s w).length := List.mem_range.mp hi
  have hb := regions_lt hl
  have hsl := xs_lt (s := s) (w := w) hi
  have hlt : (xPlan s w).directSlots.getD i 0 < 2 ^ 64 := by rw [← rawXD_slot hi]; omega
  have e : gen ^ (rawXD fs fp hn d0).slot i = Hints.count ((xPlan s w).directSlots.getD i 0) := by
    show gen ^ (slotsOf (xPlan s w)).getD i 0 = _
    rw [rawXD_slot hi, Sig.count_eq hlt, gen_pow_eq_ofK]
  rw [l2Pops, e]
  exact SameStreams.append (a := [_]) (SameStreams.refl _) (Sig.xSegPops_sameStreams _ _ _)

theorem rawSD_slot {i : ℕ} (hi : i < (hRawS s w).length) :
    (slotsOf (sPlan s w)).getD i 0 = (sPlan s w).directSlots.getD i 0 := by
  obtain ⟨hk', hs, e, -⟩ := plan_raw s.claims.sphincs ((hRawS s w).map (·.1))
    (w.children.map (·.statement.claims.sphincs)) (k := i) (by simpa using hi)
  exact (List.getD_eq_getElem _ _ hs).trans (e.trans (List.getD_eq_getElem _ _ hk').symm)

/-- **`main_loop3`'s entries are the honest pushes' raw leanSPHINCS segment**, stream by stream. -/
theorem rawS_pops_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (hl : GuestLimits s w) (d0 : LeanSphincsClaim × Sphincs.Signature) :
    SameStreams ((List.range' 0 ((hRawS s w).length - 0)).flatMap (l4Pops (rawSD fs fp hn d0)))
      ((w.sphincsSignatures.zip (coveragePlan s.claims.sphincs (w.sphincsSignatures.map (·.1))
          (w.children.map (·.statement.claims.sphincs))).directSlots).flatMap
        (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) :: Hints.sphincsHints c.1.1 c.1.2 c.2)) := by
  have hlen := plan_raw_length s.claims.sphincs (w.sphincsSignatures.map (·.1))
    (w.children.map (·.statement.claims.sphincs))
  rw [List.length_map] at hlen
  rw [flatMap_range_getD _ _ d0 0 _ hlen.ge, Nat.sub_zero, ← List.range_eq_range']
  refine sameStreams_flatMap fun i hi => ?_
  have hi : i < (hRawS s w).length := List.mem_range.mp hi
  have hb := regions_lt hl
  have hsl := ss_lt (s := s) (w := w) hi
  have hlt : (sPlan s w).directSlots.getD i 0 < 2 ^ 64 := by rw [← rawSD_slot hi]; omega
  have e : gen ^ (rawSD fs fp hn d0).slot i = Hints.count ((sPlan s w).directSlots.getD i 0) := by
    show gen ^ (slotsOf (sPlan s w)).getD i 0 = _
    rw [rawSD_slot hi, Sig.count_eq hlt, gen_pow_eq_ofK]
  rw [l4Pops, e]
  exact SameStreams.append (a := [_]) (SameStreams.refl _)
    (Sig.spSegPops_sameStreams _ _ _ (ss_verify hn d0 hi))

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s entries against the honest pushes

* `levelHints_names`, `childSeg_names`: the children's segment pops no LeanDA stream;
* `main_pops_honest`: `main`'s entries at the honest oracle, its callees' agreeing with their segments of `honestPushes`, agree with `honestPushes` stream by stream.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Node

@[expose] public section

/-- A push on both sides keeps them agreeing. -/
theorem SameStreams.cons {a b : List Pop} (x : Pop) (e : SameStreams a b) : SameStreams (x :: a) (x :: b) :=
  (SameStreams.refl [x]).append e

/-! ## Stream names -/

/-- LeanDA's streams. -/
def daNames : List String := ["da_challenge", "da_n_blobs", "da_symbols"]

theorem daHints_names (c : DaClaim) (w : Da.MatrixWitness) : ∀ p ∈ Hints.daHints c w, p.1 ∈ daNames := by
  intro p hp
  rw [Hints.daHints, List.cons_append, List.cons_append, List.nil_append] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp [daNames]
  rcases List.mem_cons.mp hp with rfl | hp
  · simp [daNames]
  obtain ⟨j, -, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨row, -, rfl⟩ := List.mem_map.mp hp
  simp [daNames]

/-- The children's streams. -/
def childNames : List String :=
  ["child_meta", "signers_split", "child_mono", "child_claim_gap", "child_claim_index", "child_defer", "child_da",
    "stream", "zc_tau_max", "table_logs", "col_group_order", "block_group_order", "merkle_leaf_rows",
    "merkle_children", "merkle_caps", "merkle_cap_active"]

theorem levelHints_names (first : Bool) (depth count : ℕ) (phase : List Opening) :
    ∀ p ∈ Hints.levelHints first depth count phase, p.1 ∈ childNames := by
  intro p hp
  simp only [Hints.levelHints, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨_, _, rfl | rfl⟩ | rfl | rfl <;> simp [childNames]

theorem merkleHints_names : ∀ (first : Bool) (qs : List (ℕ × List ℕ)) (phases : List (List Opening)),
    ∀ p ∈ Hints.merkleHints first qs phases, p.1 ∈ childNames
  | first, (d, ps) :: rest, ph :: phs, p, hp => by
    rw [Hints.merkleHints] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact levelHints_names first d ps.length ph p hp
    · exact merkleHints_names false rest phs p hp
  | _, [], _, p, hp => by unfold Hints.merkleHints at hp; simp at hp
  | _, _ :: _, [], p, hp => by unfold Hints.merkleHints at hp; simp at hp

theorem childHints_names (bytecode : List K) (iv : Digest256) (c : Child) :
    ∀ p ∈ Hints.childHints bytecode iv c, p.1 ∈ childNames := by
  intro p hp
  unfold Hints.childHints at hp
  split at hp
  · simp at hp
  · have hq := merkleHints_names true (Hints.childQueries bytecode iv c) c.proof.openings
    dsimp only at hp
    rcases List.mem_append.mp hp with hp | hp
    · revert hp
      revert p
      simp only [childNames] at hq ⊢
      simp
      intro a b h _
      simpa using hq (a, b) h
    · exact hq p hp

theorem childSlotPushes_names (offsets : List ℕ) : ∀ p ∈ Hints.childSlotPushes offsets, p.1 ∈ childNames := by
  intro p hp
  unfold Hints.childSlotPushes at hp
  split at hp
  · simp at hp
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [childNames]
    split at hp <;> simp only [List.mem_cons, List.mem_map] at hp <;>
      rcases hp with rfl | ⟨_, _, rfl⟩ <;> simp [childNames]

/-- **The children's segment of `honestPushes`.** -/
def childSeg (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : List Pop :=
  ((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).flatMap (fun ((c, xs), ss) ↦
    ("child_meta", [Hints.count c.statement.claims.xmss.length, Hints.count c.statement.claims.sphincs.length]) ::
      Hints.childSlotPushes xs ++ Hints.childSlotPushes ss ++
      [("child_defer", c.statement.deferredClaim.toWords), ("child_da", digestCells c.statement.claims.daDigest)] ++
      Hints.childHints bytecode iv c)

theorem childSeg_names (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    ∀ p ∈ childSeg bytecode iv s w, p.1 ∈ childNames := by
  intro p hp
  obtain ⟨⟨⟨c, xs⟩, ss⟩, -, hp⟩ := List.mem_flatMap.mp hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp [childNames]
        · exact childSlotPushes_names xs p hp
      · exact childSlotPushes_names ss p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [childNames]
  · exact childHints_names bytecode iv c p hp

theorem not_da_of_child {x : String} (h : x ∈ childNames) : x ∉ daNames := by
  simp only [childNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [daNames]

/-! ## `main`'s entries -/

theorem gen_pow_count {n : ℕ} (h : n < 2 ^ 64) : gen ^ n = Hints.count n :=
  (gen_pow_eq_ofK n).trans (Sig.count_eq h).symm

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- The batching's or the leaf's segment of `honestPushes`. -/
def leafSeg (s : NodeStatement) (w : NodeWitness) : List Pop :=
  if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])] else Hints.batchPushes w.batchingHints

/-- The DA check's segment of `honestPushes`. -/
def daSeg (w : NodeWitness) : List Pop := (w.daMatrix.map fun c ↦ Hints.daHints c.1 c.2).getD []

theorem leafSeg_names : ∀ p ∈ leafSeg s w, p.1 ∉ daNames ∧ p.1 ≠ "da_pick" := by
  intro p hp
  unfold leafSeg at hp
  split at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; simp [daNames]
  · simp only [Hints.batchPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [daNames]

theorem daSeg_names : ∀ p ∈ daSeg w, p.1 ∈ daNames := by
  intro p hp
  unfold daSeg at hp
  cases hm : w.daMatrix with
  | none => rw [hm] at hp; simp at hp
  | some c => rw [hm] at hp; exact daHints_names c.1 c.2 p hp

/-- **The LeanDA segment and `da_pick` move past the children's and the batching's**, stream by stream. -/
theorem tail_sameStreams :
    SameStreams (daSeg w ++ (childSeg bytecode iv s w ++ (("da_pick", [Hints.count (Hints.daPick s w)]) :: leafSeg s w)))
      (childSeg bytecode iv s w ++ (leafSeg s w ++ (daSeg w ++ [("da_pick", [Hints.count (Hints.daPick s w)])]))) := by
  have hda : ∀ p ∈ daSeg w, p.1 ≠ "da_pick" := fun p hp h => by
    have := daSeg_names p hp; rw [h] at this; simp [daNames] at this
  refine (sameStreams_append_comm fun p hp q hq => ?_).trans ?_
  · have hp' := daSeg_names p hp
    rcases List.mem_append.mp hq with hq | hq
    · exact fun e => not_da_of_child (childSeg_names bytecode iv s w q hq) (e ▸ hp')
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hda p hp
      · exact fun e => (leafSeg_names q hq).1 (e ▸ hp')
  · rw [List.append_assoc]
    refine (SameStreams.refl _).append ?_
    rw [List.cons_append, ← List.singleton_append]
    refine (sameStreams_append_comm fun p hp q hq => ?_).trans (SameStreams.of_eq (by rw [List.append_assoc]))
    rw [List.mem_singleton] at hp
    subst hp
    rcases List.mem_append.mp hq with hq | hq
    · exact fun e => (leafSeg_names q hq).2 e.symm
    · exact fun e => hda q hq e.symm

/-- **`main`'s entries are the honest pushes**, stream by stream, its callees' agreeing with their segments: the claim
lists', the duplicates', the raw signatures', the DA check's, the children's, the batching's; `exponent_tables` and
`statement_digest` popping nothing. -/
theorem main_pops_honest (fs : FnId → ℕ) (fp : ℕ) (hl : GuestLimits s w)
    {pe px ps p0 p1 p2 p3 pd p5 pa pst : List Pop} (he : pe = []) (hst : pst = [])
    (hx : SameStreams px (Hints.listPushes "claims"
      (s.claims.xmss.map fun c ↦ Hints.claimCells c.1.root c.1.parameter c.2)))
    (hs : SameStreams ps (Hints.listPushes "claims"
      (s.claims.sphincs.map fun c ↦ Hints.claimCells c.1.publicSeed c.1.root c.2)))
    (h0 : SameStreams p0 ((xPlan s w).duplicates.map fun c ↦ ("dup_claims", Hints.claimCells c.1.root c.1.parameter c.2)))
    (h1 : SameStreams p1
      ((sPlan s w).duplicates.map fun c ↦ ("dup_claims", Hints.claimCells c.1.publicSeed c.1.root c.2)))
    (h2 : SameStreams p2 ((w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
      (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) :: Hints.xmssHints c.1.1 c.1.2 c.2)))
    (h3 : SameStreams p3 ((w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
      (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) :: Hints.sphincsHints c.1.1 c.1.2 c.2)))
    (hd : w.daMatrix.isSome → SameStreams pd (daSeg w))
    (h5 : SameStreams p5 (childSeg bytecode iv s w))
    (ha : w.children ≠ [] → SameStreams pa (Hints.batchPushes w.batchingHints)) :
    SameStreams (mainOwnPops (hm fs fp iv s w) pe px ps p0 p1 p2 p3 pd p5 pa pst)
      (Hints.honestPushes bytecode iv s w) := by
  have hb : MainBounds (2 ^ 23) (hm fs fp iv s w) := hData_bounds hl fs fp
  have hmeta : (hm fs fp iv s w).cnt.map (gen ^ ·) = [Hints.count s.claims.xmss.length,
      Hints.count (xPlan s w).duplicates.length, Hints.count w.xmssSignatures.length, Hints.count s.claims.sphincs.length,
      Hints.count (sPlan s w).duplicates.length, Hints.count w.sphincsSignatures.length,
      Hints.count w.children.length, Hints.count ((w.daMatrix.map fun _ ↦ 1).getD 0)] := by
    have := hb.nc
    have := hb.nd
    simp only [MainIn.cnt, List.map_cons, List.map_nil]
    rw [gen_pow_count (by have := hb.lx; omega), gen_pow_count (by have := hb.xd; omega),
      gen_pow_count (by have := hb.rx; omega), gen_pow_count (by have := hb.ls; omega),
      gen_pow_count (by have := hb.sd; omega), gen_pow_count (by have := hb.rs; omega),
      gen_pow_count (by omega), gen_pow_count (by omega)]
    rfl
  have hpick : gen ^ (hm fs fp iv s w).pick = Hints.count (Hints.daPick s w) := by
    have := hb.pick
    have := hb.nc
    exact gen_pow_count (by omega)
  have hPD : SameStreams (if (hm fs fp iv s w).nd = 1 then pd else []) (daSeg w) := by
    show SameStreams (if (w.daMatrix.map fun _ ↦ 1).getD 0 = 1 then pd else []) _
    by_cases hs : w.daMatrix.isSome
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      have e : (w.daMatrix.map fun _ ↦ 1).getD 0 = 1 := by rw [hc]; rfl
      simp only [e, ↓reduceIte]
      exact hd hs
    · have hn : w.daMatrix = none := Option.not_isSome_iff_eq_none.mp hs
      simp only [zero_ne_one, ↓reduceIte, daSeg, hn, Option.map_none, Option.getD_none]
      exact SameStreams.refl _
  have hLB : SameStreams (if (hm fs fp iv s w).nc = 0 then [("leaf_defer", [(hm fs fp iv s w).leaf])] else pa)
      (leafSeg s w) := by
    show SameStreams (if w.children.length = 0 then [("leaf_defer", [s.deferredClaim.bytecodeValue])] else pa) _
    unfold leafSeg
    by_cases hc : w.children = []
    · simp only [hc, List.length_nil, ↓reduceIte]; exact SameStreams.refl _
    · rw [ite_neg' (fun h => hc (List.eq_nil_of_length_eq_zero h)), ite_neg' hc]; exact ha hc
  have hH : Hints.honestPushes bytecode iv s w = [("meta", [Hints.count s.claims.xmss.length,
      Hints.count (xPlan s w).duplicates.length, Hints.count w.xmssSignatures.length, Hints.count s.claims.sphincs.length,
      Hints.count (sPlan s w).duplicates.length, Hints.count w.sphincsSignatures.length,
      Hints.count w.children.length, Hints.count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
      ("fiat_shamir_iv", digestCells iv)] ++
    Hints.listPushes "claims" (s.claims.xmss.map fun c ↦ Hints.claimCells c.1.root c.1.parameter c.2) ++
    Hints.listPushes "claims" (s.claims.sphincs.map fun c ↦ Hints.claimCells c.1.publicSeed c.1.root c.2) ++
    ((xPlan s w).duplicates.map (fun c ↦ Hints.claimCells c.1.root c.1.parameter c.2) ++
      (sPlan s w).duplicates.map (fun c ↦ Hints.claimCells c.1.publicSeed c.1.root c.2)).map ("dup_claims", ·) ++
    (w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
      (fun (c, slot) ↦ ("raw_index", [Hints.count slot]) :: Hints.xmssHints c.1.1 c.1.2 c.2) ++
    (w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
      (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) :: Hints.sphincsHints c.1.1 c.1.2 c.2) ++
    childSeg bytecode iv s w ++ leafSeg s w ++ daSeg w ++ [("da_pick", [Hints.count (Hints.daPick s w)])] := by
    rfl
  rw [hH, mainOwnPops, he, hst, List.nil_append, List.append_nil, hmeta, hpick]
  simp only [List.map_append, List.map_map, List.append_assoc, List.cons_append, List.nil_append]
  refine SameStreams.cons _ (SameStreams.cons _ ?_)
  refine (hx.append (hs.append (h0.append (h1.append (h2.append (h3.append
    (hPD.append (h5.append (SameStreams.cons _ hLB))))))))).trans ?_
  refine (SameStreams.refl _).append ((SameStreams.refl _).append ((SameStreams.refl _).append
    ((SameStreams.refl _).append ((SameStreams.refl _).append ((SameStreams.refl _).append ?_)))))
  exact tail_sameStreams

end
end LeanVM.Guest.B1.Main
