/-
  LeanVM.Guest.B1.Main.MainPushes

  On an honest run, `main`'s entries (`mainOwnPops`) are `Hints.honestPushes`', stream by stream, given its callees' entries against their segments.
-/

module

public import LeanVM.Guest.B1.Main.MainPops
public import LeanVM.Guest.B1.Main.MainGoalsG
public import LeanVM.Guest.B1.Main.RawAt
public import LeanVM.Guest.B1.Main.RelAtInP
public import LeanVM.Guest.B1.Sig.XmssComplete
import LeanVM.Guest.B1.Sig.XmssVerify
public import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.Main.CompleteP
import LeanVM.Guest.B1.Common.Find

/-!
# The raw loops' entries against the honest pushes

* `Memory.sameStreams_flatMap`: stream-by-stream equality, pointwise under a `flatMap`;
* `flatMap_range_getD`: a `flatMap` over a zip as one over the indices;
* `rawXD_slot`: raw signature `i`'s slot is `coveragePlan`'s `directSlots[i]`;
* `rawX_pops_sameStreams`: `main_loop3`'s entries from the counter `1` (`rawX_loopP`) are the raw
  leanXMSS segment of the honest pushes `(rawX.zip xr.directSlots).flatMap …`, stream by stream
  (`Sig.xmssPops_sameStreams`).
-/

/-!
# `main_loop3`, placed with its pops

`RawAt`'s proof of `rawX_step` with the trees: the body's walk at the completing valuation of
`Sig.verify_lean_xmss_complete` is the prelude's atoms, the check (`FallPops`), the epilogue's atoms
and the self-call, so `relAtInP_of_walk_loop` places it, the loop placing nothing (`rawX_pure`).

* `rawXPops D i`: iteration `i`'s entries, its raw index `g^(slot i)` then the check's;
* `rawX_stepP`: an iteration, its tail's entries after its own;
* `rawX_loopP`: the loop from the counter `g^i` pops iterations `i ..< nrx`' entries in order.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef Returns disj_nil)
open LeanVM.Guest.B1.Digest (claimCells slotCells)

@[expose] public section

/-- **Iteration `i`'s entries**: its raw index, then its signature's check's. -/
noncomputable def rawXPops {nrx X tb : ℕ} {Lin : Layout} (D : RawXData nrx X tb Lin) (i : ℕ) : List Pop :=
  ("raw_index", [gen ^ (slotCells * D.slot i)]) :: Sig.xmssPops (D.pk i) (D.msg i) (D.sig i)

theorem rawX_loop : coreProgram.loop fn_idx% «main_loop3» = true := by decide +kernel

/-- `main_loop3`'s epilogue before its self-call. -/
def rawXPostA : List Stmt := rawXPostT.take 5

/-- `main_loop3`'s self-call. -/
def rawXCall : Stmt :=
  .callIf (.n (val% «main_loop3» "s5#2")) fn_idx% «main_loop3»
    [.n (val% «main_loop3» "s5#4"), .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lx_last_g"),
      .n (val% «main_loop3» "lx_table")]

theorem rawX_body_split : (fn% «main_loop3»).body = (rawXPreT ++ Sig.xSeg ++ rawXPostA) ++ [rawXCall, .ret []] := by
  rw [rawX_split, rawXPre_eq, rawXPost_eq, rawXSeg_eq, List.append_assoc, List.append_assoc]
  rfl

theorem rawXPre_fallPops (rd : Reader) (σ : Val) :
    FallPops rd σ rawXPreT [("raw_index", [σ (.n (val% «main_loop3» "idx"))])] := ⟨_, rfl, rfl, rfl⟩

theorem rawXPostA_fallPops (rd : Reader) (σ : Val) : FallPops rd σ rawXPostA [] := ⟨_, rfl, rfl, rfl⟩

/-- **One iteration of `main_loop3`, placed, with its pops**: its raw index and its check's, then its tail's `pt`
(`[]` after the last). -/
theorem rawX_stepP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X tb Lin) (hX : slotCells * X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx) {fp c Bt m : ℕ} {pt : List Pop}
    (htail : if i + 1 < nrx then
        RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) (fp + fs fn_idx% «main_loop3») c Bt m
          fn_idx% «main_loop3» (rawXArgsAt (i + 1) nrx X tb) [] pt
      else Bt = fs (tailKey fn_idx% «main_loop3») ∧ m = 0 ∧ pt = []) :
    RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c (fs fn_idx% «main_loop3» + Bt) m
      fn_idx% «main_loop3» (rawXArgsAt i nrx X tb) [] (rawXPops D i ++ pt) := by
  have hs := D.slot_lt i hi
  set T : CallRel := fun _ _ _ => True with hT
  have hsg : rawXσ rd i nrx X tb (D.slot i) Sig.xSigner = gen ^ (tb + slotCells * D.slot i) := (pow_add ..).symm
  have hv := D.verify i hi
  have hc : ∀ k < 5, LoadHolds rd (rawXσ rd i nrx X tb (D.slot i) Sig.xSigner) k
      ((Prover.cellsOfBytes (Node.LeanXmssClaim.bytes (D.pk i, D.msg i))).getD k 0) := by
    intro k hk
    have := D.claim rd hl hL i hi k hk
    rw [Node.LeanXmssClaim.toList_toClaim] at this
    rw [hsg]; exact this
  obtain ⟨σ', hext, ⟨hσ', hpops⟩, hseg⟩ := Sig.verify_lean_xmss_complete (C := T)
    (fun j hj => hl j (by omega)) hc hv
  have hoff : ∀ ss, offSeg ss = true →
      ∀ v ∈ Stmt.valsList ss, rawXσ rd i nrx X tb (D.slot i) v = σ' v := by
    intro ss h v hv
    have := List.all_eq_true.mp h v hv
    refine (hext v fun k h1 h2 e => ?_).symm
    subst e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Sig.xLo, Sig.xHi] at h1 h2 this
    omega
  have hpar : (fn% «main_loop3»).params.map σ' = rawXArgsAt i nrx X tb := by
    rw [← rawXσ_params rd i nrx X tb (D.slot i), rawX_params, List.map_map, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply]
    exact hext.apply (Or.inl (by simp only [List.mem_range] at hk; simp only [Sig.xLo]; omega))
  -- the body holds
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (rawXPost_holds (C := T) (rd := rd) (X := X) (tb := tb) (s := D.slot i) hnrx hi fun _ => trivial)
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (rawXPre_holds (C := T) D hX hl hL hi
      (next := Stmt.HoldsList T rd σ' (Sig.xSeg ++ rawXPostT) False (fun rs => rs = []))
      (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList T rd σ' (fn% «main_loop3»).body False (fun rs => rs = []) := by
    rw [rawX_split, rawXPre_eq, rawXPost_eq, rawXSeg_eq]
    generalize Sig.xSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  -- the path
  have hF : FallPops rd σ' (rawXPreT ++ Sig.xSeg ++ rawXPostA)
      ([("raw_index", [σ' (.n (val% «main_loop3» "idx"))])] ++ Sig.xmssPops (D.pk i) (D.msg i) (D.sig i) ++ []) :=
    ((rawXPre_fallPops rd σ').append (hpops σ' fun _ _ => rfl)).append (rawXPostA_fallPops rd σ')
  obtain ⟨es1, hw1, hc1, hp1⟩ := hF
  set ct : Ev := if σ' (.n (val% «main_loop3» "s5#2")) = 0 then .skip fn_idx% «main_loop3»
      [.n (val% «main_loop3» "s5#4"), .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lx_last_g"),
        .n (val% «main_loop3» "lx_table")]
    else .call fn_idx% «main_loop3»
      [.n (val% «main_loop3» "s5#4"), .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lx_last_g"),
        .n (val% «main_loop3» "lx_table")] [] with hct
  have hfb := rawX_body_split
  have hfb' : (fn% «main_loop3»).body = rawXPreT ++ (Sig.xSeg ++ rawXPostT) := by
    rw [rawX_split, rawXPre_eq, rawXPost_eq, rawXSeg_eq]
  have hf := find% «main_loop3»
  have hloop := rawX_loop
  have hpure0 := rawX_pure _ (List.mem_singleton_self _) _ hf
  generalize fn% «main_loop3» = fn at hf hfb hfb' hpar hbody hpure0
  have hw : walk σ' fn.body = .ret (es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct]) [] := by
    rw [hfb, walk_append_fall _ hw1]
    simp [walk, walk1, Out.seq, Out.pre, rawXCall, hct]
  set es := es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct] with hes
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf _ (List.mem_of_find?_eq_some hf)) hbody
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ') fn.body hpure0
  rw [hw] at hpure
  have hal : allocs σ' es = [] := allocs_pure hpure
  -- the guard
  have e66 : σ' (.n (val% «main_loop3» "s5#2")) = gen ^ i * word 2 0 + gen ^ nrx := by
    rw [hext.apply (k := val% «main_loop3» "s5#2") (by simp only [Sig.xHi]; omega)]; rfl
  have htk : decide (σ' (.n (val% «main_loop3» "s5#2")) ≠ 0) = decide (i + 1 < nrx) := by
    rw [e66, guard_taken hnrx (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hcalls : calls es = [] ++ [⟨fn_idx% «main_loop3», [.n (val% «main_loop3» "s5#4"),
      .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lx_last_g"),
      .n (val% «main_loop3» "lx_table")], [], decide (i + 1 < nrx)⟩] := by
    rw [hes, Memory.calls_append', hc1, ← htk, hct]
    by_cases h0 : σ' (.n (val% «main_loop3» "s5#2")) = 0
    · rw [ite_eq_left h0, decide_eq_false (not_not.mpr h0)]; rfl
    · rw [ite_eq_right h0, decide_eq_true h0]; rfl
  have hargs : ([.n (val% «main_loop3» "s5#4"), .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lx_last_g"),
      .n (val% «main_loop3» "lx_table")] : List V).map σ' =
      rawXArgsAt (i + 1) nrx X tb := by
    have e68 : σ' (.n (val% «main_loop3» "s5#4")) = gen ^ (i + 1) := by
      rw [hext.apply (k := val% «main_loop3» "s5#4") (by simp only [Sig.xHi]; omega)]
      show gen ^ i * word 2 0 = _
      rw [word_gen, gen_pow_mul_gen]
    have ek : ∀ k < 4, σ' (.n k) = rawXσ rd i nrx X tb (D.slot i) (.n k) := fun k hk =>
      hext.apply (Or.inl (by simp only [Sig.xLo]; omega))
    simp only [List.map_cons, List.map_nil, e68, ek _ (show val% «main_loop3» "bound" < 4 by decide),
      ek _ (show val% «main_loop3» "lx_last_g" < 4 by decide),
      ek _ (show val% «main_loop3» "lx_table" < 4 by decide)]
    rfl
  -- the pops
  have hps : splice rd σ' es ([] ++ [pt]) = rawXPops D i ++ pt := by
    have e56 : σ' (.n (val% «main_loop3» "idx")) = gen ^ (slotCells * D.slot i) := by
      rw [hext.apply (k := val% «main_loop3» "idx") (by simp only [Sig.xLo]; omega)]; rfl
    rw [hes, splice_append_of_calls_nil _ _ hc1, hp1, e56, List.append_nil]
    have : splice rd σ' [.inK (.n (val% «main_loop3» "s5#2")), ct] [pt] = pt := by
      rw [hct]; split <;> simp [splice]
    rw [List.nil_append, this]
    rfl
  have h := relAtInP_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ') (rd := rd)
    coreProgram_wf (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (Rt := RegionL Lin)
    (Dt := RegionL []) (fp := fp) (c := c) (Bt := Bt) (m := m) (N := 0) (pss := []) (pt := pt)
    hf hloop hpar hw rfl (fun e he => (hsat.1 e he).1) hcalls ?_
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
    have h2 : σ' Sig.xSigner = gen ^ (tb + slotCells * D.slot i) := by
      rw [show Sig.xSigner = .n (val% «main_loop3» "slot") from rfl,
        hext.apply (k := val% «main_loop3» "slot") (by simp only [Sig.xLo]; omega)]
      exact hsg
    have hld := rawX_loads (Lin := Lin) hfb' Lift.rawXSeg_leafOk h2 (D.regSlot i hi)
    rw [hw] at hld
    obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    obtain ⟨k, hk, hr⟩ := hld e he A hea
    exact ⟨k, hk, Or.inr (Or.inl hr)⟩

/-- **`main_loop3` from the counter `g^i`, placed, with its pops**: iterations `i ..< nrx`' entries in order. -/
theorem rawX_loopP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X tb Lin) (hX : slotCells * X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ i < nrx, ∀ fp c, RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) 0 fn_idx% «main_loop3» (rawXArgsAt i nrx X tb) []
      ((List.range' i (nrx - i)).flatMap (rawXPops D)) := by
  suffices key : ∀ t i, i + 1 + t = nrx → ∀ fp c, RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) 0 fn_idx% «main_loop3» (rawXArgsAt i nrx X tb) []
      ((List.range' i (nrx - i)).flatMap (rawXPops D)) from
    fun i hi => key (nrx - i - 1) i (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi fp c
    have h := rawX_stepP fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (Bt := fs (tailKey fn_idx% «main_loop3»))
      (m := 0) (pt := []) (by omega) (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact ⟨rfl, rfl, rfl⟩)
    rw [show nrx - i = 1 by omega, List.range'_one, List.flatMap_singleton, show 1 * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3») =
      fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3») by ring]
    rw [List.append_nil] at h
    exact h
  | succ t ih =>
    intro i hi fp c
    have h := rawX_stepP fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (by omega)
      (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]; exact ih (i + 1) (by omega) (fp + fs fn_idx% «main_loop3») c)
    rw [show nrx - i = nrx - (i + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
      show (nrx - (i + 1) + 1) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3») =
        fs fn_idx% «main_loop3» + ((nrx - (i + 1)) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) by ring]
    exact h

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Coverage (coveragePlan)

@[expose] public section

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

/-- **`main_loop3`'s entries are the honest pushes' raw leanXMSS segment**, stream by stream. -/
theorem rawX_pops_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (d0 : LeanXmssClaim × LeanXmss.Signature) :
    SameStreams ((List.range' 0 ((hRawX s w).length - 0)).flatMap (rawXPops (rawXD fs fp hn d0)))
      ((w.xmssSignatures.zip (coveragePlan s.claims.xmss (w.xmssSignatures.map (·.1))
          (w.children.map (·.statement.claims.xmss))).directSlots).flatMap
        (fun (c, slot) ↦ ("raw_index", [Hints.count (Prover.slotCells * slot)]) ::
            Hints.xmssHints c.1.1 c.1.2 c.2)) := by
  simp only [Prover.xmssHints_eq_fields]
  have hlen := plan_raw_length s.claims.xmss (w.xmssSignatures.map (·.1))
    (w.children.map (·.statement.claims.xmss))
  rw [List.length_map] at hlen
  rw [flatMap_range_getD _ _ d0 0 _ hlen.ge, Nat.sub_zero, ← List.range_eq_range']
  refine Memory.sameStreams_flatMap fun i hi => ?_
  have hi : i < (hRawX s w).length := List.mem_range.mp hi
  have e : gen ^ (Digest.slotCells * (rawXD fs fp hn d0).slot i) =
      Hints.count (Prover.slotCells * (xPlan s w).directSlots.getD i 0) := by
    show gen ^ (Prover.slotCells * (slotsOf (xPlan s w)).getD i 0) = _
    rw [rawXD_slot hi, gen_pow_count']
  rw [rawXPops, e]
  exact (SameStreams.refl [_]).append (Sig.xmssPops_sameStreams _ _ _)

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s entries against the honest pushes

* `levelHintsAt_names`, `childSeg_names`: the children's segment pops no LeanDA stream;
* `main_pops_honest`: `main`'s entries at the honest oracle, its callees' agreeing with their segments of `honestPushes`, agree with `honestPushes` stream by stream.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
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

/-- The children's statements' streams (`main_loop7`). -/
def childStmtNames : List String :=
  ["child_meta", "signers_split", "child_mono", "child_claim_gap", "child_claim_index", "child_defer", "child_da"]

/-- The children's proofs' streams (`main_loop8`'s `verify_sub`). -/
def childProofNames : List String :=
  ["stream", "zc_tau_max", "table_logs", "col_group_order", "block_group_order", "merkle_leaf_rows",
    "merkle_children", "merkle_caps", "merkle_cap_active", "merkle_slots"]

/-- The children's streams. -/
def childNames : List String := childStmtNames ++ childProofNames

theorem levelHintsAt_names (zeros depth count : ℕ) (phase : List Opening) :
    ∀ p ∈ Hints.levelHintsAt zeros depth count phase, p.1 ∈ childProofNames := by
  intro p hp
  simp only [Hints.levelHintsAt, Hints.queryPushes, Hints.capPushes, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
  rcases hp with ⟨_, _, (rfl | rfl) | ⟨_, _, rfl⟩⟩ | rfl | rfl <;> simp [childProofNames]

theorem merkleHints_names : ∀ (zeros : ℕ) (phases : List (List Opening)),
    ∀ p ∈ Hints.merkleHints zeros phases, p.1 ∈ childProofNames
  | zeros, ph :: phs, p, hp => by
    rw [Hints.merkleHints] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact levelHintsAt_names zeros _ _ ph p hp
    · exact merkleHints_names 0 phs p hp
  | _, [], p, hp => by simp [Hints.merkleHints] at hp

theorem childHints_names (bytecode : List K) (iv : Digest256) (c : Child) :
    ∀ p ∈ Hints.childHints bytecode iv c, p.1 ∈ childProofNames := by
  intro p hp
  unfold Hints.childHints at hp
  split at hp
  · next layout _ read _ _ =>
    dsimp only at hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [childProofNames]
    · exact merkleHints_names _ read.openings p hp
  · simp at hp

theorem childSlotPushes_names (offsets : List ℕ) :
    ∀ p ∈ Hints.childSlotPushes offsets, p.1 ∈ childStmtNames := by
  intro p hp
  unfold Hints.childSlotPushes at hp
  split at hp
  · simp at hp
  · simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [childStmtNames]
    split at hp <;> simp only [List.mem_cons, List.mem_map] at hp <;>
      rcases hp with rfl | ⟨_, _, rfl⟩ <;> simp [childStmtNames]

/-- **The children's segment of `honestPushes`.** -/
def childSeg (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (((w.children.zip (xPlan s w).childSlots).zip (sPlan s w).childSlots).zip (pPlan s w).childSlots).flatMap
    (fun (((c, xs), ss), ps) ↦
    ("child_meta", [Hints.count c.statement.claims.xmss.length, Hints.count c.statement.claims.sphincs.length,
        Hints.count c.statement.claims.leanPcs.length]) ::
      Hints.childSlotPushes xs ++ Hints.childSlotPushes ss ++ Hints.childSlotPushes ps ++
      [("child_defer", c.statement.deferredClaim.toWords), ("child_da", digestCells c.statement.claims.daDigest)] ++
      Hints.childHints bytecode iv c)

theorem childSeg_names (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    ∀ p ∈ childSeg bytecode iv s w, p.1 ∈ childNames := by
  intro p hp
  obtain ⟨⟨⟨⟨c, xs⟩, ss⟩, ps⟩, -, hp⟩ := List.mem_flatMap.mp hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [childNames, List.mem_append]
    left
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_append.mp hp with hp | hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · simp [childStmtNames]
          · exact childSlotPushes_names xs p hp
        · exact childSlotPushes_names ss p hp
      · exact childSlotPushes_names ps p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [childStmtNames]
  · exact List.mem_append_right _ (childHints_names bytecode iv c p hp)

theorem not_da_of_child {x : String} (h : x ∈ childNames) : x ∉ daNames := by
  simp only [childNames, childStmtNames, childProofNames, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [daNames]

/-! ## `main`'s entries -/

theorem gen_pow_count {n : ℕ} (_h : n < 2 ^ 64) : gen ^ n = Hints.count n := gen_pow_count'

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- The batching's or the leaf's segment of `honestPushes`. -/
def leafSeg (s : NodeStatement) (w : NodeWitness) : List Pop :=
  if w.children = [] then [("leaf_defer", [s.deferredClaim.bytecodeValue])] else Hints.batchPushes w.batchingHints

/-- The DA check's segment of `honestPushes`. -/
def daSeg (w : NodeWitness) : List Pop := (w.daMatrix.map fun c ↦ Hints.daHints c.1 c.2).getD []

/-- The merge's segment of `honestPushes`: the merged statement's slot, then its hints, each input's slot and mark
read off the children's lists (`childEntryOf`). -/
def mergeSeg (s : NodeStatement) (w : NodeWitness) : List Pop :=
  (((pPlan s w).directSlots.drop w.rawLeanPcs.length).zip w.leanPcsMerge.toList).flatMap
    (fun (slot, first, second) ↦
    let entryOf hashes := Hints.childEntryOf ((LeanPcs.statementOfHashes hashes).getD
      (Vector.replicate 40 0)) (w.children.map (·.statement.claims)) (pPlan s w).childSlots
      (w.xmssSignatures.length + w.sphincsSignatures.length + w.rawLeanPcs.length + w.mergedLeanPcs.toList.length)
    ("lean_pcs_merge_index", [Hints.count (Prover.slotCells * slot)]) ::
      Hints.leanPcsMergeHints first second (entryOf first) (entryOf second))

/-- The streams of the merge's hints. -/
def mergeNames : List String := ["lean_pcs_merge_index", "lean_pcs_merge", "lean_pcs_merge_hashes", "lean_pcs_periods"]

theorem mergeSeg_names : ∀ p ∈ mergeSeg s w, p.1 ∈ mergeNames := by
  intro p hp
  obtain ⟨⟨slot, first, second⟩, -, hp⟩ := List.mem_flatMap.mp hp
  simp only [Hints.leanPcsMergeHints, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [mergeNames, Hints.leanPcsPeriods]

theorem not_merge_of_child {x : String} (h : x ∈ childNames) : x ∉ mergeNames := by
  simp only [childNames, childStmtNames, childProofNames, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [mergeNames]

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

/-- **The merge's segment moves before the LeanDA and the children's**, stream by stream: they share no stream. -/
theorem merge_tail_sameStreams :
    SameStreams (daSeg w ++ (childSeg bytecode iv s w ++ (mergeSeg s w ++
        (("da_pick", [Hints.count (Hints.daPick s w)]) :: leafSeg s w))))
      (mergeSeg s w ++ (childSeg bytecode iv s w ++ (leafSeg s w ++ (daSeg w ++
        [("da_pick", [Hints.count (Hints.daPick s w)])])))) := by
  have hc : SameStreams ((daSeg w ++ childSeg bytecode iv s w) ++ mergeSeg s w)
      (mergeSeg s w ++ (daSeg w ++ childSeg bytecode iv s w)) := by
    refine sameStreams_append_comm fun p hp q hq => fun e => ?_
    have hq' := mergeSeg_names q hq
    rcases List.mem_append.mp hp with hp | hp
    · have := daSeg_names p hp
      rw [e] at this
      simp only [mergeNames, List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with h | h | h | h <;> rw [h] at this <;> simp [daNames] at this
    · exact not_merge_of_child (childSeg_names bytecode iv s w p hp) (e ▸ hq')
  refine (SameStreams.of_eq (by simp only [List.append_assoc])).trans ((hc.append (SameStreams.refl
    (("da_pick", [Hints.count (Hints.daPick s w)]) :: leafSeg s w))).trans ?_)
  rw [List.append_assoc, List.append_assoc]
  exact (SameStreams.refl _).append tail_sameStreams

/-- **`main`'s entries are the honest pushes**, stream by stream, its callees' agreeing with their segments: the three
claim lists', the three duplicates' loops', the raw signatures' and the raw leanPCS statement's loops', the DA check's,
the children's two loops', the merge's loop's, the batching's; `exponent_tables` and `statement_digest` popping
nothing. The raw leanPCS statements' segment comes before the children's and the merge's on both sides, so their
common streams (`merkle_slots`, `lean_pcs_periods`) keep their order. -/
theorem main_pops_honest (fs : FnId → ℕ) (fp : ℕ)
    {pe px ps pp p0 p1 pc p2 p3 pr pd p5 p6 pm pa pst : List Pop} (he : pe = []) (hst : pst = [])
    (hx : SameStreams px (Hints.listPushes "claims" (s.claims.xmss.map xCells)))
    (hs : SameStreams ps (Hints.listPushes "claims" (s.claims.sphincs.map sCells)))
    (hp : SameStreams pp (Hints.listPushes "claims" (s.claims.leanPcs.map pCells)))
    (h0 : SameStreams p0 ((xPlan s w).duplicates.map fun c ↦ ("dup_claims", xCells c)))
    (h1 : SameStreams p1 ((sPlan s w).duplicates.map fun c ↦ ("dup_claims", sCells c)))
    (hc : SameStreams pc ((pPlan s w).duplicates.map fun c ↦ ("dup_claims", pCells c)))
    (h2 : SameStreams p2 ((w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
      (fun (c, slot) ↦
        ("raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.xmssHints c.1.1 c.1.2 c.2)))
    (h3 : SameStreams p3 ((w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
      (fun (c, slot) ↦
        ("sp_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.sphincsHints c.1.1 c.1.2 c.2)))
    (hr : SameStreams pr ((w.rawLeanPcs.zip (pPlan s w).directSlots).flatMap
      (fun (raw, slot) ↦ ("lean_pcs_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.leanPcsStatementHints raw.2)))
    (hd : w.daMatrix.isSome → SameStreams pd (daSeg w))
    (h5 : SameStreams (p5 ++ p6) (childSeg bytecode iv s w))
    (hmg : SameStreams pm (mergeSeg s w))
    (ha : w.children ≠ [] → SameStreams pa (Hints.batchPushes w.batchingHints)) :
    SameStreams (mainOwnPops (hm fs fp iv s w) pe px ps pp p0 p1 pc p2 p3 pr pd p5 p6 pm pa pst)
      (Hints.honestPushes bytecode iv s w) := by
  have hmeta : (hm fs fp iv s w).cnt.map (gen ^ ·) = [Hints.count s.claims.xmss.length,
      Hints.count (xPlan s w).duplicates.length, Hints.count w.xmssSignatures.length, Hints.count s.claims.sphincs.length,
      Hints.count (sPlan s w).duplicates.length, Hints.count w.sphincsSignatures.length,
      Hints.count s.claims.leanPcs.length, Hints.count (pPlan s w).duplicates.length, Hints.count w.rawLeanPcs.length,
      Hints.count w.mergedLeanPcs.toList.length,
      Hints.count w.children.length, Hints.count ((w.daMatrix.map fun _ ↦ 1).getD 0)] := by
    simp only [MainIn.cnt, List.map_cons, List.map_nil, gen_pow_count']
    rfl
  have hpick : gen ^ (hm fs fp iv s w).pick = Hints.count (Hints.daPick s w) := gen_pow_count'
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
      Hints.count s.claims.leanPcs.length, Hints.count (pPlan s w).duplicates.length, Hints.count w.rawLeanPcs.length,
      Hints.count w.mergedLeanPcs.toList.length,
      Hints.count w.children.length, Hints.count ((w.daMatrix.map fun _ ↦ 1).getD 0)]),
      ("fiat_shamir_iv", digestCells iv)] ++
    Hints.listPushes "claims" (s.claims.xmss.map xCells) ++
    Hints.listPushes "claims" (s.claims.sphincs.map sCells) ++
    Hints.listPushes "claims" (s.claims.leanPcs.map pCells) ++
    ((xPlan s w).duplicates.map xCells ++ (sPlan s w).duplicates.map sCells ++
      (pPlan s w).duplicates.map pCells).map ("dup_claims", ·) ++
    (w.xmssSignatures.zip (xPlan s w).directSlots).flatMap
      (fun (c, slot) ↦
        ("raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.xmssHints c.1.1 c.1.2 c.2) ++
    (w.sphincsSignatures.zip (sPlan s w).directSlots).flatMap
      (fun (c, slot) ↦ ("sp_raw_index", [Hints.count (Prover.slotCells * slot)]) ::
          Hints.sphincsHints c.1.1 c.1.2 c.2) ++
    (w.rawLeanPcs.zip (pPlan s w).directSlots).flatMap
      (fun (raw, slot) ↦ ("lean_pcs_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.leanPcsStatementHints raw.2) ++
    mergeSeg s w ++ childSeg bytecode iv s w ++ leafSeg s w ++ daSeg w ++ [("da_pick", [Hints.count (Hints.daPick s w)])] := by
    rfl
  rw [hH, mainOwnPops, he, hst, List.nil_append, List.append_nil, hmeta, hpick]
  simp only [List.map_append, List.map_map, List.append_assoc, List.cons_append, List.nil_append]
  rw [← List.append_assoc p5 p6]
  refine SameStreams.cons _ (SameStreams.cons _ ?_)
  refine (hx.append (hs.append (hp.append (h0.append (h1.append (hc.append (h2.append (h3.append (hr.append
    (hPD.append (h5.append (hmg.append (SameStreams.cons _ hLB))))))))))))).trans ?_
  refine (SameStreams.refl _).append ((SameStreams.refl _).append ((SameStreams.refl _).append
    ((SameStreams.refl _).append ((SameStreams.refl _).append ((SameStreams.refl _).append
      ((SameStreams.refl _).append ((SameStreams.refl _).append ((SameStreams.refl _).append ?_))))))))
  exact merge_tail_sameStreams

end
end LeanVM.Guest.B1.Main
