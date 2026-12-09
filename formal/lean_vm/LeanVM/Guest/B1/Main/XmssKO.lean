/-
  LeanVM.Guest.B1.Main.XmssKO

  `main_loop2`'s honest trees decorated node by node (`KO`): each iteration's node by its raw signature's token
  states and hinted values, and `main`'s goal for it in that form.
-/

module

public import LeanVM.Guest.B1.Main.XmssKNode
public import LeanVM.Guest.B1.Main.MainKO
public import LeanVM.Guest.B1.Main.MainPopsSR
public import LeanVM.Guest.B1.Main.RelAtInE
public import LeanVM.Guest.B1.Common.KSpecLocalF
public import LeanVM.Guest.B1.Main.XmssFills
public import LeanVM.Guest.B1.Main.MainKOF
import LeanVM.Guest.B1.Main.MainLoop3E
import LeanVM.Guest.B1.Common.PathKeccak
import LeanVM.Guest.B1.Sig.Codeword
import LeanVM.Guest.Exact.MainLoop2
import LeanVM.Guest.B1.Sig.XmssLinks
import LeanVM.Guest.B1.Sig.XmssVerify
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Tactic.Ring

/-!
# `main_loop2`'s trees, `KO`

`XmssQD D`: a node of `main_loop2` at the counter `g^i` (`xIt`), `i` below the count, whose path returns and whose
names' words carry `XmssKD` of raw signature `i` of `D`. `rawX_stepPQ`, `rawX_loopPQ`: `rawX_stepP`, `rawX_loopP`
by trees every node of which is so. At such a node `main_loop2` is decorated on its own (`NodeKF`) by
`xSpD D σ` and `xFeD D σ` (`xmss_nodeKF`): `main_loop2_knode`, no token parameter, return, copy or load
(`l2_noTokCL`). So a valid tree of `main_loop2` every node of which is so is `KO` (`xmss_ko`), decorated by
`KDec.at (xSpF D) (xFeF D)`. `mainGoalsRK_l3`: `MainGoalsRR.l3` at `withExact.withKO`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Digest (claimCells)
open LeanVM.Guest.B1.Sig (XmssKD xMap xhR xhVals xhSib xHonest_kd)

@[expose] public section

/-! ## The honest nodes -/

/-- The iteration a valuation of `main_loop2` runs: the exponent of its counter. -/
noncomputable def xIt (σ : Val) : ℕ := logG (σ (.n 0))

/-- **An honest node of `main_loop2`**: at the counter `g^i`, `i` below the count, its path returning nothing and its
names' words carrying `XmssKD` of raw signature `i`. -/
def XmssQD {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (f : FnId) (σ : Val) : Prop :=
  f = fn_idx% «main_loop2» ∧ xIt σ < nrx ∧
    (∃ fn es, coreProgram.find? fn_idx% «main_loop2» = some fn ∧ walk σ fn.body = .ret es []) ∧
    XmssKD (xMap.rho σ) (D.pk (xIt σ)).toPublicKey (D.msg (xIt σ)) (xhR (D.sig (xIt σ))) (xhVals (D.sig (xIt σ)))
      (xhSib (D.sig (xIt σ)))

/-- The decoration's token states at a node: its raw signature's (`xSp`). -/
noncomputable def xSpF {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (_ : FnId) (σ : Val) :
    V → KeccakState :=
  xSp (D.pk (xIt σ)).toPublicKey (xMap.rho σ) (D.sig (xIt σ))

/-- The decoration's entries at a node: its raw signature's hinted values (`xhFe`). -/
noncomputable def xFeF {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (_ : FnId) (σ : Val) :
    List (List E) :=
  xhFe (xMap.rho σ) (D.sig (xIt σ))

/-- Iteration `i`'s hints: its raw index's, then its signature's (`xmssHints`). -/
def l2Hints {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (i : ℕ) : List Pop :=
  ("raw_index", [gen ^ D.slot i]) :: Prover.xmssHints (D.pk i) (D.msg i) (D.sig i)

/-- **An honest node of `main_loop2` with its fills**: `XmssQD`, its free `KECCAK`s after their hints with entries
(`FreeAdj`), its one call the next iteration's, entered when there is one, and its own filled entries, its callee's
after them, matching iteration `xIt σ`'s hints entry by entry. -/
def XmssQF {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (rd : Reader) (f : FnId) (σ : Val) :
    Prop :=
  XmssQD D f σ ∧ FreeAdj coreProgram f σ (xFeF D f σ) ∧
    ∃ fn es ct OF, coreProgram.find? fn_idx% «main_loop2» = some fn ∧ walk σ fn.body = .ret es [] ∧
      calls es = [ct] ∧ ct.f = fn_idx% «main_loop2» ∧
      ct.taken = decide (xIt σ + 1 < nrx) ∧ (ct.args.map σ).head? = some (gen ^ (xIt σ + 1)) ∧
      PopsMatch OF (l2Hints D (xIt σ)) ∧
      ∀ Dk : ℕ → List MarkE, (evMEL rd σ (xFeF D f σ) Dk 0 0 es).filterMap MarkE.fill =
        OF ++ if ct.taken then (Dk 0).filterMap MarkE.fill else []

/-! ## The loop with honest nodes -/

/-- **One iteration of `main_loop2`, placed, with its pops, by an honest tree** (`rawX_stepP`). -/
theorem rawX_stepPQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx) {fp c Bt m : ℕ} {pt : List Pop}
    (htail : if i + 1 < nrx then
        RelAtInCPE coreProgram fs cert rd (XmssQF D rd) (RegionL Lin) (RegionL []) (fp + fs fn_idx% «main_loop2») c Bt m
          fn_idx% «main_loop2» (l2ArgsAt (i + 1) nrx X cv tb) [] pt
      else Bt = fs (tailKey fn_idx% «main_loop2») ∧ m = 0 ∧ pt = []) :
    RelAtInCPE coreProgram fs cert rd (XmssQF D rd) (RegionL Lin) (RegionL []) fp c (fs fn_idx% «main_loop2» + Bt) m
      fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) [] (l2Pops D i ++ pt) := by
  have hs := D.slot_lt i hi
  set T : CallRel := fun _ _ _ => True with hT
  have hsg : l2σ rd i nrx X cv tb (D.slot i) Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
    show gen ^ tb * (gen ^ D.slot i * gen ^ D.slot i) = _
    rw [← pow_add, ← pow_add, claimCells_two, two_mul]
  have hv := (Sig.xmss_verifyFields_iff _ _ _).mpr ((Sig.xmss_verify_iff _ _ _).mp (D.verify i hi))
  have hc : Sig.XClaimAt rd.read (l2σ rd i nrx X cv tb (D.slot i) Sig.xSigner)
      (Node.LeanXmssClaim.toClaim ((D.pk i).toPublicKey, D.msg i)) := by
    rw [hsg]; exact D.claim rd hl hL i hi
  obtain ⟨σ', hext, ⟨hσ', hpops⟩, hseg⟩ := Sig.verify_lean_xmss_complete (C := T)
    (fun j hj => hl j (by omega)) hc hv
  rw [← hl.free] at hseg hpops
  have hoff : ∀ ss, offSeg ss = true →
      ∀ v ∈ Stmt.valsList ss, l2σ rd i nrx X cv tb (D.slot i) v = σ' v := by
    intro ss h v hv
    have := List.all_eq_true.mp h v hv
    refine (hext v fun k h1 h2 e => ?_).symm
    subst e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Sig.xLo, Sig.xHi] at h1 h2 this
    omega
  have hpar : (fn% «main_loop2»).params.map σ' = l2ArgsAt i nrx X cv tb := by
    rw [← l2σ_params rd i nrx X cv tb (D.slot i), l2_params, List.map_map, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply]
    exact hext.apply (Or.inl (by simp only [List.mem_range] at hk; simp only [Sig.xLo]; omega))
  -- the body holds
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Post_holds (C := T) (rd := rd) (X := X) (cv := cv) (tb := tb) (s := D.slot i) hnrx hi fun _ => trivial)
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Pre_holds (C := T) D hX hl hL hi
      (next := Stmt.HoldsList T rd σ' (Sig.xSeg ++ l2PostT) False (fun rs => rs = []))
      (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList T rd σ' (fn% «main_loop2»).body False (fun rs => rs = []) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq, l2Seg_eq]
    generalize Sig.xSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  -- the path
  have hF : FallPops rd σ' (l2PreT ++ Sig.xSeg ++ l2PostA)
      ([("raw_index", [σ' (.n (val% «main_loop2» "idx"))])] ++ Sig.xmssPops (D.pk i) (D.msg i) (D.sig i) ++ []) :=
    ((l2Pre_fallPops rd σ').append (hpops σ' fun _ _ => rfl)).append (l2PostA_fallPops rd σ')
  obtain ⟨es1, hw1, hc1, hp1⟩ := hF
  set ct : Ev := if σ' (.n (val% «main_loop2» "s5#2")) = 0 then .skip fn_idx% «main_loop2»
      [.n (val% «main_loop2» "s5#4"), .n (val% «main_loop2» "bound"), .n (val% «main_loop2» "lx_slots_g"),
        .n (val% «main_loop2» "cover"), .n (val% «main_loop2» "lx_table")]
    else .call fn_idx% «main_loop2»
      [.n (val% «main_loop2» "s5#4"), .n (val% «main_loop2» "bound"), .n (val% «main_loop2» "lx_slots_g"),
        .n (val% «main_loop2» "cover"), .n (val% «main_loop2» "lx_table")] [] with hct
  have hfb := l2_body_split
  have hfb' : (fn% «main_loop2»).body = l2PreT ++ (Sig.xSeg ++ l2PostT) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq, l2Seg_eq]
  have hf := find_loop2'
  have hloop := main_loop2_loop
  have hpure0 := raw3_pure _ (List.mem_singleton_self _) _ hf
  generalize fn% «main_loop2» = fn at hf hfb hfb' hpar hbody hpure0
  have hw : walk σ' fn.body = .ret (es1 ++ [.inK (.n (val% «main_loop2» "s5#2")), ct]) [] := by
    rw [hfb, walk_append_fall' _ hw1]
    simp [walk, walk1, Out.seq, Out.pre, l2Call, hct]
  set es := es1 ++ [.inK (.n (val% «main_loop2» "s5#2")), ct] with hes
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf _ (List.mem_of_find?_eq_some hf)) hbody
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ') fn.body hpure0
  rw [hw] at hpure
  have hal : allocs σ' es = [] := allocs_pure hpure
  -- the guard
  have e66 : σ' (.n (val% «main_loop2» "s5#2")) = gen ^ i * word 2 0 + gen ^ nrx := by
    rw [hext.apply (k := val% «main_loop2» "s5#2") (by simp only [Sig.xHi]; omega)]; rfl
  have htk : decide (σ' (.n (val% «main_loop2» "s5#2")) ≠ 0) = decide (i + 1 < nrx) := by
    rw [e66, guard_taken hnrx (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hcalls : calls es = [] ++ [⟨fn_idx% «main_loop2», [.n (val% «main_loop2» "s5#4"),
      .n (val% «main_loop2» "bound"), .n (val% «main_loop2» "lx_slots_g"), .n (val% «main_loop2» "cover"),
      .n (val% «main_loop2» "lx_table")], [], decide (i + 1 < nrx)⟩] := by
    rw [hes, Memory.calls_append', hc1, ← htk, hct]
    by_cases h0 : σ' (.n (val% «main_loop2» "s5#2")) = 0
    · rw [ite_eq_left h0, decide_eq_false (not_not.mpr h0)]; rfl
    · rw [ite_eq_right h0, decide_eq_true h0]; rfl
  have e68 : σ' (.n (val% «main_loop2» "s5#4")) = gen ^ (i + 1) := by
    rw [hext.apply (k := val% «main_loop2» "s5#4") (by simp only [Sig.xHi]; omega)]
    show gen ^ i * word 2 0 = _
    rw [word_gen, gen_pow_mul_gen]
  have e56 : σ' (.n (val% «main_loop2» "idx")) = gen ^ D.slot i := by
    rw [hext.apply (k := val% «main_loop2» "idx") (by simp only [Sig.xLo]; omega)]; rfl
  have hargs : ([.n (val% «main_loop2» "s5#4"), .n (val% «main_loop2» "bound"), .n (val% «main_loop2» "lx_slots_g"),
      .n (val% «main_loop2» "cover"), .n (val% «main_loop2» "lx_table")] : List V).map σ' =
      l2ArgsAt (i + 1) nrx X cv tb := by
    have ek : ∀ k < 5, σ' (.n k) = l2σ rd i nrx X cv tb (D.slot i) (.n k) := fun k hk =>
      hext.apply (Or.inl (by simp only [Sig.xLo]; omega))
    simp only [List.map_cons, List.map_nil, e68, ek _ (show val% «main_loop2» "bound" < 5 by decide),
      ek _ (show val% «main_loop2» "lx_slots_g" < 5 by decide), ek _ (show val% «main_loop2» "cover" < 5 by decide),
      ek _ (show val% «main_loop2» "lx_table" < 5 by decide)]
    rfl
  -- the pops
  have hps : splice rd σ' es ([] ++ [pt]) = l2Pops D i ++ pt := by
    rw [hes, splice_append_of_calls_nil _ _ hc1, hp1, e56, List.append_nil]
    have : splice rd σ' [.inK (.n (val% «main_loop2» "s5#2")), ct] [pt] = pt := by
      rw [hct]; split <;> simp [splice]
    rw [List.nil_append, this]
    rfl
  have hit : xIt σ' = i := by
    have e0 : σ' (.n 0) = gen ^ i := by
      rw [hext.apply (k := 0) (Or.inl (by simp only [Sig.xLo]; omega))]; rfl
    rw [xIt, e0]
    exact logG_gen_pow (by omega)
  have hq : XmssQD D fn_idx% «main_loop2» σ' := by
    refine ⟨rfl, by rw [hit]; exact hi, ⟨fn, _, hf, hw⟩, ?_⟩
    rw [hit]
    exact (xHonest_kd hv).congr fun x hx => by rw [hσ']; exact rho_xPatch hx
  -- the fills
  obtain ⟨hFA, hcalls1, OF, hOF, hfill⟩ := l2_fillsOwn (rd := rd) hσ' hw1 (by rw [hp1, e56])
  have hTna : ∀ e ∈ [Ev.inK (.n (val% «main_loop2» "s5#2")), ct], ∀ a, e ≠ .atom a := by
    intro e he a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fun h => by cases h
    · rw [hct]; split <;> exact fun h => by cases h
  have hT2 : ∀ (Dk : ℕ → List MarkE) (j : ℕ),
      (evMEL rd σ' (xhFe (xMap.rho σ') (D.sig i)) Dk 0 j [Ev.inK (.n (val% «main_loop2» "s5#2")), ct]).filterMap
        MarkE.fill = if decide (i + 1 < nrx) then (Dk 0).filterMap MarkE.fill else [] := by
    intro Dk j
    rw [← htk, hct]
    by_cases h0 : σ' (.n (val% «main_loop2» "s5#2")) = 0
    · simp [h0, evMEL, evME]
    · simp [h0, evMEL, evME, calls]
      rfl
  have hqF : XmssQF D rd fn_idx% «main_loop2» σ' := by
    refine ⟨hq, ?_, fn, es, ⟨fn_idx% «main_loop2», [.n (val% «main_loop2» "s5#4"), .n (val% «main_loop2» "bound"),
      .n (val% «main_loop2» "lx_slots_g"), .n (val% «main_loop2» "cover"), .n (val% «main_loop2» "lx_table")], [],
      decide (i + 1 < nrx)⟩, OF, hf, hw, by rw [hcalls]; rfl, rfl, by rw [hit], ?_, by rw [hit]; exact hOF,
      fun Dk => ?_⟩
    · show FreeAdjL _ 0 _
      rw [events_node hf hw, xFeF, hit, hes]
      exact hFA _ hTna
    · simp only [List.map_cons, List.head?_cons]; rw [e68, hit]
    · rw [xFeF, hit, hes, evMEL_append rfl, List.filterMap_append, hfill Dk 0, hcalls1, List.length_nil,
        Nat.add_zero, hT2]
  have h := relAtInPE_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ') (rd := rd)
    coreProgram_wf (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (Rt := RegionL Lin)
    (Dt := RegionL []) (fp := fp) (c := c) (Bt := Bt) (m := m) (N := 0) (pss := []) (pt := pt)
    (Q := XmssQF D rd) hf hloop hpar hw rfl (fun e he => (hsat.1 e he).1) hcalls ?_
    (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    ⟨rfl, fun _ h => h⟩ (fun j hj => Or.inl hj) ?_ (fun j hj => by simp [RegionL] at hj) hps hqF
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
    have h1 : σ' (.n (val% «main_loop2» "s2#0")) = gen ^ (cv + D.slot i) := by
      rw [hext.apply (k := val% «main_loop2» "s2#0") (by simp only [Sig.xLo]; omega)]
      show gen ^ cv * gen ^ D.slot i = _; rw [← pow_add]
    have h2 : σ' Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
      rw [show Sig.xSigner = .n (val% «main_loop2» "s3#1") from rfl,
        hext.apply (k := val% «main_loop2» "s3#1") (by simp only [Sig.xLo]; omega)]
      exact hsg
    have hld := l2_loads (Lin := Lin) hfb' Lift.loop2Seg_leafOk h1 h2 (D.regCover i hi) (D.regClaim i hi)
    rw [hw] at hld
    obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    obtain ⟨k, hk, hr⟩ := hld e he A hea
    exact ⟨k, hk, Or.inr (Or.inl hr)⟩


/-- **`main_loop2` from the counter `g^i`, placed, with its pops, by an honest tree** (`rawX_loopP`). -/
theorem rawX_loopPQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ i < nrx, ∀ fp c, RelAtInCPE coreProgram fs cert rd (XmssQF D rd) (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) 0 fn_idx% «main_loop2»
      (l2ArgsAt i nrx X cv tb) []
      ((List.range' i (nrx - i)).flatMap (l2Pops D)) := by
  suffices key : ∀ t i, i + 1 + t = nrx → ∀ fp c,
      RelAtInCPE coreProgram fs cert rd (XmssQF D rd) (RegionL Lin) (RegionL []) fp c
      ((nrx - i) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) 0 fn_idx% «main_loop2»
      (l2ArgsAt i nrx X cv tb) []
      ((List.range' i (nrx - i)).flatMap (l2Pops D)) from
    fun i hi => key (nrx - i - 1) i (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi fp c
    have h := rawX_stepPQ fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (Bt := fs (tailKey fn_idx% «main_loop2»))
      (m := 0) (pt := []) (by omega) (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact ⟨rfl, rfl, rfl⟩)
    rw [show nrx - i = 1 by omega, List.range'_one, List.flatMap_singleton,
      show 1 * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») =
      fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») by ring]
    rw [List.append_nil] at h
    exact h
  | succ t ih =>
    intro i hi fp c
    have h := rawX_stepPQ fs cert D hX hnrx hl hL (i := i) (fp := fp) (c := c) (by omega)
      (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          exact ih (i + 1) (by omega) (fp + fs fn_idx% «main_loop2») c)
    rw [show nrx - i = nrx - (i + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
      show (nrx - (i + 1) + 1) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2») =
        fs fn_idx% «main_loop2» +
          ((nrx - (i + 1)) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)) by ring]
    exact h


/-! ## `KO` -/

/-- A copy or load into a token value. -/
def tokCLB (tkf : V → Bool) : Atom → Bool
  | .copy d _ => !tkf d
  | .load d _ _ => !tkf d
  | _ => true

theorem l2_noTokCL : Stmt.atomsAll (tokCLB (guestTk fn_idx% «main_loop2»)) (fn% «main_loop2»).body = true := by
  decide +kernel

theorem l2_params_tk : (fn% «main_loop2»).params.all (fun p => !guestTk fn_idx% «main_loop2» p) = true := by
  decide +kernel

/-- **An honest node of `main_loop2` is decorated on its own** by its raw signature's states and entries. -/
theorem xmss_nodeKF {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) {σ : Val}
    (hq : XmssQD D fn_idx% «main_loop2» σ) :
    NodeKF coreProgram guestTk fn_idx% «main_loop2» σ (xSpF D fn_idx% «main_loop2» σ)
      (xFeF D fn_idx% «main_loop2» σ) := by
  obtain ⟨-, -, ⟨fn0, es0, hf0, hw0⟩, hD⟩ := hq
  refine ⟨main_loop2_knode hD, fun fn es vs hf hw => ?_⟩
  rw [hf0] at hf
  cases hf
  rw [hw0] at hw
  cases hw
  have hfn : fn0 = fn% «main_loop2» := Option.some.inj (hf0.symm.trans Sig.find_main_loop2_k)
  subst hfn
  have hA := walk_atomsAll (σ := σ) l2_noTokCL
  rw [hw0] at hA
  refine ⟨fun p hp => by simpa using List.all_eq_true.mp l2_params_tk p hp, fun p hp => absurd hp List.not_mem_nil,
    fun x y hx ht => ?_, fun x p off hx => ?_⟩
  · have := hA _ hx
    simp [tokCLB, ht] at this
  · have := hA _ hx
    simpa [tokCLB] using this

theorem l2_cover : coverIn [idx% «main_loop2»] = true := by decide +kernel

theorem l2_sub : subIn [idx% «main_loop2»] [idx% «main_loop2»] = true := by decide +kernel

theorem l2_noLoad : noLoadIn [idx% «main_loop2»] = true := by decide +kernel

/-- **A valid tree of `main_loop2` whose every node is honest is `KO`**, decorated by `KDec.at (xSpF D) (xFeF D)`
(`Tree.KSpec.of_localF`). -/
theorem xmss_ko {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) {t : Tree} {rd : Reader}
    {args rets : List E} (hv : t.Valid coreProgram rd args rets) (hn : t.name = fn_idx% «main_loop2»)
    (hE : t.Every (XmssQD D)) : KO t := by
  refine ⟨Tree.KSpecOn.of_localF (spF := xSpF D) (feF := xFeF D) hv (hE.mono fun f σ h => ?_),
    Tree.TokCover.of_noLoad l2_cover l2_sub l2_noLoad hv
      ⟨idx% «main_loop2», List.mem_singleton_self _, by rw [coreProgram_length]; decide, hn⟩⟩
  have h' := h
  obtain ⟨rfl, -⟩ := h
  exact xmss_nodeKF D h'

/-! ## `KOF` -/

mutual
/-- A tree whose nodes meet `Q` at their given states and entries meets it at every node of `KDec.at`. -/
theorem everyD_at {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop}
    {spF : FnId → Val → V → KeccakState} {feF : FnId → Val → List (List E)} :
    ∀ t : Tree, t.Every (fun f σ => Q f σ (spF f σ) (feF f σ)) → t.EveryD Q (KDec.at spF feF t)
  | .node f σ b ks, h => by
    rw [Tree.every_node] at h
    rw [KDec.at, Tree.EveryD]
    exact ⟨h.1, everyDKids_at ks h.2⟩
  | .phantom .., _ => trivial

/-- `Tree.everyD_at` of the callees. -/
theorem everyDKids_at
    {Q : FnId → Val → (V → KeccakState) → List (List E) → Prop}
    {spF : FnId → Val → V → KeccakState} {feF : FnId → Val → List (List E)} :
    ∀ ks : List Tree, Tree.EveryKids (fun f σ => Q f σ (spF f σ) (feF f σ)) ks →
      Tree.EveryDKids Q ks (KDec.atKids spF feF ks)
  | [], _ => by rw [KDec.atKids]; trivial
  | k :: ks, h => by
    rw [KDec.atKids, Tree.EveryDKids]
    exact ⟨everyD_at k h.1, everyDKids_at ks h.2⟩
end

/-- **The fills of a valid tree of `main_loop2` from the counter `g^i` every node of which is honest** match
iterations `i ..< nrx`' hints, entry by entry. -/
theorem l2_fills_tree {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (hnrx : nrx < 2 ^ 34)
    (rd : Reader) : ∀ (n : ℕ) (t : Tree) {rd' : Reader} {args rets : List E}, t.Valid coreProgram rd' args rets →
      t.Every (XmssQF D rd) → nrx - xIt t.val = n →
      PopsMatch (t.fills coreProgram rd (KDec.at (xSpF D) (xFeF D) t))
        ((List.range' (xIt t.val) (nrx - xIt t.val)).flatMap (l2Hints D)) := by
  intro n
  induction n with
  | zero =>
    intro t rd' args rets hv hE hn
    cases t with
    | phantom => exact hv.elim
    | node f σ b ks =>
      rw [Tree.every_node] at hE
      have := hE.1.1.2.1
      simp only [Tree.val] at hn
      omega
  | succ n ih =>
    intro t rd' args rets hv hE hn
    cases t with
    | phantom => exact hv.elim
    | node f σ b ks =>
      obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
      rw [Tree.every_node] at hE
      obtain ⟨⟨⟨hf0, hlt, -⟩, -, fn', es', ct, OF, hf', hw', hc, hcf, htk, harg, hOF, hfill⟩, hk⟩ := hE
      subst hf0
      rw [hf] at hf'
      cases hf'
      rw [hw] at hw'
      cases hw'
      simp only [Tree.val] at hn ⊢
      rw [Tree.fills, KDec.at, Tree.marksE, LeanVM.Guest.Memory.events_node (bufs := b) (kids := ks) hf hw, hfill]
      rw [hc] at hkv
      match ks, hkv, hk with
      | [], h, _ => exact h.elim
      | _ :: _ :: _, ⟨_, _, h⟩, _ => exact h.elim
      | [k], ⟨hkn, hkv', _⟩, ⟨hkE, _⟩ =>
        by_cases ht : xIt σ + 1 < nrx
        · rw [htk, decide_eq_true ht] at hkv' ⊢
          simp only [↓reduceIte] at hkv' ⊢
          have hxk : xIt k.val = xIt σ + 1 := by
            cases k with
            | phantom => exact hkv'.elim
            | node g σk bk kk =>
              have hg : g = fn_idx% «main_loop2» := by rw [← hcf]; exact hkn
              obtain ⟨fnk, hfk, hpk, -⟩ := hkv'
              rw [hg] at hfk
              have hpar : fnk.params = (List.range 5).map V.n := by
                rw [Option.some.inj (hfk.symm.trans find_loop2')]; exact l2_params
              have h0 : σk (.n 0) = gen ^ (xIt σ + 1) := by
                have := congrArg List.head? hpk
                rw [harg, hpar, show List.range 5 = [0, 1, 2, 3, 4] from rfl] at this
                simpa using this
              simp only [Tree.val]
              rw [xIt, h0]; exact logG_gen_pow (by omega)
          have ih' := ih k hkv' hkE (by omega)
          rw [Tree.fills, hxk] at ih'
          simp only [KDec.atKids, Tree.marksEKids, List.getD_cons_zero]
          rw [show nrx - xIt σ = nrx - (xIt σ + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]
          exact PopsMatch.append hOF ih'
        · rw [htk, decide_eq_false ht]
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          rw [show nrx - xIt σ = 1 by omega, List.range'_one, List.flatMap_singleton]
          exact hOF

/-- The root of `main_loop2`'s tree, at the counter `1`, is iteration `0`. -/
theorem xIt_root {t : Tree} {rd : Reader} {a rets : List E} (hv : t.Valid coreProgram rd (1 :: a) rets)
    (hn : t.name = fn_idx% «main_loop2») : xIt t.val = 0 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ b ks =>
    obtain ⟨fn, hf, hp, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    have hpar : fn.params = (List.range 5).map V.n := by
      rw [Option.some.inj (hf.symm.trans find_loop2')]; exact l2_params
    have h0 : σ (.n 0) = 1 := by
      have := congrArg List.head? hp
      rw [hpar, show List.range 5 = [0, 1, 2, 3, 4] from rfl] at this
      simpa using this
    simp only [Tree.val, xIt, h0]
    rw [← pow_zero gen]
    exact logG_gen_pow (by norm_num)

/-- **A valid tree of `main_loop2` from iteration `0` every node of which is honest is `KOF`** with any entries its
iterations' hints match, stream by stream: decorated by `KDec.at (xSpF D) (xFeF D)`, its free `KECCAK`s after their
hints (`XmssQF`), its fills matching the hints (`l2_fills_tree`). -/
theorem xmss_kof {nrx X cv tb : ℕ} {Lin : Layout} (D : RawXData nrx X cv tb Lin) (hnrx : nrx < 2 ^ 34) {t : Tree}
    {rd : Reader} {args rets : List E} {L : List Pop} (hv : t.Valid coreProgram rd args rets)
    (hn : t.name = fn_idx% «main_loop2») (h0 : xIt t.val = 0) (hE : t.Every (XmssQF D rd))
    (hL : SameStreams ((List.range' 0 nrx).flatMap (l2Hints D)) L) : KOF rd L t := by
  have hEQ : t.Every (XmssQD D) := hE.mono fun _ _ h => h.1
  have hNK : t.Every fun f σ => NodeKF coreProgram guestTk f σ (xSpF D f σ) (xFeF D f σ) := hEQ.mono fun f σ h => by
    have h' := h
    obtain ⟨rfl, -⟩ := h
    exact xmss_nodeKF D h'
  have hF := l2_fills_tree D hnrx rd _ t hv hE rfl
  rw [h0, Nat.sub_zero] at hF
  refine ⟨⟨fun _ => none, fun _ h => by simp at h, fun H _ => ⟨KDec.at (xSpF D) (xFeF D) t,
    Tree.KSpec.of_localF t hv hNK H, ?_, hF.sameStreams.trans hL⟩⟩, (xmss_ko D hv hn hEQ).2⟩
  exact everyD_at (Q := fun f σ _ fe => FreeAdj coreProgram f σ fe) t (hE.mono fun _ _ h => h.2.1)

/-! ## `main`'s goal -/

/-- **A callee's predicate from each valid tree's**, on the memories it runs on. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoValid {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hX : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hX rd t rets ht.1 ht.2.1 hT⟩⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop2` on an honest run, by trees popping its iterations' entries, every node honest.** -/
theorem mainGoalL3RK (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»))
    (h0 : (hm fs fp iv s w).nrx ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77]) (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawX s w).length).flatMap (l2Pops (rawXD fs fp hn ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0))))
        ∧ t.Every (XmssQF (rawXD fs fp hn ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0))) rd))
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := by
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld hl.noOtherCells
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have hX' : rX s w ≤ 2 ^ 23 := by omega
  have hr : (hRawX s w).length < 2 ^ 34 := by omega
  have e : l2ArgsAt 0 (hRawX s w).length (rX s w) (hPos iv s w fs fp 2) (hPos iv s w fs fp 0) =
      [1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] := by
    rw [l2ArgsAt, pow_zero]
    rfl
  rw [← e]
  refine B1.completeAtDTBR_of_relAtInT_on (fun fp' => ⟨_, fun rd hlow hL =>
    (rawX_loopPQ fs cert (rawXD fs fp hn (hRawX s w)[0]) hX' hr hlow hL 0 hpos fp'
      (fp' + (((hRawX s w).length - 0) * fs fn_idx% «main_loop2» + fs (tailKey fn_idx% «main_loop2»)))).relAtInPE⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [l2ArgsAt, logG_gen_pow (show (hRawX s w).length < 2 ^ 64 - 1 by omega)]
  rfl

/-- **The raw leanXMSS signatures' hints, iteration by iteration**, are `main_loop2`'s segment of the honest pushes,
stream by stream. -/
theorem rawX_hints_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (d0 : LeanXmssClaim × LeanXmss.Signature) :
    SameStreams ((List.range' 0 (hRawX s w).length).flatMap (l2Hints (rawXD fs fp hn d0))) (xRawSeg s w) := by
  have hlen := plan_raw_length s.claims.xmss (w.xmssSignatures.map (·.1.toClaim))
    (w.children.map (·.statement.claims.xmss))
  rw [List.length_map] at hlen
  unfold xRawSeg
  rw [flatMap_range_getD _ _ d0 0 _ (show w.xmssSignatures.length ≤ (xPlan s w).directSlots.length from hlen.ge),
    ← List.range_eq_range']
  refine sameStreams_flatMap fun i hi => ?_
  have hi : i < (hRawX s w).length := List.mem_range.mp hi
  have e : gen ^ (rawXD fs fp hn d0).slot i = Hints.count ((xPlan s w).directSlots.getD i 0) := by
    show gen ^ (slotsOf (xPlan s w)).getD i 0 = _
    rw [rawXD_slot hi, gen_pow_count']
  rw [l2Hints, e]
  exact SameStreams.refl _

/-- **`MainGoalsRR.l3` at `withExact.withKOF`**, `q` popping the raw leanXMSS signatures' entries: every node exact
(`main_loop2_exactFree`), the tree `KOF` with `main_loop2`'s segment of the honest pushes (`xmss_kof`). -/
theorem mainGoalsRKF_l3 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} {L3 : List Pop} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p2 rd = xRawPops s w) : (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77]) (Returns [])
      ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF (xRawSeg s w) L3).P2
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := fun h0 => by
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld hl.noOtherCells
  have hr : (hRawX s w).length < 2 ^ 34 := by omega
  exact (mainGoalL3RK hn hl hS.l3 h0).monoValid fun rd t _ htn hv h =>
    ⟨⟨h.1.trans (by rw [hq, xRawPops_eq ((hRawX s w)[0]'(Nat.pos_of_ne_zero h0))]; rfl),
      every_exact_of_free main_loop2_exactFree hv htn rd⟩,
      xmss_kof _ hr hv htn (xIt_root hv htn) h.2 (rawX_hints_sameStreams fs fp hn _)⟩

end
end LeanVM.Guest.B1.Main
