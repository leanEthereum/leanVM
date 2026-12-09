/-
  LeanVM.Guest.B1.Main.RawAtK

  `main_loop2` complete by trees whose every node's names carry `XmssK`'s data, and `main`'s
  goal for it with that predicate.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestB
public import LeanVM.Guest.B1.Main.RelInQ
public import LeanVM.Guest.B1.Sig.XmssHonestK
public import LeanVM.Guest.Fast.Owns
import LeanVM.Guest.B1.Sig.XmssPops
import LeanVM.Guest.B1.Sig.XmssLinksAll
import LeanVM.Guest.B1.Sig.XmssLinks5
import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.ValRef
import LeanVM.Guest.Memory.GuestWf

/-!
# `main_loop2`, its `KECCAK`s' data carried

`XmssHQ f σ`: at a node of `main_loop2`, the names' words `xMap.rho σ` satisfy `XmssKD` for some
key, message and signature (`xhR`, `xhVals`, `xhSib` its hinted values). An iteration's honest
valuation is `xPatch` of the honest names, whose owners lie in the check's values (`xKOwners`), so
the names' words are the honest ones there (`rho_xPatch`) and `xHonest_kd` gives `XmssKD`; those
owners are no temporaries (`xKOwners_ok`), so the predicate survives the re-choice of temporaries
(`xmssHQ_congr`). `rawX_completeAtBK`, `mainGoalL3BK`: `rawX_completeAtB`, `mainGoalL3B` by trees
satisfying `XmssHQ` at every node.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.B1.Sig (XName xMap xKNames xLo xHi xPatch XmssKD xhR xhVals xhSib x_distinct xvC xvWin
  xvGrp xvSt xHonest_kd)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (LowDef CompleteAtDTB Returns completeAtDTB_of_relInQ)
open LeanVM.Guest.Fast (OwnsIn ownsB ownsB_spec owns_rho)

@[expose] public section

/-! ## The names' owners -/

/-- The owners of `xKNames` in `xMap`: the claim's cells, the claim's words, the digest's cells,
the windows, the groups, the stream. -/
def xKOwners : List (XName × ℕ) :=
  (List.range 8).map (fun i => (.c i, xvC + i)) ++
    [(.sk 0, val% «main_loop2» "s3.i2:verify_lean_xmss.s2#0"),
      (.sk 1, val% «main_loop2» "s3.i2:verify_lean_xmss.s2#0[1]")] ++
    [(.dig 0, val% «main_loop2» "s3.i2:verify_lean_xmss.s23#0"),
      (.dig 1, val% «main_loop2» "s3.i2:verify_lean_xmss.s23#0[1]")] ++
    (List.range 4).map (fun w => (.win w, xvWin + w)) ++
    (List.range 18).map (fun g => (.grp g, xvGrp + g)) ++
    (List.range 81).map (fun k => (.st k, xvSt + k))

theorem xKOwners_names : xKOwners.map Prod.fst = xKNames := rfl

/-- **The owners**: each owns its name, lies in the check's values, and is no temporary of
`main_loop2`. -/
theorem xKOwners_ok : (xKOwners.all fun p => ownsB xMap p.2 p.1 && decide (xLo ≤ p.2) &&
    decide (p.2 < xHi) && !((coreProgram.temps fn_idx% «main_loop2»).contains (.n p.2))) = true := by
  decide +kernel

theorem xKOwners_of {x : XName} {k : ℕ} (h : (x, k) ∈ xKOwners) :
    OwnsIn xMap k x ∧ xLo ≤ k ∧ k < xHi ∧ V.n k ∉ coreProgram.temps fn_idx% «main_loop2» := by
  have hc := List.all_eq_true.mp xKOwners_ok _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨ho, h1⟩, h2⟩, ht⟩ := hc
  exact ⟨ownsB_spec ho, h1, h2, fun hm => by rw [List.contains_iff_mem.mpr hm] at ht; cases ht⟩

theorem xKNames_owner {x : XName} (hx : x ∈ xKNames) : ∃ k, (x, k) ∈ xKOwners := by
  rw [← xKOwners_names, List.mem_map] at hx
  obtain ⟨⟨y, k⟩, hk, rfl⟩ := hx
  exact ⟨k, hk⟩

/-- **The names' words at a patched valuation** are the patch's. -/
theorem rho_xPatch {σ : Val} {ρ : XName → E} {x : XName} (hx : x ∈ xKNames) :
    xMap.rho (xPatch σ ρ) x = ρ x := by
  obtain ⟨k, hk⟩ := xKNames_owner hx
  obtain ⟨ho, h1, h2, -⟩ := xKOwners_of hk
  rw [owns_rho x_distinct _ ho, xPatch, ite_eq_left ⟨rfl, rfl, h1, h2⟩]
  show (xMap.h (.n k)).eval ρ = ρ x
  rw [Map.h, show (V.n k).idx = k from rfl, ho]
  rfl

/-! ## The predicate -/

/-- **`main_loop2`'s nodes carry `XmssK`'s data**: some key, message and signature whose
randomizer, chain values and siblings `XmssKD` reads at the names' words. -/
def XmssHQ (f : FnId) (σ : Val) : Prop :=
  f = fn_idx% «main_loop2» → ∃ (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message)
    (sig : LeanXmss.SignatureFields),
    XmssKD (xMap.rho σ) pk.toPublicKey m (xhR sig) (xhVals sig) (xhSib sig)

/-- `XmssHQ` reads no temporary. -/
theorem xmssHQ_congr : ∀ f σ σ', (∀ v, v ∉ coreProgram.temps f → σ' v = σ v) →
    XmssHQ f σ → XmssHQ f σ' := by
  rintro f σ σ' he hq rfl
  obtain ⟨pk, m, sig, hd⟩ := hq rfl
  refine ⟨pk, m, sig, hd.congr fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := xKNames_owner hx
  obtain ⟨ho, -, -, ht⟩ := xKOwners_of hk
  rw [owns_rho x_distinct σ' ho, owns_rho x_distinct σ ho, he _ ht]

/-! ## The loop -/

/-- `main_loop2`'s relation by a tree satisfying `Q` from a run of its body, loading from the
region. -/
theorem l2_relInQ_of_body {rd : Reader} {R : ℕ → Prop} {Q : FnId → Val → Prop} {σ : Val}
    {args : List E} {fn : Fn}
    (hf : coreProgram.find? fn_idx% «main_loop2» = some fn) (hpar : fn.params.map σ = args)
    (hbody : Stmt.HoldsList (coreProgram.RelInQ rd R Q) rd σ fn.body False (fun rs => rs = []))
    (hall : (walk σ fn.body).All fun e => ∀ A, e.loadAddr? σ = some A →
      ∃ k, A = addressOfIndex k ∧ R k) (hQ : Q fn_idx% «main_loop2» σ) :
    coreProgram.RelInQ rd R Q fn_idx% «main_loop2» args [] := by
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hbody
  cases hw : walk σ fn.body with
  | fall es => rw [hw] at hsat; exact hsat.2.elim
  | stuck => rw [hw] at hsat; exact hsat.elim
  | ret es vs =>
    rw [hw] at hsat hall
    obtain ⟨hok, hr⟩ := hsat
    refine relInQ_of_walk coreProgram_wf hf hpar hw hr (fun e he => (hok e he).1)
      (fun A hA => ?_) hQ (fun c hc ht => ?_)
    · obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
      exact hall e he A hea
    · obtain ⟨e, he, hec⟩ := List.mem_filterMap.mp hc
      cases e with
      | call f args rets =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        exact (hok _ he).2 f args rets rfl
      | skip f args =>
        simp only [Ev.call?, Option.some.injEq] at hec
        subst hec
        cases ht
      | _ => simp [Ev.call?] at hec

/-- **One iteration of `main_loop2` loads from the caller's words by an honest tree**, given the
next one's. -/
theorem rawX_stepQ {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) {i : ℕ} (hi : i < nrx)
    (hnext : i + 1 < nrx → coreProgram.RelInQ rd (RegionL Lin) XmssHQ fn_idx% «main_loop2»
      (l2ArgsAt (i + 1) nrx X cv tb) []) :
    coreProgram.RelInQ rd (RegionL Lin) XmssHQ fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) [] := by
  have hs := D.slot_lt i hi
  have hsg : l2σ rd i nrx X cv tb (D.slot i) Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
    show gen ^ tb * (gen ^ D.slot i * gen ^ D.slot i) = _
    rw [← pow_add, ← pow_add, claimCells_two, two_mul]
  have hv := (Sig.xmss_verifyFields_iff _ _ _).mpr ((Sig.xmss_verify_iff _ _ _).mp (D.verify i hi))
  have hc : Sig.XClaimAt rd.read (l2σ rd i nrx X cv tb (D.slot i) Sig.xSigner)
      (Node.LeanXmssClaim.toClaim ((D.pk i).toPublicKey, D.msg i)) := by
    rw [hsg]; exact D.claim rd hl hL i hi
  obtain ⟨σ', hext, ⟨hσ', -⟩, hseg⟩ := Sig.verify_lean_xmss_complete
    (C := coreProgram.RelInQ rd (RegionL Lin) XmssHQ) (fun j hj => hl j (by omega)) hc hv
  rw [← hl.free] at hseg
  have hQ : XmssHQ fn_idx% «main_loop2» σ' := fun _ =>
    ⟨D.pk i, D.msg i, D.sig i, (xHonest_kd hv).congr fun x hx => by rw [hσ']; exact rho_xPatch hx⟩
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
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Post_holds (C := coreProgram.RelInQ rd (RegionL Lin) XmssHQ) (rd := rd) (X := X) (cv := cv)
      (tb := tb) (s := D.slot i) hnrx hi hnext)
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l2Pre_holds (C := coreProgram.RelInQ rd (RegionL Lin) XmssHQ) D hX hl hL hi
      (next := Stmt.HoldsList (coreProgram.RelInQ rd (RegionL Lin) XmssHQ) rd σ' (Sig.xSeg ++ l2PostT)
        False (fun rs => rs = [])) (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList (coreProgram.RelInQ rd (RegionL Lin) XmssHQ) rd σ'
      (fn% «main_loop2»).body False (fun rs => rs = []) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq, l2Seg_eq]
    generalize Sig.xSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  have h1 : σ' (.n (val% «main_loop2» "s2#0")) = gen ^ (cv + D.slot i) := by
    rw [hext.apply (k := val% «main_loop2» "s2#0") (by simp only [Sig.xLo]; omega)]
    show gen ^ cv * gen ^ D.slot i = _; rw [← pow_add]
  have h2 : σ' Sig.xSigner = gen ^ (tb + claimCells * D.slot i) := by
    rw [show Sig.xSigner = .n (val% «main_loop2» "s3#1") from rfl,
      hext.apply (k := val% «main_loop2» "s3#1") (by simp only [Sig.xLo]; omega)]
    exact hsg
  have hfb : (fn% «main_loop2»).body = l2PreT ++ (l2Seg ++ l2PostT) := by
    rw [loop2_split, l2Pre_eq, l2Post_eq]
  have hS : Lift.Stmt.leafOkList Lift.segLoad l2Seg = true := Lift.loop2Seg_leafOk
  have hf := find_loop2'
  generalize fn% «main_loop2» = fn at hf hfb hpar hbody
  generalize l2Seg = S at hfb hS
  exact l2_relInQ_of_body hf hpar hbody (l2_loads hfb hS h1 h2 (D.regCover i hi) (D.regClaim i hi)) hQ

/-- **`main_loop2` loads from the caller's words by an honest tree**, from every counter below
the count. -/
theorem rawX_relInQ {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ i < nrx, coreProgram.RelInQ rd (RegionL Lin) XmssHQ fn_idx% «main_loop2»
      [gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb] [] := by
  have key : ∀ t i, i + 1 + t = nrx → coreProgram.RelInQ rd (RegionL Lin) XmssHQ
      fn_idx% «main_loop2» (l2ArgsAt i nrx X cv tb) [] := by
    intro t
    induction t with
    | zero => intro i hi; exact rawX_stepQ D hX hnrx hl hL (by omega) fun h => absurd h (by omega)
    | succ t ih =>
      intro i hi; exact rawX_stepQ D hX hnrx hl hL (by omega) fun _ => ih (i + 1) (by omega)
  intro i hi
  exact key (nrx - i - 1) i (by omega)

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`main_loop2` within its static bound by an honest tree**, from every counter below the
count. -/
theorem rawX_completeAtBK {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)) :
    ∀ i < nrx, CompleteAtDTB fs cert 23 fn_idx% «main_loop2» Lin
      ([gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb]) (Returns []) (fun t => t.Every XmssHQ)
      (nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := fun i hi =>
  completeAtDTB_of_relInQ raw3_pure (by simp) xmssHQ_congr
    (fun rd t rets' hn hv hb => by
      have := hT rd t _ rets' hn (loopPre_pow hi (by omega) _) hv hb
      simpa [logG_gen_pow (show nrx < 2 ^ 64 - 1 by omega)] using this)
    fun rd hl hL => rawX_relInQ D hX hnrx hl hL i hi

variable (fp : ℕ) (iv : Digest256) (s : NodeStatement) (w : NodeWitness)

/-- **`MainGoalL3B` by an honest tree**: `main_loop2` complete at the words `main` passes it,
every node of its tree carrying `XmssK`'s data. -/
def MainGoalL3BK (SK : FnId → ℕ) : Prop :=
  (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        (hm fs fp iv s w).a117, (hm fs fp iv s w).a77]) (Returns []) (fun t => t.Every XmssHQ)
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)

variable {fs cert fp iv s w} {bytecode : List K}

/-- **`main_loop2` on an honest run, by an honest tree.** -/
theorem mainGoalL3BK (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)) :
    MainGoalL3BK fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld hl.noOtherCells
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have h := rawX_completeAtBK fs cert (rawXD fs fp hn (hRawX s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [pow_zero] at h
  exact h

end
end LeanVM.Guest.B1.Main
