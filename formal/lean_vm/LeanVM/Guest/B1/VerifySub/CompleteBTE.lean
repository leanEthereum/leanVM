/-
  LeanVM.Guest.B1.VerifySub.CompleteBTE

  `verify_sub` complete within its child's bound by a node exact at every node, given its `verify_tables`,
  `verify_shift`, `verify_keccak`, `open_stacked` and `check_opening_terminal` callees' trees exact.
-/

module

public import LeanVM.Guest.B1.VerifySub.CompleteBT
import LeanVM.Guest.B1.Exact.GPower
import LeanVM.Guest.B1.Bits.BusGrindPlacedE
import LeanVM.Guest.B1.Bits.Log2PlacedAll
import LeanVM.Guest.Budget.BoundedE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.VerifySub.CompleteB
import LeanVM.Guest.B1.VerifySub.CMatch
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.CompleteE
public import LeanVM.Guest.Exact.Ok
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.Vt
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.Bits.GrindPlaced
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Ring.CompleteB
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.Bits.GrindData

/-!
# `verify_sub`, every node exact

`vsPsRE`: `vsPsR`'s predicates, each tree also exact on the memory. `vs_kidsDepBPRE`: the callees within their bounds by trees of them:
`g_power_of_word` (`gpw_exactOk`) and the callees without a computed hint in their subtrees (`certify_placement`, the
squeeze's arms, `opening_message__L1_L1`, `verify_bus_gkr`, `ring_switch_target`) exact on every valid tree, the two
`log2_ceil_in_the_exponent`s and the bus grind's arm by their E forms, `verify_tables`,
`verify_keccak` (`VkCompleteAtBKE`), `open_stacked` and the terminal given, `verify_shift` on every honest child
(`VshKidExact`). `verify_sub_completeBTGE`:
on an honest child, `verify_sub` is complete within the bound at its stack log and rate by a node of `vsTsAny`
(`completeAt_flatDepRBPR` with `vs_obligations` and `vs_kidsDepBPRE`), its valuation the honest one, its own buffers
held (`vsQn`), exact at every node (`flatShape_every_sites`, `verify_sub`'s own computed hints pinned but
its two inlined grinds' windows, exact on the honest valuation by `gcInlineO_exact_of_good`),
its buffers `vsSizes` of its bus depth (`vs_allocs_events`, its validity's buffers by `CompleteAtDTBR.monoVB`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Exact on every valid tree -/

theorem everyOn_exactOk {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E} (hg : ExactOk f) :
    EveryOn k f Lin args fun rd => ExactAt coreProgram rd :=
  fun _ _ _ _ _ hn hv => every_exact_of_ok hg hv hn

theorem cp_exactFree : ExactFreeG fn_idx% «certify_placement» :=
  exactFreeG_of (j := idx% «certify_placement») (by decide +kernel)

theorem om_exactFree : ExactFreeG fn_idx% «opening_message__L1_L1» :=
  exactFreeG_of (j := idx% «opening_message__L1_L1») (by decide +kernel)

theorem vbg_exactFree : ExactFreeG fn_idx% «verify_bus_gkr» :=
  exactFreeG_of (j := idx% «verify_bus_gkr») (by decide +kernel)

theorem rst_exactFree : ExactFreeG fn_idx% «ring_switch_target» :=
  exactFreeG_of (j := idx% «ring_switch_target») (by decide +kernel)

theorem squeeze_exactFree : ∀ n ∈ squeezeNames, ExactFreeG n := by
  simp only [squeezeNames, List.mem_cons, List.not_mem_nil, or_false]
  rintro n (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L20») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L21») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L22») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L23») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L24») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L25») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L26») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L27») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L28») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L29») (by decide +kernel)
  · exact exactFreeG_of (j := idx% «squeeze_point_from__L30») (by decide +kernel)

/-- **`grind_check` inlined, its reads at `off`, evaluated, is exact**: on the caller's evaluated valuation (as in
`gcInlineO_vals_of_good`), every atom of the expansion is exact, its two hints the word's windows. -/
theorem gcInlineO_exact_of_good {rd : Reader} {S : List Atom} {wo : ℕ → E} {σ : Val} {b o off : ℕ}
    (hb : b ∈ grindBitsDeployed) {w tabs : V} (hwo : w.idx < o) (hto : tabs.idx < o)
    (hg : ∀ s ∈ gcInlineOT b o off w tabs, Fwd.GoodS rd S wo σ s)
    (hS : ∀ a ∈ S, loadInto o (o + (gcLen b - 2)) a = false)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ tabs * gen ^ off)) (hwin : ∀ j ≤ gcW b, wo (o + j) = gcWin b (σ w) j) :
    ∀ a, Stmt.atom a ∈ gcInlineOT b o off w tabs → a.Exact rd σ := by
  have hv := gcInlineO_vals_of_good hb hwo hto hg hS hrc ht hwin
  intro a ha
  rw [gcInlineOT] at ha
  obtain ⟨s0, hs0, e0⟩ := renameList_mem_inv ha
  have hR : ∀ k, 2 ≤ k → k < gcLen b → σ (gcRen o w tabs (.n k)) = gcVals rd b (σ w) (σ tabs) k :=
    fun k h2 hk ↦ by rw [gcRen_own o w tabs h2]; exact hv k h2 hk
  have hW := gcW_pos b hb
  have hP : ∀ s ∈ gcPre b, ∃ a, s = .atom a ∧ atomNoWit a = true ∧
      a.Exact rd (fun v => gcVals rd b (σ w) (σ tabs) v.idx) := fun _ hs ↦ gcPre_atom (gc_shape b hb) hs
  have e0' : σ (gcRen o w tabs (V.n 0)) = (fun v : V => gcVals rd b (σ w) (σ tabs) v.idx) (V.n 0) := rfl
  simp only [gcPreO, gcHeadO, gcIterAtO, gcTailPre, List.mem_append, List.mem_flatten, List.mem_map,
    List.mem_range] at hs0
  rcases hs0 with (hs0 | ⟨l, ⟨i, hi, rfl⟩, hs0⟩) | hs0
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a0, e1, -, hex⟩ := hP (.atom (.hint (.windowsExp (.n 0) b 11 (gcW b)
        (.stack ((List.range (gcW b)).map fun j => .n (2 + j)))))) (by
          simp only [gcPre, gcHead, List.mem_append, List.mem_cons, true_or])
      simp only [Stmt.atom.injEq] at e1
      subst e1
      simp only [Stmt.rename, Stmt.atom.injEq] at e0
      subst e0
      show (((List.range (gcW b)).map fun j => V.n (2 + j)).map (gcRen o w tabs)).map σ = _
      have e : ((List.range (gcW b)).map fun j => V.n (2 + j)).map
          (fun v => gcVals rd b (σ w) (σ tabs) v.idx) = _ := hex
      rw [e0', ← e]
      simp only [List.map_map]
      refine List.map_congr_left fun j hj ↦ ?_
      have hj := List.mem_range.mp hj
      exact hR (2 + j) (by omega) (by unfold gcLen; omega)
    · obtain ⟨a0, e1, -, hex⟩ := hP (.atom (.hint (.windowsExp (.n 0) (b + 11 * gcW b) (gcTop b) 1
        (.stack [.n (gcW b + 2)])))) (by simp only [gcPre, gcHead, List.mem_append, List.mem_cons, true_or, or_true])
      simp only [Stmt.atom.injEq] at e1
      subst e1
      simp only [Stmt.rename, Stmt.atom.injEq] at e0
      subst e0
      show ((([V.n (gcW b + 2)]).map (gcRen o w tabs))).map σ = _
      have e : ([V.n (gcW b + 2)]).map (fun v => gcVals rd b (σ w) (σ tabs) v.idx) = _ := hex
      rw [e0', ← e, List.map_map]
      simp only [List.map_cons, List.map_nil, Function.comp_apply,
        hR (gcW b + 2) (by omega) (by unfold gcLen; omega)]
    all_goals (simp only [Stmt.rename, Stmt.atom.injEq] at e0; subst e0; trivial)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Stmt.rename, Stmt.atom.injEq] at e0; subst e0; trivial)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
    rcases hs0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Stmt.rename, Stmt.atom.injEq] at e0; subst e0; trivial)

/-- `verify_sub`'s computed hints not pinned by their next atom are its two inlined grinds'. -/
theorem vs_pinnedSites :
    Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ vsSPg1 ++ vsSPg2)) pinsInverse
      (fn% «verify_sub»).body = true := by
  decide +kernel

/-- **The inlined grinds' atoms are exact on the honest valuation.** -/
theorem vs_sites_exactD {rd : Reader} {w : ℕ → E} {args : List E} (D : VsSecData rd w args) :
    ∀ a ∈ vsSPg1 ++ vsSPg2, a.Exact rd (vsσ rd w args) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · have c1 := (vs_ood (rd := rd) (w := w) D.hl D.hws).2.1
    exact gcInlineO_exact_of_good (by decide) (by decide) (by decide) (vsOodGrind_good D.hl) (by decide +kernel)
      (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_param4 (rd := rd) (w := w) D.hl]; exact D.hwt)
      (fun j hj ↦ by rw [c1]; exact D.hgw1 j hj) a (vs_mem_atomsOf ha)
  · have c1 := (vs_maps (rd := rd) (w := w) (args := args) D.hl D.hnonce).2.1
    exact gcInlineO_exact_of_good (by decide) (by decide) (by decide) (vsRingGrind_good D.hl) (by decide +kernel)
      (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_param4 (rd := rd) (w := w) D.hl]; exact D.hwt)
      (fun j hj ↦ by rw [c1]; exact D.hgw2 j hj) a (vs_mem_atomsOf ha)

/-! ## The callees' E forms -/

/-- **`verify_keccak`'s bounded completeness, exact at every node.** -/
def VkCompleteAtBKE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (f chis outs xs op point slices : List E) (word : E) (s' : Fs)
    (curE chiE olE zvE slE tbE stE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length → outs.length = 25 →
    f.length = 5 → (∃ sp, (⟨f, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) outs) ⟨f, []⟩ xs ([⟨qkeccak, op, word⟩], point, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (chiE, chis), (olE, outs), (zvE, op), (zvE + qkeccakVarsCap, point),
        (slE, slices), (tbE, winTabWords)]
      (f ++ [ofK (Parameters.addressOfIndex curE), gen ^ τ, ofK (Parameters.addressOfIndex chiE),
        ofK (Parameters.addressOfIndex olE), ofK (Parameters.addressOfIndex zvE),
        ofK (Parameters.addressOfIndex slE), ofK (Parameters.addressOfIndex tbE),
        ofK (Parameters.addressOfIndex stE)])
      (Returns (capOf s'.perm ++ [ofK (Parameters.addressOfIndex curE) * gen ^ xs.length, word]))
      (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk

/-- **`verify_shift` on every honest child within `W.Bsh` words, exact at every node.** -/
def VshKidExact (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) : Prop :=
  ∀ {bytecode : List K}, bytecode.length = 2 ^ 23 → ∀ {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (bs : List ℕ) (sqE : ℕ) (pv : List (List E × Main.Layout)),
    CompleteAtDTBR fs cert κ fn_idx% «verify_shift» ((S.kids bs sqE).getD 10 noKid pv).Lin
      ((S.kids bs sqE).getD 10 noKid pv).args ((S.kids bs sqE).getD 10 noKid pv).Out
      (fun rd t => t.Every (ExactAt coreProgram rd)) W.Bsh

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The bus grind's arm on the honest child, exact.** -/
theorem busGrind_kidE (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 11 ≤ κ) (sqE : ℕ) :
    CompleteAtDTBR fs cert κ (busGrindNames.getD (S.d - 20) 0) (vsExpLin sqE)
      [cellsOfState S.busSt false 1, ptr sqE * gen ^ winTabAt] (Returns [0])
      (fun rd t => True ∧ t.Every (ExactAt coreProgram rd)) (busGrindMax fs) := by
  have hd := S.d_bounds hbl
  rw [busGrindName_eq]
  exact (bus_grind_check_completeDTBR (d := S.d - 20) (List.mem_range.2 (by omega)) hκ
    fun _ _ hL ↦ ⟨rfl, _, _, rfl, winTabs_vsExp hL, S.busPow hbl⟩).mono (le_busGrindMax (by omega))
    fun _ _ h => ⟨trivial, h.2⟩

/-- **`verify_keccak` on the honest child, exact.** -/
theorem vk_kidBE (hbl : bytecode.length = 2 ^ 23) {κ Bvk : ℕ} (hvk : VkCompleteAtBKE fs cert κ Bvk)
    (bs : List ℕ) (sqE : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak» ((S.kids bs sqE).getD 11 noKid []).Lin
      ((S.kids bs sqE).getD 11 noKid []).args ((S.kids bs sqE).getD 11 noKid []).Out
      (fun rd t => t.Every (ExactAt coreProgram rd)) Bvk := by
  obtain ⟨-, -, hrun⟩ := S.keccak_run hbl
  obtain ⟨h9, h22, hn, ho, hf, -⟩ := S.keccak_facts hbl
  obtain ⟨-, -, h5⟩ := S.H_spec hbl
  have hc : ∃ sp, (⟨S.H.s3.squeeze.2.cap, []⟩ : Fs).Carries sp := by rw [← h5]; exact S.c5
  exact hvk S.τ _ S.H.chiW S.outs S.xsK S.kOut.point S.kc.2.1 S.kc.2.2 S.kOut.value S.s6 (S.cK bs)
    (vb bs 9) (S.cL bs) (vb bs 11) (vb bs 12) (sqE + winTabAt) (vb bs 1) h9 (by omega) hn ho hf hc hrun

end ChildSegs

/-! ## The callees -/

/-- **`verify_sub`'s callees' predicates of the memory, each tree also exact.** -/
noncomputable def vsPsRE (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop) : List (Reader → Tree → Prop) :=
  (vsPsR W Pcp Pvt Pos).map fun P rd t => P rd t ∧ t.Every (ExactAt coreProgram rd)

theorem vsPsRE_imp (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop) (rd : Reader) :
    List.Forall₂ (fun P P' => ∀ t, P t → P' t) ((vsPsRE W Pcp Pvt Pos).map (· rd))
      ((vsPsR W Pcp Pvt Pos).map (· rd)) := by
  rw [vsPsRE, List.map_map]
  generalize vsPsR W Pcp Pvt Pos = Ps
  induction Ps with
  | nil => exact .nil
  | cons P Ps ih => exact .cons (fun _ h => h.1) ih

theorem vsPsRE_every (W : VsWordsOs fs) (Pcp Pvt Pos : Reader → Tree → Prop) (rd : Reader) :
    ∀ P ∈ (vsPsRE W Pcp Pvt Pos).map (· rd), ∀ t, P t → t.Every (ExactAt coreProgram rd) := by
  intro P hP t hPt
  simp only [vsPsRE, List.map_map, List.mem_map, Function.comp_apply] at hP
  obtain ⟨Q, -, rfl⟩ := hP
  exact hPt.2

/-- **`verify_sub`'s callees on an honest child, each within its bound by a tree of its predicate of the memory and
exact**, given `verify_tables`', `verify_shift`'s, `verify_keccak`'s, `open_stacked`'s and the terminal's. -/
theorem vs_kidsDepBPRE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) {iv : Digest256}
    {c : Child} (S : ChildSegs bytecode iv c) {κ : ℕ} (hκ : 16 ≤ κ) (W : VsWordsOs fs) {Bvk : ℕ}
    (hvk : VkCompleteAtBKE fs cert κ Bvk) (hsh : VshKidExact fs cert κ W) (bs : List ℕ) (sqE : ℕ)
    {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs (vb bs 4) sqE)
      [ptr (vb bs 4), ptr sqE] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ B, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (S.H.linL B) (S.H.args B) (Returns (S.H.retsH B))
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd))
      (Tables.vtMax fs W.vt))
    (hos : ∀ pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.kids bs sqE).getD 13 noKid pv).Lin
      ((S.kids bs sqE).getD 13 noKid pv).args ((S.kids bs sqE).getD 13 noKid pv).Out
      (fun rd t => Pos rd t ∧ t.Every (ExactAt coreProgram rd)) (osBosAt fs W.Bnd S.μs))
    (hterm : ∀ pv, ((S.kids bs sqE).getD 14 noKid pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.kids bs sqE).getD 14 noKid pv).f
        ((S.kids bs sqE).getD 14 noKid pv).Lin ((S.kids bs sqE).getD 14 noKid pv).args
        ((S.kids bs sqE).getD 14 noKid pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs)) :
    KidsDepBPR fs cert κ (S.kids bs sqE) (vsBsAt W Bvk S.μs S.rate) (vsPsRE W Pcp Pvt Pos) := by
  refine kidsDepBPR_of _ _ _ (by rw [ChildSegs.kids_length]; rfl) (by rw [ChildSegs.kids_length]; rfl)
    fun j hj pv ↦ ?_
  have hj15 : j < 15 := by simpa [ChildSegs.kids_length] using hj
  have hμ1 := S.hmu20
  have hμ2 := S.hmu30
  have hd := S.d_bounds hbl
  have hdE : S.d = log2Ceil S.pushT := S.d_eq hbl
  have hst := S.stackTotal_le hbl
  obtain ⟨hhs, h5⟩ := S.hs_bounds hbl
  have hgp : ExactOk fn_idx% «g_power_of_word» := gpw_exactOk
  interval_cases j <;> simp only [vsBsAt, vsBsWith, List.getD_cons_succ, List.getD_cons_zero]
  · exact ⟨fun _ ↦ ((vs_gpw_completeAtB κ [] (by have := S.hr4; omega) W.hg).toDTB.toR.andEvery
      (everyOn_exactOk hgp)), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ ((vs_gpw_completeAtB κ [] (by have := S.h30; omega) W.hg).toDTB.toR.andEvery
      (everyOn_exactOk hgp)), fun h ↦ by cases h⟩
  · refine ⟨fun _ ↦ (log2_L0_completeAtBE κ (by omega) S.pushT sqE ?_ ?_).mono le_rfl fun _ _ h => ⟨trivial, h⟩,
      fun h ↦ by cases h⟩
    · have := log2Ceil_le_iff.mp (show log2Ceil S.pushT ≤ 31 by omega)
      calc S.pushT ≤ 2 ^ 31 := this
        _ < 2 ^ 34 := by norm_num
    · show max 0 (log2Ceil S.pushT) < 34; omega
  · exact ⟨fun _ ↦ hcp.andEvery (everyOn_exactOk (.free cp_exactFree)), fun h ↦ by cases h⟩
  · have hl : log2Ceil (Tables.stackTotal S.kappas) ≤ 30 := log2Ceil_le_iff.mpr hst
    exact ⟨fun _ ↦ (log2_L16_completeAtBE κ (by omega) _ sqE (lt_of_le_of_lt hst (by norm_num)) (by omega)).mono
      le_rfl fun _ _ h => ⟨trivial, h⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.spf_kid κ W bs).toDTB.toR.andEvery (everyOn_exactOk (.free (squeeze_exactFree _
      (squeezeName_mem hμ1 hμ2)))), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.om_kid κ W bs).toDTB.toR.andEvery (everyOn_exactOk (.free om_exactFree)), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ S.busGrind_kidE hbl (by omega) sqE, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.vbg_kidB hbl (by omega) W bs sqE).toDTB.toR.andEvery (everyOn_exactOk (.free vbg_exactFree)),
      fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ hvt _, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (hsh hbl S bs sqE pv).mono le_rfl fun _ _ h => ⟨trivial, h⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (S.vk_kidBE hbl hvk bs sqE).mono le_rfl fun _ _ h => ⟨trivial, h⟩, fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ (rst_completeAtB κ (S.keccak_facts hbl).2.2.2.2.2.2.2 S.rchs_length W.hl14).toDTB.toR.andEvery
      (everyOn_exactOk (.free rst_exactFree)), fun h ↦ by cases h⟩
  · exact ⟨fun _ ↦ hos pv, fun h ↦ by cases h⟩
  · refine ⟨fun ht ↦ hterm pv ht, fun _ ↦ ?_⟩
    show fs (tailKey fn_idx% «check_opening_terminal») ≤ termBound fs W.Beqc W.K15 W.Bcs W.Brs
    have := W.htl fn_idx% «check_opening_terminal»
    unfold termBound
    omega

/-! ## `verify_sub` -/

/-- **A node of flat shape whose function's computed hints are pinned is exact** when each of its callees'
predicates gives it. -/
theorem flatShape_every {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {Ts : List (Tree → Prop)} {t : Tree}
    {args rets : List E} (h : Budget.FlatShape coreProgram f Ts t) (hv : t.Valid coreProgram rd args rets)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every (ExactAt coreProgram rd)) : t.Every (ExactAt coreProgram rd) := by
  obtain ⟨σ, bufs, ks, rfl, hw⟩ := h
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwk, -, -, hkv⟩ := hv'
  rw [hf] at hf'
  cases hf'
  obtain ⟨hl, hK⟩ := hw fn es vs hf hwk
  exact Tree.every_node.mpr ⟨exactAt_of_body hf hpin hv rd, everyKids_of_kidsT hkv hl hK
    fun _ T hm _ t _ _ hTt => hT T (List.of_mem_zip hm).2 t hTt⟩

/-- **A node of flat shape whose function's computed hints are pinned but those `p2` holds of is exact** when the
atoms `p2` holds of are and each of its callees' predicates gives it. -/
theorem flatShape_every_sites {rd : Reader} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {p2 : Atom → Bool} (hpin : Stmt.blockNextOk (fun a ↦ isComputed a && !p2 a) pinsInverse fn.body = true)
    {Ts : List (Tree → Prop)} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (h : Budget.FlatShape coreProgram f Ts (.node f σ bufs ks))
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hs : ∀ a, p2 a = true → a.Exact rd σ)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every (ExactAt coreProgram rd)) :
    (Memory.Tree.node f σ bufs ks).Every (ExactAt coreProgram rd) := by
  obtain ⟨σ', bufs', ks', e, hw⟩ := h
  cases e
  have hv' := hv
  obtain ⟨fn', hf', -, es, vs, hwk, -, hes, hkv⟩ := hv'
  rw [hf] at hf'
  cases hf'
  obtain ⟨hl, hK⟩ := hw fn es vs hf hwk
  exact Tree.every_node.mpr ⟨exactAt_of_walk hf hwk (exact_of_pinned_except hpin hwk hes fun a _ h ↦ hs a h),
    everyKids_of_kidsT hkv hl hK fun _ T hm _ t _ _ hTt => hT T (List.of_mem_zip hm).2 t hTt⟩

theorem namedP_every {Q : Tree → Prop} : ∀ (ns : List FnId) (Bs : List ℕ) (Ps : List (Tree → Prop)),
    (∀ P ∈ Ps, ∀ t, P t → Q t) → ∀ T ∈ namedP fs ns Bs Ps, ∀ t, T t → Q t
  | n :: ns, b :: Bs, P :: Ps, h, T, hT, t, hTt => by
    rcases List.mem_cons.mp hT with rfl | hT
    · exact h P List.mem_cons_self t hTt.2
    · exact namedP_every ns Bs Ps (fun P' hP' => h P' (List.mem_cons_of_mem _ hP')) T hT t hTt
  | [], _, _, _, _, hT, _, _ => by simp [namedP] at hT
  | _ :: _, [], _, _, _, hT, _, _ => by simp [namedP] at hT
  | _ :: _, _ :: _, [], _, _, hT, _, _ => by simp [namedP] at hT

/-- **A node's valid trees satisfy the predicate**, from their validity and buffers. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoVB {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out : List E → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, t.Valid coreProgram rd args rets → t.BufsOk coreProgram → T rd t → T' rd t) :
    CompleteAtDTBR fs cert k f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.2.1 ht.2.2.1 hT'⟩⟩

/-- **`verify_sub`'s path allocates `vsSizes`** at a valuation dispatching and sized as the obligations say. -/
theorem vs_allocs_events {σ : Val} (hdo : ∀ s ∈ vsCPre, DispOk σ s)
    (hsz : (vsCPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = vsSizes) :
    allocs σ ((Memory.Tree.node fn_idx% «verify_sub» σ [] []).events coreProgram) = vsSizes := by
  unfold Tree.events
  simp only [Memory.Tree.name, Memory.Tree.val, find_vs, vs_body.trans vsT_splitPre, walk_flat σ _ _ vs_cflat hdo]
  exact (flat_parts σ _ vs_cflat).2.1.trans hsz

/-- **`verify_sub` is complete on an honest child within its own bound, exact at every node**, generic in what its
`certify_placement`, `verify_tables` and `open_stacked` callees' trees satisfy, given
`verify_tables`', `verify_shift`'s, `verify_keccak`'s, `open_stacked`'s and the terminal's trees exact. -/
theorem verify_sub_completeBTGE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hvk : VkCompleteAtBKE fs cert κ Bvk) (hsh : VshKidExact fs cert κ W) {iv : Digest256}
    {c : Child}
    (S : ChildSegs bytecode iv c) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    {Pcp Pvt Pos : Reader → Tree → Prop}
    (hcp : ∀ e1 e2, CompleteAtDTBR fs cert κ fn_idx% «certify_placement» (Tables.cpLin S.logMem S.hs e1 e2)
      [ptr e1, ptr e2] (Tables.cpOut S.logMem S.hs) Pcp (fs fn_idx% «certify_placement» + Tables.cpSizes.sum))
    (hvt : ∀ B, CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (S.H.linL B) (S.H.args B) (Returns (S.H.retsH B))
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (W.ωv op) (vtWB W.toVsWords op) t) ∧ Pvt rd t) ∧
        t.Every (ExactAt coreProgram rd))
      (Tables.vtMax fs W.vt))
    (hos : ∀ bs pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.kids bs sqE).getD 13 noKid pv).Lin
      ((S.kids bs sqE).getD 13 noKid pv).args ((S.kids bs sqE).getD 13 noKid pv).Out
      (fun rd t => Pos rd t ∧ t.Every (ExactAt coreProgram rd)) (osBosAt fs W.Bnd S.μs))
    (hPos : ∀ rd t, Pos rd t → OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t)
    (hterm : ∀ bs pv, ((S.kids bs sqE).getD 14 noKid pv).taken = true →
      CompleteAtDTBR fs cert κ ((S.kids bs sqE).getD 14 noKid pv).f
        ((S.kids bs sqE).getD 14 noKid pv).Lin ((S.kids bs sqE).getD 14 noKid pv).args
        ((S.kids bs sqE).getD 14 noKid pv).Out
        (fun rd t ↦ (∀ op, Budget.WeighsLe coreProgram (W.ωv op) (termWB W.toVsWords op) t) ∧
          t.Every (ExactAt coreProgram rd))
        (termBound fs W.Beqc W.K15 W.Bcs W.Brs)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (vsTsAny fs W Bvk S.μs S.rate t ∧ ∃ σ ks, t = .node fn_idx% «verify_sub» σ (vsSizes) ks ∧
        vsQn S sqE outE rd σ ∧ ∀ k ∈ ks, (∃ a r, k.Valid coreProgram rd a r) → VsKidQ Pcp Pvt Pos rd k) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk S.μs S.rate) := by
  have hd := S.d_bounds hbl
  obtain ⟨hkr, hkm, hσ⟩ := vs_obligations hbl S fs (κ := κ) (by omega) hexp hout (vs_callsMatch hbl S hexp)
  have h := completeAt_flatDepRBPR (fs := fs) (cert := cert) find_vs vs_not_loop κ Lin _ []
    (vs_body.trans vsT_splitPre) vs_cflat vs_caddrs vs_notIte (vsSizes) (fun _ ↦ S.ownW)
    (fun _ ↦ S.ownW_fits hbl hst)
    (fun fp ↦ S.kids (bases (fp + fs fn_idx% «verify_sub») (vsSizes)) sqE)
    (vsNames S.μs S.rate (S.d - 20)) (vsBsAt W Bvk S.μs S.rate) (vsPsRE W Pcp Pvt Pos)
    (fun rd σ ↦ vsQn S sqE outE rd σ ∧ allocs σ ((Memory.Tree.node fn_idx% «verify_sub» σ [] []).events coreProgram) =
      vsSizes ∧ ∀ a ∈ vsSPg1 ++ vsSPg2, a.Exact rd σ)
    (fun _ ↦ vs_names S _ sqE)
    (fun fp ↦ vs_kidsDepBPRE hbl S hκ W hvk hsh _ sqE (hcp _ _) hvt (hos _) (hterm _))
    hkr hkm fun fp outs hlen ho rd hlow hB hL hLo =>
      let ⟨σ, e, h⟩ := hσ fp outs hlen ho rd hlow hB hL hLo
      ⟨σ, ⟨⟨_, outs, e, hB⟩, vs_allocs_events h.2.1 h.2.2.2.1, by
        obtain ⟨D⟩ := vs_sig hbl S _ sqE outE hexp hout (vs_outs S _ sqE outs (by rw [hlen]; rfl) ho)
          (by omega) hlow hB hL
        rw [e]
        exact vs_sites_exactD D⟩, h⟩
  refine CompleteAtDTBR.monoVB h (by simp only [vsSizes, List.sum_cons, List.sum_nil, vsBoundAt, vsOwnBufs, ChildSegs.μs]; omega)
    fun rd t rets hv hbo ⟨hF0, hn⟩ ↦ ?_
  obtain ⟨σ, bufs, ks, rfl, hQn, hal, hsites⟩ := hn
  have hE := flatShape_every_sites find_vs vs_pinnedSites hF0 hv (fun a h ↦ hsites a (of_decide_eq_true h))
    (namedP_every _ _ _ (vsPsRE_every W Pcp Pvt Pos rd))
  have hF := flatShape_mono hF0 (namedP_mono _ _ _ _ (vsPsRE_imp W Pcp Pvt Pos rd))
  refine ⟨⟨⟨S.d - 20, by omega, flatShape_mono hF (namedP_mono _ _ _ _ (vsPsR_imp W _ _ _ rd (hPos rd)))⟩, ?_⟩, hE⟩
  obtain rfl : bufs = vsSizes := by
    rw [hbo.1, ← hal]
    simp only [Tree.events, Memory.Tree.name, Memory.Tree.val]
  refine ⟨σ, ks, rfl, hQn, fun k hk hkv ↦ ?_⟩
  obtain ⟨σ', bufs', ks', e, hw⟩ := hF
  cases e
  obtain ⟨fn, hf, -, es, vs, hwk, -, -, hkk⟩ := hv
  obtain ⟨hl, hkT⟩ := hw fn es vs hf hwk
  obtain ⟨T, hT, hTt⟩ := kidsT_valid_mem _ _ _ hkk hkT hl k hk hkv
  exact vsNames_kidQ W Bvk S.μs S.rate (S.d - 20) _ _ _ rd T hT k hTt

end
end LeanVM.Guest.B1.VerifySub
