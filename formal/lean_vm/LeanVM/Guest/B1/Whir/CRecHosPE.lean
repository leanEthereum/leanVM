/-
  LeanVM.Guest.B1.Whir.CRecHosPE

  `verify_sub` complete on an honest child by a node popping its hints and exact at every node, given its four callees
  with computed hints in their subtrees exact (`VsKidsExact`).
-/

module

public import LeanVM.Guest.B1.Whir.CRecHos
import LeanVM.Guest.B1.Place.ArmPops
import LeanVM.Guest.B1.Place.OsFinal
import LeanVM.Guest.B1.Place.ArmWithin
public import LeanVM.Guest.B1.VerifySub.CompleteBTE
import LeanVM.Guest.B1.Exact.Terminal
public import LeanVM.Guest.B1.Exact.VerifyTables
import LeanVM.Guest.B1.Place.ArmExactAll
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.CHonest
public import LeanVM.Guest.B1.Place.ArmLift
import LeanVM.Guest.B1.VerifySub.ChildPopsHon
import LeanVM.Guest.B1.VerifySub.GroupOrderCol
import LeanVM.Guest.B1.VerifySub.H.KidsB
import LeanVM.Guest.B1.VerifySub.H.TermCtx
import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Guest.B1.Whir.Flatness
import LeanVM.Facts.Layout

/-!
# `verify_sub`, popping its hints, every node exact

`open_stacked_completeAtBPE_Spec`: `open_stacked` complete within its bound by trees popping its levels' entries
(`OsPopsT`), their callees within their bounds (`OsWithin`), exact at every node; `open_stacked_completeAtBPE`
proves it (the arm's node of `Arm.open_stacked_completeAtOT_of`, exact at every node by `Arm.flatNodeT_every`, its
callees' trees satisfying `armXT`: `Arm.armTs_xt`, its window hints the honest valuation's:
`Arm.winHint_exact_of_winEx`); `vs_hos_ofE`: from it, on segments whose query steps are
the child's, the `hos` `verify_sub_completeBTPE` takes. `VsKidsExact`: `verify_keccak`
(`VkCompleteAtBKE`) and `open_stacked` by trees exact on the memory, and `verify_tables`' own computed hints exact at
its honest valuation (`VtOwnExact`; its callees are `vt_callees_ok`, the terminal `ChildSegs.term_kidBWE`);
`vs_kids_exact_of_vk`: from `verify_keccak`'s alone. `verify_sub_completeBTPE`: `verify_sub` complete
on an honest child by a node popping `childHints` and exact (`verify_sub_completeBTGE`, `vs_hon_child_pops`);
`verify_sub_completeBTSE`: with its `hos` discharged.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- **`open_stacked` complete placed within its bound by a tree popping its levels' `level_queries` entries, exact at
every node on the memory.** -/
def open_stacked_completeAtBPE_Spec : Prop :=
  ∀ (μ r placed : ℕ), Whir.minOpenLog ≤ μ → μ ≤ 30 → 1 ≤ r → r ≤ 4 →
    2 ^ (μ - 1) < placed → placed ≤ 2 ^ μ →
    ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (Bnd : FnId → ℕ),
      Lift.RunsFit fs cert → RunsConsec cert → RunsInj cert → 11 ≤ κ → OsLeafBounds fs Bnd →
      OsLqBounds fs Bnd → (∀ f, fs f < 2 ^ 32) → (∀ f, fs (tailKey f) ≤ fs f) →
      ∀ (S : KeccakState) (root : Digest256) (target cur tabs : E) (sqE : ℕ) (xs : List E)
        (os : List (List Opening)) (w : Whir.WhirEnd) (s' : Fs) (roots' : List (Digest256 × ℕ × ℕ × ℕ)),
        Whir.RunsWith (Whir.whirOpen μ r target) ⟨capOf S, []⟩ xs os
          [(root, Whir.stackRow μ r (committedLanes placed μ))] w s' roots' →
        Whir.StepsAgree μ r (committedLanes placed μ) target S xs os root →
        ∀ Lin : Main.Layout, (∀ rd, LowDef κ rd → Main.MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs) →
          ∀ etabs : ℕ, Arm.SplitAt κ Lin tabs etabs →
          (∀ rd, Main.MemL rd Lin → Main.MemL rd (log2Lin sqE)) →
          (∀ i, Main.RegionL (log2Lin sqE) i → Main.RegionL Lin i) →
          CompleteAtDTBR fs cert κ (Whir.openName μ) Lin
            (Whir.rateSel r :: capOf S ++ [target, (digestHalves root).1, (digestHalves root).2,
              gen ^ placed, cur, tabs, ofK (addressOfIndex sqE)])
            (OsOut μ w) (fun rd t => (OsPopsT μ r (committedLanes placed μ) target S root xs os w rd t ∧
              OsWithin fs Bnd (μ - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
            (osBosAt fs Bnd μ)

/-- **`open_stacked` is complete placed within its bound by a tree popping its levels' `level_queries` entries and
exact at every node.** -/
theorem open_stacked_completeAtBPE : open_stacked_completeAtBPE_Spec := by
  intro μ r placed h1 h2 h3 h4 hlo hhi fs cert κ Bnd hrf hcons hinj hκ hleaf hlq hfs htl S root target cur tabs sqE
    xs os w s' roots' hrun hcaps Lin hLin etabs hTabs hLsq hRsq
  have h20 : 20 ≤ μ := h1
  have hlanes : committedLanes placed μ ≤ 2 ^ Whir.initialFold :=
    committedLanes_le hhi (le_trans (by decide) h20)
  obtain ⟨cfg, Ls, hR, hst⟩ := Whir.honRunS_of h1 h2 h3 h4 hlanes hrun hcaps
  have hm : μ - Whir.minOpenLog < 11 := hR.m11
  obtain ⟨fn, hf, hbody, h⟩ := Arm.open_stacked_completeAtOT_of (Bd := some Bnd) level_residual_completeAt
    level_residual_slow_completeAt h2 h3 h4 hrf hcons hinj hκ (fun _ hB ↦ by cases hB; exact hleaf)
    (fun _ hB ↦ by cases hB; exact hlq)
    (fun _ _ ↦ helperBounds fs cert κ hrf hcons hinj hκ hfs htl) (fun _ _ ↦ hfs) (fun _ _ ↦ htl)
    (hR.osHonest (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl) hLin hTabs hLsq hRsq
  obtain ⟨fn', hf', hmu⟩ := Arm.armMute_all hm
  have hf0 := hf
  rw [Whir.openName_eq hm] at hf0
  rw [hf0, Option.some.injEq] at hf'
  subst hf'
  intro fp
  obtain ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  refine ⟨n, Lown, rets, Lout, hn _ rfl, ho, hw, hd, fun rd hl hmem ↦ ?_⟩
  obtain ⟨t, ht, hT⟩ := hr rd hl hmem
  have hT0 := hT
  rw [Whir.openName_eq hm] at hT0
  refine ⟨t, ht, ⟨⟨cfg, Ls, hR, hst, ?_⟩, osWithin_of_flatNodeT hf0 hT0 ht.2.1 ?hlen
      (fun σ ↦ Arm.armTs_total _ σ rd) (fun σ hQ ↦ hQ.2.2)⟩,
    Arm.flatNodeT_every hm hf hT ht.2.1 (fun σ _ _ hQ hw ↦ Arm.winHint_exact_of_winEx
        (hbody.trans (Whir.osBody_eq _)) (Whir.osBodyA_flat _) hQ.2.1 hw rd) ?hlen
      fun σ c T hc _ hx t' hn' _ hT' ↦ Arm.armTs_xt _ σ rd T (List.of_mem_zip hc).2 t' hT' (by rw [hn']; exact hx)⟩
  case hlen =>
    intro σ
    have e := congrArg List.length (Arm.osBodyA_calls σ (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)))
    rw [List.length_map] at e
    rw [e]
    simp only [Arm.armTs, Arm.armRest, List.length_append, List.length_map, Arm.lvTs_length, le_refl]
  · have hP : (List.range (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)).levels.length).flatMap
        (Arm.osLvPops (hR.osHonest (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi
          rfl)) =
        (List.range (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)).levels.length).flatMap
          (Whir.lvPops Ls μ r (committedLanes placed μ)) := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hR.osHonest_fields (cur := cur) (tabs := tabs)
        (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl
      refine List.flatMap_congr fun l hl ↦ ?_
      rw [List.mem_range] at hl
      simp only [Arm.osLvPops, Whir.lvPops, e1, e2, e3, e4, e5, e6, e7, e8, e9]
      by_cases h0 : l = 0
      · subst h0
        rfl
      · have hb : (oqSA (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)) l).base ≠ 1 := by
          rw [(hR.cdpd hl).2.2.2]
          simp [Whir.lvBase, h0]
        simp only [lqPopsE, oqPops, hb, ↓reduceIte]
        rfl
    rw [Arm.arm_pops hm hR.r4 hf hmu ht.2.1 hT, hP]
    exact SameStreams.refl _

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The exponent tables hold the split tables.** -/
theorem splitTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    SplitTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  exact splitTabs_of_expSplitTab ((expTabAll_iff rd _).2 hr).2.2

/-- **`verify_sub_completeBTPE`'s `hos`**, from `open_stacked_completeAtBPE_Spec`. -/
theorem vs_hos_ofE (hP : open_stacked_completeAtBPE_Spec) {bytecode : List K}
    (hbl : bytecode.length = 2 ^ 23) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true)
    {κ : ℕ} (hκ : 11 ≤ κ) (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (hinj : RunsInj cert)
    (W : VsWordsOs fs) (bs : List ℕ) (sqE : ℕ) (pv : List (List E × Main.Layout)) :
    CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.kids bs sqE).getD 12 noKid pv).Lin
      ((S.kids bs sqE).getD 12 noKid pv).args ((S.kids bs sqE).getD 12 noKid pv).Out
      (fun rd t => (vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
      (osBosAt fs W.Bnd S.μs) := by
  have hlanes := S.stackLanes_placed hbl
  have hexp : ∀ q ∈ vsExpLin sqE, q ∈ [(S.cW bs, S.xsW), (sqE, expTabAllWords)] := fun q hq ↦ by
    simp only [vsExpLin, List.mem_singleton] at hq
    simp [hq]
  have h : CompleteAtDTBR fs cert κ (B1.Whir.openName S.μs) [(S.cW bs, S.xsW), (sqE, expTabAllWords)]
      (B1.Whir.rateSel S.rate :: capOf S.s7.perm ++ [S.target, (digestHalves S.root).1,
        (digestHalves S.root).2, gen ^ Tables.stackTotal S.kappas, ptr (S.cW bs),
        ptr sqE * gen ^ winTabAt, ptr sqE]) (vsOsOut S.μs S.w)
      (fun rd t => (OsPopsT S.μs S.rate (committedLanes (Tables.stackTotal S.kappas) S.μs) S.target S.s7.perm
        S.root S.xsW (Coverage.childOpenings bytecode iv c) S.w rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧
        t.Every (ExactAt coreProgram rd)) (osBosAt fs W.Bnd S.μs) :=
    hP S.μs S.rate (Tables.stackTotal S.kappas) S.hmu20 S.hmu30 S.hr1 S.hr4 (S.placed_bounds hbl).1
      (S.placed_bounds hbl).2 fs cert κ W.Bnd hrf hcons hinj hκ W.hleaf W.hlq W.hfs W.htl
      S.s7.perm S.root S.target (ptr (S.cW bs))
      (ptr sqE * gen ^ winTabAt) sqE S.xsW (Coverage.childOpenings bytecode iv c) S.w S.s' S.roots'
      (hlanes ▸ S.runW) (hlanes ▸ S.agreeW) _
      (fun _ _ hL ↦ ⟨hL (S.cW bs, _) List.mem_cons_self, winTabs_vsExp fun q hq ↦ hL q (hexp q hq)⟩)
      (sqE + winTabAt)
      ⟨ofK_addr_mul_gen_pow sqE winTabAt, fun _ _ hL ↦ splitTabs_vsExp fun q hq ↦ hL q (hexp q hq),
        fun e he ↦ ⟨(sqE, expTabAllWords), by simp, by simp only; omega, by
          simp only [length_expTabAllWords, winTabAt, splitTab, splitTabLen] at he ⊢; omega⟩⟩
      (fun rd hL q hq ↦ by
        simp only [log2Lin, List.mem_singleton] at hq
        subst hq
        exact subOf_memL hL (subOf_expTableWords hexp))
      (fun i ⟨q, hq, h1, h2⟩ ↦ by
        simp only [log2Lin, List.mem_singleton] at hq
        subst hq
        exact subOf_region (subOf_expTableWords hexp) h1 h2)
  refine h.mono le_rfl fun rd t ⟨⟨⟨cfg, Ls, hR, hst, hss⟩, hW⟩, hE⟩ ↦ ⟨⟨?_, hW⟩, hE⟩
  rw [← hlanes] at hR hst hss
  exact hss.trans (child_merkle_sameStreams S hS hvd hR rfl hst)

/-- **What `verify_sub`'s exactness still needs**: the certificates' frame runs holding one value a cell
(`RunsInj`, which `opening_queries` takes), `verify_keccak` within `Bvk` and `open_stacked` by trees exact on
the memory, `verify_tables`' own computed hints exact at its honest valuation. -/
structure VsKidsExact (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (W : VsWordsOs fs) (Bvk : ℕ) : Prop where
  inj : RunsInj cert
  vk : VkCompleteAtBKE fs cert κ Bvk
  vt : VtOwnExact
  os : open_stacked_completeAtBPE_Spec

/-- **`VsKidsExact` from `verify_keccak`'s alone**: `verify_tables`' own hints by `vtOwnExact`, `open_stacked` by
`open_stacked_completeAtBPE`. -/
theorem vs_kids_exact_of_vk {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {W : VsWordsOs fs} {Bvk : ℕ}
    (hinj : RunsInj cert) (hvk : VkCompleteAtBKE fs cert κ Bvk) : VsKidsExact fs cert κ W Bvk :=
  ⟨hinj, hvk, vtOwnExact, open_stacked_completeAtBPE⟩

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints` and exact at
every node**, given its `open_stacked` callee's trees popping the child's Merkle hints and
its other callees with computed hints exact. -/
theorem verify_sub_completeBTPE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hK : VsKidsExact fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin)
    (hos : ∀ bs pv, CompleteAtDTBR fs cert κ (Whir.openName S.μs) ((S.kids bs sqE).getD 12 noKid pv).Lin
      ((S.kids bs sqE).getD 12 noKid pv).args ((S.kids bs sqE).getD 12 noKid pv).Out
      (fun rd t => (vsPos bytecode iv c S.layout.stackLanes rd t ∧
        OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
      (osBosAt fs W.Bnd S.μs)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk S.μs S.rate) := by
  refine CompleteAtDTBR.monoV (verify_sub_completeBTGE hbl W hκ hK.vk S sqE outE Lin hst hexp hout
    (fun _ _ ↦ S.cp_kidBP hbl (by omega) _ _) (fun B => S.vt_kidBWPE hbl (by omega) W hK.vt B) hos (fun _ _ h ↦ h.2)
    (fun bs pv => S.term_kidBWE hbl (by omega) W bs sqE pv)) le_rfl
    fun rd t rets hv ⟨⟨hT, σ, ks, e, hQn, hKq⟩, hE⟩ ↦ ?_
  subst e
  obtain ⟨b, outs, rfl, hB⟩ := hQn
  obtain ⟨tcp, tvt, tos, ncp, nvt, nos, hmem, himpl⟩ :=
    vs_hon_child_pops S (args := vsArgs iv c sqE outE) rfl b outs hB hst hv
  have hQ : ∀ t ∈ [tcp, tvt, tos],
      VsKidQ (vsPcp S.logMem S.hs) (fun rd t ↦ vsPvt S.logMem S.rowsN S.H.n rd t)
        (fun rd t ↦ vsPos bytecode iv c S.layout.stackLanes rd t ∧
          OsWithin fs W.Bnd (S.μs - Whir.minOpenLog) t) rd t := by
    intro t ht
    obtain ⟨hm, a, r, hvt'⟩ := hmem t ht
    exact hKq t hm ⟨a, r, hvt'⟩
  refine ⟨⟨hT, ?_⟩, hE⟩
  have hlay : S.layout = Tables.layoutOf bytecode S.logMem S.rowsN := S.hlayout
  refine himpl ?_ ?_ ((hQ tos (by simp)).2.2 nos).1
  · rw [(hQ tcp (by simp)).1 ncp, hlay, colGroupOrder_layoutOf hbl S.logMem S.hrowsL]
    rfl
  · have hn : S.H.n < 2 ^ 64 := by
      have := S.nT_le hbl
      have e : S.H.n = S.nT := rfl
      omega
    rw [(hQ tvt (by simp)).2.1 nvt, hlay, blockGroupOrder_eq hbl S.logMem S.hrowsL, count_eq_gen (by
      show S.H.n < 2 ^ 64; exact hn)]
    rfl

/-- **`verify_sub` is complete on an honest child within its own bound by a node popping `childHints` and exact at
every node**, on segments whose query steps are the child's. -/
theorem verify_sub_completeBTSE {bytecode : List K} (hbl : bytecode.length = 2 ^ 23)
    (hrf : Lift.RunsFit fs cert) (hcons : RunsConsec cert) (W : VsWordsOs fs) {Bvk κ : ℕ}
    (hκ : 16 ≤ κ) (hK : VsKidsExact fs cert κ W Bvk) {iv : Digest256} {c : Child}
    (S : ChildSegs bytecode iv c) (hS : SegSteps S)
    (hvd : verifyDeferred bytecode iv (Node.statementDigest iv c.statement)
      c.freshClaim c.proof = true) (sqE outE : ℕ) (Lin : Main.Layout)
    (hst : (Coverage.childStream bytecode iv c).length ≤ Coverage.childStreamCap)
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (hout : (outE, BytecodeClaim.toWords c.freshClaim) ∈ Lin) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_sub» Lin (vsArgs iv c sqE outE) (Returns [])
      (fun rd t ↦ (vsTsAny fs W Bvk S.μs S.rate t ∧
        SameStreams (t.pops coreProgram rd) (Hints.childHints bytecode iv c)) ∧
        t.Every (ExactAt coreProgram rd))
      (vsBoundAt W Bvk S.μs S.rate) :=
  verify_sub_completeBTPE hbl W hκ hK S sqE outE Lin hst hexp hout
    fun bs pv ↦ vs_hos_ofE hK.os hbl S hS hvd (by omega) hrf hcons hK.inj W bs sqE pv

end
end LeanVM.Guest.B1.VerifySub
