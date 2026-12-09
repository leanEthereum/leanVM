/-
  LeanVM.Guest.B1.Whir.CRecHosOs

  `open_stacked` complete placed within its bound by a tree popping its levels' `level_queries` entries, exact at
  every node.
-/

module

public import LeanVM.Guest.B1.Whir.CRecHos
import LeanVM.Guest.B1.Place.ArmPops
public import LeanVM.Guest.B1.Place.OsFinal
public import LeanVM.Guest.B1.Place.ArmWithin
public import LeanVM.Guest.B1.Place.OsWithin
import LeanVM.Guest.B1.Whir.Sound
import LeanVM.Guest.B1.Whir.Flatness
import LeanVM.Guest.B1.Place.ArmExactAll
public import LeanVM.Guest.B1.Whir.CHonest
public import LeanVM.Guest.B1.Place.ArmLift
import LeanVM.Facts.Layout

/-!
# `open_stacked`, popping its hints, every node exact

`open_stacked_completeAtBPE_Spec`: `open_stacked` complete within its bound by trees popping its levels' entries
(`OsPopsT`), their callees within their bounds (`OsWithin`), exact at every node; `open_stacked_completeAtBPE`
proves it (the arm's node of `Arm.open_stacked_completeAtOT_of`, exact at every node by `Arm.flatNodeT_every`, its
callees' trees satisfying `armXT`: `Arm.armTs_xt`, its window hints the honest valuation's:
`Arm.winHint_exact_of_winEx`). The sponge enters as its token word `tok`.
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
      ∀ (S : KeccakState) (root : Digest256) (tok target cur tabs : E) (sqE : ℕ) (xs : List E)
        (os : List (List Opening)) (w : Whir.WhirEnd) (s' : Fs) (roots' : List (Digest256 × ℕ × ℕ × ℕ)),
        Whir.RunsWith (Whir.whirOpen μ r target) ⟨S, []⟩ xs os
          [(root, Whir.stackRow μ r (committedLanes placed μ))] w s' roots' →
        Whir.StepsAgree μ r (committedLanes placed μ) target S xs os root →
        ∀ Lin : Main.Layout, (∀ rd, LowDef κ rd → Main.MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs) →
          ∀ etabs : ℕ, Arm.SplitAt κ Lin tabs etabs →
          (∀ rd, Main.MemL rd Lin → Main.MemL rd (log2Lin sqE)) →
          (∀ i, Main.RegionL (log2Lin sqE) i → Main.RegionL Lin i) →
          CompleteAtDTBR fs cert κ (Whir.openName μ) Lin
            [Whir.rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2,
              gen ^ placed, cur, tabs, ofK (addressOfIndex sqE)]
            (OsOut μ w) (fun rd t => (OsPopsT μ r (committedLanes placed μ) target S root xs os w rd t ∧
              OsWithin fs Bnd (μ - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd))
            (osBosAt fs Bnd μ)

/-- **`open_stacked` is complete placed within its bound by a tree popping its levels' `level_queries` entries and
exact at every node.** -/
theorem open_stacked_completeAtBPE : open_stacked_completeAtBPE_Spec := by
  intro μ r placed h1 h2 h3 h4 hlo hhi fs cert κ Bnd hrf hcons hinj hκ hleaf hlq hfs htl S root tok target cur tabs sqE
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
    (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl) hLin hTabs hLsq hRsq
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
        (Arm.osLvPops (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi
          rfl)) =
        (List.range (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)).levels.length).flatMap
          (Whir.lvPops Ls μ r (committedLanes placed μ)) := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hR.osHonest_fields (tok := tok) (cur := cur) (tabs := tabs)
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

end
end LeanVM.Guest.B1.VerifySub
