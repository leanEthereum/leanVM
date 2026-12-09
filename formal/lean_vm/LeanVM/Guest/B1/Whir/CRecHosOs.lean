/-
  LeanVM.Guest.B1.Whir.CRecHosOs

  `open_stacked` complete placed within its bound by a tree popping its levels' `level_queries` entries, exact at
  every node, its node `KNode` on every decoration naming the run's sponges, decorated from its incoming state,
  covered by owners, reading in the caller's words or off its token cells.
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
public import LeanVM.Guest.B1.Whir.OsKNodeG
public import LeanVM.Guest.B1.Whir.OsKSpec
import LeanVM.Guest.B1.Whir.OsKSpecArm
import LeanVM.Guest.B1.Whir.CHonRunK
import LeanVM.Guest.B1.Whir.OsPlainArm
import LeanVM.Guest.CoreMode.Fam.RefPlain
import LeanVM.Guest.B1.VerifySub.SubKeccakT
import LeanVM.Guest.Memory.CalleeIdx
import LeanVM.Guest.CoreIds
import LeanVM.Facts.Layout

/-!
# `open_stacked`, popping its hints, every node exact

`open_stacked_completeAtBPE_Spec`: `open_stacked` complete within its bound by trees popping its levels' entries
(`OsPopsT`), their callees within their bounds (`OsWithin`), exact at every node, its node `KNode` at the guest's
token values on every decoration naming the run's sponges (`Whir.OsKNodeT`), and, its bound below the order of `g`,
decorated from the incoming state with its token accesses covered by owners (`Whir.OsKSpecT`), reading in the caller's
words or off its token cells, its results `1` and `2` pointing at `pointCap` words off them;
`open_stacked_completeAtBPE` proves it (the arm's node of `Arm.open_stacked_completeAtOT_of`, exact at every node by
`Arm.flatNodeT_every`, its callees' trees satisfying `armXT`: `Arm.armTs_xt`, its window hints the honest valuation's:
`Arm.winHint_exact_of_winEx`, `KNode` by `Whir.open_stacked_knodeG` at its permutations' data words, decorated by
`Whir.osKSpecT_of_arm` on the run's sponges `HonRun.osRunK`, its plain reads by `Whir.osPlain_of_arm`). The sponge
enters as its token word `tok`.

`osBelow`: the functions below the arms (their callees' closure), among those below `verify_sub` (covered,
`vs_cover`), listing only callees below the arms, none of them an arm, the arms' callees among them (`os_below`): no
callee's tree of an arm has a node of it (`os_everyKids`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

/-- The functions below `open_stacked`'s arms, by index. -/
private noncomputable def osBelow : List ℕ := reachIdx 12 Arm.armIdxs 0 []

private theorem os_below : (subIn osBelow vsReach &&
    Arm.armIdxs.all fun j ↦ avoidIn (j + 1) osBelow && calleesIn j osBelow) = true := by
  decide +kernel

/-- **An arm's callees' trees have no node of the arm.** -/
private theorem os_everyKids {μ : ℕ} (hm : μ - Whir.minOpenLog < 11) {fn : Fn}
    (hf : coreProgram.find? (Whir.openName μ) = some fn) {rd : Reader} {σ : Val} {bufs : List ℕ}
    {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node (Whir.openName μ) σ bufs ks).Valid coreProgram rd args rets) :
    Memory.Tree.EveryKids (fun g _ ↦ g ≠ Whir.openName μ) ks := by
  obtain ⟨j, hj⟩ := Arm.armExact_all hm
  unfold Arm.armExactOk at hj
  split at hj
  · next fn' hj' =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.all_eq_true] at hj
    obtain ⟨⟨⟨hn, hA⟩, -⟩, hc⟩ := hj
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj'
    obtain rfl : fn = coreProgram[j] := by
      rw [← hn, coreProgram_find_getElem hlt] at hf
      exact (Option.some.inj hf).symm
    have hb := os_below
    simp only [Bool.and_eq_true] at hb
    have hos := List.all_eq_true.mp hb.2 j hA
    rw [Bool.and_eq_true] at hos
    refine everyKids_ne_of_avoid vs_cover hb.1 (by rw [← hn, coreProgram_getElem_id hlt]; exact hos.1) hf
      (fun g hg ↦ ?_) hv
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hc g hg)
    obtain ⟨hkL, hkl⟩ := inMask_sound (List.all_eq_true.mp hos.2 k (calleeIdx_mem hk))
    have hs := calleeIdx_spec hk
    rw [List.getElem?_eq_getElem hkl, Option.map_some, Option.some.injEq, coreProgram_getElem_id hkl] at hs
    exact ⟨k, hkL, hkl, hs.symm⟩
  · cases hj

@[expose] public section

/-- **`open_stacked` complete placed within its bound by a tree popping its levels' `level_queries` entries, exact at
every node on the memory, its node `KNode` on every decoration naming the run's sponges, and, its bound below the
order of `g`, decorated from the incoming state, covered by owners, reading in the caller's words or off its token
cells, its results `1` and `2` pointing at `pointCap` words no token access of it takes.** -/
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
            (OsOut μ w) (fun rd t => ((OsPopsT μ r (committedLanes placed μ) target S root xs os w rd t ∧
              OsWithin fs Bnd (μ - Whir.minOpenLog) t) ∧ t.Every (ExactAt coreProgram rd)) ∧
              (Whir.OsKNodeT μ r (committedLanes placed μ) target S root xs os w t ∧
                (osBosAt fs Bnd μ ≤ 2 ^ 64 - 1 → Whir.OsKSpecT S t ∧
                  t.PlainIn coreProgram EndExec.guestTk (Main.RegionL Lin) ∧
                  ∀ args rets, t.Valid coreProgram rd args rets → ∀ j ∈ [1, 2], ∀ b,
                    rets.getD j 0 = ofK (addressOfIndex b) → ∀ k < Whir.pointCap,
                      (true, addressOfIndex (b + k)) ∉ t.accs coreProgram EndExec.guestTk)))
            (osBosAt fs Bnd μ)

/-- **`open_stacked` is complete placed within its bound by a tree popping its levels' `level_queries` entries,
exact at every node, its node `KNode` on every decoration naming the run's sponges, decorated from the incoming
state.** -/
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
  obtain ⟨t, ht, fpN, hNA, hTR⟩ := hr rd hl hmem
  have hT := Arm.flatNodeT_armTs hTR
  have hT0 := hT
  rw [Whir.openName_eq hm] at hT0
  refine ⟨t, ht, ⟨⟨⟨cfg, Ls, hR, hst, ?_⟩, osWithin_of_flatNodeT hf0 hT0 ht.2.1 ?hlen
      (fun σ ↦ Arm.armTs_total _ σ rd) (fun σ hQ ↦ hQ.2.2.1)⟩,
    Arm.flatNodeT_every hm hf hT ht.2.1 (fun σ _ _ hQ hw ↦ Arm.winHint_exact_of_winEx
        (hbody.trans (Whir.osBody_eq _)) (Whir.osBodyA_flat _) hQ.2.1 hw rd) ?hlen
      fun σ c T hc _ hx t' hn' _ hT' ↦ Arm.armTs_xt _ σ rd T (List.of_mem_zip hc).2 t' hT' (by rw [hn']; exact hx)⟩,
    ⟨cfg, Ls, hR, ?hK⟩, ?hKS⟩
  case hKS =>
    -- decorated from the incoming state: the arm's callees at the run's sponges, the bound below the order of `g`;
    -- reading in the caller's words or off the token cells
    intro hB
    have htot : t.total fs ≤ 2 ^ 64 - 1 := (le_of_eq ht.2.2.2.2.1).trans ((hn _ rfl).trans hB)
    refine ⟨?_, Whir.osPlain_of_arm (Ot := OsOut μ w) hm (show r - 1 < 4 by omega)
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl) hLin hl
      (Main.memL_append.mp hmem).2 hf0 hbody
      (fun rets Lout ⟨b, b1, hr', hL⟩ ↦ ⟨b, b1, by rw [hr']; rfl, by rw [hr']; rfl, by rw [hL]; rfl⟩)
      (by rw [Whir.openName_eq hm] at hNA; exact hNA) (by rw [Whir.openName_eq hm] at hTR; exact hTR) ht.2.1
      ht.2.2.1 htot (every_runsFitAt hrf t)⟩
    obtain ⟨σ, bufs, ks, es, vs, rfl, hw', hcs, hQ, hKs⟩ := hT
    have hA0 := (hR.osHonest_keccak (tok := tok) (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo
      hhi rfl).1
    have hk := Whir.osKSpecT_of_arm hm (show r - 1 < 4 by omega) _
      (hR.osRunK (tok := tok) (cur := cur) (tabs := tabs) (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl)
      hf0 hw' hcs hKs ht.2.1 ht.2.2.1 ht.2.2.2.1 le_rfl
      ((le_of_eq ht.2.2.2.2.1).trans (((hn _ rfl).trans hB).trans (Nat.le_add_right _ _))) hQ.2.2.2
    rwa [hA0] at hk
  case hK =>
    -- the node `KNode` at its permutations' data words; its callees have no node of it
    have hv := ht.2.1
    obtain ⟨σ, bufs, ks, es, vs, rfl, -, -, hQ, -⟩ := hT
    obtain ⟨hA0, hsp⟩ := hR.osHonest_keccak (tok := tok) (cur := cur) (tabs := tabs)
      (sq := ofK (addressOfIndex sqE)) h1 hlo hhi rfl
    have hd := hQ.2.2.2
    rw [hA0, hsp] at hd
    refine Memory.Tree.every_node.mpr
      ⟨fun _ sp hsp' ↦ ?_, (os_everyKids hm hf hv).mono fun _ _ hg he ↦ absurd he hg⟩
    rw [Whir.openName_eq hm]
    exact Whir.open_stacked_knodeG hm hd hsp'
  case hlen =>
    intro σ
    have e := congrArg List.length (Arm.osBodyA_calls σ (Whir.osCfgR (μ - Whir.minOpenLog) (r - 1)))
    rw [List.length_map] at e
    rw [e]
    simp only [Arm.armTs, Arm.armRest, List.length_append, List.length_map, List.length_range', Arm.lvTs_length,
      le_refl]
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
