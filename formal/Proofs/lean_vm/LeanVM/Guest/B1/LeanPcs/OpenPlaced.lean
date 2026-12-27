/-
  LeanVM.Guest.B1.LeanPcs.OpenPlaced

  `lean_pcs_open` is complete, placed, on every accepted opening proof.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenSigma
public import LeanVM.Guest.B1.LeanPcs.OpenWords
import LeanVM.Guest.B1.LeanPcs.OpenSound
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_open»

/-!
# `lean_pcs_open`, placed

`lean_pcs_open(nsel, crec, point, oodp, tabs)` verifies one opening proof: it writes the shape record,
hints the scalars, seeds the sponge from the claim's record, runs the levels, the final level and
the glued weights, and checks the terminal's equation. Here its ten callees are composed
(`completeAt_flatDemO`) at the honest valuation, and the node is read back into its shape, its
pops and its exactness.

* `OpenDat.placed`: on the honest words `D` of an accepted opening proof (`OpenDat.Facts`,
  `OpenDat.Rec`), from the levels' and the final level's placed statements, `lean_pcs_open` is placed
  at `openShp n`, popping the scalars then every level's Merkle hints.
* `openDat`, `openDat_facts`, `openDat_rec`: the honest words from the chain of accepted levels
  (`ChainC`), with their facts.
* **`lean_pcs_open_placed`**: `LeanPcsOpenPlaced`, from the levels' and the final level's placed
  statements on every accepted level.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add eqPrefixW)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open _root_.LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

theorem open_notLoop : coreProgram.loop fn_idx% «lean_pcs_open» = false := by decide +kernel

/-- The words of `lean_pcs_open`'s buffers: the shape's bound. -/
theorem openSizes_sum : openSizes.sum = openHeap := by decide

/-- Where `lean_pcs_open`'s words lie, the function entered at `fp`. -/
def adrAt (cert : FnId → V → ℕ) (sqE crecE pointE oodpE fp : ℕ) : OpenAdr :=
  ⟨sqE, crecE, pointE, oodpE, fp + Deployed.fs fn_idx% «lean_pcs_open»,
    fp + cert fn_idx% «lean_pcs_open» oSe⟩

namespace OpenDat

variable {D : OpenDat} {n : ℕ}

/-- **`lean_pcs_open` is complete, placed, on the honest words of an accepted opening proof**: from the
levels' and the final level's placed statements, on a layout holding the tables, the claim's
record, its point and the out-of-domain point, by a tree of the shape `openShp n` that pops the
scalars then every level's Merkle hints and is exact at every node, within the shape's words. -/
theorem placed (hDR : B1.VerifySub.DeployedRuns cert) (h16 : 16 ≤ n) (h32 : n ≤ 32) (hF : D.Facts n)
    (hlev : ∀ (H : LevelHonest) (k : ℕ), k + 1 < levelCount n → H.Ok n k → LeanPcsLevelPlaced cert H n k)
    (hfin : LeanPcsFinalPlaced cert D.F n)
    (hch : ChainC n 1 (D.H0.S6 (levelVars n 0) (levelSqueezes n 0))
      (D.H0.claim1 + D.H0.lam (levelVars n 0) (levelSqueezes n 0) * D.H0.y0)
      (rootOfScalars (D.H0.x0, D.H0.x1)) D.Hs D.F)
    (hx1 : D.H0.x1.c2 = 0) {crec : List E} (hR : D.Rec crec) {sqE crecE pointE oodpE : ℕ}
    {Lin : Layout} (hsq : (sqE, expTabAllWords) ∈ Lin) (hcrec : (crecE, crec) ∈ Lin)
    (hpoint : (pointE, D.point) ∈ Lin) (hoodp : (oodpE, D.oodp) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_open» Lin (leanPcsOpenArgs n crecE pointE oodpE sqE) (Returns [])
      (openShp n) (("lean_pcs_stream", D.stream) :: D.ops.flatMap Prover.leanPcsLevelHints) := by
  obtain ⟨fn, hfind, hps, hbody⟩ := open_body
  have hL := hF.count
  have hLb := levelCount_bounds h16 h32
  -- the callees' bounds
  obtain ⟨vk, hvk⟩ := openKids_words h16 h32
  obtain ⟨v0, w0, h0, hw0, e0⟩ := Shp.evalL_cons_some hvk
  obtain ⟨v1, w1, h1, hw1, e1⟩ := Shp.evalL_cons_some hw0
  obtain ⟨v2, w2, h2, hw2, e2⟩ := Shp.evalL_cons_some hw1
  obtain ⟨v3, w3, h3, hw3, e3⟩ := Shp.evalL_cons_some hw2
  obtain ⟨v4, w4, h4, hw4, e4⟩ := Shp.evalL_cons_some hw3
  obtain ⟨v5, w5, h5, hw5, e5⟩ := Shp.evalL_cons_some hw4
  obtain ⟨v6, w6, h6, hw6, e6⟩ := Shp.evalL_cons_some hw5
  obtain ⟨v7, w7, h7, hw7, e7⟩ := Shp.evalL_cons_some hw6
  obtain ⟨v8, w8, h8, hw8, e8⟩ := Shp.evalL_cons_some hw7
  obtain ⟨v9, w9, h9, hw9, e9⟩ := Shp.evalL_cons_some hw8
  have e10 : w9 = 0 := by
    rw [Shp.evalL] at hw9
    exact (Option.some.inj hw9).symm
  have hev : (openShp n).eval true wcertOf Deployed.fs =
      some (Deployed.fs fn_idx% «lean_pcs_open» + openHeap + vk) := by
    rw [openShp, Shp.eval, hvk, Option.map_some, Bool.cond_true]
  refine ⟨_, hev, ?_⟩
  -- the frame run fits the frame
  have hfit : cert fn_idx% «lean_pcs_open» oSe + 13 ≤ Deployed.fs fn_idx% «lean_pcs_open» :=
    hDR.fit _ fn hfind oSePtr oSe (vRun (val% «lean_pcs_open» "se" + 1) 12) (mem_blockAtoms (by
      rw [hbody]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ List.mem_cons_self)))))))
  have hfw : ∀ (fp : ℕ) (_ : List ℕ), Within (([] : Layout) ++
      [(fp + cert fn_idx% «lean_pcs_open» oSe, cellsList D.H0.S)]) fp
      (Deployed.fs fn_idx% «lean_pcs_open») := by
    intro fp _ q hq
    rw [List.nil_append, List.mem_singleton] at hq
    subst hq
    exact ⟨Nat.le_add_right _ _, by
      show fp + cert fn_idx% «lean_pcs_open» oSe + 13 ≤ fp + Deployed.fs fn_idx% «lean_pcs_open»
      omega⟩
  -- the callees' words are the shape's kids'
  have hkB : ∀ fp, kidsOBound Deployed.fs (D.kidsO (adrAt cert sqE crecE pointE oodpE fp) n cert)
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] ≤ vk := by
    intro fp
    have ev2 : (if (!D.Hs.isEmpty) = true then v2
        else Deployed.fs (tailKey fn_idx% «lean_pcs_open_loop0»)) = v2 := by
      by_cases h : (!D.Hs.isEmpty) = true
      · exact ite_eq_left h
      · rw [ite_eq_right h]
        have hnil : D.Hs = [] := by
          cases hH : D.Hs with
          | nil => rfl
          | cons a l =>
            rw [hH] at h
            exact absurd rfl h
        have hz : levelCount n - 2 = 0 := by
          rw [hnil] at hL
          simp only [List.length_nil] at hL
          omega
        rw [hz, levelsShp, Shp.eval, Bool.cond_true] at h2
        exact Option.some.inj h2
    show v0 + (v1 + ((if (!D.Hs.isEmpty) = true then v2
      else Deployed.fs (tailKey fn_idx% «lean_pcs_open_loop0»)) +
        (v3 + (v4 + (v5 + (v6 + (v7 + (v8 + (v9 + 0))))))))) ≤ vk
    rw [ev2]
    omega
  have hown : ∀ (fp : ℕ) (_ : List ℕ) (_ : List (List E × Layout)) (dems : List Layout),
      List.Forall₂ (fun c s ↦ c.length ≤ s) (D.own (adrAt cert sqE crecE pointE oodpE fp) dems)
        openSizes := by
    intro fp _ _ dems
    rw [own, openSizes]
    refine .cons (le_of_eq hF.shape_len) (.cons (le_of_eq hF.stream_len) (.cons ?_ (.cons ?_
      (.cons (List.length_take_le _ _) (.cons ?_ (.cons (le_of_eq hF.eqc_len) .nil))))))
    · rw [hF.pt_len]
      exact h32
    · rw [List.length_map, hF.pt_len]
      exact h32
    · rw [hF.acc_len]
      show _ ≤ 12
      omega
  have hC := completeAt_flatDemO (fs := Deployed.fs) (cert := cert) hfind open_notLoop 16
    (fun _ ↦ Lin) (leanPcsOpenArgs n crecE pointE oodpE sqE) (pre := openPre) (vs := [])
    (hbody.trans openBody_pre) openPre_flat openPre_noLoadIte openSizes
    (fun _ _ ↦ []) (fun fp _ ↦ [(fp + cert fn_idx% «lean_pcs_open» oSe, cellsList D.H0.S)])
    hfw (fun _ _ ↦ List.pairwise_singleton _ _)
    (fun fp ↦ D.kidsO (adrAt cert sqE crecE pointE oodpE fp) n cert)
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] vk (OpenKidT n D.ops)
    (fun _ ↦ kidsO_dem hDR h16 h32 hF hlev hfin hch hx1 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9) hkB
    (fun fp _ _ dems ↦ D.own (adrAt cert sqE crecE pointE oodpE fp) dems) hown
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ [])
    (fun _ rets _ Ldem ↦ rets = [] ∧ Ldem = [])
    (fun _ _ rd σ ↦ D.Keep n rd σ)
    (fun fp fps outs dems hl1 hl2 hl3 _ ho hs ↦ ⟨⟨rfl, rfl⟩,
      sigma (A := adrAt cert sqE crecE pointE oodpE fp) h16 h32 hF hR hsq hcrec hpoint hoodp hps hbody
        rfl hl1 hl2 hl3 ho hs⟩)
  rw [openSizes_sum] at hC
  refine completeAtDTBR_of_fbt (Out := fun _ rets _ ↦ rets = [])
    (CompleteAtDem.toFBT (Out := fun _ rets _ ↦ rets = []) hC) (fun _ _ _ h ↦ h)
    fun rd t rets _ hval hT ↦ ?_
  obtain ⟨fp, fps, σ, ks, rfl, ⟨hdo, h0', hws, hskip⟩, hK⟩ := hT
  have hops : 2 ≤ D.ops.length := by
    have : D.ops.length = D.Hs.length + 1 + 1 := by simp
    omega
  exact openNode_placedT h16 h32 hops hval hdo h0' hws hskip hK

end OpenDat

/-! ## The honest words of an accepted opening proof -/

/-- A digest's five lanes. -/
theorem digestLanes_eq (d : Digest320) : digestLanes d =
    [ofK (K.ofLane d[0]), ofK (K.ofLane d[1]), ofK (K.ofLane d[2]), ofK (K.ofLane d[3]),
      ofK (K.ofLane d[4])] := by
  obtain ⟨⟨l⟩, hl⟩ := d
  obtain ⟨a0, l0, rfl, h0⟩ := cons_len (k := 4) hl
  obtain ⟨a1, l1, rfl, h1⟩ := cons_len (k := 3) h0
  obtain ⟨a2, l2, rfl, h2⟩ := cons_len (k := 2) h1
  obtain ⟨a3, l3, rfl, h3⟩ := cons_len (k := 1) h2
  obtain ⟨a4, l4, rfl, h4⟩ := cons_len (k := 0) h3
  obtain rfl := List.eq_nil_of_length_eq_zero h4
  rfl

/-- A word a run holds, as its default read. -/
theorem getD_of_some {W : List E} {k : ℕ} {v : E} (h : W[k]? = some v) : W.getD k 0 = v := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- **The honest words of an accepted opening proof**, from its levels `H0 :: Hs` before the final
one and its final level `F`: the shape record, the scalars zero padded, the closing point, the
running claims and the four eq chains. -/
def openDat (n : ℕ) (H0 : LevelHonest) (Hs : List LevelHonest) (F : FinalHonest)
    (point oodp : List E) (eps : E) : OpenDat where
  H0 := H0
  Hs := Hs
  F := F
  point := point
  oodp := oodp
  eps := eps
  r0 := eqcSeed n 1 point (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n))
  r2 := eqcSeed n eps oodp (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n))
  shape := shapeW n
  stream := streamW n (H0 :: Hs) F
  pt := tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)
  acc := accW n (H0 :: Hs) F
  eqc := eqcW n point oodp eps (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n))

/-- **The honest words satisfy what `lean_pcs_open`'s callees ask**, on a chain of accepted levels
whose phases agree and whose terminal's equation holds. -/
theorem openDat_facts {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {S : KeccakState} {g : E}
    {root : Digest320} {H0 : LevelHonest} {Hs : List LevelHonest} {F : FinalHonest}
    (hc : ChainC n 0 S g root (H0 :: Hs) F) {point oodp : List E} {eps : E}
    (hp : point.length = n) (ho : oodp.length = n)
    (hag : ∀ k (hk : k < (H0 :: Hs).length), PhaseAgrees treeHash (H0 :: Hs)[k].openings)
    (heq : (gluedTerms n (F.data n) 0 (chainData n 0 (H0 :: Hs)) +
        batchedWeight point oodp eps
          ((tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).drop (levelFold 0) ++
            (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).take (levelFold 0))) *
      multilinearEval F.fold F.tail =
        F.claimF + deficitTerms (F.data n) 0 (chainData n 0 (H0 :: Hs))) :
    (openDat n H0 Hs F point oodp eps).Facts n := by
  have hlen := hc.length
  have hlt : ∀ k, k < (H0 :: Hs).length → k + 1 < levelCount n := fun k hk ↦ by
    have := hc.lt_length.mp hk
    omega
  obtain ⟨hfS, hfC, -, hfR⟩ := hc.final_start (k := Hs.length) rfl
  obtain ⟨ta, t138, t140, tb, te⟩ := hc.terminal h16 h32 hp ho heq
  exact
    { count := by
        rw [List.length_cons] at hlen
        show Hs.length + 2 = levelCount n
        omega
      shape_len := length_shapeW n
      stream_len := hc.length_streamW h16 h32
      pt_len := hc.length_pt h16 h32
      acc_len := length_accW
      eqc_len := length_eqcW h32 hp ho
      point_len := hp
      oodp_len := ho
      shape_at := fun rd p h ↦ shapeAt_of_reads h16 h32 h
      sh_mid := getD_of_some (shapeW_head h16 h32).1
      sh_yr := getD_of_some (shapeW_head h16 h32).2.1
      sh_rest := getD_of_some (shapeW_head h16 h32).2.2
      ls_q := fun i hi ↦ (shapeW_level h16 h32 hi).1
      ls_sqz := fun i hi ↦ (shapeW_level h16 h32 hi).2
      ls_mu := fun i hi ↦ (shapeW_level_mid h16 h32 hi).1
      ls_qb := fun i hi ↦ (shapeW_level_mid h16 h32 hi).2
      cur_level := fun k hk ↦ hc.stream_level hk
      cur_final := hc.stream_final
      pt_level0 := hc.pt_alphas (k := 0) (Nat.zero_lt_succ _)
      pt_level := fun k hk hpos ↦ by
        have h := hc.pt_alphas hk
        rwa [ptOff_pos hpos] at h
      pt_final := by
        have h := hc.pt_final
        rwa [ptOff_pos (k := (H0 :: Hs).length) (Nat.succ_pos _)] at h
      ok := fun k hk ↦ hc.levelOk hk
      x_len := fun k hk ↦ by
        show ((tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).drop
          (leanPcsFold0 + leanPcsFold * k)).length = levelVars n k
        rw [hc.pt_tail_eq hk]
        exact hc.length_pt_tail h16 h32 hk
      g_li := fun k _ h ↦ LevelHonest.lamInv_data _ n k h
      g_ql := fun k hk ↦ (hc.levelOk hk).length_queries
      g_zl := fun k hk ↦ LevelHonest.length_ood _ h16 h32 (hlt k hk)
      g_fl := fun k _ ↦ LevelHonest.length_data_folds _ n k
      g_fo := fun k hk ↦ LevelHonest.folds_fn h16 h32 (hlt k hk) (hc.levelOk hk) (hag k hk)
      g_q := fun k hk wins _ ↦
        (hc.levelOk hk).queries_slice h16 h32 (Nat.lt_of_succ_lt (hlt k hk)) wins
      g_f := fun k hk wins hw ↦
        (hc.levelOk hk).folds_slice h16 h32 (Nat.lt_of_succ_lt (hlt k hk)) hw
      acc_step := fun k hk ↦ by
        have hk' : k < (H0 :: Hs).length := hk
        have hs := acc_level (n := n) (Hs := H0 :: Hs) (F := F) hk'
        have e0 : (accW n (H0 :: Hs) F).getD (2 * k) 0 =
            accA0 n (F.data n) (chainData n 0 (H0 :: Hs)) k := getD_of_some (hs 0 (by simp))
        have e1 : (accW n (H0 :: Hs) F).getD (2 * k + 1) 0 =
            accA1 (F.data n) F.claimF (chainData n 0 (H0 :: Hs)) k :=
          getD_of_some (hs 1 (by simp))
        show (accW n (H0 :: Hs) F).getD (2 * k + 2) 0 = (accW n (H0 :: Hs) F).getD (2 * k) 0 +
            ((H0 :: Hs)[k].data n k).lam * eqEval ((H0 :: Hs)[k].data n k).oodPoint
              ((tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).drop (leanPcsFold0 + leanPcsFold * k)) +
            ((H0 :: Hs)[k].data n k).lam * ((H0 :: Hs)[k].data n k).lam *
              inducedWeight (levelVars n k) ((H0 :: Hs)[k].data n k).queries
                (powers ((H0 :: Hs)[k].data n k).lam ((H0 :: Hs)[k].data n k).queries.length)
                ((tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).drop
                  (leanPcsFold0 + leanPcsFold * k)) ∧
          (accW n (H0 :: Hs) F).getD (2 * k + 3) 0 = (accW n (H0 :: Hs) F).getD (2 * k + 1) 0 +
            ((H0 :: Hs)[k].data n k).lam * ((H0 :: Hs)[k].data n k).lam *
              ((H0 :: Hs)[k].data n k).batched k *
              ((tailPoint (chainData n 0 (H0 :: Hs)) (F.data n)).drop
                (leanPcsFold0 + leanPcsFold * k)).prod
        rw [hc.pt_tail_eq hk', e0, e1]
        exact ⟨getD_of_some (hs 2 (by simp)), getD_of_some (hs 3 (by simp))⟩
      acc0 := getD_of_some accW_zero
      acc1 := getD_of_some accW_one
      eq0 := eqcW_chain0 n point oodp eps _
      eq1 := eqcW_chain1 h32 point oodp eps _
      eq2 := eqcW_chain2 h32 hp oodp eps _
      eq3 := eqcW_chain3 h32 hp oodp eps _
      eq_r0 := getD_of_some (eqcW_seed0 hp oodp eps _)
      eq_r2 := getD_of_some (eqcW_seed2 h32 hp ho eps _)
      fin_S := hfS
      fin_claim := hfC
      fin_root := hfR
      terminal := by
        show ((accW n (H0 :: Hs) F).getD (2 * (H0 :: Hs).length) 0 +
            (eqcW n point oodp eps (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n))).getD
              (leanPcsMaxVars + 1 + leanPcsFold0) 0 +
            (eqcW n point oodp eps (tailPoint (chainData n 0 (H0 :: Hs)) (F.data n))).getD
              (3 * (leanPcsMaxVars + 1) + leanPcsFold0) 0) * multilinearEval F.fold F.tail =
          (accW n (H0 :: Hs) F).getD (2 * (H0 :: Hs).length + 1) 0
        rw [getD_of_some ta, getD_of_some t138, getD_of_some t140, getD_of_some tb]
        exact te }

/-- **The claim's record gives the honest words' start**: the seed's sponge squeezes the batching
challenge and leaves level `0`'s sponge, and level `0`'s claim and root are the record's. -/
theorem openDat_rec {n : ℕ} {claim : LeanPcs.Claim} {H0 : LevelHonest}
    {Hs : List LevelHonest} {F : FinalHonest} {point oodp : List E}
    (hS : H0.S = (openSeedFs claim).squeeze.2.state)
    (hcl : H0.claim = claim.value + (openSeedFs claim).squeeze.1 * claim.commitment.ood)
    (hroot : H0.root = claim.commitment.root) :
    (openDat n H0 Hs F point oodp (openSeedFs claim).squeeze.1).Rec
      (claimRecOf claim).cells := by
  have hcells : (claimRecOf claim).cells =
      [ofK (K.ofLane claim.commitment.root[0]), ofK (K.ofLane claim.commitment.root[1]),
        ofK (K.ofLane claim.commitment.root[2]), ofK (K.ofLane claim.commitment.root[3]),
        ofK (K.ofLane claim.commitment.root[4]), claim.commitment.ood, claim.value,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[0])
          (K.ofLane (claimRecOf claim).seed[1]) 0,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[2])
          (K.ofLane (claimRecOf claim).seed[3]) 0,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[4]) 0 0] ++
        digestLanes (claimRecOf claim).hash := by
    rw [ClaimRec.cells, digestLanes_eq (claimRecOf claim).root, digestEven]
    rfl
  rw [hcells]
  -- the sponge the seed's three cells give
  let I0 : OpenIn := (openDat n H0 Hs F point oodp (openSeedFs claim).squeeze.1).inp
    ⟨0, 0, 0, 0, 0, 0⟩ n ([ofK (K.ofLane claim.commitment.root[0]),
        ofK (K.ofLane claim.commitment.root[1]),
        ofK (K.ofLane claim.commitment.root[2]), ofK (K.ofLane claim.commitment.root[3]),
        ofK (K.ofLane claim.commitment.root[4]), claim.commitment.ood, claim.value,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[0])
          (K.ofLane (claimRecOf claim).seed[1]) 0,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[2])
          (K.ofLane (claimRecOf claim).seed[3]) 0,
        E.ofLimbs (K.ofLane (claimRecOf claim).seed[4]) 0 0] ++
        digestLanes (claimRecOf claim).hash) 0 0 0 0 0 0
  have hS1 : I0.S1 = (openSeedFs claim).state :=
    (OpenIn.S1_seed I0 (seed := (claimRecOf claim).seed) rfl).trans
      (claimSeedWith_keccakF1600 claim).symm
  have hsq : (openSeedFs claim).squeeze = (I0.eps, ⟨I0.S2, []⟩) := by
    have h := OpenIn.squeeze I0
    rw [hS1] at h
    exact h
  refine ⟨by rw [List.length_append]; exact Nat.le_add_right 10 _, rfl, rfl, rfl, ?_, hcl, ?_,
    ?_⟩
  · refine (OpenIn.squeeze I0).trans ?_
    show (I0.eps, (⟨I0.S2, []⟩ : Fs)) =
      ((openSeedFs claim).squeeze.1, ⟨H0.S, []⟩)
    rw [hS, hsq]
  · show (rootScalars H0.root).1 = ofK (K.ofLane claim.commitment.root[0]) +
      word 0 1 * ofK (K.ofLane claim.commitment.root[1]) +
      word 0 0 1 * ofK (K.ofLane claim.commitment.root[2])
    rw [hroot, tower3]
    rfl
  · show (rootScalars H0.root).2 = ofK (K.ofLane claim.commitment.root[3]) +
      word 0 1 * ofK (K.ofLane claim.commitment.root[4])
    rw [hroot, word_y, ofK_add_y_mul_ofK]
    rfl

/-! ## The end theorem -/

/-- **`lean_pcs_open` is complete, placed, on every accepted opening proof** (`LeanPcsOpenPlaced`): from the
placed statement of `lean_pcs_level` on every accepted level before the final one and of `lean_pcs_final` on
every accepted final level. -/
theorem lean_pcs_open_placed (hDR : B1.VerifySub.DeployedRuns cert)
    (hlev : ∀ (H : LevelHonest) (n i : ℕ), 16 ≤ n → n ≤ 32 → i + 1 < levelCount n → H.Ok n i →
      LeanPcsLevelPlaced cert H n i)
    (hfin : ∀ (F : FinalHonest) (n : ℕ), 16 ≤ n → n ≤ 32 → F.Ok n → LeanPcsFinalPlaced cert F n) :
    LeanPcsOpenPlaced cert := by
  intro n claim proof read hread sqE crecE pointE oodpE Lin hsq hcrec hpoint hoodp
  obtain ⟨h16, h32, Hs, F, hc, hsc, hop, heq, hag⟩ := open_inv hread
  have hLb := levelCount_bounds h16 h32
  have hlen := hc.length
  obtain ⟨H0, Hs, rfl⟩ : ∃ H0 Hs', Hs = H0 :: Hs' := by
    cases Hs with
    | nil =>
      rw [List.length_nil] at hlen
      omega
    | cons a l => exact ⟨a, l, rfl⟩
  obtain ⟨hS, hcl, hroot⟩ := hc.first (Nat.zero_lt_succ _)
  obtain ⟨-, -, hx1, -, hrest⟩ := hc.at_level 0 (Nat.zero_lt_succ _)
  have hpl : claim.point.length = n := LeanPcs.length_point_of_leanPcsRead hread
  have hol : (oodPointWith (M := Id) keccakF1600 n claim.commitment.root).length = n := by
    rw [oodPointWith_keccakF1600, List.length_map, List.length_range]
  have hF := openDat_facts h16 h32 hc hpl hol (fun k hk ↦ hag _ (by
    rw [hop]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hk)))) heq
  have hR := openDat_rec (n := n) (Hs := Hs) (F := F) (point := claim.point)
    (oodp := oodPointWith (M := Id) keccakF1600 n claim.commitment.root) hS hcl hroot
  have h := OpenDat.placed hDR h16 h32 hF (fun H k hk hok ↦ hlev H n k h16 h32 hk hok)
    (hfin F n h16 h32 hc.finalOk) hrest hx1 hR hsq hcrec hpoint hoodp
  rw [leanPcsOpenHints, hsc, hop]
  exact h

end
end LeanVM.Guest.B1.LeanPcs
