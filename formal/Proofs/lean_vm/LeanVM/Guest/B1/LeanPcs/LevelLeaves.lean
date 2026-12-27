/-
  LeanVM.Guest.B1.LeanPcs.LevelLeaves

  The positions' arm of a leanPCS level, placed as a leaf of the level's shape.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.LeanPcs.LevelAt
public import LeanVM.Guest.B1.Common.Layout
public import LeanVM.Guest.B1.LeanPcs.RoundsPlaced
public import LeanVM.Guest.B1.LeanPcs.LevelPartsC
public import LeanVM.Guest.B1.Place.ArmFinal
public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.B1.Place.ArmLay
public import LeanVM.Guest.B1.Place.ArmKidsMem
public import LeanVM.Guest.B1.LeanPcs.FoldRoundsAtGrind
public import LeanVM.Guest.B1.KeccakGkr.LoopRuns
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Whir.QRecs
import LeanVM.Guest.B1.Whir.TableKeysLp
import LeanVM.Guest.B1.Whir.IsZero
import LeanVM.Guest.Lift.OsCallees
import LeanVM.Guest.Data.NameStrings

/-!
# The positions' arm, placed

A level's positions are `level_positions` at the pair of its tree's depth and its cap's
(`Place/Lp.lean`). Its caller's words depend on its own frame pointer: the query records hold the
pointers to its decoders' runs. So its placed statement is `CompleteAtFBT`: at level `i` of `2^n`
words, any level, the arm is complete by a tree that is the leaf of the level's shape, pops
nothing and is exact at every node, within the leaf's bound.

* `positionsArms_eq`: the dispatch's arms are the shape's.
* `levelPos_fit`: a level's squeezes' positions fit the records' first region.
* **`lean_pcs_positions_placed`**: the arm, placed, with the helper's loop `loop`: it returns its last
  row's pointer (`lpLast`) and hands back its decoders' and its loop's runs (`lpRuns`).
* **`lean_pcs_positions_at`**: the same on explicit words: the run of the sponge, the positions and
  the windows' pointers in the records, and the tables, the squeezed words the sponge's.
* `isZero_noWit`, **`is_zero_placed`**: `is_zero`, a leaf that returns its word's zero flag.
* `ood_noWit`, `ood_exactOk`, **`lean_pcs_ood_placed`**: the out-of-domain point's arm
  (`squeeze_point_from`), a leaf returning the run of its last permutation, within a bound at least
  its frame.
* `levelWinPtrs`, `levelWinsE`, `levelWinPtrs_get`, `levelWins_inRun`: the pointers the positions'
  arm leaves in the query records, where a position's windows lie, and that they are a run inside
  the arm's decoders' runs, at any level.
* `levelWinPtrs_queries`, `levelBuf_fits`: the queries' pointers are the first of the arm's, and
  the query records' buffer's regions fit, at any level.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (lpTable lpKey lp_names zeroOf dqwName)
open LeanVM.Guest.Lift
open LeanVM.Guest.B1.VerifySub (ptr loadHolds_ptr_add cellsList_length memL_entry)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- The positions' dispatch's arms are the shape's. -/
theorem positionsArms_eq : leanPcsPositionsArms = positionsArms := by decide +kernel

/-- The out-of-domain point's dispatch's arms are the shape's. -/
theorem oodArms_eq' : leanPcsSqueezeArms = oodArms := by decide +kernel

/-- **Every level's squeezes' positions fit the records' first region**, one kernel check. -/
theorem levelPos_fit_all : sizes.all (fun n ↦
    (List.range (levelCount n)).all fun i ↦
      decide (levelSqueezes n i * (192 / levelDepth n i) ≤ qWins)) = true := by
  decide +kernel

theorem levelPos_fit {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n) :
    levelSqueezes n i * (192 / levelDepth n i) ≤ qWins :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp levelPos_fit_all n
    (mem_sizes h16 h32)) i (List.mem_range.mpr hi))

/-- **The positions' arm, placed**, at level `i` of `2^n` words, within the bound `v` of its leaf
in the level's shape: with `loop` the helper's loop, from the sponge `S0` behind `t0`, the squeezed
words `w` (word `j ≥ 1` the challenge of the squeeze state `j`), on caller's words that hold the
window table, the sponge's capacity and, in the records at `eq`, the positions and the pointers to
the decoders' runs, the arm returns its last row's pointer and hands back its decoders' and its
loop's runs, by a tree that is the leaf, pops nothing and is exact at every node. -/
theorem lean_pcs_positions_placed (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) {v : ℕ}
    (hv : (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) :
    ∃ loop : FnId, ∀ (w : ℕ → E) (t0 : E) (S0 : KeccakState) (eq : ℕ) (tabs : E)
      (Lin : ℕ → Layout),
      (∀ t < levelSqueezes n i - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1))) →
      (∀ fp, ∀ k < levelSqueezes n i * (192 / levelDepth n i),
        RegionL (Lin fp) (eq + k) ∧ RegionL (Lin fp) (eq + (qWins + k))) →
      (∀ fp, ∀ t < 256, ∃ j, tabs.limb 0 * addressOfIndex t = addressOfIndex j ∧
        RegionL (Lin fp) j) →
      (∀ fp, ∀ o, 8 ≤ o → o < 13 → ∃ j, t0.limb 0 * addressOfIndex o = addressOfIndex j ∧
        RegionL (Lin fp) j) →
      (∀ fp rd, LowDef 16 rd → MemL rd (Lin fp) → PtrAt rd t0 S0 ∧
        LpMem cert (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i)
          (lpDecPos LeanVM.Guest.Deployed.fs (leanPcsPositionsArms.getD (levelPair n i) 0) loop
            (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) fp) w
          (ofK (addressOfIndex eq)) tabs rd) →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
        (leanPcsPositionsArms.getD (levelPair n i) 0) Lin
        [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ levelSqueezes n i]
        (fun fp rets Lout ↦
          rets = [lpLast LeanVM.Guest.Deployed.fs cert
            (leanPcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) fp t0] ∧
          Lout = lpRuns LeanVM.Guest.Deployed.fs cert
            (leanPcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) S0 w fp)
        (PlacedT (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]) []) v := by
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  have hchk := List.all_eq_true.mp pairCheck_all _ (List.mem_range.mpr hPlt)
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
    Nat.ble_eq] at hchk
  obtain ⟨⟨⟨hmem, -⟩, -⟩, -⟩ := hchk
  obtain ⟨e, he, hed⟩ := List.mem_map.mp hmem
  obtain ⟨-, hname⟩ := lp_names e he
  have hd : e.2.2.1 = levelDepth n i := (congrArg Prod.fst hed).trans hPD
  have hcd : e.2.2.2 = levelCapDepth n i := (congrArg Prod.snd hed).trans hPC
  have harm : leanPcsPositionsArms.getD (levelPair n i) 0 = e.1 := by
    rw [hname, lpKey, show e.2.2 = (pairDepth (levelPair n i), pairCap (levelPair n i)) from hed,
      positionsArms_eq, List.getD_eq_getElem _ _ (by rw [length_positionsArms]; exact hPlt)]
    simp only [positionsArms, List.getElem_map, List.getElem_range]
  have hS2 := levelSqueezes_two h16 h32 hi
  have hSlt := levelSqueezes_lt h16 h32 hi
  have hcap : guest_const% LEAN_PCS_SQZ_CAP ≤ 64 := by decide
  have hfit := levelPos_fit h16 h32 hi
  rw [armShp, harm] at hv
  have hT : Memory.TotalLeOn coreProgram LeanVM.Guest.Deployed.fs e.1
      (fun a ↦ a.getD 4 0 = ofK (addressOfIndex (levelSqueezes n i))) (fun _ ↦ v) :=
    fun rd t args rets hn hpre hvd hb ↦
      Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked w_handOk hv hn hvd hb
        fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact hpre
  have hlp := level_positions_completeAtBE LeanVM.Guest.Deployed.fs cert 16
    hR.fit hR.consec (by norm_num)
    (fun f ↦ lt_trans (Deployed.fs_lt f) (by norm_num)) e he (levelSqueezes n i)
    (by omega) (by omega) (by rw [hd]; exact hfit) v hT
  rw [hd, hcd] at hlp
  rw [harm]
  refine ⟨e.2.1, fun w t0 S0 eq tabs Lin hw hreg htab ht0 hM fp ↦ ?_⟩
  obtain ⟨m, Lown, hwi, hdj, hB, hr⟩ := hlp w t0 S0 eq tabs Lin hw hreg htab ht0 hM fp
  refine ⟨m, Lown, _, _, hB v rfl, ⟨rfl, rfl⟩, hwi, hdj, fun rd hl hm ↦ ?_⟩
  obtain ⟨t, ht, hp, hex⟩ := hr rd hl hm
  refine ⟨t, ht, ⟨⟨ht.1.trans harm.symm, ArgsAt.of_valid ht.2.1 fun q hq ↦ ?_⟩, ?_⟩, hex⟩
  · rw [List.mem_singleton.mp hq]
    exact gen_pow_eq_ofK _
  · rw [hp]
    exact SameStreams.refl _

/-- **The positions' arm on explicit words**, at level `i` of `2^n` words, within the bound `v` of
its leaf: with `loop` the helper's loop, on caller's words that hold, the arm entered at `p`, the
run of the sponge `S0` at `rE`, in the records at `bufE` every squeeze's positions and, from
`qWins`, the pointers to the arm's decoders' runs, and the tables at `sqE`, the arm draws its
squeezes from `S0`, returns its last row's pointer and hands back its decoders' and its loop's
runs. -/
theorem lean_pcs_positions_at (hR : B1.VerifySub.DeployedRuns cert) {n i : ℕ} (h16 : 16 ≤ n)
    (h32 : n ≤ 32) (hi : i < levelCount n) {v : ℕ}
    (hv : (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v) :
    ∃ loop : FnId, ∀ (S0 : KeccakState) (rE bufE sqE : ℕ) (L : ℕ → Layout),
      (∀ p, (rE, cellsList S0) ∈ L p) →
      (∀ p, (bufE, (List.range (levelSqueezes n i * (192 / levelDepth n i))).map fun k ↦
        eOfNat (qwPosOf (levelDepth n i)
          (challengeOf (sqStates S0 (k / (192 / levelDepth n i))))
          (k % (192 / levelDepth n i)))) ∈ L p) →
      (∀ p, (bufE + qWins, (List.range (levelSqueezes n i * (192 / levelDepth n i))).map fun k ↦
        qwPtrAt cert (dqwName (levelDepth n i) (levelCapDepth n i))
          (lpDecPos LeanVM.Guest.Deployed.fs (leanPcsPositionsArms.getD (levelPair n i) 0) loop
            (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) p
            (k / (192 / levelDepth n i)))
          (levelDepth n i) (levelCapDepth n i) (k % (192 / levelDepth n i))) ∈ L p) →
      (∀ p, (sqE, expTabAllWords) ∈ L p) →
      CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
        (leanPcsPositionsArms.getD (levelPair n i) 0) L
        [challengeOf S0, ptr rE, ptr bufE, ptr sqE * gen ^ winTabAt, gen ^ levelSqueezes n i]
        (fun p rets Lout ↦
          rets = [lpLast LeanVM.Guest.Deployed.fs cert
            (leanPcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) p (ptr rE)] ∧
          Lout = lpRuns LeanVM.Guest.Deployed.fs cert
            (leanPcsPositionsArms.getD (levelPair n i) 0) loop (levelSqueezes n i) (levelDepth n i)
            (levelCapDepth n i) S0 (fun j ↦ challengeOf (sqStates S0 j)) p)
        (PlacedT (armShp leanPcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)]) []) v := by
  have hrow := levelTables h16 h32 hi
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hper : 1 ≤ 192 / levelDepth n i := hPD ▸ pairDepth_pos hPlt
  have hlen : winTabAt + 256 ≤ expTabAllWords.length := by
    rw [length_expTabAllWords]
    decide
  obtain ⟨loop, h⟩ := lean_pcs_positions_placed hR h16 h32 hi hv
  refine ⟨loop, fun S0 rE bufE sqE L hrun hpos hwins hsq ↦ ?_⟩
  refine h (fun j ↦ challengeOf (sqStates S0 j)) (ptr rE) S0 bufE (ptr sqE * gen ^ winTabAt) L
    (fun t _ ↦ by rw [Nat.add_comm]) (fun p k hk ↦ ?_) (fun p t ht ↦ ?_) (fun p o h8 h13 ↦ ?_)
    (fun p rd _ hm ↦ ⟨ptrAt_of_reads (hm _ (hrun p)), winTabs_of_expTab (memL_entry hm (hsq p)),
      fun j hj k hk ↦ ?_⟩)
  · exact ⟨⟨_, hpos p, Nat.le_add_right _ _, by
        rw [List.length_map, List.length_range]; omega⟩,
      ⟨_, hwins p, by omega, by rw [List.length_map, List.length_range]; omega⟩⟩
  · refine ⟨sqE + winTabAt + t, ?_, regionL_of_mem (hsq p) (by omega) (by omega)⟩
    rw [ofK_addr_mul_gen_pow]
    exact Main.addr_ofK _ _
  · exact ⟨rE + o, Main.addr_ofK rE o, ⟨_, hrun p, by omega, by rw [cellsList_length]; omega⟩⟩
  · have h1 : j * (192 / levelDepth n i) + 192 / levelDepth n i ≤
        levelSqueezes n i * (192 / levelDepth n i) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    have e1 : (j * (192 / levelDepth n i) + k) / (192 / levelDepth n i) = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hper, Nat.div_eq_of_lt hk, Nat.zero_add]
    have e2 : (j * (192 / levelDepth n i) + k) % (192 / levelDepth n i) = k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have a := hm _ (hpos p) (j * (192 / levelDepth n i) + k)
      (by rw [List.length_map, List.length_range]; omega)
    have b := hm _ (hwins p) (j * (192 / levelDepth n i) + k)
      (by rw [List.length_map, List.length_range]; omega)
    simp only [List.getElem_map, List.getElem_range] at a b
    rw [e1, e2] at a b
    exact ⟨a, loadHolds_ptr_add.mp b⟩

/-! ## `is_zero` -/

/-- **`is_zero` pops nothing.** -/
theorem isZero_noWit : NoWitG fn_idx% «is_zero» :=
  noWitG_of_callee (j := idx% «lean_pcs_level__L1_L6») (by decide +kernel)

/-- **`is_zero`, placed**: on any caller's words it returns its word's zero flag, by a tree that is
its leaf, pops nothing and is exact at every node, within the leaf's bound. -/
theorem is_zero_placed (x : E) (Lin : Layout) {v : ℕ}
    (hv : (Shp.leaf fn_idx% «is_zero» []).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «is_zero» Lin [x]
      (Returns [zeroOf x]) (PlacedT (.leaf fn_idx% «is_zero» []) []) v := by
  have h := completeRelRegDB_of_iff (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
    iz_leafSpec (fun rd a r ↦ is_zero_iff rd a r) 16 (B := fun _ ↦ v)
    (fun rd t args rets hn hvd hb ↦
      Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked w_handOk hv hn hvd hb
        fun q hq ↦ absurd hq List.not_mem_nil)
    [x] [zeroOf x] Lin (fun p hp ↦ absurd hp List.not_mem_nil) (fun _ _ _ ↦ rfl)
  refine CompleteAtDTBR.placedLeaf (ps := []) ?_ [] (fun _ hq ↦ absurd hq List.not_mem_nil)
  exact h.toR.monoNV fun rd t rets hn hvd _ ↦
    ⟨SameStreams.of_eq (pops_nil_of_noWitness isZero_noWit hvd hn rd), isZero_every_exact hn hvd⟩

/-! ## The out-of-domain point -/

/-- **The out-of-domain point's arms pop nothing.** -/
theorem ood_noWit : ∀ a ∈ oodArms, NoWitG a := by
  have h : (oodArms.all fun a ↦ noWitCallee (idx% «lean_pcs_level__L1_L6») a) = true := by
    decide +kernel
  exact fun a ha ↦ noWitG_of_callee (List.all_eq_true.mp h a ha)

/-- **The out-of-domain point's arms are exact on every valid tree.** -/
theorem ood_exactOk : ∀ a ∈ oodArms, ExactOk a := by
  have h : (oodArms.all fun a ↦ exactCallee (idx% «lean_pcs_level__L1_L6») a) = true := by
    decide +kernel
  exact fun a ha ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h a ha))

/-- Where `squeeze_point_from__L{mu}`, entered at `fp`, leaves the sponge after its squeezes: the
run of its last permutation, in its frame. -/
def spfRunAt (cert : FnId → V → ℕ) (mu fp : ℕ) : ℕ :=
  fp + cert (spfName mu) (.n (16 * (mu - 2) + 13))

/-- **The out-of-domain point's arm, placed**, at `mu` variables left, within a bound `v` of its
leaf that is at least its frame: through the run of `S` at `t`, the point at `p` holding `z` and
the `mu - 1` squeezes from `S`, it returns the pointer to the run of the state after them, in its
frame, by a tree that is the leaf, pops nothing and is exact at every node. -/
theorem lean_pcs_ood_placed (hR : B1.VerifySub.DeployedRuns cert) {mu : ℕ} (hlo : leanPcsMuMin ≤ mu)
    (hhi : mu < leanPcsMuMin + leanPcsMus) {v : ℕ} (hB : LeanVM.Guest.Deployed.fs (spfName mu) ≤ v)
    (S : KeccakState) (t z p : E) (Lin : ℕ → Layout)
    (hM : ∀ fp rd, LowDef 16 rd → MemL rd (Lin fp) →
      Whir.RunHeld rd t S ∧ ReadsAt rd p (z :: ((⟨S, []⟩ : Fs).squeezeN (mu - 1)).1)) :
    leanPcsSqueezeArms.getD (mu - leanPcsMuMin) 0 = spfName mu ∧
    CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16 (spfName mu) Lin [t, z, p]
      (fun fp rets Lout ↦
        rets = [ofK (addressOfIndex (spfRunAt cert mu fp))] ∧
        Lout = [(spfRunAt cert mu fp, cellsList ((⟨S, []⟩ : Fs).squeezeN (mu - 1)).2.state)])
      (PlacedT (armShp leanPcsSqueezeArms (mu - leanPcsMuMin) []) []) v := by
  have h6 : leanPcsMuMin = 6 := rfl
  have hlt : mu - leanPcsMuMin < oodArms.length := by
    simp only [oodArms, List.length_map, List.length_range]
    omega
  have ha : leanPcsSqueezeArms.getD (mu - leanPcsMuMin) 0 = spfName mu := by
    rw [oodArms_eq', List.getD_eq_getElem _ _ hlt]
    simp only [oodArms, List.getElem_map, List.getElem_range]
    rw [Nat.sub_add_cancel hlo]
  have hmem : spfName mu ∈ oodArms := by
    rw [← ha, oodArms_eq', List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  have hdep : mu ∈ spfDeployed := by
    refine List.mem_map.mpr ⟨mu - 6, List.mem_range.mpr ?_, ?_⟩
    · have : leanPcsMuMin + leanPcsMus ≤ 31 := by decide
      omega
    · show mu - 6 + 6 = mu
      omega
  refine ⟨ha, ?_⟩
  have h := spf_completeAtDem hR.fit 16 hdep S t z p Lin hM
  intro fp
  obtain ⟨m, Lown, rets, Lout, Ldem, hm, ⟨hr, hL, rfl⟩, hw, hd, hrel⟩ := h fp
  refine ⟨m, Lown, rets, Lout, hm.trans hB, ⟨hr, hL⟩, hw, hd, fun rd hl hmm ↦ ?_⟩
  have hx := hrel rd hl (by simpa using hmm)
  rw [region_or_nil] at hx
  obtain ⟨t', ht, -⟩ := hx
  exact ⟨t', ht, ⟨⟨ht.1.trans ha.symm, ArgsAt.of_valid ht.2.1 fun q hq ↦
      absurd hq List.not_mem_nil⟩,
    SameStreams.of_eq (pops_nil_of_noWitness (ood_noWit _ hmem) ht.2.1 ht.1 rd)⟩,
    every_exact_of_ok (ood_exactOk _ hmem) ht.2.1 ht.1⟩

/-! ## A position's windows -/

/-- **The windows' pointers the positions' arm leaves in the query records**, the arm entered at
`p` with the helper's loop `loop`: position `k`'s is into the run of squeeze `k / (192 / d)`'s
decoder. -/
noncomputable def levelWinPtrs (cert : FnId → V → ℕ) (n i : ℕ) (loop : FnId) (p : ℕ) : List E :=
  (List.range (levelSqueezes n i * (192 / levelDepth n i))).map fun k ↦
    qwPtrAt cert (Whir.dqwName (levelDepth n i) (levelCapDepth n i))
      (lpDecPos LeanVM.Guest.Deployed.fs (leanPcsPositionsArms.getD (levelPair n i) 0) loop
        (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) p
        (k / (192 / levelDepth n i)))
      (levelDepth n i) (levelCapDepth n i) (k % (192 / levelDepth n i))

/-- **Where position `s`'s windows lie**, the positions' arm entered at `p` with the helper's loop
`loop`: in the run of squeeze `s / (192 / d)`'s decoder. -/
noncomputable def levelWinsE (cert : FnId → V → ℕ) (n i : ℕ) (loop : FnId) (p s : ℕ) : ℕ :=
  sqEb LeanVM.Guest.Deployed.fs cert (lpLvP (levelDepth n i) (levelCapDepth n i)) loop
    (levelSqueezes n i)
    (lpKidsAt LeanVM.Guest.Deployed.fs (leanPcsPositionsArms.getD (levelPair n i) 0)
      (levelSqueezes n i) p) s

/-- The pointer the arm leaves for position `s` is to its windows. -/
theorem levelWinPtrs_get {n i : ℕ} {loop : FnId} {p s : ℕ}
    (hs : s < levelSqueezes n i * (192 / levelDepth n i)) :
    (levelWinPtrs cert n i loop p)[s]? = some (ptr (levelWinsE cert n i loop p s)) := by
  unfold levelWinPtrs
  rw [List.getElem?_map, List.getElem?_range hs]
  exact congrArg some (ofK_addr_mul_gen_pow _ _)

/-- The queries' windows' pointers are the first of the pointers the arm leaves. -/
theorem levelWinPtrs_queries {n i : ℕ} (loop : FnId) (p : ℕ)
    (hQ : levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i)) :
    SubAt (levelWinPtrs cert n i loop p) 0
      ((List.range (levelQueries n i)).map fun s ↦ ptr (levelWinsE cert n i loop p s)) :=
  fun j hj ↦ by
    have hj' : j < levelQueries n i := by simpa using hj
    rw [Nat.zero_add, levelWinPtrs_get (by omega)]
    simp

/-- **The query records' buffer's regions fit**, at level `i` of `2^n` words: the queries are among
the squeezes' positions; and where the positions' cells `pos` are every squeeze's and the marks and
the folds a query's each, the positions, the windows' pointers and the marks fit `qWins` words
each, and the buffer ends with the folds. -/
theorem levelBuf_fits {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i < levelCount n)
    {pos marks folds : List E} (hP : pos.length = levelSqueezes n i * (192 / levelDepth n i))
    (hM : marks.length = levelQueries n i) (hF : folds.length = levelQueries n i) (loop : FnId)
    (p : ℕ) :
    levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) ∧
      pos.length ≤ qWins ∧ (levelWinPtrs cert n i loop p).length ≤ qWins ∧
      marks.length ≤ qWins ∧
      (levelQueriesW pos (levelWinPtrs cert n i loop p) marks folds).length =
        qFold + levelQueries n i := by
  have hrow := levelTables h16 h32 hi
  have hper : 1 ≤ 192 / levelDepth n i := hrow.pairDepth_eq ▸ pairDepth_pos hrow.pair_lt
  have hSqe : levelSqueezes n i =
      Whir.sqCount (192 / levelDepth n i) (levelQueries n i) := rfl
  have hQ : levelQueries n i ≤ levelSqueezes n i * (192 / levelDepth n i) := by
    rw [hSqe]
    exact Whir.le_sqCount_mul hper _
  have hfit := levelPos_fit h16 h32 hi
  have lW : (levelWinPtrs cert n i loop p).length =
      levelSqueezes n i * (192 / levelDepth n i) := by simp [levelWinPtrs]
  refine ⟨hQ, by omega, by omega, by omega, ?_⟩
  rw [length_levelQueriesW (by omega) (by omega) (by omega), hF]

/-- **A position's windows are inside the run of its squeeze's decoder**, among the runs the
positions' arm hands back, at any level: the squeezes `w` from the sponge `S0`. -/
theorem levelWins_inRun {n i : ℕ} (loop : FnId) (p : ℕ) (S0 : KeccakState) (w : ℕ → E) {s : ℕ}
    (hs : s < levelSqueezes n i * (192 / levelDepth n i)) :
    InRun (lpRuns LeanVM.Guest.Deployed.fs cert (leanPcsPositionsArms.getD (levelPair n i) 0) loop
        (levelSqueezes n i) (levelDepth n i) (levelCapDepth n i) S0 w p)
      (levelWinsE cert n i loop p s, levelWinsW n i
        (qwPosOf (levelDepth n i) (w (s / (192 / levelDepth n i)))
          (s % (192 / levelDepth n i)))) := by
  have hsq : s < levelSqueezes n i * sqPer (lpLvP (levelDepth n i) (levelCapDepth n i)) := hs
  have hj : s / (192 / levelDepth n i) < levelSqueezes n i :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsq)
  refine ⟨_, _, (s % (192 / levelDepth n i)) * qwN (levelDepth n i) (levelCapDepth n i),
    sqGroupRuns_mem (fs := LeanVM.Guest.Deployed.fs) (cert := cert)
      (lv := lpLvP (levelDepth n i) (levelCapDepth n i)) (L := loop) (S0 := S0) (w := w) hj, rfl,
    fun t ht ↦ ?_⟩
  have ht' : t < qwN (levelDepth n i) (levelCapDepth n i) := by simpa [levelWinsW] using ht
  obtain ⟨-, hlt⟩ := sqEb_split (lv := lpLvP (levelDepth n i) (levelCapDepth n i)) hsq ht'
  show (qwRunList (levelDepth n i) (levelCapDepth n i) (w (s / (192 / levelDepth n i))))[
      s % (192 / levelDepth n i) * qwN (levelDepth n i) (levelCapDepth n i) + t]? = _
  have hlt' : s % (192 / levelDepth n i) * qwN (levelDepth n i) (levelCapDepth n i) + t <
      192 / levelDepth n i * qwN (levelDepth n i) (levelCapDepth n i) := hlt
  rw [List.getElem?_eq_getElem (by simpa [qwRunList] using hlt')]
  simp only [qwRunList, levelWinsW, List.getElem_map, List.getElem_range]
  rw [qwRunW_at _ ht']

end
end LeanVM.Guest.B1.LeanPcs
