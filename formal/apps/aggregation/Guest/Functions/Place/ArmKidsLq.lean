/-
  Guest.Functions.Place.ArmKidsLq

  `open_stacked`'s `level_queries` callees with their demands.
-/

module

public import Guest.Functions.Place.ArmKidsLp
import Guest.Functions.Place.LqProof

/-!
# The arm's `level_queries` calls

`kidOk_lq`: level `l`'s `level_queries`, complete with no demand, popping the level's honest entries.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

/-- A non-final level's `λ` and roots, the final level's roots and `hs` pointer, at the sponge's pointers `P`. -/
theorem osMidWA_lam (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) (lv : OsLv)
    (S : KeccakState) (cl : E) : (osMidWA c b own (Sp.withP P) l).lam lv S cl = (Sp.mid l).lam lv S cl := rfl

theorem osMidWA_r (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (l : ℕ) :
    (osMidWA c b own Sp l).r0 = (osRootA own l).1 ∧ (osMidWA c b own Sp l).r1 = (osRootA own l).2 := ⟨rfl, rfl⟩

theorem osFinWA_r (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) :
    (osFinWA c b own Sp).r0 = (osRootA own c.yrLevel).1 ∧ (osFinWA c b own Sp).r1 = (osRootA own c.yrLevel).2 ∧
      (osFinWA c b own Sp).pH = osPtrA c b (11 + c.yrLevel) := ⟨rfl, rfl, rfl⟩

/-- A layout among another's lies in its region. -/
theorem regionL_sub {L L' : Layout} (h : ∀ q ∈ L, q ∈ L') {i : ℕ} (hi : RegionL L i) : RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  exact ⟨q, h q hq, h1, h2⟩

/-- **Level `l`'s `level_queries`, complete with no demand, popping its honest entries.** -/
theorem kidOk_lq (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).levels.length) :
    KidOk fs cert κ Bk H name Lin fp (.lq l) := by
  intro ps
  have hyr := arm_yr m A.hm ri
  have hF := armLv_ok A.hm A.hri l hl
  have hst := osLq_static H hl hF.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hlqE, -, hpo, hqS, hper, -, -, hpdcd, hfo, -, -⟩ := hF
  obtain ⟨-, hSp, hSpR⟩ := A.hTabs
  have hlen : H.own.length = (osSizesL (osCfgR m ri)).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := osCfgR m ri) (by omega)
  have h3 : 3 < (osSizesL (osCfgR m ri)).length := by omega
  have h10 : osIxQposA < (osSizesL (osCfgR m ri)).length := by simp only [osIxQposA]; omega
  have hlen3 : (osOwnA H.own 3).length = 2 * (osCfgR m ri).nFolds := by
    rw [osOwnA, forall₂_getD_len H.own_len h3]; rfl
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal (osCfgR m ri) + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hposIn : ∀ k < (osLvA (osCfgR m ri) l).queries,
      (osLvA (osCfgR m ri) l).posOff + k < osPosTotal (osCfgR m ri) :=
    fun k hk ↦ posOff_add_lt hl hpo (lt_of_lt_of_le hk hqS)
  have hMF : qMark ≤ qFold := by decide
  have hqw := armPos_ok m A.hm ri A.hri
  have hlt : osLpIx (osCfgR m ri) l < (OsKidK.lq l).ix (osCfgR m ri) := by
    simp only [osLpIx, OsKidK.ix]; split <;> omega
  -- the words: the caller's, the frame runs, the earlier calls' runs and demands
  set b0 := fp + fs name with hb0
  set D := osLvDA (osCfgR m ri) H.Sp l with hD
  set pq := ps.getD (osLpIx (osCfgR m ri) l) 0 with hpq
  set Lk := osLkA (osCfgR m ri) b0 H.own Lin ++ osFrL cert (osCfgR m ri) name H.Sp fp ++
    osPrevL fs cert H b0 ps ((OsKidK.lq l).ix (osCfgR m ri)) with hLk
  set eq := baseA (osCfgR m ri) b0 osIxQposA + (osLvA (osCfgR m ri) l).posOff with heq
  set eb : ℕ → ℕ := sqEb fs cert (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)
    (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes
    (lpKidsAt fs (osPositionsName (osLvA (osCfgR m ri) l)) (osLvA (osCfgR m ri) l).squeezes pq) with heb
  set ehs : ℕ := if l = (osCfgR m ri).yrLevel then baseA (osCfgR m ri) b0 (osIxLaneA (osCfgR m ri))
    else baseA (osCfgR m ri) b0 osIxHsA + l * hsStride with hehs
  set lam' : E := if l = (osCfgR m ri).yrLevel then 0 else D.lam with hlam
  have hLkA : ∀ rd, MemL rd Lk → MemL rd (osLkA (osCfgR m ri) b0 H.own Lin) := fun rd h ↦
    (Main.memL_append.mp (Main.memL_append.mp h).1).1
  have hRk : ∀ {i}, RegionL (osLkA (osCfgR m ri) b0 H.own Lin) i → RegionL Lk i := fun h ↦
    regionL_append_left (regionL_append_left h)
  -- `level_positions`' runs and demand, among the earlier calls'
  have hlpK : OsKidK.lp l ∈ osKidKs (osCfgR m ri) := by
    simp only [osKidKs, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hl, by split <;> simp⟩))))
  have hg := (osKidKs_getD_ix hlpK).2
  rw [show (OsKidK.lp l).ix (osCfgR m ri) = osLpIx (osCfgR m ri) l from rfl] at hg
  have hprev : ∀ q, q ∈ runsS fs cert (osCfgR m ri) (osLvDA (osCfgR m ri) H.Sp) l pq ∨
      q ∈ winW fs cert (osCfgR m ri) b0 l pq → q ∈ Lk := fun q hq ↦ by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨osLpIx (osCfgR m ri) l, List.mem_range.mpr hlt, ?_⟩)
    rw [hg]
    rcases hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ hq
  have hRuns : ∀ q ∈ runsS fs cert (osCfgR m ri) (osLvDA (osCfgR m ri) H.Sp) l pq, q ∈ Lk :=
    fun q hq ↦ hprev q (Or.inl hq)
  have hWin : ∀ q ∈ winW fs cert (osCfgR m ri) b0 l pq, q ∈ Lk := fun q hq ↦ hprev q (Or.inr hq)
  -- the queries' cells but the windows' pointers: among the callees' words, and loaded
  have hqR : ∀ o k, o + ((osLvA (osCfgR m ri) l).posOff + k) < osPosTotal (osCfgR m ri) + qFold →
      (o + ((osLvA (osCfgR m ri) l).posOff + k) < qWins ∨ qMark ≤ o + ((osLvA (osCfgR m ri) l).posOff + k)) →
      RegionL Lk (eq + (o + k)) := fun o k ht hk ↦ by
    have := regionL_lkA_q (c := osCfgR m ri) (b := b0) (Lin := Lin) (by rw [← osOwnA, hlenQ]; exact ht) hk
    rw [show baseA (osCfgR m ri) b0 osIxQposA + (o + ((osLvA (osCfgR m ri) l).posOff + k)) = eq + (o + k) by
      rw [heq]; omega] at this
    exact hRk this
  have hqL : ∀ rd, MemL rd Lk → ∀ o k, o + ((osLvA (osCfgR m ri) l).posOff + k) < osPosTotal (osCfgR m ri) + qFold →
      (o + ((osLvA (osCfgR m ri) l).posOff + k) < qWins ∨ qMark ≤ o + ((osLvA (osCfgR m ri) l).posOff + k)) →
      LoadHolds rd (ofK (addressOfIndex eq)) (o + k)
        ((osOwnA H.own osIxQposA).getD (o + (osLvA (osCfgR m ri) l).posOff + k) 0) := fun rd hm o k ht hk ↦ by
    have e : (osLvA (osCfgR m ri) l).posOff + (o + k) = o + (osLvA (osCfgR m ri) l).posOff + k := by omega
    have := osMemA_load_mul_q (o := (osLvA (osCfgR m ri) l).posOff) (t := o + k) (osMemA_of_lk hlen (hLkA rd hm))
      h10 (by rw [hlenQ]; omega) (by omega)
    rwa [osPtrA_mul, e] at this
  have hhs : osHsPtrA (osCfgR m ri) b0 l = ofK (addressOfIndex ehs) := by
    unfold osHsPtrA
    split
    · next h => simp only [hehs, h, ↓reduceIte]; rfl
    · next h => simp only [hehs, h, ↓reduceIte, osPtrA_mul]
  -- the call's arguments and returns
  have hargs : (osKidD fs cert H name Lin fp (.lq l)).args ps =
      [lam', ofK (addressOfIndex (baseA (osCfgR m ri) b0 3 + 2 * (osLvA (osCfgR m ri) l).foldsOff)),
        ofK (addressOfIndex ehs), ofK (addressOfIndex eq), gen ^ H.z, ofK (addressOfIndex etabs)] := by
    rw [osKidD_args, ← A.hTabs.1]
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin, OsKidK.sig, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, osPtrA_mul, (osFinWA_r _ _ _ _).2.2, hlam, hehs, heq, osIxLaneA]
      rfl
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, commitCV, OsKidK.sig, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, osPtrA_mul, osLvStA_withP, osMidWA_lam, hlam, hehs, heq, hD, osLvDA]
      rfl
  have hrets : ∀ p, (osKVAt fs cert H name fp (fixK ((OsKidK.lq l).ix (osCfgR m ri)) ps p) (.lq l)).drop 7 =
      [(osRootA H.own l).1, (osRootA H.own l).2, lam' ^ (osLvA (osCfgR m ri) l).queries] := by
    intro p
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin, List.getD_cons_succ, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, (osFinWA_r _ _ _ _).1,
        (osFinWA_r _ _ _ _).2.1, hlam]
      rw [← hy]
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, commitCV, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
        (osMidWA_r _ _ _ _ _).1, (osMidWA_r _ _ _ _ _).2, osLvStA_withP, osMidWA_lam, hlam, hD, osLvDA]
  -- `level_queries`' premises
  have hz : (oqSA (osCfgR m ri) l).base = 1 → H.z < l0Zeros ∧ gen ^ H.z = gen ^ H.z ∧
      ∀ j < H.nd l, (H.rows l j).take H.z = List.replicate H.z 0 := by
    intro hb
    have hbase : (oqSA (osCfgR m ri) l).base = lvBase l := (lqTable_facts _ hlqE).2.1
    obtain rfl : l = 0 := by
      by_contra h0
      simp [hbase, lvBase, h0] at hb
    exact ⟨H.z_lt, rfl, H.rows0⟩
  have h2fo : ∀ j < 2 * (oqSA (osCfgR m ri) l).folds,
      2 * (osLvA (osCfgR m ri) l).foldsOff + j < (osOwnA H.own 3).length := fun j hj ↦ by rw [hlen3]; omega
  have hreg : LqReg (RegionL Lk) (oqSA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).capDepth
      (osLvA (osCfgR m ri) l).queries
      (if l = (osCfgR m ri).yrLevel then (osCfgR m ri).yrLen + (osLvA (osCfgR m ri) l).folds else 0)
      (if l = (osCfgR m ri).yrLevel then 1 else 0) (baseA (osCfgR m ri) b0 3 + 2 * (osLvA (osCfgR m ri) l).foldsOff)
      ehs eq etabs eb := by
    refine ⟨fun j hj ↦ ?_, fun hf j hj ↦ ?_, fun e he ↦ hRk (regionL_lkA_lin (hSpR e he)), fun k hk ↦
      ⟨?_, regionL_sub hWin (regionL_winW (lt_of_lt_of_le hk hqS)),
        hqR qMark k (by have := hposIn k hk; omega) (Or.inr (by omega)),
        hqR qFold k (by have := hposIn k hk; omega) (Or.inr (by omega)), fun i hi ↦ ?_⟩⟩
    · rw [Nat.add_assoc]
      exact hRk (regionL_lkA_buf hlen h3 (by decide) (h2fo j hj))
    · have hfin : l = (osCfgR m ri).yrLevel := by
        by_contra h
        exact absurd hf (by simp [h])
      have hix : osIxLaneA (osCfgR m ri) < (osSizesL (osCfgR m ri)).length := by unfold osIxLaneA; omega
      have hlane : (osOwnA H.own (osIxLaneA (osCfgR m ri))).length =
          (osCfgR m ri).yrLen + (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).folds := by
        rw [osOwnA, forall₂_getD_len H.own_len hix, osIxLaneA,
          show 11 + (osCfgR m ri).yrLevel = 11 + (osCfgR m ri).yrLevel + 0 by rfl, osSizesL_hi (by omega) 0]
        rfl
      rw [ite_eq_left hfin] at hj
      rw [hehs, ite_eq_left hfin]
      refine hRk (regionL_lkA_buf hlen hix (by simp only [osIxLaneA, osIxQposA]; omega) ?_)
      rw [← osOwnA, hlane, ← hfin]
      exact hj
    · have := hqR 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
      rwa [Nat.zero_add] at this
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) :=
        lt_of_lt_of_le hk hqS
      rw [hpdcd] at hi
      exact regionL_sub hRuns (sqGroup_region (lv := lpLvP (osLvA (osCfgR m ri) l).depth
        (osLvA (osCfgR m ri) l).capDepth) hk' hi)
  have hmem : ∀ rd, LowDef κ rd → MemL rd Lk →
      LqMem rd (oqSA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).capDepth (osLvA (osCfgR m ri) l).queries
        (if l = (osCfgR m ri).yrLevel then 1 else 0) (baseA (osCfgR m ri) b0 3 + 2 * (osLvA (osCfgR m ri) l).foldsOff)
        ehs eq etabs (H.rounds l) (H.hsv l) eb (H.qs l)
        (fun k ↦ (osOwnA H.own osIxQposA).getD (qMark + (osLvA (osCfgR m ri) l).posOff + k) 0)
        (fun k ↦ (osOwnA H.own osIxQposA).getD (qFold + (osLvA (osCfgR m ri) l).posOff + k) 0) := by
    intro rd hlow hm
    have hmk := hLkA rd hm
    have hmw : MemL rd (winW fs cert (osCfgR m ri) b0 l pq) := fun q hq ↦ hm q (hWin q hq)
    have hms : MemL rd (runsS fs cert (osCfgR m ri) (osLvDA (osCfgR m ri) H.Sp) l pq) :=
      fun q hq ↦ hm q (hRuns q hq)
    obtain ⟨q1, q2⟩ := H.qMem b0 rd (osMemA_of_lk hlen hmk) l hl
    rw [osPtrA_mul] at q1
    refine ⟨q1, fun hf ↦ ?_, A.hTabs.1 ▸ hSp rd hlow (memL_lin_of_lkA hmk), fun k hk ↦ ⟨?_, ?_, fun i hi ↦ ?_,
      hqL rd hm qMark k (by have := hposIn k hk; omega) (Or.inr (by omega)),
      hqL rd hm qFold k (by have := hposIn k hk; omega) (Or.inr (by omega))⟩⟩
    · have hfin : l = (osCfgR m ri).yrLevel := by
        by_contra h
        exact absurd hf (by simp [h])
      rw [← hhs]
      exact q2 hfin
    · have := hqL rd hm 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
      rw [Nat.zero_add, Nat.zero_add, osPos_word H hl hqS hper hk] at this
      exact this
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) :=
        lt_of_lt_of_le hk hqS
      have hkl : k < (winPtrsA fs cert (osCfgR m ri) l pq).length := by rw [winPtrsA_length]; exact hk'
      have := winW_load hmw hkl
      simp only [winPtrsA, sqWinPtrs, List.getElem_map, List.getElem_range] at this
      have e : qwPtrAt cert (sqDecName (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth))
          (sqDecPos fs (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)
            (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes
            (lpKidsAt fs (osPositionsName (osLvA (osCfgR m ri) l)) (osLvA (osCfgR m ri) l).squeezes pq)
            (k / sqPer (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)))
          (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth).depth
          (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth).capDepth
          (k % sqPer (lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)) =
          ofK (addressOfIndex (eb k)) := by
        rw [qwPtrAt, ofK_addr_mul_gen_pow]; rfl
      rw [e] at this
      exact this
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) :=
        lt_of_lt_of_le hk hqS
      rw [hpdcd] at hi ⊢
      have := sqGroup_wins (fs := fs) (cert := cert)
        (lv := lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)
        (L := lpLoopA (osCfgR m ri) l) hms hk' hi
      rw [H.qs_eq l hl k hk]
      exact this
  have hE := A.hlq _ hlqE (lq_name_mem A.hm A.hri hl)
  simp only at hE
  have hOP := hE Lk lam' (baseA (osCfgR m ri) b0 3 + 2 * (osLvA (osCfgR m ri) l).foldsOff) ehs eq etabs
    (H.rounds l) (H.hsv l) eb (H.qs l) _ _ (H.nd l) (H.slot l) (osTieA H l) (H.ops l) (H.rows l) (H.sibs l)
    (fun r ↦ (H.reps l r).1) (fun r ↦ (H.reps l r).2) (H.capW l) (H.flW l) (osRootA H.own l).1
    (osRootA H.own l).2 H.z (gen ^ H.z) (H.rounds_len l hl) hz hst (H.caps l hl) hreg hmem
  -- complete with no demand, its tree popping the level's entries
  have hDem := CompleteAtDem.monoV (completeAtDem_of_dtbr fun _ ↦ (CompleteAtOP.toDTBR hOP).withTotal)
    (le_max_right (fs ((OsKidK.lq l).f (osCfgR m ri))) (Bk ((OsKidK.lq l).f (osCfgR m ri))))
    (T' := OsKidK.T fs Bk H (.lq l)) fun rd t _ hn _ _ h Bk' hBk ↦ by
      cases hBk
      exact ⟨⟨fun _ ↦ h.1, armXT_of_not (by rw [hn]; exact armExactS_lq hlqE)⟩, h.2⟩
  simp only [osKidD_Lin]
  rw [hargs]
  refine CompleteAtDem.out hDem fun p rets Lout Ldem h ↦ ?_
  rw [osKidD_Out]
  exact ⟨h.1.trans (hrets p).symm, h.2.1, h.2.2⟩

end
end LeanVM.Guest.Functions.Arm
