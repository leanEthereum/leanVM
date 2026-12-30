/-
  LeanVM.Guest.B1.Place.ArmKidsLq

  `open_stacked`'s `level_queries` callees with their demands.
-/

module

public import LeanVM.Guest.B1.Place.ArmKidsLp
import LeanVM.Guest.B1.Place.LqProof

/-!
# The arm's `level_queries` calls

`kidOk_lq`: level `l`'s `level_queries`, complete with no demand, popping the level's honest entries.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

set_option maxRecDepth 8192 in
/-- A non-final level's `λ` and roots, the final level's roots and `hs` pointer, at the sponge's pointers `P`. -/
theorem osMidWA_lam (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) (lv : OsLv)
    (S : KeccakState) (cl : E) : (osMidWA own (Sp.withP P) l).lam lv S cl = (Sp.mid l).lam lv S cl := rfl

/-- `λ` does not read the claim. -/
theorem midLam_cl (W : MidW) (lv : OsLv) (S : KeccakState) (cl : E) : W.lam lv S cl = W.lam lv S 0 := by
  simp only [MidW.lam, MidW.SL, MidW.S3, midS2_cl W lv S cl]

theorem osMidWA_r (own : List (List E)) (Sp : OsSpD) (l : ℕ) :
    (osMidWA own Sp l).r0 = (osRootA own l).1 ∧ (osMidWA own Sp l).r1 = (osRootA own l).2 := ⟨rfl, rfl⟩

theorem osFinWA_r (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) :
    (osFinWA c b own Sp).r0 = (osRootA own c.yrLevel).1 ∧ (osFinWA c b own Sp).r1 = (osRootA own c.yrLevel).2 ∧
      (osFinWA c b own Sp).pH = osPtrA c b osIxLaneA := ⟨rfl, rfl, rfl⟩

/-- **The final level's normalized polynomial fills its buffer.** -/
theorem arm_finLog : ∀ m < 13, ∀ ri < 4,
    2 ^ (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).logCols = (osCfgR m ri).yrLen := by
  decide +kernel

/-- A layout among another's lies in its region. -/
theorem regionL_sub {L L' : Layout} (h : ∀ q ∈ L, q ∈ L') {i : ℕ} (hi : RegionL L i) : RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  exact ⟨q, h q hq, h1, h2⟩

set_option maxRecDepth 8192 in
/-- **Level `l`'s `level_queries`, complete with no demand, popping its honest entries.** -/
theorem kidOk_lq (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).levels.length) :
    KidOk fs cert κ Bk H name Lin fp (.lq l) := by
  intro ps
  have hyr := arm_yr m A.hm ri
  have hF := armLv_ok A.hm A.hri l hl
  have hst := osLq_static H hl hF.2.2.2.2.2.2.2.2.1
  obtain ⟨-, hlqE, -, hpo, hqS, hper, -, -, hpdcd, hfo, -⟩ := hF
  replace hpdcd : (oqSA (osCfgR m ri) l).pd + (osLvA (osCfgR m ri) l).capDepth = (osLvA (osCfgR m ri) l).depth :=
    hpdcd
  obtain ⟨-, hSp, hSpR⟩ := A.hTabs
  have hlen : H.own.length = (osSizesL (osCfgR m ri)).length := H.own_len.length_eq
  have hSL := osSizesL_length (osCfgR m ri)
  have h2 : osIxFchA < (osSizesL (osCfgR m ri)).length := by simp only [osIxFchA]; omega
  have h10 : osIxQposA < (osSizesL (osCfgR m ri)).length := by simp only [osIxQposA]; omega
  have hlen2 : (H.own.getD osIxFchA []).length = (osCfgR m ri).nFolds := by
    rw [forall₂_getD_len H.own_len h2]; rfl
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
  set ea := baseA (osCfgR m ri) b0 osIxFchA + (osLvA (osCfgR m ri) l).foldsOff with hea
  set ehs : ℕ := baseA (osCfgR m ri) b0 osIxLaneA with hehs
  set lam' : E := if l = (osCfgR m ri).yrLevel then 0 else D.lam with hlam
  have hLkA : ∀ rd, MemL rd Lk → MemL rd (osLkA (osCfgR m ri) b0 H.own Lin) := fun rd h ↦
    (Main.memL_append.mp (Main.memL_append.mp h).1).1
  have hRk : ∀ {i}, RegionL (osLkA (osCfgR m ri) b0 H.own Lin) i → RegionL Lk i := fun h ↦
    regionL_append_left (regionL_append_left h)
  -- `level_positions`' runs and demand, among the earlier calls'
  have hlpK : OsKidK.lp l ∈ osKidKs (osCfgR m ri) := mem_osKidKs_lv hl (by unfold osLvKs; split_ifs <;> simp)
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
  have hhs : l = (osCfgR m ri).yrLevel → osHsPtrA (osCfgR m ri) b0 l = ofK (addressOfIndex ehs) := fun hy ↦ by
    simp only [osHsPtrA, hy, ↓reduceIte, hehs, osPtrA_eq]
  -- the call's arguments and returns
  have hpM : ∀ P : OsPtrs, l ≠ (osCfgR m ri).yrLevel →
      (osMidWA H.own (H.Sp.withP P) l).pairs.length = (osLvA (osCfgR m ri) l).folds := fun P hy ↦ by
    have := H.pairs_len l hl
    rwa [osPairsA, ite_eq_right hy] at this
  have hpF : ∀ P : OsPtrs, l = (osCfgR m ri).yrLevel →
      (osFinWA (osCfgR m ri) b0 H.own (H.Sp.withP P)).pairs.length = (osLvA (osCfgR m ri) l).folds :=
    fun P hy ↦ by
      have := H.pairs_len l hl
      rwa [osPairsA, ite_eq_left hy] at this
  have hargs : (osKidD fs cert H name Lin fp (.lq l)).args ps =
      [lam', ofK (addressOfIndex ea), if (if l = (osCfgR m ri).yrLevel then 1 else 0) = 1 then
        ofK (addressOfIndex ehs) else 0, ofK (addressOfIndex eq), gen ^ H.z, ofK (addressOfIndex etabs)] := by
    rw [osKidD_args, ← A.hTabs.1]
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin]
      rw [tailCV_append_getD (hpF _ hy)]
      simp only [OsKidK.sig, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, osPtrA_mul,
        (osFinWA_r _ _ _ _).2.2, hlam, hehs, heq, hea, ← osPtrA_eq, ite_eq_left hy, ↓reduceIte]
      rfl
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, List.append_assoc]
      rw [tailCV_append_getD (hpM _ hy)]
      simp only [commitCV, OsKidK.sig, List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons,
        List.drop_zero, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append, osPtrA_mul,
        osLvStA_withP, osMidWA_lam, hlam, heq, hea, hD, osLvDA, ite_eq_right hy, zero_ne_one, reduceIte, hb0,
        midLam_cl _ _ _ (H.lcl l)]
  have hrets : ∀ p, (osKVAt fs cert H name fp (fixK ((OsKidK.lq l).ix (osCfgR m ri)) ps p) (.lq l)).drop 7 =
      [(osRootA H.own l).1, (osRootA H.own l).2, lam' ^ (osLvA (osCfgR m ri) l).queries] := by
    intro p
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin]
      rw [tailCV_append_getD (hpF _ hy)]
      simp only [List.getD_cons_succ, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, (osFinWA_r _ _ _ _).1,
        (osFinWA_r _ _ _ _).2.1, hlam, ite_eq_left hy]
      rw [← hy]
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, List.append_assoc]
      rw [tailCV_append_getD (hpM _ hy)]
      simp only [commitCV, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append,
        (osMidWA_r _ _ _).1, (osMidWA_r _ _ _).2, osLvStA_withP, osMidWA_lam, hlam, hD, osLvDA, ite_eq_right hy,
        midLam_cl _ _ _ (H.lcl l)]
  -- `level_queries`' premises
  have hz : (oqSA (osCfgR m ri) l).base = 1 → H.z < zeroLanesCap ∧ gen ^ H.z = gen ^ H.z ∧
      ∀ j < (osLvA (osCfgR m ri) l).queries, (H.rows l j).length = 2 ^ (oqSA (osCfgR m ri) l).folds - H.z := by
    intro hb
    have hbase : (oqSA (osCfgR m ri) l).base = lvBase l := (lqTable_facts _ hlqE).2.1
    obtain rfl : l = 0 := by
      by_contra h0
      simp [hbase, lvBase, h0] at hb
    exact ⟨H.z_lt, rfl, H.rows0⟩
  have hreg : LqReg (RegionL Lk) (oqSA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).capDepth
      (osLvA (osCfgR m ri) l).queries
      (if l = (osCfgR m ri).yrLevel then (osLvA (osCfgR m ri) l).logCols else 0)
      (if l = (osCfgR m ri).yrLevel then 1 else 0) ea ehs eq etabs eb := by
    refine ⟨fun j hj ↦ ?_, fun hf j hj ↦ ?_, fun e he ↦ hRk (regionL_lkA_lin (hSpR e he)), fun k hk ↦
      ⟨?_, regionL_sub hWin (regionL_winW (lt_of_lt_of_le hk hqS)),
        hqR qMark k (by have := hposIn k hk; omega) (Or.inr (by omega)),
        hqR qFold k (by have := hposIn k hk; omega) (Or.inr (by omega)), fun i hi ↦ ?_⟩⟩
    · rw [hea, Nat.add_assoc]
      exact hRk (regionL_lkA_buf hlen h2 (by decide) (by rw [hlen2]; have := hfo; simp only [oqSA] at hj; omega))
    · have hfin : l = (osCfgR m ri).yrLevel := by
        by_contra h
        exact absurd hf (by simp [h])
      have hix : osIxLaneA < (osSizesL (osCfgR m ri)).length := by simp only [osIxLaneA]; omega
      have hlane : (H.own.getD osIxLaneA []).length = (osCfgR m ri).yrLen := by
        rw [forall₂_getD_len H.own_len hix, show osIxLaneA = 9 + 0 from rfl, osSizesL_hi]
        rfl
      rw [ite_eq_left hfin, hfin, arm_finLog m A.hm ri A.hri] at hj
      exact hRk (regionL_lkA_buf hlen hix (by decide) (by rw [hlane]; exact hj))
    · have := hqR 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
      rwa [Nat.zero_add] at this
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (192 / (osLvA (osCfgR m ri) l).depth) :=
        lt_of_lt_of_le hk hqS
      rw [hpdcd] at hi
      exact regionL_sub hRuns (sqGroup_region (lv := lpLvP (osLvA (osCfgR m ri) l).depth
        (osLvA (osCfgR m ri) l).capDepth) hk' hi)
  have hmem : ∀ rd, LowDef κ rd → MemL rd Lk →
      LqMem rd (oqSA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).capDepth (osLvA (osCfgR m ri) l).queries
        (if l = (osCfgR m ri).yrLevel then 1 else 0) ea ehs eq etabs (H.alphas l) (H.hsv l) eb (H.qs l)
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
      rw [← hhs hfin]
      exact q2 hfin
    · have := hqL rd hm 0 k (by have := hposIn k hk; omega) (Or.inl (by have := hposIn k hk; omega))
      rw [Nat.zero_add, Nat.zero_add, osPos_word H hl hqS hper hk] at this
      exact this
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (192 / (osLvA (osCfgR m ri) l).depth) :=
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
    · have hk' : k < (osLvA (osCfgR m ri) l).squeezes * (192 / (osLvA (osCfgR m ri) l).depth) :=
        lt_of_lt_of_le hk hqS
      rw [hpdcd] at hi ⊢
      have := sqGroup_wins (fs := fs) (cert := cert)
        (lv := lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth)
        (L := lpLoopA (osCfgR m ri) l) hms hk' hi
      rw [H.qs_eq l hl k hk]
      exact this
  have hE := A.hlq _ hlqE (lq_name_mem A.hm A.hri hl)
  simp only at hE
  have hOP := hE Lk lam' ea ehs eq etabs
    (H.alphas l) (H.hsv l) eb (H.qs l) _ _ (H.slot l) (osTieA H l) (H.ops l) (H.rows l) (H.sibs l)
    (H.capW l) (H.flW l) (osRootA H.own l).1
    (osRootA H.own l).2 H.z (gen ^ H.z) (H.alphas_len l hl) hz hst (H.caps l hl) hreg hmem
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
end LeanVM.Guest.B1.Arm
