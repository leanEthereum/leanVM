/-
  Guest.Functions.Place.ArmKidsLp

  `open_stacked`'s `level_positions` callees with their demands.
-/

module

public import Guest.Functions.Place.ArmKids

/-!
# The arm's `level_positions` calls

`kidOk_lp`: level `l`'s `level_positions`, complete with its decoders' and loop's runs and its demand, the
windows' pointers in the queries' cells.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters Common.Transcript
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

/-! ## The levels' calls, named -/

/-- Level `l`'s calls are the body's. -/
theorem lvK_calls_body {m ri l : ℕ} (hl : l < (osCfgR m ri).levels.length) (σ : Val) :
    ∀ c' ∈ (lvK σ (osCfgR m ri) l (osLvA (osCfgR m ri) l) (osLvSt (osCfgR m ri) l)).calls,
      c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ) := by
  intro c' hc'
  have hi : l < (osLvKOf σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2).length := by
    rwa [osLvKOf_length]
  have e := osLvKOf_get σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 l hl
  rw [Nat.zero_add, levels_getElem_eq hl] at e
  rw [osBodyA_calls]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
  rw [e]
  exact hc'

/-- Level `l`'s `level_positions` is a callee of the arm. -/
theorem lp_name_mem {m ri l : ℕ} (hm : m < 11) (hri : ri < 4) (hl : l < (osCfgR m ri).levels.length) :
    osPositionsName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) := by
  have h := osKids_names (dispOk_rate hm hri) _
    (lvK_calls_body hl (σRate ri) _ (List.mem_append_right _ List.mem_cons_self))
  have e : (lvK (σRate ri) (osCfgR m ri) l (osLvA (osCfgR m ri) l) (osLvSt (osCfgR m ri) l)).sq.f =
      osPositionsName (osLvA (osCfgR m ri) l) := selName_rate hri rfl l osPositionsName
  rwa [e] at h

/-- Level `l`'s `level_queries` is a callee of the arm. -/
theorem lq_name_mem {m ri l : ℕ} (hm : m < 11) (hri : ri < 4) (hl : l < (osCfgR m ri).levels.length) :
    osQueriesName (osCfgR m ri) l (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) := by
  have h := osKids_names (dispOk_rate hm hri) _
    (lvK_calls_body hl (σRate ri) _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _)))))
  have e : (Main.mkCall (σRate ri) (none, selName (σRate ri) (osCfgR m ri) l (osQueriesName (osCfgR m ri) l),
      (osQCallOf (osCfgR m ri) l (osLvA (osCfgR m ri) l)
        (osPreQ (osCfgR m ri) l (osLvA (osCfgR m ri) l) (osLvSt (osCfgR m ri) l))).1,
      (osQCallOf (osCfgR m ri) l (osLvA (osCfgR m ri) l)
        (osPreQ (osCfgR m ri) l (osLvA (osCfgR m ri) l) (osLvSt (osCfgR m ri) l))).2)).f =
      osQueriesName (osCfgR m ri) l (osLvA (osCfgR m ri) l) := selName_rate hri rfl l _
  rwa [e] at h

/-! ## Completeness with demands, extra words -/

/-- **`CompleteAtDem` without extra words `X`** that every memory holding the words holds, in their region. -/
theorem CompleteAtDem.dropX {κ : ℕ} {f : FnId} {L : ℕ → Layout} {X : Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f (fun p ↦ L p ++ X) args Out T B)
    (hX : ∀ p rd, LowDef κ rd → MemL rd (L p) → MemL rd X ∧ ∀ i, RegionL X i → RegionL (L p) i) :
    CompleteAtDem fs cert κ f L args Out T B := by
  intro p
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h p
  refine ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, fun rd hl hm ↦ ?_⟩
  obtain ⟨hm1, hm2⟩ := Main.memL_append.mp hm
  obtain ⟨hm3, hm4⟩ := Main.memL_append.mp hm1
  obtain ⟨hXm, hXr⟩ := hX p rd hl hm4
  have e : (fun i ↦ RegionL (L p ++ X) i ∨ RegionL Ldem i) = fun i ↦ RegionL (L p) i ∨ RegionL Ldem i := by
    funext i
    simp only [regionL_append_eq]
    exact propext ⟨fun h ↦ h.imp_left fun h ↦ h.elim id (hXr i), fun h ↦ h.imp_left Or.inl⟩
  have := hr rd hl (Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hm3, Main.memL_append.mpr ⟨hm4, hXm⟩⟩, hm2⟩)
  rwa [e] at this

/-- **The window table's cells, in the caller's words** or, where no memory holds those, in extra words. -/
theorem tabs_region (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) :
    ∃ X : Layout, (∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧ RegionL (Lin ++ X) i) ∧
      ∀ rd, LowDef κ rd → MemL rd Lin → MemL rd X ∧ ∀ i, RegionL X i → RegionL Lin i := by
  by_cases h0 : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lin
  · obtain ⟨rd0, hl0, hm0⟩ := h0
    refine ⟨[], fun t ht ↦ ?_, fun _ _ _ ↦ ⟨fun _ h ↦ by simp at h, fun i ⟨q, hq, _⟩ ↦ by simp at hq⟩⟩
    obtain ⟨i, hi, hR⟩ := os_addr_in_regionL
      (fun rd hl' hm ↦ ((A.hLin rd hl' hm).2.1 t (lt_of_lt_of_le ht (by norm_num [winTabBits]))).2) hl0 hm0
    exact ⟨i, hi, by rwa [List.append_nil]⟩
  · refine ⟨[(etabs, List.replicate 256 0)], fun t ht ↦ ⟨etabs + t, ?_,
      regionL_append_right ⟨_, List.mem_singleton_self _, Nat.le_add_right _ _,
        by rw [List.length_replicate]; omega⟩⟩,
      fun rd hl' hm ↦ absurd ⟨rd, hl', hm⟩ h0⟩
    rw [A.hTabs.1, Main.addr_ofK]

/-! ## The squeezes' samples -/

theorem sqStates_succ' (S0 : KeccakState) : ∀ t, sqStates S0 (t + 1) = sqStates (⟨S0, []⟩ : Fs).perm t
  | 0 => by rw [sqStates.eq_2, sqStates.eq_1, sqStates.eq_1]
  | t + 1 =>
    calc sqStates S0 (t + 1 + 1) = (⟨sqStates S0 (t + 1), []⟩ : Fs).perm := sqStates.eq_2 S0 (t + 1)
      _ = (⟨sqStates (⟨S0, []⟩ : Fs).perm t, []⟩ : Fs).perm := by rw [sqStates_succ' S0 t]
      _ = sqStates (⟨S0, []⟩ : Fs).perm (t + 1) := (sqStates.eq_2 _ t).symm

/-- The sponge after `t` squeezes from `S0` is the squeeze loop's state `t`. -/
theorem squeezeN_sqStates : ∀ (t : ℕ) (S0 : KeccakState), ((⟨S0, []⟩ : Fs).squeezeN t).2 = ⟨sqStates S0 t, []⟩
  | 0, _ => rfl
  | t + 1, S0 => by
    rw [sqStates_succ', ← squeezeN_sqStates t, Fs.squeezeN_succ]
    rfl

/-- **A level's sample `1 + t` is the challenge of the squeeze loop's state `t + 1`.** -/
theorem sqSample_succ (w0 : E) (S0 : KeccakState) (t : ℕ) :
    sqSample w0 S0 (1 + t) = challengeOf (sqStates S0 (t + 1)) := by
  have h : 1 + t ≠ 0 := by omega
  simp only [sqSample, h, ↓reduceIte, Nat.add_sub_cancel_left, squeezeN_sqStates]
  rfl

/-! ## `level_positions` -/

/-- A level's data at the sponge's pointers `P`: its words the honest data's, its pointers `P`'s. -/
theorem osMidWA_S2 (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) (lv : OsLv)
    (S : KeccakState) (cl : E) : (osMidWA c b own (Sp.withP P) l).S2 lv S cl = (Sp.mid l).S2 lv S cl := rfl

theorem osFinWA_S2 (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (lv : OsLv)
    (S : KeccakState) (cl : E) : (osFinWA c b own (Sp.withP P)).S2 lv S cl = Sp.fin.S2 lv S cl := rfl

theorem osMidWA_aP (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osMidWA c b own (Sp.withP P) l).aP = (P.mid l).2.2.2.1 := rfl

theorem osMidWA_tq (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osMidWA c b own (Sp.withP P) l).tq = (P.mid l).2.2.2.2 := rfl

theorem osFinWA_t (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).t = P.fin.2.1 := rfl

theorem osFinWA_tq (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).tq = P.fin.2.2 := rfl

/-- The run `level_positions` starts from: a non-final level's positions' frame run, the final level's
`opening_message`'s returned run, after the frame pointers `ps`. -/
def lpT0 (cert : FnId → V → ℕ) (c : OsCfg) (name : FnId) (fp : ℕ) (ps : List ℕ) (l : ℕ) : ℕ :=
  if l = c.yrLevel then (OsKidK.om l).runAt cert c (ps.getD (osLvIx c l) 0) else osFrI cert c name fp (2 * l + 1)

/-- **Level `l`'s `level_positions`, complete with its runs and its demand.** -/
theorem kidOk_lp (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).levels.length) :
    KidOk fs cert κ Bk H name Lin fp (.lp l) := by
  intro ps
  have hyr := arm_yr m A.hm ri
  obtain ⟨-, -, -, hpo, -, -, -, -, -⟩ := armLv_ok A.hm A.hri l hl
  have hlen : H.own.length = (osSizesL (osCfgR m ri)).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := osCfgR m ri) (by omega)
  have h10 : osIxQposA < (osSizesL (osCfgR m ri)).length := by simp only [osIxQposA]; omega
  have hlenQ : (osOwnA H.own osIxQposA).length = osPosTotal (osCfgR m ri) + qFold := by
    rw [osOwnA, forall₂_getD_len H.own_len h10]; rfl
  have hposIn : ∀ k < (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth),
      (osLvA (osCfgR m ri) l).posOff + k < osPosTotal (osCfgR m ri) := fun k hk ↦ posOff_add_lt hl hpo hk
  have hqw := armPos_ok m A.hm ri A.hri
  have hlt : osLvIx (osCfgR m ri) l < osLpIx (osCfgR m ri) l := by simp only [osLpIx]; split <;> omega
  obtain ⟨X, htabR, hX⟩ := tabs_region A
  -- the words, the run it starts from
  set b0 := fp + fs name with hb0
  set D := osLvDA (osCfgR m ri) H.Sp l with hD
  set Lk := osLkA (osCfgR m ri) b0 H.own Lin ++ osFrL cert (osCfgR m ri) name H.Sp fp ++
    osPrevL fs cert H b0 ps (osLpIx (osCfgR m ri) l) with hLk
  set eq := baseA (osCfgR m ri) b0 osIxQposA + (osLvA (osCfgR m ri) l).posOff with heq
  set e0 := lpT0 cert (osCfgR m ri) name fp ps l with he0
  have hLkA : ∀ rd, MemL rd Lk → MemL rd (osLkA (osCfgR m ri) b0 H.own Lin) := fun rd h ↦
    (Main.memL_append.mp (Main.memL_append.mp h).1).1
  have hRk : ∀ {i}, RegionL (osLkA (osCfgR m ri) b0 H.own Lin) i → RegionL Lk i := fun h ↦
    regionL_append_left (regionL_append_left h)
  have hrun : (e0, cellsList D.S) ∈ Lk := by
    by_cases hy : l = (osCfgR m ri).yrLevel
    · have hK : OsKidK.om l ∈ osKidKs (osCfgR m ri) := by
        simp only [osKidKs, List.mem_append, List.mem_flatMap, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, hl, by split <;> simp⟩))))
      have hg := (osKidKs_getD_ix hK).2
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨osLvIx (osCfgR m ri) l, List.mem_range.mpr hlt, ?_⟩)
      rw [show (OsKidK.om l).ix (osCfgR m ri) = osLvIx (osCfgR m ri) l from rfl] at hg
      rw [hg]
      refine List.mem_append_left _ ?_
      simp only [OsKidK.lout, List.mem_singleton, he0, lpT0, ite_eq_left hy, hD, osLvDA, osMsgOutA,
        osMsgInA, osMsgA]
      rfl
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨2 * l + 1,
        List.mem_range.mpr (by omega), ?_⟩))
      simp only [he0, lpT0, ite_eq_right hy, hD, osLvDA, osFrW, show 2 * l + 1 ≠ 2 * (osCfgR m ri).yrLevel by omega,
        show (2 * l + 1) % 2 ≠ 0 by omega, show (2 * l + 1) / 2 = l by omega, ↓reduceIte]
  -- the call's arguments and returns
  have hargs : (osKidD fs cert H name Lin fp (.lp l)).args ps =
      [sqSample D.w0 D.S 0, ofK (addressOfIndex e0), ofK (addressOfIndex eq), tabs,
        gen ^ (osLvA (osCfgR m ri) l).squeezes] := by
    rw [osKidD_args]
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin, OsKidK.sig, OsKidK.ix, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
        List.cons_append, List.nil_append, osPtrA_mul, osLvStA_withP, osFinWA_S2, osFinWA_t, osPtrsOf, osPkOf,
        he0, lpT0, heq, hD, osLvDA, sqSample, ↓reduceIte]
      rw [← hy, fixK_getD hlt]
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, commitCV, OsKidK.sig, OsKidK.ix,
        List.getD_cons_succ, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
        List.take_zero, List.cons_append, List.nil_append, osPtrA_mul, osLvStA_withP, osMidWA_S2, osMidWA_aP,
        osPtrsOf, he0, lpT0, heq, hD, osLvDA, sqSample, ↓reduceIte]
      rfl
  have hrets : ∀ p, (osKVAt fs cert H name fp (fixK (osLpIx (osCfgR m ri) l) ps p) (.lp l)).drop 6 =
      [lpLast fs cert (osPositionsName (osLvA (osCfgR m ri) l)) (lpLoopA (osCfgR m ri) l)
        (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth p
        (ofK (addressOfIndex e0))] := by
    intro p
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp only [osKVAt, osKV, osLvCV, ite_eq_left hy, cvFin, List.getD_cons_succ, List.getD_cons_zero,
        List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, osFinWA_tq, osPtrsOf,
        osPkOf, he0, lpT0]
      rw [← hy, fixK_getD_self, fixK_getD hlt]
    · simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, commitCV, List.getD_cons_succ,
        List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, osMidWA_tq,
        osPtrsOf, osPkOf, he0, lpT0, fixK_getD_self]
  -- `level_positions`' premises at its words and demand
  have hreg : ∀ p, ∀ k < (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth),
      RegionL ((Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) (eq + k) ∧
        RegionL ((Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) (eq + (qWins + k)) := by
    intro p k hk
    refine ⟨regionL_append_left (regionL_append_left (hRk ?_)), regionL_append_right (regionL_winW hk)⟩
    have := regionL_lkA_q (c := osCfgR m ri) (b := b0) (own := H.own) (Lin := Lin)
      (t := (osLvA (osCfgR m ri) l).posOff + k) (by rw [← osOwnA, hlenQ]; have := hposIn k hk; omega)
      (Or.inl (by have := hposIn k hk; omega))
    rwa [← Nat.add_assoc] at this
  have htab : ∀ p, ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧
      RegionL ((Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) i := by
    intro p t ht
    obtain ⟨i, hi, hR⟩ := htabR t ht
    refine ⟨i, hi, regionL_append_left ?_⟩
    rcases os_regionL_append hR with h | h
    · exact regionL_append_left (hRk (regionL_lkA_lin h))
    · exact regionL_append_right h
  have ht0 : ∀ p, ∀ o, 8 ≤ o → o < 13 → ∃ i, (ofK (addressOfIndex e0)).limb 0 * addressOfIndex o =
      addressOfIndex i ∧ RegionL ((Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) i := by
    intro p o _ ho
    refine ⟨e0 + o, Main.addr_ofK e0 o, regionL_append_left (regionL_append_left
      ⟨_, hrun, Nat.le_add_right _ _, ?_⟩)⟩
    show e0 + o < e0 + (cellsList D.S).length
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  have hmem : ∀ p rd, LowDef κ rd → MemL rd ((Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) →
      PtrAt rd (ofK (addressOfIndex e0)) D.S ∧
        LpMem cert (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
          (osLvA (osCfgR m ri) l).capDepth
          (lpDecPos fs (osPositionsName (osLvA (osCfgR m ri) l)) (lpLoopA (osCfgR m ri) l)
            (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth p)
          (sqSample D.w0 D.S) (ofK (addressOfIndex eq)) tabs rd := by
    intro p rd hlow hm
    obtain ⟨hm1, hW⟩ := Main.memL_append.mp hm
    have hLk' := (Main.memL_append.mp hm1).1
    have hk := hLkA rd hLk'
    refine ⟨(runHeld_of_memL hLk' hrun).ptrAt, (A.hLin rd hlow (memL_lin_of_lkA hk)).2.1,
      fun j hj i hi ↦ ⟨?_, ?_⟩⟩
    · have hk' : j * (128 / (osLvA (osCfgR m ri) l).depth) + i <
          (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) := by
        have : (j + 1) * (128 / (osLvA (osCfgR m ri) l).depth) ≤
            (osLvA (osCfgR m ri) l).squeezes * (128 / (osLvA (osCfgR m ri) l).depth) :=
          Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at this
        omega
      have := osMemA_load_mul_q (osMemA_of_lk hlen hk) h10 (o := (osLvA (osCfgR m ri) l).posOff)
        (t := j * (128 / (osLvA (osCfgR m ri) l).depth) + i) (by rw [hlenQ]; have := hposIn _ hk'; omega)
        (Or.inl (by have := hposIn _ hk'; omega))
      rw [osPtrA_mul, ← Nat.add_assoc, H.posW l hl j hj i hi] at this
      exact this
    · obtain ⟨hk, he⟩ := sqWinPtrs_get (fs := fs) (cert := cert)
        (lv := lpLvP (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth) (L := lpLoopA (osCfgR m ri) l)
        (b := lpKidsAt fs (osPositionsName (osLvA (osCfgR m ri) l)) (osLvA (osCfgR m ri) l).squeezes p) hj hi
      have := winW_load (p := p) hW hk
      simp only [winPtrsA] at this
      rw [he] at this
      exact this
  have hE := A.hlp l hl (lp_name_mem A.hm A.hri hl) (sqSample D.w0 D.S) (ofK (addressOfIndex e0)) D.S eq tabs
    (fun p ↦ (Lk ++ X) ++ winW fs cert (osCfgR m ri) b0 l p) (fun t _ ↦ sqSample_succ _ _ t) hreg htab ht0 hmem
  -- with its demand, the extra words dropped
  have hDem : CompleteAtDem fs cert κ (osPositionsName (osLvA (osCfgR m ri) l)) (fun _ ↦ Lk ++ X)
      [sqSample D.w0 D.S 0, ofK (addressOfIndex e0), ofK (addressOfIndex eq), tabs,
        gen ^ (osLvA (osCfgR m ri) l).squeezes]
      (fun p rets Lout Ldem ↦ rets = [lpLast fs cert (osPositionsName (osLvA (osCfgR m ri) l))
          (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
          (osLvA (osCfgR m ri) l).capDepth p (ofK (addressOfIndex e0))] ∧
        Lout = lpRuns fs cert (osPositionsName (osLvA (osCfgR m ri) l)) (lpLoopA (osCfgR m ri) l)
          (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth (osLvA (osCfgR m ri) l).capDepth D.S
          (sqSample D.w0 D.S) p ∧ Ldem = winW fs cert (osCfgR m ri) b0 l p)
      (lvTB fs (some Bk) (fun _ ↦ armXT) l)
      (max (fs (osPositionsName (osLvA (osCfgR m ri) l))) (Bk (osPositionsName (osLvA (osCfgR m ri) l)))) := by
    intro p
    obtain ⟨n, Lown, hW, hDj, hn, hr⟩ := hE p
    refine ⟨n, Lown, _, _, _, (hn _ rfl).trans (le_max_right _ _), ⟨rfl, rfl, rfl⟩, hW, hDj, fun rd hlw hm ↦ ?_⟩
    obtain ⟨t, ht, -, hev⟩ := hr rd hlw (by simpa only [List.append_assoc] using hm)
    rw [regionL_append_eq (Lk ++ X) (winW fs cert (osCfgR m ri) b0 l p)] at ht
    refine ⟨t, ht, fun Bk' hBk ↦ ?_⟩
    cases hBk
    exact ⟨fun _ ↦ hev, by rw [ht.2.2.2.2.1, ht.1]; exact hn _ rfl⟩
  have hfin := CompleteAtDem.dropX hDem fun p rd hlw hm ↦
    ⟨(hX rd hlw (memL_lin_of_lkA (hLkA rd hm))).1,
      fun i hi ↦ hRk (regionL_lkA_lin ((hX rd hlw (memL_lin_of_lkA (hLkA rd hm))).2 i hi))⟩
  simp only [osKidD_Lin]
  rw [hargs]
  refine CompleteAtDem.out hfin fun p rets Lout Ldem h ↦ ?_
  rw [osKidD_Out]
  exact ⟨h.1.trans (hrets p).symm, h.2.1, h.2.2⟩

end
end LeanVM.Guest.Functions.Arm
