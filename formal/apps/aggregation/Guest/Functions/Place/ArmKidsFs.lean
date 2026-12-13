/-
  Guest.Functions.Place.ArmKidsFs

  `open_stacked`'s head, Fiat-Shamir, `is_zero` and `fold_final_msg` callees with their demands.
-/

module

public import Guest.Functions.Place.ArmKids
import Guest.CompletenessBounds.BoundedR
import Guest.Functions.Bits.Log2Placed
import Mathlib.Data.List.GetD

/-!
# The arm's leaf and Fiat-Shamir callees

`kidOk_asg`, `kidOk_om`, `kidOk_spf`, `kidOk_otr`, `kidOk_izl`, `kidOk_izb`, `kidOk_izr`, `kidOk_ffm`: each
call of those kinds complete with its demand (none) after every prefix of frame pointers, within its bound, by a
tree of its predicate.

* `names_fs`: the callees these calls enter are the arm's (`osCalleeNames`), from its frames at `σRate`;
  `arm_fsKinds`, `arm_ffmKind`: their kinds, by the kernel over the arms.
* `kidOk_of_dtbr`: a call with no run and no demand from its callee's completeness at its words (`kidL`).
* `osKVAt_om`, `osKVAt_spf`, `osKVAt_otr` (`tailCV_getD`, `tlCl`): the Fiat-Shamir calls' values.
* `lpLast_run`: `level_positions`' returned pointer names its last state (`sqStates_eq`).
* `kidOk_om_of`, `kidOk_otr_of`: `opening_message` and `opening_tail_round` given the honest message's length and
  the honest closing rounds' count.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters Common.Transcript
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

/-! ## The callees' names -/

/-- A frame of the body at `σRate` names a callee of the arm. -/
theorem name_of_call {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {c' : Call}
    (hc : c' ∈ (headFrames (osCfgR m ri)).map (Main.mkCall (σRate ri)) ++
      ((osLvKOf (σRate ri) (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2).flatMap OsLvK.calls ++
        (((osTlA (osCfgR m ri)).filterMap Main.Stmt.callS).map (Main.mkCall (σRate ri)) ++
          (finFrames (σRate ri) (osCfgR m ri)).map (Main.mkCall (σRate ri))))) :
    c'.f ∈ osCalleeNames (osCfgR m ri) :=
  osKids_names (dispOk_rate hm hri) c' (by rw [osBodyA_calls]; exact hc)

/-- A frame of level `l` at `σRate` names a callee of the arm. -/
theorem name_of_lv {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {l : ℕ} (hl : l < (osCfgR m ri).levels.length)
    {c' : Call} (hc : c' ∈ (lvK (σRate ri) (osCfgR m ri) l (osLvA (osCfgR m ri) l) (osLvSt (osCfgR m ri) l)).calls) :
    c'.f ∈ osCalleeNames (osCfgR m ri) := by
  have hl' : l < (osCfgR m ri).levels.length := hl
  have e := osLvKOf_get (σRate ri) (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 l hl'
  rw [Nat.zero_add, levels_getElem_eq hl'] at e
  refine name_of_call hm hri (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨_, List.getElem_mem (by rw [osLvKOf_length]; exact hl'), ?_⟩)))
  rw [e]
  exact hc

theorem callS_frame_mem {x : Option V × FnId × List V × List V} {pre post mid : List Stmt}
    (h : x ∈ mid.filterMap Main.Stmt.callS) : x ∈ (pre ++ mid ++ post).filterMap Main.Stmt.callS := by
  rw [List.filterMap_append, List.filterMap_append]
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem osCommit_frames (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) :
    (∃ a r, Stmt.call (omName (2 + lv.folds, 1)) a r ∈ (osCommit c lvl lv s).1) ∧
      ∃ a r, Stmt.call (spfName lv.logCols) a r ∈ (osCommit c lvl lv s).1 := by
  unfold osCommit
  dsimp only
  exact ⟨⟨_, _, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ List.mem_cons_self)))⟩,
    ⟨_, _, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ List.mem_cons_self)))))))⟩⟩

theorem osFinalMsg_frames (c : OsCfg) (lv : OsLv) (s : OsSt) :
    ∃ a r, Stmt.call (omName (c.yrLen + lv.folds, 1)) a r ∈ (osFinalMsg c lv s).1 := by
  unfold osFinalMsg
  dsimp only
  exact ⟨_, _, List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)⟩

theorem call_frame_mem {f : FnId} {a r : List V} {pre post mid : List Stmt} (h : Stmt.call f a r ∈ mid) :
    (none, f, a, r) ∈ (pre ++ mid ++ post).filterMap Main.Stmt.callS :=
  callS_frame_mem (List.mem_filterMap.mpr ⟨_, h, rfl⟩)

/-- Level `l`'s message's frames before its positions: `opening_message`'s, a non-final level's
`squeeze_point_from`'s. -/
theorem lvPre_frames (c : OsCfg) (l : ℕ) (lv : OsLv) (s : OsSt) :
    (∃ a r, (none, omName (if l = c.yrLevel then c.yrLen + lv.folds else 2 + lv.folds, 1), a, r) ∈
      (lvPre c l lv s).filterMap Main.Stmt.callS) ∧
    (l ≠ c.yrLevel → ∃ a r, (none, spfName lv.logCols, a, r) ∈ (lvPre c l lv s).filterMap Main.Stmt.callS) := by
  unfold lvPre
  dsimp only
  split_ifs with h
  · obtain ⟨a, r, he⟩ := osFinalMsg_frames c lv (osRounds c lv.foldsOff lv.folds (osRates c l s).2).2
    exact ⟨⟨a, r, call_frame_mem he⟩, fun h' ↦ absurd h h'⟩
  · obtain ⟨⟨a1, r1, h1⟩, a2, r2, h2⟩ := osCommit_frames c l lv (osRounds c lv.foldsOff lv.folds (osRates c l s).2).2
    exact ⟨⟨a1, r1, call_frame_mem h1⟩, fun _ ↦ ⟨a2, r2, call_frame_mem h2⟩⟩

/-- **The names the arm's leaf and Fiat-Shamir calls enter are its callees.** -/
theorem names_fs {m ri : ℕ} (hm : m < 11) (hri : ri < 4) :
    fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) ∧
    (∀ l < (osCfgR m ri).levels.length, omName (osOmN (osCfgR m ri) l, 1) ∈ osCalleeNames (osCfgR m ri) ∧
      (l ≠ (osCfgR m ri).yrLevel → spfName (osLvA (osCfgR m ri) l).logCols ∈ osCalleeNames (osCfgR m ri) ∧
        fn_idx% «is_zero» ∈ osCalleeNames (osCfgR m ri))) ∧
    (0 < (osCfgR m ri).yrLog → fn_idx% «opening_tail_round» ∈ osCalleeNames (osCfgR m ri)) ∧
    foldFinalMsgName (osCfgR m ri).yrLog ∈ osCalleeNames (osCfgR m ri) := by
  set c := osCfgR m ri with hc
  refine ⟨name_of_call hm hri (c' := Main.mkCall (σRate ri)
      (none, fn_idx% «assert_small_g_power», [.n (osRest c), .n osGSq], []))
    (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self)), fun l hl ↦ ?_, fun hy ↦ ?_, ?_⟩
  · have hpre := lvPre_frames c l (osLvA c l) (osLvSt c l)
    have hA : ∀ x ∈ (lvPre c l (osLvA c l) (osLvSt c l)).filterMap Main.Stmt.callS,
        x.2.1 ∈ osCalleeNames c := fun x hx ↦ by
      have := name_of_lv hm hri hl (c' := Main.mkCall (σRate ri) x)
        (List.mem_append_left _ (List.mem_map_of_mem hx))
      rwa [mkCall_f'] at this
    obtain ⟨⟨a, r, hom⟩, hspf⟩ := hpre
    refine ⟨?_, fun hy ↦ ⟨?_, ?_⟩⟩
    · have := hA _ hom
      unfold osOmN
      split_ifs at this ⊢ <;> exact this
    · obtain ⟨a, r, h⟩ := hspf hy
      exact hA _ h
    · have := name_of_lv hm hri hl (c' := Main.mkCall (σRate ri) (lamIz
        (osPositions c l (lvPosSt c l (osLvA c l) (osLvSt c l))).2))
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem
          (by rw [lvIzF, ite_eq_right hy]; exact List.mem_singleton_self _)))))
      exact this
  · obtain ⟨hlen, hall⟩ := osTlA_callS c
    obtain ⟨x, hx⟩ : ∃ x, x ∈ (osTlA c).filterMap Main.Stmt.callS :=
      List.exists_mem_of_length_pos (by omega)
    have := name_of_call hm hri (c' := Main.mkCall (σRate ri) x)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hx))))
    rwa [mkCall_f', (hall x hx).2.1] at this
  · have := name_of_call hm hri (c' := Main.mkCall (σRate ri) ((finFrames (σRate ri) c).getD 0 default))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem ?_))))
    · rwa [mkCall_f', show finFrames (σRate ri) c = _ from (by unfold finFrames; rw [osFinishA_callSF]),
        List.getD_cons_zero] at this
    · unfold finFrames
      rw [osFinishA_callSF, List.getD_cons_zero]
      exact List.mem_cons_self

/-! ## The named callees' kinds -/

/-- An arm's level `l`'s message and point: deployed, with their kinds. -/
def fsKindsB (c : OsCfg) (l : ℕ) : Bool :=
  decide ((osOmN c l, 1) ∈ omDeployed) && decide (osKindOf (omName (osOmN c l, 1)) = some (.msg (osOmN c l) 1)) &&
    (l == c.yrLevel || decide ((osLvA c l).logCols ∈ spfDeployed) &&
      decide (osKindOf (spfName (osLvA c l).logCols) = some (.spf (osLvA c l).logCols)))

theorem arm_fsKindsB : ∀ m < 11, ∀ ri < 4,
    (List.range (osCfgR m ri).levels.length).all (fsKindsB (osCfgR m ri)) = true := by
  decide +kernel

/-- **Every arm's messages are deployed `opening_message`s and its non-final levels' points deployed
`squeeze_point_from`s**, with their kinds. -/
theorem arm_fsKinds {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {l : ℕ} (hl : l < (osCfgR m ri).levels.length) :
    (osOmN (osCfgR m ri) l, 1) ∈ omDeployed ∧
      osKindOf (omName (osOmN (osCfgR m ri) l, 1)) = some (.msg (osOmN (osCfgR m ri) l) 1) ∧
      (l ≠ (osCfgR m ri).yrLevel → (osLvA (osCfgR m ri) l).logCols ∈ spfDeployed ∧
        osKindOf (spfName (osLvA (osCfgR m ri) l).logCols) = some (.spf (osLvA (osCfgR m ri) l).logCols)) := by
  have h := List.all_eq_true.mp (arm_fsKindsB m hm ri hri) l (List.mem_range.mpr hl)
  simp only [fsKindsB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, fun hy ↦ h3.resolve_left hy⟩

/-- **Every arm's final message fills `fold_final_msg`'s reads**, its closing rounds within their buffer, with its
kind. -/
theorem arm_ffmKind : ∀ m < 11, (osCfg m).yrLog ≤ yrLogCap ∧ 2 ^ (osCfg m).yrLog ≤ (osCfg m).yrLen ∧
    osKindOf (foldFinalMsgName (osCfg m).yrLog) = some (.ffm (osCfg m).yrLog) := by
  decide +kernel

theorem osKindOf_tail : osKindOf fn_idx% «opening_tail_round» = some .tail := by decide +kernel

/-! ## A call with no run and no demand -/

section Leaf

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

/-- The words a call reads after the frame pointers `ps`. -/
abbrev kidL (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (name : FnId) (Lin : Layout) (fp : ℕ) (k : ℕ) (ps : List ℕ) : Layout :=
  osLkA c (fp + fs name) H.own Lin ++ osFrL cert c name H.Sp fp ++ osPrevL fs cert H (fp + fs name) ps k

private theorem regionL_or_nil (L : Layout) : (fun i ↦ RegionL L i ∨ RegionL ([] : Layout) i) = RegionL L := by
  funext i
  simp [RegionL]

/-- **A call of a kind with no run and no demand**, from its callee's completeness at its words after every prefix
of frame pointers. -/
theorem kidOk_of_dtbr {name : FnId} {Lin : Layout} {fp : ℕ} (K : OsKidK) (hlo : ∀ p, K.lout fs cert H p = [])
    (hde : ∀ p, K.dem fs cert c (fp + fs name) p = []) {T0 : Reader → Tree → Prop} {B0 : ℕ}
    (h : ∀ ps p, CompleteAtDTBR fs cert κ (K.f c) (kidL fs cert H name Lin fp (K.ix c) ps)
      ((osKidD fs cert H name Lin fp K).args ps)
      (Returns ((osKVAt fs cert H name fp (fixK (K.ix c) ps p) K).drop (K.sig.1 + K.sig.2))) T0 B0)
    (hB : B0 ≤ max (fs (K.f c)) (Bk (K.f c)))
    (hT : ∀ rd t a r, t.name = K.f c → t.Valid coreProgram rd a r → t.BufsOk coreProgram → T0 rd t →
      K.T fs Bk H rd t) :
    KidOk fs cert κ Bk H name Lin fp K := by
  intro ps
  refine CompleteAtDem.monoV (T := T0) (B := B0) (fun p ↦ ?_) hB fun rd t r hn hv hb h ↦ hT rd t _ r hn hv hb h
  obtain ⟨n, Lown, rets, Lout, hn, ⟨hr, hlo'⟩, hw, hd, hR⟩ := h ps p p
  refine ⟨n, Lown, rets, Lout, [], hn, (osKidD_Out H name Lin fp K ps p rets Lout []).mpr
    ⟨hr, by rw [hlo', hlo], by rw [hde]⟩, hw, hd, fun rd hl hm ↦ ?_⟩
  rw [osKidD_Lin] at hm ⊢
  rw [regionL_or_nil]
  exact hR rd hl (by simpa using hm)

/-- The parts of a call's words. -/
theorem kidL_mem {rd : Reader} {name : FnId} {Lin : Layout} {fp k : ℕ} {ps : List ℕ}
    (h : MemL rd (kidL fs cert H name Lin fp k ps)) :
    MemL rd (osLkA c (fp + fs name) H.own Lin) ∧ MemL rd (osFrL cert c name H.Sp fp) ∧
      MemL rd (osPrevL fs cert H (fp + fs name) ps k) := by
  obtain ⟨h1, h2⟩ := Main.memL_append.mp h
  obtain ⟨h1, h3⟩ := Main.memL_append.mp h1
  exact ⟨h1, h3, h2⟩

theorem kidL_region {name : FnId} {Lin : Layout} {fp k : ℕ} {ps : List ℕ} {i : ℕ}
    (h : RegionL (osLkA c (fp + fs name) H.own Lin) i) : RegionL (kidL fs cert H name Lin fp k ps) i :=
  regionL_append_left (regionL_append_left h)

/-- An earlier call's runs are among a call's words. -/
theorem osPrevL_mem {b0 : ℕ} {ps : List ℕ} {k j : ℕ} (hj : j < k) {K : OsKidK}
    (hK : (osKidKs c).getD j (.asg 0) = K) {q : ℕ × List E} (hq : q ∈ K.lout fs cert H (ps.getD j 0)) :
    q ∈ osPrevL fs cert H b0 ps k :=
  List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_append_left _ (hK ▸ hq)⟩

end Leaf

/-! ## The finish's values -/

theorem flat3_length {α : Type} (f g h : ℕ → α) : ∀ n,
    ((List.range n).flatMap fun j ↦ [f j, g j, h j]).length = 3 * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, flat3_length f g h n]
    simp
    ring

theorem flat3_getD {α : Type} (f g h : ℕ → α) (d : α) : ∀ n l, l < n →
    ((List.range n).flatMap fun j ↦ [f j, g j, h j]).getD (3 * l) d = f l ∧
      ((List.range n).flatMap fun j ↦ [f j, g j, h j]).getD (3 * l + 1) d = g l ∧
      ((List.range n).flatMap fun j ↦ [f j, g j, h j]).getD (3 * l + 2) d = h l
  | 0, _, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, l, hl => by
    have hlen := flat3_length f g h n
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_eq_getElem?_getD]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · have ih := flat3_getD f g h d n l hl
      simp only [List.getD_eq_getElem?_getD] at ih
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
        List.getElem?_append_left (by omega)]
      exact ih
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), hlen]
      simp

theorem osFinCVA_izb {c : OsCfg} {b : ℕ} {own : List (List E)} {D : ℕ → OsLvData} {res : E} {l : ℕ}
    (hl : l < c.yrLevel) :
    (osFinCVA c b own D res).getD (1 + l) [] = [osLaA c own l, zeroOf (osLaA c own l)] := by
  unfold osFinCVA
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), Nat.add_comm,
    List.getElem?_cons_succ]
  simp [hl]

theorem osFinCVA_izr {c : OsCfg} {b : ℕ} {own : List (List E)} {D : ℕ → OsLvData} {res : E} {l : ℕ}
    (hl : l < c.yrLevel) :
    (osFinCVA c b own D res).getD (1 + c.yrLevel + 3 * l + 1) [] = [osLaA c own l, zeroOf (osLaA c own l)] := by
  unfold osFinCVA
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_range]
  rw [show 1 + c.yrLevel + 3 * l + 1 - (c.yrLevel + 1) = 3 * l + 1 by omega, ← List.getD_eq_getElem?_getD]
  exact (flat3_getD _ _ _ _ _ l hl).2.1

/-! ## The leaves -/

section Leaves

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

theorem osKVAt_izl {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hy : l ≠ c.yrLevel) :
    osKVAt fs cert H name fp fps (.izl l) =
      [(H.Sp.mid l).lam (osLvA c l) (osLvStA c H.Sp l) 0, zeroOf ((H.Sp.mid l).lam (osLvA c l) (osLvStA c H.Sp l) 0)] := by
  simp only [osKVAt, osKV, osLvCV]
  rw [ite_eq_right hy]
  simp only [cvMid, commitCV, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    osLvStA_withP]
  rfl

theorem osKVAt_izb {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.yrLevel) :
    osKVAt fs cert H name fp fps (.izb l) = [osLaA c H.own l, zeroOf (osLaA c H.own l)] :=
  osFinCVA_izb hl

theorem osKVAt_izr {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.yrLevel) :
    osKVAt fs cert H name fp fps (.izr l) = [osLaA c H.own l, zeroOf (osLaA c H.own l)] :=
  osFinCVA_izr hl

end Leaves

/-- A call of `is_zero` on `x` returning `zeroOf x`, its predicate within the bound of its name. -/
theorem kidOk_iz (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) {name : FnId} {fp : ℕ} (K : OsKidK)
    {l : ℕ} (hl : l < (osCfgR m ri).levels.length) (hy : l ≠ (osCfgR m ri).yrLevel)
    (hf : K.f (osCfgR m ri) = fn_idx% «is_zero») (hlo : ∀ p, K.lout fs cert H p = [])
    (hde : ∀ p, K.dem fs cert (osCfgR m ri) (fp + fs name) p = []) (hs : K.sig = (0, 1))
    (x : E) (hx : ∀ fps, osKVAt fs cert H name fp fps K = [x, zeroOf x])
    (hT : ∀ rd t, t.name = fn_idx% «is_zero» → armXT rd t ∧ t.total fs ≤ Bk t.name → K.T fs Bk H rd t) :
    KidOk fs cert κ Bk H name Lin fp K := by
  have hiz := ((names_fs A.hm A.hri).2.1 l hl).2 hy |>.2
  refine kidOk_of_dtbr K hlo hde (fun ps p ↦ ?_) (le_max_right _ _) fun rd t _ _ hn _ _ h ↦ hT rd t (hn.trans hf) h
  rw [hf]
  have hargs : (osKidD fs cert H name Lin fp K).args ps = [x] := by
    rw [osKidD_args, hx, hs]; rfl
  rw [hargs, hx, hs]
  exact (A.hnamedT _ hiz .iz osKindOf_isZero rfl [x] [zeroOf x] _ (fun _ hp ↦ by simp [OsKind.spec] at hp)
    fun _ _ _ ↦ rfl).withTotal

/-! ## The Fiat-Shamir callees' values -/

section FsValues

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

/-- **`opening_message`'s values**: the message's run in the frame, the cursor past the rounds, the message's
buffer; the message's challenge and second cell, the returned run's pointer, the cursor past the message. -/
theorem osKVAt_om {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} :
    osKVAt fs cert H name fp fps (.om l) =
      [ofK (addressOfIndex (osFrI cert c name fp (2 * l))), MidW.cur1 (osLvA c l) (cur * gen ^ osCurOffA c l),
        osPtrA c (fp + fs name) (if l = c.yrLevel then 0 else 11 + l),
        challengeOf (osMsgOutA c H.Sp l), powCell (osMsgOutA c H.Sp l),
        ofK (addressOfIndex ((OsKidK.om l).runAt cert c (fps.getD (osLvIx c l) 0))),
        MidW.cur1 (osLvA c l) (cur * gen ^ osCurOffA c l) * gen ^ (osOmN c l + 1)] := by
  simp only [osKVAt, osKV, osLvCV]
  split_ifs with h
  · subst h
    simp only [cvFin, omRets, List.cons_append, List.nil_append, List.getD_cons_zero, osMsgOutA, osMsgInA,
      osMsgA, osOmN, ↓reduceIte, osLvStA_withP]
    simp only [List.cons.injEq, and_true]
    repeat' constructor
  · simp only [cvMid, commitCV, omRets, List.cons_append, List.nil_append, List.getD_cons_zero, osMsgOutA,
      osMsgInA, osMsgA, osOmN, h, ↓reduceIte, osLvStA_withP]
    simp only [List.cons.injEq, and_true]
    repeat' constructor

/-- **`squeeze_point_from`'s values**: `opening_message`'s returned run, its challenge, the point's slot; the
returned run's pointer. -/
theorem osKVAt_spf {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hy : l ≠ c.yrLevel) :
    osKVAt fs cert H name fp fps (.spf l) =
      [ofK (addressOfIndex ((OsKidK.om l).runAt cert c (fps.getD (osLvIx c l) 0))), challengeOf (osMsgOutA c H.Sp l),
        osPtrA c (fp + fs name) 7 * gen ^ ((l + 1) * ligColsCap),
        ofK (addressOfIndex ((OsKidK.spf l).runAt cert c (fps.getD (osLvIx c l + 1) 0)))] := by
  simp only [osKVAt, osKV, osLvCV]
  rw [ite_eq_right hy]
  simp only [cvMid, commitCV, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ,
    osMsgOutA, osMsgInA, osMsgA, hy, ↓reduceIte, osLvStA_withP]
  simp only [List.cons.injEq, and_true]
  repeat' constructor

end FsValues

/-- The claim closing round `j` starts from, the rounds' words `tw` from the state `S` and the claim `cl`. -/
def tlCl (S : KeccakState) (cl : E) : List (E × E) → ℕ → E
  | _, 0 => cl
  | [], _ + 1 => cl
  | p :: rest, j + 1 => tlCl (tailState S p) ((tailRets S 0 cl p 0).getD 2 0) rest j

theorem cons_tail_getD (ts : List E) (j : ℕ) : (ts.getD 0 0 :: ts.tail).getD j 0 = ts.getD j 0 := by
  cases ts with
  | nil => cases j <;> rfl
  | cons t ts => rfl

/-- **Closing round `j`'s values**: its sponge's pointer, the cursor `2j` words on, its claim, the table, then its
returns from the state after the rounds before. -/
theorem tailCV_getD (tabs : E) : ∀ (tw : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E) (j : ℕ),
    j < tw.length → (tailCV tabs tw S sp cl cur ts).getD j [] =
      [(sp :: ts).getD j 0, cur * gen ^ (2 * j), tlCl S cl tw j, tabs] ++
        tailRets ((tw.take j).foldl tailState S) (cur * gen ^ (2 * j)) (tlCl S cl tw j) (tw.getD j (0, 0))
          (ts.getD j 0)
  | [], _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | p :: rest, S, sp, cl, cur, ts, 0, _ => by
    simp [tailCV, tlCl]
  | p :: rest, S, sp, cl, cur, ts, j + 1, h => by
    have ih := tailCV_getD tabs rest (tailState S p) (ts.getD 0 0) ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0)
      (cur * gen ^ 2) ts.tail j (by simpa using h)
    have e : ts.tail.getD j 0 = ts.getD (j + 1) 0 := by cases ts <;> simp
    have e2 : (tailRets S cur cl p (ts.getD 0 0)).getD 2 0 = (tailRets S 0 cl p 0).getD 2 0 := by
      simp only [tailRets, List.getD_cons_succ, List.getD_cons_zero]
    simp only [tailCV, List.getD_cons_succ]
    rw [ih, cons_tail_getD, show cur * gen ^ 2 * gen ^ (2 * j) = cur * gen ^ (2 * (j + 1)) by ring, e, e2]
    simp only [tlCl, List.take_succ_cons, List.foldl_cons]

theorem sqStates_succ (S : KeccakState) (n : ℕ) : sqStates S (n + 1) = (⟨sqStates S n, []⟩ : Fs).perm := rfl

/-- The squeezes' states, permutation by permutation. -/
private theorem sqStates_succ' (S : KeccakState) : ∀ n, sqStates S (n + 1) = sqStates (Fs.perm ⟨S, []⟩) n
  | 0 => by rw [sqStates_succ]; rfl
  | n + 1 => by rw [sqStates_succ, sqStates_succ' S n, sqStates_succ]

theorem sqStates_eq : ∀ (n : ℕ) (S : KeccakState), sqStates S n = ((⟨S, []⟩ : Fs).squeezeN n).2.state
  | 0, _ => rfl
  | n + 1, S => by
    rw [sqStates_succ', sqStates_eq n, Fs.squeezeN_succ]
    simp only [Fs.squeeze]

/-- **`level_positions`' returned pointer names its last state**: its loop's last output run, or the input run
after one squeeze. -/
private theorem lpLast_run {rd : Reader} {name loop : FnId} {S d cd fp : ℕ} {t0 : E} {S0 : KeccakState} {w : ℕ → E}
    (hS : 1 ≤ S) (hm : MemL rd (lpRuns fs cert name loop S d cd S0 w fp)) (h0 : S = 1 → RunHeld rd t0 S0) :
    RunHeld rd (lpLast fs cert name loop S d cd fp t0) ((⟨S0, []⟩ : Fs).squeezeN (S - 1)).2.state := by
  obtain ⟨t, rfl⟩ : ∃ t, S = t + 1 := ⟨S - 1, by omega⟩
  cases t with
  | zero => exact h0 rfl
  | succ t =>
    rw [Nat.add_sub_cancel, ← sqStates_eq]
    refine runHeld_of_memL hm (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨t, List.mem_range.mpr (by omega), ?_⟩)))
    simp only [Nat.zero_add]
    rfl


private theorem mem_osKidKs_om {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) : OsKidK.om l ∈ osKidKs c := by
  simp only [osKidKs, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, ?_⟩)))))
  split_ifs <;> simp

/-- The memory of a call's words holds the cursor's words and the buffers. -/
theorem kidL_memC (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) {name : FnId} {fp k : ℕ} {ps : List ℕ}
    {rd : Reader} (hl : LowDef κ rd) (hm : MemL rd (kidL fs cert H name Lin fp k ps)) :
    OsMemC (osCfgR m ri) (fp + fs name) H.own cur xs rd :=
  ⟨(A.hLin rd hl (memL_lin_of_lkA (kidL_mem hm).1)).1, osMemA_of_lk H.own_len.length_eq (kidL_mem hm).1⟩

/-- **A Fiat-Shamir call, its tree's predicate**: within the bound of its name, as its kind is no `is_zero`. -/
theorem fsT {f : FnId} {K : OsKind} (hK : osKindOf f = some K) (hx : K.exactS = false)
    (hT : TotalLe coreProgram fs f (fun _ ↦ Bk f)) {rd : Reader} {t : Tree} {a r : List E} (hn : t.name = f)
    (hv : t.Valid coreProgram rd a r) (hb : t.BufsOk coreProgram) :
    armXT rd t ∧ t.total fs ≤ Bk t.name :=
  ⟨armXT_of_not (by rw [hn]; exact armExactS_kind hK hx), by rw [hn]; exact hT rd t a r hn hv hb⟩

/-- **Level `l`'s `opening_message`, complete with its run, no demand**, its message's words as many as its
callee reads. -/
theorem kidOk_om_of (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).levels.length)
    (hlen : (osMsgA (osCfgR m ri) H.Sp l).1.length = osOmN (osCfgR m ri) l) :
    KidOk fs cert κ Bk H name Lin fp (.om l) := by
  have hyr := arm_yr m A.hm ri
  obtain ⟨hdep, hK, -⟩ := arm_fsKinds A.hm A.hri hl
  have hf := ((names_fs A.hm A.hri).2.1 l hl).1
  intro ps
  have hargs : (osKidD fs cert H name Lin fp (.om l)).args ps =
      [ofK (addressOfIndex (osFrI cert (osCfgR m ri) name fp (2 * l))),
        MidW.cur1 (osLvA (osCfgR m ri) l) (cur * gen ^ osCurOffA (osCfgR m ri) l),
        osPtrA (osCfgR m ri) (fp + fs name) (if l = (osCfgR m ri).yrLevel then 0 else 11 + l)] := by
    rw [osKidD_args, osKVAt_om]; rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (om_completeAtDem A.hrf κ hdep (osMsgInA (osCfgR m ri) H.Sp l) _ hlen
    (osMsgA (osCfgR m ri) H.Sp l).2 _ _ _ _ fun p rd hl' hm ↦ ?_) fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_)
    (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    obtain ⟨hnr, hrd, -⟩ := (H.named_ok _ rd (kidL_memC A hl' hm)).1 l hl
    refine ⟨runHeld_of_memL (kidL_mem hm).2.1 (List.mem_map.mpr ⟨2 * l, List.mem_range.mpr (by omega), ?_⟩),
      hnr, hrd⟩
    by_cases hy : l = (osCfgR m ri).yrLevel
    · simp [osFrW, hy]
    · simp [osFrW, show 2 * l ≠ 2 * (osCfgR m ri).yrLevel by omega]
  · refine (osKidD_Out H name Lin fp (.om l) ps p rets Lout Ldem).mpr ⟨?_, by rw [hlo]; rfl, hd⟩
    rw [hr, osKVAt_om]
    simp only [OsKidK.ix]
    rw [fixK_getD_self]
    rfl
  · cases hB
    exact fsT hK rfl (A.hnamedB _ hf (by rw [hK]; rfl)) hn hv hb

/-- **The head's `assert_small_g_power` calls, complete with no demand.** -/
theorem kidOk_asg (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {i : ℕ} (_hi : i < 2) :
    KidOk fs cert κ Bk H name Lin fp (.asg i) := by
  have hasgN := (names_fs A.hm A.hri).1
  have he : (if i = 0 then H.e1 else H.e2) < 2 ^ 36 := by split_ifs; exacts [H.e1_lt, H.e2_lt]
  have hv : ∀ fps, osKVAt fs cert H name fp fps (.asg i) =
      [gen ^ (if i = 0 then H.e1 else H.e2), ofK (addressOfIndex sqE)] := fun _ ↦ by
    simp only [osKVAt, osKV, A.hsq]
  refine kidOk_of_dtbr (.asg i) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (T0 := fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) (fun ps p ↦ ?_)
    (le_max_left _ _) fun rd t a r hn hv' hb h Bk' hB ↦ ?_
  · have hargs : (osKidD fs cert H name Lin fp (.asg i)).args ps =
        [gen ^ (if i = 0 then H.e1 else H.e2), ofK (addressOfIndex sqE)] := by
      rw [osKidD_args, hv]; rfl
    rw [hargs, hv]
    exact CompleteAtDTBR.linMono (asg_completeAtBE (fs := fs) (cert := cert) κ (by have := A.hκ; omega) sqE _ he)
      (fun rd hm ↦ A.hLsq rd (memL_lin_of_lkA (kidL_mem hm).1))
      fun i hi ↦ kidL_region (regionL_lkA_lin (A.hRsq i hi))
  · cases hB
    refine ⟨fun _ ↦ h.2, ?_⟩
    rw [hn]
    exact A.hasg hasgN rd t a r hn hv' hb

/-- **Level `l`'s `opening_message`, complete with its run, no demand.** -/
theorem kidOk_om (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).levels.length) :
    KidOk fs cert κ Bk H name Lin fp (.om l) :=
  kidOk_om_of A name fp hl (H.msg_len l hl)

/-- **Non-final level `l`'s `squeeze_point_from`, complete with its run, no demand.** -/
theorem kidOk_spf (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ} (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.spf l) := by
  have hyr := arm_yr m A.hm ri
  have hl' : l < (osCfgR m ri).levels.length := by omega
  have hy : l ≠ (osCfgR m ri).yrLevel := by omega
  obtain ⟨hdep, hK⟩ := (arm_fsKinds A.hm A.hri hl').2.2 hy
  have hf := (((names_fs A.hm A.hri).2.1 l hl').2 hy).1
  have hom := (osKidKs_getD_ix (mem_osKidKs_om hl')).2
  intro ps
  have hargs : (osKidD fs cert H name Lin fp (.spf l)).args ps =
      [ofK (addressOfIndex ((OsKidK.om l).runAt cert (osCfgR m ri) (ps.getD (osLvIx (osCfgR m ri) l) 0))),
        challengeOf (osMsgOutA (osCfgR m ri) H.Sp l),
        osPtrA (osCfgR m ri) (fp + fs name) 7 * gen ^ ((l + 1) * ligColsCap)] := by
    rw [osKidD_args, osKVAt_spf hy]
    simp only [OsKidK.ix, OsKidK.sig]
    rw [fixK_getD (Nat.lt_succ_self _)]
    rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (spf_completeAtDem A.hrf κ hdep (osMsgOutA (osCfgR m ri) H.Sp l) _ _ _ _
    fun p rd hl'' hm ↦ ?_) fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_)
    (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    refine ⟨runHeld_of_memL (kidL_mem hm).2.2 (osPrevL_mem (j := osLvIx (osCfgR m ri) l)
      (Nat.lt_succ_self _) hom List.mem_cons_self), ?_⟩
    exact ((H.named_ok _ rd (kidL_memC A hl'' hm)).1 l hl').2.2 hy
  · refine (osKidD_Out H name Lin fp (.spf l) ps p rets Lout Ldem).mpr ⟨?_, by rw [hlo]; rfl, hd⟩
    rw [hr, osKVAt_spf hy]
    simp only [OsKidK.ix, OsKidK.sig]
    rw [fixK_getD_self]
    rfl
  · cases hB
    exact fsT hK rfl (A.hnamedB _ hf (by rw [hK]; rfl)) hn hv hb

section Otr

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

/-- **`opening_tail_round`'s values**, round `j` of the honest rounds. -/
theorem osKVAt_otr {name : FnId} {fp : ℕ} {fps : List ℕ} {j : ℕ} (hj : j < H.Sp.tw.length) :
    osKVAt fs cert H name fp fps (.otr j) =
      [((osPkOf fs cert c name fp fps).fin.2 :: (osPkOf fs cert c name fp fps).ts).getD j 0,
        cur * gen ^ osCurOffA c c.levels.length * gen ^ (2 * j),
        tlCl (H.Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c H.Sp c.yrLevel) 0) H.tcl H.Sp.tw j, tabs] ++
      tailRets (osTailStA c H.Sp j) (cur * gen ^ osCurOffA c c.levels.length * gen ^ (2 * j))
        (tlCl (H.Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c H.Sp c.yrLevel) 0) H.tcl H.Sp.tw j)
        (H.Sp.tw.getD j (0, 0)) ((osPkOf fs cert c name fp fps).ts.getD j 0) := by
  simp only [osKVAt, osKV, osTlCV]
  rw [tailCV_getD _ _ _ _ _ _ _ _ (show j < (H.Sp.withP _).tw.length from hj), osLvStA_withP]
  have e : ((H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))).tw.take j).foldl tailState
      ((H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))).fin.S3 (osLvA c c.yrLevel)
        (osLvStA c H.Sp c.yrLevel) 0) = osTailStA c H.Sp j := by
    simp only [osTailStA, OsSpD.withP, FinWD.S3, FinWD.S2, FinWD.S1]
    rfl
  rw [e]
  simp only [OsSpD.withP, osPtrsOf, FinWD.S3, FinWD.S2, FinWD.S1]

end Otr

private theorem mem_osKidKs_lp {c : OsCfg} {l : ℕ} (hl : l < c.levels.length) : OsKidK.lp l ∈ osKidKs c := by
  simp only [osKidKs, List.mem_append]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, ?_⟩)))))
  split_ifs <;> simp

private theorem mem_osKidKs_otr {c : OsCfg} {j : ℕ} (hj : j < c.yrLog) : OsKidK.otr j ∈ osKidKs c := by
  simp only [osKidKs, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))

theorem osPkOf_ts_getD {c : OsCfg} {f : FnId} {fp : ℕ} {fps : List ℕ} {j : ℕ} (hj : j < c.yrLog) :
    (osPkOf fs cert c f fp fps).ts.getD j 0 =
      ofK (addressOfIndex ((OsKidK.otr j).runAt cert c (fps.getD (osTlIx c + j) 0))) := by
  simp only [osPkOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem osTailStA_succ {c : OsCfg} {Sp : OsSpD} {j : ℕ} (hj : j < Sp.tw.length) :
    osTailStA c Sp (j + 1) = osTailStepA (osTailStA c Sp j) (Sp.tw.getD j (0, 0)) := by
  simp only [osTailStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hj]

/-- **Closing round `j`'s `opening_tail_round`, complete with its run, no demand**, the honest rounds as many as the
closing rounds. -/
theorem kidOk_otr_of (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {j : ℕ}
    (hj : j < (osCfgR m ri).yrLog) (htw : H.Sp.tw.length = (osCfgR m ri).yrLog) :
    KidOk fs cert κ Bk H name Lin fp (.otr j) := by
  have hyr := arm_yr m A.hm ri
  have hyl : (osCfgR m ri).yrLevel < (osCfgR m ri).levels.length := by omega
  have hf := (names_fs A.hm A.hri).2.2.1 (by omega)
  have hjt : j < H.Sp.tw.length := by omega
  have hix : OsKidK.ix (osCfgR m ri) (.otr j) = osTlIx (osCfgR m ri) + j := rfl
  have hTl : osTlIx (osCfgR m ri) = osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel + 3 := by
    rw [osTlIx, ← hyr, osLvIx, ite_eq_left rfl]
  have hLp : osLpIx (osCfgR m ri) (osCfgR m ri).yrLevel = osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel + 1 := by
    rw [osLpIx, ite_eq_left rfl]
  intro ps
  -- the sponge's pointer at the frame pointers before the round: `level_positions`' or the round before's
  have hsp : ∀ p, ((osPkOf fs cert (osCfgR m ri) name fp (fixK (osTlIx (osCfgR m ri) + j) ps p)).fin.2 ::
      (osPkOf fs cert (osCfgR m ri) name fp (fixK (osTlIx (osCfgR m ri) + j) ps p)).ts).getD j 0 =
      ((osPkOf fs cert (osCfgR m ri) name fp ps).fin.2 :: (osPkOf fs cert (osCfgR m ri) name fp ps).ts).getD j 0 := by
    intro p
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, osPkOf]
      rw [fixK_getD (by omega), fixK_getD (by omega)]
    | succ j =>
      rw [List.getD_cons_succ, List.getD_cons_succ, osPkOf_ts_getD (by omega), osPkOf_ts_getD (by omega),
        fixK_getD (by omega)]
  have hargs : (osKidD fs cert H name Lin fp (.otr j)).args ps =
      [((osPkOf fs cert (osCfgR m ri) name fp ps).fin.2 :: (osPkOf fs cert (osCfgR m ri) name fp ps).ts).getD j 0,
        cur * gen ^ osCurOffA (osCfgR m ri) (osCfgR m ri).levels.length * gen ^ (2 * j),
        tlCl (H.Sp.fin.S3 (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel)
          (osLvStA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel) 0) H.tcl H.Sp.tw j, tabs] := by
    rw [osKidD_args, osKVAt_otr hjt, hix, hsp]
    rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (otr_completeAtDem A.hrf κ (osTailStA (osCfgR m ri) H.Sp j)
    (H.Sp.tw.getD j (0, 0)).1 (H.Sp.tw.getD j (0, 0)).2 _ _ _ _ _ fun p rd hl hm ↦ ?_)
    fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_) (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    refine ⟨?_, (H.named_ok _ rd (kidL_memC A hl hm)).2 j hj⟩
    have hprev := (kidL_mem hm).2.2
    cases j with
    | zero =>
      -- `level_positions`' last run, or `opening_message`'s run after one squeeze
      have hlp := (osKidKs_getD_ix (mem_osKidKs_lp hyl)).2
      have hom := (osKidKs_getD_ix (mem_osKidKs_om hyl)).2
      have hsq := (armLv_ok A.hm A.hri _ hyl).2.2.2.2.2.2.1
      have hm' : MemL rd (runsS fs cert (osCfgR m ri) (osLvDA (osCfgR m ri) H.Sp) (osCfgR m ri).yrLevel
          (ps.getD (osLpIx (osCfgR m ri) (osCfgR m ri).yrLevel) 0)) := fun q hq ↦
        hprev q (osPrevL_mem (by simp only [OsKidK.ix]; omega) hlp hq)
      have e0 : osTailStA (osCfgR m ri) H.Sp 0 = ((⟨(osLvDA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel).S, []⟩ : Fs).squeezeN
          ((osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).squeezes - 1)).2.state := by
        simp only [osTailStA, List.take_zero, List.foldl_nil, osLvDA, ↓reduceIte, FinWD.S3, sqStateD]
      have hS1 : osMsgOutA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel =
          (osLvDA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel).S := by
        simp only [osMsgOutA, osMsgInA, osMsgA, osLvDA, ↓reduceIte, FinWD.S2]
      rw [e0, List.getD_cons_zero]
      exact lpLast_run hsq hm' fun _ ↦ hS1 ▸ runHeld_of_memL hprev
        (osPrevL_mem (j := osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel) (by simp only [OsKidK.ix]; omega) hom
          List.mem_cons_self)
    | succ j =>
      have hot := (osKidKs_getD_ix (mem_osKidKs_otr (c := osCfgR m ri) (j := j) (by omega))).2
      rw [List.getD_cons_succ, osPkOf_ts_getD (by omega)]
      exact runHeld_of_memL hprev (osPrevL_mem (j := osTlIx (osCfgR m ri) + j) (by simp only [OsKidK.ix]; omega) hot
        List.mem_cons_self)
  · refine (osKidD_Out H name Lin fp (.otr j) ps p rets Lout Ldem).mpr ⟨?_, ?_, hd⟩
    · rw [hr, osKVAt_otr hjt, osPkOf_ts_getD hj, hix, fixK_getD_self]
      rfl
    · rw [hlo, OsKidK.lout, osTailStA_succ hjt]
      rfl
  · cases hB
    exact fsT osKindOf_tail rfl (A.hnamedB _ hf (by rw [osKindOf_tail]; rfl)) hn hv hb

/-- **Closing round `j`'s `opening_tail_round`, complete with its run, no demand.** -/
theorem kidOk_otr (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {j : ℕ}
    (hj : j < (osCfgR m ri).yrLog) :
    KidOk fs cert κ Bk H name Lin fp (.otr j) :=
  kidOk_otr_of A name fp hj H.tw_len

/-- **Non-final level `l`'s `is_zero` of `λ`, complete with no demand.** -/
theorem kidOk_izl (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ} (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izl l) := by
  have hyr := arm_yr m A.hm ri
  exact kidOk_iz A (.izl l) (l := l) (by omega) (by omega) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _
    (fun _ ↦ osKVAt_izl (by omega)) fun rd t hn h Bk' hB ↦ by
      cases hB
      exact ⟨⟨fun hne ↦ absurd hn hne, h.1⟩, h.2⟩

/-- **The finish's basis row `l`'s `is_zero`, complete with no demand.** -/
theorem kidOk_izb (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ} (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izb l) := by
  have hyr := arm_yr m A.hm ri
  exact kidOk_iz A (.izb l) (l := l) (by omega) (by omega) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _
    (fun _ ↦ osKVAt_izb hl) fun rd t _ h Bk' hB ↦ by
      cases hB
      exact h

/-- **Non-final level `l`'s residual's `is_zero`, complete with no demand.** -/
theorem kidOk_izr (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ} (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izr l) := by
  have hyr := arm_yr m A.hm ri
  exact kidOk_iz A (.izr l) (l := l) (by omega) (by omega) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _
    (fun _ ↦ osKVAt_izr hl) fun rd t _ h Bk' hB ↦ by
      cases hB
      exact h

/-- **`fold_final_msg`, complete with no demand.** -/
theorem kidOk_ffm (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) :
    KidOk fs cert κ Bk H name Lin fp .ffm := by
  have hyr := arm_yr m A.hm ri
  obtain ⟨hyl, h2y, hK⟩ := arm_ffmKind m A.hm
  have hyl' : (osCfgR m ri).yrLog ≤ yrLogCap := hyl
  have h2y' : 2 ^ (osCfgR m ri).yrLog ≤ (osCfgR m ri).yrLen := h2y
  have hlen : H.own.length = (osSizesL (osCfgR m ri)).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := osCfgR m ri) (by omega)
  have hf := (names_fs A.hm A.hri).2.2.2
  have hv : ∀ fps, osKVAt fs cert H name fp fps .ffm =
      [osPtrA (osCfgR m ri) (fp + fs name) 0, osPtrA (osCfgR m ri) (fp + fs name) (osIxTchA (osCfgR m ri)), res] :=
    fun _ ↦ rfl
  refine kidOk_of_dtbr .ffm (fun _ ↦ rfl) (fun _ ↦ rfl) (T0 := fun rd t ↦ armXT rd t ∧ t.total fs ≤ Bk t.name)
    (fun ps p ↦ ?_) (le_max_right _ _) fun rd t _ _ _ _ _ h Bk' hB ↦ ?_
  · have hargs : (osKidD fs cert H name Lin fp .ffm).args ps =
        [osPtrA (osCfgR m ri) (fp + fs name) 0, osPtrA (osCfgR m ri) (fp + fs name) (osIxTchA (osCfgR m ri))] := by
      rw [osKidD_args, hv]; rfl
    rw [hargs, hv]
    refine (A.hnamedT _ hf _ hK rfl _ [res] _ (fun q hq t ht ↦ ?_) fun rd hl hm ↦ ?_).withTotal
    · simp only [OsKind.spec, foldFinalSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at ht
      · have h0 : (H.own.getD 0 []).length =
            (osCfgR m ri).yrLen + (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).folds := by
          rw [forall₂_getD_len H.own_len (by omega)]; rfl
        have ht' : t < (H.own.getD 0 []).length := by
          rw [h0]; exact lt_of_lt_of_le ht (le_trans h2y' (Nat.le_add_right _ _))
        exact ⟨_, limb_ofK_addr _ t, kidL_region (regionL_lkA_buf hlen (by omega) (by decide) ht')⟩
      · have htc : osIxTchA (osCfgR m ri) < (osSizesL (osCfgR m ri)).length := by unfold osIxTchA; omega
        have h1 : (H.own.getD (osIxTchA (osCfgR m ri)) []).length = yrLogCap := by
          rw [forall₂_getD_len H.own_len htc, osIxTchA,
            show 12 + (osCfgR m ri).yrLevel = 11 + (osCfgR m ri).yrLevel + 1 by omega, osSizesL_hi (by omega) 1]
          rfl
        have ht' : t < (H.own.getD (osIxTchA (osCfgR m ri)) []).length := by
          rw [h1]; exact lt_of_lt_of_le ht hyl'
        exact ⟨_, limb_ofK_addr _ t, kidL_region (regionL_lkA_buf hlen htc
          (by simp only [osIxTchA, osIxQposA]; omega) ht')⟩
    · have hk := (kidL_mem hm).1
      exact H.ffm_ok _ rd ⟨(A.hLin rd hl (memL_lin_of_lkA hk)).1, osMemA_of_lk hlen hk⟩
  · cases hB
    exact h

end
end LeanVM.Guest.Functions.Arm
