/-
  LeanVM.Guest.B1.Place.ArmKidsFs

  `open_stacked`'s head, Fiat-Shamir, `is_zero` and `fold_final_msg` callees with their demands.
-/

module

public import LeanVM.Guest.B1.Place.ArmKidsShape
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Bits.Log2Placed
import Mathlib.Data.List.GetD

/-!
# The arm's leaf and Fiat-Shamir callees

`kidOk_asg`, `kidOk_rnd`, `kidOk_om`, `kidOk_spf`, `kidOk_otr`, `kidOk_izl`, `kidOk_izb`, `kidOk_izr`, `kidOk_ffm`:
each call of those kinds complete with its demand (none) after every prefix of frame pointers, within its bound, by a
tree of its predicate. The callees they enter are the arm's (`kind_name_mem`).

* `arm_omKind`, `arm_spfKind`, `arm_ffmKind`, `osKindOf_plain`: the callees' kinds, by the kernel over the arms;
  `arm_rounds`: every final level has a level before it and a round.
* `kidOk_of_dtbr`: a call with no run and no demand from its callee's completeness at its words (`kidL`).
* `osKVAt_rnd`, `osKVAt_om`, `osKVAt_spf`, `osKVAt_otr` (`tailCV_getD`, `tlCl`): the Fiat-Shamir calls' values.
* `lpLast_run`: `level_positions`' returned pointer names its last state (`sqStates_eq`).
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E}
  {xs : List E} {tgt inn res : E} {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1}
  {Lin : Layout} {sqE etabs : ℕ}

/-! ## The named callees' kinds -/

/-- **Every arm's final message is a deployed `opening_message`**, with its kind. -/
theorem arm_omKind : ∀ m < 11, ((osCfg m).yrLen, 1) ∈ omDeployed ∧
    osKindOf (omName ((osCfg m).yrLen, 1)) = some (.msg (osCfg m).yrLen 1) := by
  decide +kernel

/-- A non-final level's point: a deployed `squeeze_point_from`, with its kind. -/
def spfKindB (c : OsCfg) (l : ℕ) : Bool :=
  l == c.yrLevel || decide ((osLvA c l).logCols ∈ spfDeployed) &&
    decide (osKindOf (spfName (osLvA c l).logCols) = some (.spf (osLvA c l).logCols))

theorem arm_spfKindB : ∀ m < 11, ∀ ri < 4,
    (List.range (osCfgR m ri).levels.length).all (spfKindB (osCfgR m ri)) = true := by
  decide +kernel

/-- **Every arm's non-final levels' points are deployed `squeeze_point_from`s**, with their kinds. -/
theorem arm_spfKind {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {l : ℕ} (hl : l < (osCfgR m ri).levels.length)
    (hy : l ≠ (osCfgR m ri).yrLevel) :
    (osLvA (osCfgR m ri) l).logCols ∈ spfDeployed ∧
      osKindOf (spfName (osLvA (osCfgR m ri) l).logCols) = some (.spf (osLvA (osCfgR m ri) l).logCols) := by
  have h := List.all_eq_true.mp (arm_spfKindB m hm ri hri) l (List.mem_range.mpr hl)
  simp only [spfKindB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.resolve_left hy

/-- **Every arm's final message fills `fold_final_msg`'s reads**, its closing rounds within their buffer, with its
kind. -/
theorem arm_ffmKind : ∀ m < 11, (osCfg m).yrLog ≤ yrLogCap ∧ 2 ^ (osCfg m).yrLog ≤ (osCfg m).yrLen ∧
    osKindOf (foldFinalMsgName (osCfg m).yrLog) = some (.ffm (osCfg m).yrLog) := by
  decide +kernel

theorem osKindOf_plain : osKindOf fn_idx% «plain_round» = some .plain := by decide +kernel

/-- **Every arm's final level has a level before it, and every level a round.** -/
theorem arm_rounds : ∀ m < 11, ∀ ri < 4, 1 ≤ (osCfgR m ri).yrLevel ∧
    ∀ l < (osCfgR m ri).levels.length, 1 ≤ (osLvA (osCfgR m ri) l).folds := by
  decide +kernel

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
    (osFinCVA c b own D res).getD (1 + l) [] = [osLaA own l, zeroOf (osLaA own l)] := by
  unfold osFinCVA
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega), Nat.add_comm,
    List.getElem?_cons_succ]
  simp [hl]

theorem osFinCVA_izr {c : OsCfg} {b : ℕ} {own : List (List E)} {D : ℕ → OsLvData} {res : E} {l : ℕ}
    (hl : l < c.yrLevel) :
    (osFinCVA c b own D res).getD (1 + c.yrLevel + 3 * l + 1) [] = [osLaA own l, zeroOf (osLaA own l)] := by
  unfold osFinCVA
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_range]
  rw [show 1 + c.yrLevel + 3 * l + 1 - (c.yrLevel + 1) = 3 * l + 1 by omega, ← List.getD_eq_getElem?_getD]
  exact (flat3_getD _ _ _ _ _ l hl).2.1

/-! ## The leaves -/

section Leaves

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

theorem osKVAt_izl {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.levels.length) (hy : l ≠ c.yrLevel) :
    osKVAt fs cert H name fp fps (.izl l) =
      [(H.Sp.mid l).lam (osLvA c l) (osLvStA c H.Sp l) 0, zeroOf ((H.Sp.mid l).lam (osLvA c l) (osLvStA c H.Sp l) 0)] := by
  have hp : ∀ P, (osMidWA H.own (H.Sp.withP P) l).pairs.length = (osLvA c l).folds := fun P ↦ by
    have := H.pairs_len l hl
    rwa [osPairsA, ite_eq_right hy] at this
  simp only [osKVAt, osKV, osLvCV, ite_eq_right hy, cvMid, List.append_assoc]
  rw [tailCV_append_getD (hp _)]
  simp only [commitCV, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, osLvStA_withP]
  rfl

theorem osKVAt_izb {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.yrLevel) :
    osKVAt fs cert H name fp fps (.izb l) = [osLaA H.own l, zeroOf (osLaA H.own l)] :=
  osFinCVA_izb hl

theorem osKVAt_izr {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.yrLevel) :
    osKVAt fs cert H name fp fps (.izr l) = [osLaA H.own l, zeroOf (osLaA H.own l)] :=
  osFinCVA_izr hl

end Leaves

/-- A call of `is_zero` on `x` returning `zeroOf x`, its predicate within the bound of its name. -/
theorem kidOk_iz (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) {name : FnId} {fp : ℕ} (K : OsKidK)
    (hK : K ∈ osKidKs (osCfgR m ri)) (hf : K.f (osCfgR m ri) = fn_idx% «is_zero») (hlo : ∀ p, K.lout fs cert H p = [])
    (hde : ∀ p, K.dem fs cert (osCfgR m ri) (fp + fs name) p = []) (hs : K.sig = (0, 1))
    (x : E) (hx : ∀ fps, osKVAt fs cert H name fp fps K = [x, zeroOf x])
    (hT : ∀ rd t, t.name = fn_idx% «is_zero» → armXT rd t ∧ t.total fs ≤ Bk t.name → K.T fs Bk H rd t) :
    KidOk fs cert κ Bk H name Lin fp K := by
  have hiz : fn_idx% «is_zero» ∈ osCalleeNames (osCfgR m ri) := hf ▸ kind_name_mem A.hm A.hri hK
  refine kidOk_of_dtbr K hlo hde (fun ps p ↦ ?_) (le_max_right _ _) fun rd t _ _ hn _ _ h ↦ hT rd t (hn.trans hf) h
  rw [hf]
  have hargs : (osKidD fs cert H name Lin fp K).args ps = [x] := by
    rw [osKidD_args, hx, hs]; rfl
  rw [hargs, hx, hs]
  exact (A.hnamedT _ hiz .iz osKindOf_isZero rfl [x] [zeroOf x] _ (fun _ hp ↦ by simp [OsKind.spec] at hp)
    fun _ _ _ ↦ rfl).withTotal

/-! ## The Fiat-Shamir callees' values -/

/-- The claim round `j` starts from, the rounds' words `tw` from the state `S` and the claim `cl`. -/
def tlCl (S : KeccakState) (cl : E) : List (E × E) → ℕ → E
  | _, 0 => cl
  | [], _ + 1 => cl
  | p :: rest, j + 1 => tlCl (tailState S p) ((tailRets S 0 cl p 0).getD 2 0) rest j

theorem cons_tail_getD (ts : List E) (j : ℕ) : (ts.getD 0 0 :: ts.tail).getD j 0 = ts.getD j 0 := by
  cases ts with
  | nil => cases j <;> rfl
  | cons t ts => rfl

/-- **Round `j`'s values**: its sponge's pointer, the cursor `2j` words on, its claim, then its returns from the state
after the rounds before. -/
theorem tailCV_getD : ∀ (tw : List (E × E)) (S : KeccakState) (sp cl cur : E) (ts : List E) (j : ℕ),
    j < tw.length → (tailCV tw S sp cl cur ts).getD j [] =
      [(sp :: ts).getD j 0, cur * gen ^ (2 * j), tlCl S cl tw j] ++
        tailRets ((tw.take j).foldl tailState S) (cur * gen ^ (2 * j)) (tlCl S cl tw j) (tw.getD j (0, 0))
          (ts.getD j 0)
  | [], _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | p :: rest, S, sp, cl, cur, ts, 0, _ => by
    simp [tailCV, tlCl]
  | p :: rest, S, sp, cl, cur, ts, j + 1, h => by
    have ih := tailCV_getD rest (tailState S p) (ts.getD 0 0) ((tailRets S cur cl p (ts.getD 0 0)).getD 2 0)
      (cur * gen ^ 2) ts.tail j (by simpa using h)
    have e : ts.tail.getD j 0 = ts.getD (j + 1) 0 := by cases ts <;> simp
    have e2 : (tailRets S cur cl p (ts.getD 0 0)).getD 2 0 = (tailRets S 0 cl p 0).getD 2 0 := by
      simp only [tailRets, List.getD_cons_succ, List.getD_cons_zero]
    simp only [tailCV, List.getD_cons_succ]
    rw [ih, cons_tail_getD, show cur * gen ^ 2 * gen ^ (2 * j) = cur * gen ^ (2 * (j + 1)) by ring, e, e2]
    simp only [tlCl, List.take_succ_cons, List.foldl_cons]

/-- A level's rounds' values, before its other calls'. -/
theorem tailCV_append_getD_lt {tw : List (E × E)} {j : ℕ} (hj : j < tw.length) (S : KeccakState) (sp cl cur : E)
    (ts : List E) (rest : List (List E)) :
    (tailCV tw S sp cl cur ts ++ rest).getD j [] = (tailCV tw S sp cl cur ts).getD j [] :=
  List.getD_append _ _ _ _ (by rw [tailCV_len]; exact hj)

/-- The state round `j` starts from, then the round's. -/
theorem rndSt_succ {pairs : List (E × E)} {S : KeccakState} {j : ℕ} (hj : j < pairs.length) :
    osRndStA pairs S (j + 1) = tailState (osRndStA pairs S j) (pairs.getD j (0, 0)) := by
  simp only [osRndStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hj]

/-- After its rounds a level's state is its rounds' fold. -/
theorem rndSt_all : ∀ (pairs : List (E × E)) (S : KeccakState) (cl : E),
    (tailRun pairs S cl).2.2 = osRndStA pairs S pairs.length
  | [], _, _ => rfl
  | (c0, c2) :: rest, S, cl => by
    rw [show osRndStA ((c0, c2) :: rest) S ((c0, c2) :: rest).length = osRndStA rest (tailState S (c0, c2))
      rest.length by simp [osRndStA]]
    exact rndSt_all rest _ _

section FsValues

variable {c : OsCfg} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

theorem osMidWA_pairs (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osMidWA own (Sp.withP P) l).pairs = (Sp.mid l).pairs := rfl

theorem osMidWA_aR (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osMidWA own (Sp.withP P) l).aR = if l = 0 then Sp.fs0 else (P.mid l).1 := rfl

theorem osMidWA_ts (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) (l : ℕ) :
    (osMidWA own (Sp.withP P) l).ts = (P.mid l).2.1 := rfl

theorem osFinWA_pairs (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).pairs = Sp.fin.pairs := rfl

theorem osFinWA_aR (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).aR = P.fin.1 := rfl

theorem osFinWA_ts (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).ts = P.fin.2.1 := rfl

theorem osFinWA_aF (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) (P : OsPtrs) :
    (osFinWA c b own (Sp.withP P)).aF = (P.fin.1 :: P.fin.2.1).getD Sp.fin.pairs.length 0 := rfl

/-- The sponge pointer level `l`'s round `j` reads at the frame pointers `fps`: at its first round the parameter
pointer (level `0`) or the frame run of the state entering the level, then the round before's returned run. -/
def rndSp (cert : FnId → V → ℕ) (c : OsCfg) (name : FnId) (fp : ℕ) (fs0 : E) (fps : List ℕ) (l : ℕ) : ℕ → E
  | 0 => if l = 0 ∧ l ≠ c.yrLevel then fs0 else osFrP cert c name fp (3 * l - 1)
  | j + 1 => (OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0)

/-- **Level `l`'s round `j`'s values**: its sponge's pointer, the cursor `2j` words past the level's, its claim,
then `plain_round`'s returns from the state after the rounds before. -/
theorem osKVAt_rnd {name : FnId} {fp : ℕ} {fps : List ℕ} {l j : ℕ} (hl : l < c.levels.length)
    (hj : j < (osLvA c l).folds) :
    osKVAt fs cert H name fp fps (.rnd l j) =
      [rndSp cert c name fp H.Sp.fs0 fps l j, cur * gen ^ osCurOffA c l * gen ^ (2 * j),
          tlCl (osLvStA c H.Sp l) 0 (osPairsA c H.Sp l) j] ++
        tailRets (osRndStA (osPairsA c H.Sp l) (osLvStA c H.Sp l) j) (cur * gen ^ osCurOffA c l * gen ^ (2 * j))
          (tlCl (osLvStA c H.Sp l) 0 (osPairsA c H.Sp l) j) ((osPairsA c H.Sp l).getD j (0, 0))
          ((OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0)) := by
  have hp := H.pairs_len l hl
  have hts : ((List.range (osLvA c l).folds).map fun j ↦
      (OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0)).getD j 0 =
      (OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  simp only [osKVAt, osKV, osLvCV, osLvStA_withP]
  split_ifs with hy
  · subst hy
    rw [osPairsA, ite_eq_left rfl] at hp ⊢
    simp only [cvFin]
    rw [tailCV_append_getD_lt (by exact hp ▸ hj), tailCV_getD _ _ _ _ _ _ _ (by exact hp ▸ hj)]
    simp only [osFinWA_pairs, osFinWA_aR, osFinWA_ts, osPtrsOf, osPkOf, getD_cons_range_map _ _ hj.le, hts,
      osRndStA]
    cases j <;> simp only [rndSp, ne_eq, not_true_eq_false, and_false, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]
  · rw [osPairsA, ite_eq_right hy] at hp ⊢
    simp only [cvMid, List.append_assoc]
    rw [tailCV_append_getD_lt (by exact hp ▸ hj), tailCV_getD _ _ _ _ _ _ _ (by exact hp ▸ hj)]
    simp only [osMidWA_pairs, osMidWA_aR, osMidWA_ts, osPtrsOf, osPkOf, getD_cons_range_map _ _ hj.le, hts,
      osRndStA]
    cases j <;> simp only [rndSp, hy, ne_eq, not_false_eq_true, and_true, Nat.add_one_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]

/-- **`opening_message`'s values**: the final level's last round's returned run, the cursor past the rounds,
`final_msg`; the message's challenge and lane, the returned run's pointer, the cursor past the message. -/
theorem osKVAt_om {name : FnId} {fp : ℕ} {fps : List ℕ} (hyl : c.yrLevel < c.levels.length) :
    osKVAt fs cert H name fp fps (.om c.yrLevel) =
      [rndSp cert c name fp H.Sp.fs0 fps c.yrLevel (osLvA c c.yrLevel).folds,
        MidW.cur1 (osLvA c c.yrLevel) (cur * gen ^ osCurOffA c c.yrLevel), osPtrA c (fp + fs name) 0] ++
      omRets (osMsgInA c H.Sp c.yrLevel) H.Sp.fin.poly (some H.Sp.fin.nq)
        (MidW.cur1 (osLvA c c.yrLevel) (cur * gen ^ osCurOffA c c.yrLevel)) (c.yrLen + 1)
        ((OsKidK.om c.yrLevel).ptrAt cert c (fps.getD (osMsgIx c c.yrLevel) 0)) := by
  have hp := H.pairs_len c.yrLevel hyl
  rw [osPairsA, ite_eq_left rfl] at hp
  simp only [osKVAt, osKV, osLvCV, osLvStA_withP, ↓reduceIte, cvFin]
  rw [tailCV_append_getD_len (by exact hp)]
  simp only [List.getD_cons_zero, osFinWA_aF, osPtrsOf, osPkOf, hp, getD_cons_range_map _ _ le_rfl, osMsgInA,
    ↓reduceIte]
  cases (osLvA c c.yrLevel).folds <;> simp only [rndSp, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
    Nat.add_sub_cancel] <;> rfl

/-- **`squeeze_point_from`'s values**: the root halves' output run, its challenge, the point's slot; the
returned run's pointer. -/
theorem osKVAt_spf {name : FnId} {fp : ℕ} {fps : List ℕ} {l : ℕ} (hl : l < c.levels.length) (hy : l ≠ c.yrLevel) :
    osKVAt fs cert H name fp fps (.spf l) =
      [osFrP cert c name fp (3 * l), challengeOf ((H.Sp.mid l).P1 (osLvStA c H.Sp l) 0),
        osPtrA c (fp + fs name) osIxOodA * gen ^ ((l + 1) * ligColsCap),
        (OsKidK.spf l).ptrAt cert c (fps.getD (osMsgIx c l) 0)] := by
  have hp := H.pairs_len l hl
  rw [osPairsA, ite_eq_right hy] at hp
  simp only [osKVAt, osKV, osLvCV, osLvStA_withP, ite_eq_right hy, cvMid, List.append_assoc]
  rw [tailCV_append_getD_len (by exact hp)]
  simp only [commitCV, List.cons_append, List.nil_append, List.getD_cons_zero]
  rfl

/-- **Closing round `j`'s values**, round `j` of the honest rounds. -/
theorem osKVAt_otr {name : FnId} {fp : ℕ} {fps : List ℕ} {j : ℕ} (hj : j < H.Sp.tw.length) :
    osKVAt fs cert H name fp fps (.otr j) =
      [((osPkOf fs cert c name fp fps).fin.2.2 :: (osPkOf fs cert c name fp fps).ts).getD j 0,
        cur * gen ^ osCurOffA c c.levels.length * gen ^ (2 * j),
        tlCl (H.Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c H.Sp c.yrLevel) 0) H.tcl H.Sp.tw j] ++
      tailRets (osTailStA c H.Sp j) (cur * gen ^ osCurOffA c c.levels.length * gen ^ (2 * j))
        (tlCl (H.Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c H.Sp c.yrLevel) 0) H.tcl H.Sp.tw j)
        (H.Sp.tw.getD j (0, 0)) ((osPkOf fs cert c name fp fps).ts.getD j 0) := by
  simp only [osKVAt, osKV, osTlCV]
  rw [tailCV_getD _ _ _ _ _ _ _ (show j < (H.Sp.withP _).tw.length from hj), osLvStA_withP]
  have e : ((H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))).tw.take j).foldl tailState
      ((H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))).fin.S3 (osLvA c c.yrLevel)
        (osLvStA c H.Sp c.yrLevel) 0) = osTailStA c H.Sp j := by
    simp only [osTailStA, OsSpD.withP, FinWD.S3, FinWD.S2, FinWD.S1]
    rfl
  rw [e]
  simp only [OsSpD.withP, osPtrsOf, FinWD.S3, FinWD.S2, FinWD.S1]

end FsValues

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
private theorem lpLast_held {rd : Reader} {name loop : FnId} {S d cd fp : ℕ} {t0 : E} {S0 : KeccakState} {w : ℕ → E}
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

/-- **The head's `assert_small_g_power` calls, complete with no demand.** -/
theorem kidOk_asg (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {i : ℕ} (_hi : i < 2) :
    KidOk fs cert κ Bk H name Lin fp (.asg i) := by
  have hasgN : fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) :=
    kind_name_mem A.hm A.hri (mem_osKidKs_asg _hi)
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

/-- The state an OOD point's squeezes leave: its halves' permutation's, squeezed. -/
private theorem oodPt_state (S : KeccakState) (x0 x1 : E) (m : ℕ) :
    (oodPt ⟨S, []⟩ x0 x1 (m + 1)).2.state = ((⟨commitP1 S x0 x1, []⟩ : Fs).squeezeN m).2.state := by
  have hF1e : (⟨S, []⟩ : Fs).absorbAll [x0, x1] dsObserve = ⟨S, [(x0, dsObserve), (x1, dsObserve)]⟩ := by
    simp [Fs.absorbAll, Fs.absorb, rateScalars]
  rw [oodPt, hF1e]
  rfl

/-- **Level `l`'s round `j`'s `plain_round`, complete with its run, no demand.** -/
theorem kidOk_rnd (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l j : ℕ}
    (hl : l < (osCfgR m ri).levels.length) (hj : j < (osLvA (osCfgR m ri) l).folds) :
    KidOk fs cert κ Bk H name Lin fp (.rnd l j) := by
  have hyr := arm_yr m A.hm ri
  have hy1 := (arm_rounds m A.hm ri A.hri).1
  have hf : fn_idx% «plain_round» ∈ osCalleeNames (osCfgR m ri) := kind_name_mem A.hm A.hri (mem_osKidKs_rnd hl hj)
  have hpl := H.pairs_len l hl
  have hix : OsKidK.ix (osCfgR m ri) (.rnd l j) = osLvIx (osCfgR m ri) l + j := rfl
  intro ps
  have hargs : (osKidD fs cert H name Lin fp (.rnd l j)).args ps =
      [rndSp cert (osCfgR m ri) name fp H.Sp.fs0 ps l j,
        cur * gen ^ osCurOffA (osCfgR m ri) l * gen ^ (2 * j),
        tlCl (osLvStA (osCfgR m ri) H.Sp l) 0 (osPairsA (osCfgR m ri) H.Sp l) j] := by
    rw [osKidD_args, osKVAt_rnd hl hj, hix]
    cases j with
    | zero => rfl
    | succ j =>
      simp only [rndSp]
      rw [fixK_getD (by omega)]
      rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (pr_completeAtDem A.hrf κ
    (osRndStA (osPairsA (osCfgR m ri) H.Sp l) (osLvStA (osCfgR m ri) H.Sp l) j)
    ((osPairsA (osCfgR m ri) H.Sp l).getD j (0, 0)).1 ((osPairsA (osCfgR m ri) H.Sp l).getD j (0, 0)).2 _ _ _ _
    fun p rd hlw hm ↦ ?_) fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_) (le_max_left _ _)
    fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    refine ⟨?_, ((H.named_ok _ rd (kidL_memC A hlw hm)).1 l hl).1 j hj⟩
    cases j with
    | zero =>
      simp only [rndSp, osRndStA, List.take_zero, List.foldl_nil]
      split_ifs with h0
      · rw [h0.1]
        exact (A.hLin rd hlw (memL_lin_of_lkA (kidL_mem hm).1)).2.2
      · have hl0 : 0 < l := by omega
        have h := runHeld_of_memL (kidL_mem hm).2.1
          (List.mem_map.mpr ⟨3 * l - 1, List.mem_range.mpr (by omega), rfl⟩)
        rw [osFrW, ite_eq_right (by omega), ite_eq_right (by omega), show (3 * l - 1) / 3 + 1 = l by omega] at h
        exact h.ptrAt
    | succ j =>
      have hr := (osKidKs_getD_ix (mem_osKidKs_rnd (c := osCfgR m ri) hl (j := j) (by omega))).2
      exact (runHeld_of_memL (kidL_mem hm).2.2 (osPrevL_mem (j := osLvIx (osCfgR m ri) l + j)
        (by rw [hix]; omega) hr List.mem_cons_self)).ptrAt
  · refine (osKidD_Out H name Lin fp (.rnd l j) ps p rets Lout Ldem).mpr ⟨?_, ?_, hd⟩
    · rw [hr, osKVAt_rnd hl hj, hix, fixK_getD_self]
      rfl
    · rw [hlo, OsKidK.lout, rndSt_succ (by omega)]
      rfl
  · cases hB
    exact fsT osKindOf_plain rfl (A.hnamedB _ hf (by rw [osKindOf_plain]; rfl)) hn hv hb

/-- **The final level's `opening_message`, complete with its run, no demand.** -/
theorem kidOk_om (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) :
    KidOk fs cert κ Bk H name Lin fp (.om (osCfgR m ri).yrLevel) := by
  have hyr := arm_yr m A.hm ri
  have hyl : (osCfgR m ri).yrLevel < (osCfgR m ri).levels.length := by omega
  obtain ⟨hdep, hK⟩ := arm_omKind m A.hm
  have hf : omName ((osCfgR m ri).yrLen, 1) ∈ osCalleeNames (osCfgR m ri) :=
    kind_name_mem A.hm A.hri (mem_osKidKs_om hyl rfl)
  obtain ⟨n, hn⟩ : ∃ n, (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).folds = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos ((arm_rounds m A.hm ri A.hri).2 _ hyl)).symm⟩
  have hpl : H.Sp.fin.pairs.length = n + 1 := by
    have := H.pairs_len _ hyl
    rwa [osPairsA, ite_eq_left rfl, hn] at this
  have hix : OsKidK.ix (osCfgR m ri) (.om (osCfgR m ri).yrLevel) = osMsgIx (osCfgR m ri) (osCfgR m ri).yrLevel := rfl
  have hlt : osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel + n < osMsgIx (osCfgR m ri) (osCfgR m ri).yrLevel := by
    simp only [osMsgIx, hn]; omega
  have hS : osMsgInA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel =
      osRndStA H.Sp.fin.pairs (osLvStA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel) (n + 1) := by
    rw [osMsgInA, ite_eq_left rfl, ← hpl]
    exact rndSt_all _ _ _
  intro ps
  have hargs : (osKidD fs cert H name Lin fp (.om (osCfgR m ri).yrLevel)).args ps =
      [(OsKidK.rnd (osCfgR m ri).yrLevel n).ptrAt cert (osCfgR m ri) (ps.getD (osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel + n) 0),
        MidW.cur1 (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel)
          (cur * gen ^ osCurOffA (osCfgR m ri) (osCfgR m ri).yrLevel),
        osPtrA (osCfgR m ri) (fp + fs name) 0] := by
    rw [osKidD_args, osKVAt_om hyl, hix, hn]
    simp only [rndSp]
    rw [fixK_getD hlt]
    rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (om_completeAtDem A.hrf κ hdep
    (osMsgInA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel) _ H.poly_len H.Sp.fin.nq _ _ _ _ fun p rd hlw hm ↦ ?_)
    fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_) (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    obtain ⟨-, hrd, -⟩ := (H.named_ok _ rd (kidL_memC A hlw hm)).1 _ hyl
    refine ⟨?_, hrd rfl⟩
    have hr := (osKidKs_getD_ix (mem_osKidKs_rnd (c := osCfgR m ri) hyl (j := n) (by omega))).2
    have h := runHeld_of_memL (kidL_mem hm).2.2 (osPrevL_mem (j := osLvIx (osCfgR m ri) (osCfgR m ri).yrLevel + n)
      (by rw [hix]; exact hlt) hr List.mem_cons_self)
    have e : osPairsA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel = H.Sp.fin.pairs := by
      rw [osPairsA, ite_eq_left rfl]
    rw [e] at h
    rw [hS]
    exact h
  · refine (osKidD_Out H name Lin fp (.om (osCfgR m ri).yrLevel) ps p rets Lout Ldem).mpr ⟨?_, ?_, hd⟩
    · rw [hr, osKVAt_om hyl, hix, fixK_getD_self]
      rfl
    · rw [hlo, OsKidK.lout, osMsgInA, ite_eq_left rfl]
      rfl
  · cases hB
    exact fsT hK rfl (A.hnamedB _ hf (by rw [hK]; rfl)) hn hv hb

/-- **Non-final level `l`'s `squeeze_point_from`, complete with its run, no demand.** -/
theorem kidOk_spf (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.spf l) := by
  have hyr := arm_yr m A.hm ri
  have hl' : l < (osCfgR m ri).levels.length := by omega
  have hy : l ≠ (osCfgR m ri).yrLevel := by omega
  obtain ⟨hdep, hK⟩ := arm_spfKind A.hm A.hri hl' hy
  have hf : spfName (osLvA (osCfgR m ri) l).logCols ∈ osCalleeNames (osCfgR m ri) :=
    kind_name_mem A.hm A.hri (mem_osKidKs_spf hl' hy)
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hdep
  intro ps
  have hargs : (osKidD fs cert H name Lin fp (.spf l)).args ps =
      [osFrP cert (osCfgR m ri) name fp (3 * l), challengeOf ((H.Sp.mid l).P1 (osLvStA (osCfgR m ri) H.Sp l) 0),
        osPtrA (osCfgR m ri) (fp + fs name) osIxOodA * gen ^ ((l + 1) * ligColsCap)] := by
    rw [osKidD_args, osKVAt_spf hl' hy]
    rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (spf_completeAtDem A.hrf κ hdep
    ((H.Sp.mid l).P1 (osLvStA (osCfgR m ri) H.Sp l) 0) _ _ _ _ fun p rd hlw hm ↦ ?_)
    fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_) (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    refine ⟨?_, (((H.named_ok _ rd (kidL_memC A hlw hm)).1 l hl').2.2 hy).2⟩
    have h := runHeld_of_memL (kidL_mem hm).2.1 (List.mem_map.mpr ⟨3 * l, List.mem_range.mpr (by omega), rfl⟩)
    rwa [osFrW, ite_eq_left (by omega), show 3 * l / 3 = l by omega] at h
  · refine (osKidD_Out H name Lin fp (.spf l) ps p rets Lout Ldem).mpr ⟨?_, ?_, hd⟩
    · rw [hr, osKVAt_spf hl' hy, show OsKidK.ix (osCfgR m ri) (.spf l) = osMsgIx (osCfgR m ri) l from rfl,
        fixK_getD_self]
      rfl
    · rw [hlo, OsKidK.lout]
      congr 3
      obtain ⟨k, hk⟩ : ∃ k, (osLvA (osCfgR m ri) l).logCols = k + 1 := ⟨i + 5, by omega⟩
      rw [MidW.S2s, hk, oodPt_state, Nat.add_sub_cancel]
      rfl
  · cases hB
    exact fsT hK rfl (A.hnamedB _ hf (by rw [hK]; rfl)) hn hv hb

theorem osPkOf_ts_getD {c : OsCfg} {f : FnId} {fp : ℕ} {fps : List ℕ} {j : ℕ} (hj : j < c.yrLog) :
    (osPkOf fs cert c f fp fps).ts.getD j 0 = (OsKidK.otr j).ptrAt cert c (fps.getD (osTlIx c + j) 0) := by
  simp only [osPkOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem osTailStA_succ {c : OsCfg} {Sp : OsSpD} {j : ℕ} (hj : j < Sp.tw.length) :
    osTailStA c Sp (j + 1) = osTailStepA (osTailStA c Sp j) (Sp.tw.getD j (0, 0)) := by
  simp only [osTailStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hj]

/-- **Closing round `j`'s `plain_round`, complete with its run, no demand.** -/
theorem kidOk_otr (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {j : ℕ}
    (hj : j < (osCfgR m ri).yrLog) :
    KidOk fs cert κ Bk H name Lin fp (.otr j) := by
  have hyr := arm_yr m A.hm ri
  have hyl : (osCfgR m ri).yrLevel < (osCfgR m ri).levels.length := by omega
  have hf : fn_idx% «plain_round» ∈ osCalleeNames (osCfgR m ri) := kind_name_mem A.hm A.hri (mem_osKidKs_otr hj)
  have hjt : j < H.Sp.tw.length := by rw [H.tw_len]; exact hj
  have hix : OsKidK.ix (osCfgR m ri) (.otr j) = osTlIx (osCfgR m ri) + j := rfl
  have hTl : osTlIx (osCfgR m ri) =
      osMsgIx (osCfgR m ri) (osCfgR m ri).yrLevel + 3 := by
    rw [osTlIx, ← hyr, osLvIx, ite_eq_left rfl, osMsgIx]
  have hLp : osLpIx (osCfgR m ri) (osCfgR m ri).yrLevel = osMsgIx (osCfgR m ri) (osCfgR m ri).yrLevel + 1 := rfl
  intro ps
  -- the sponge's pointer at the frame pointers before the round: `level_positions`' or the round before's
  have hsp : ∀ p, ((osPkOf fs cert (osCfgR m ri) name fp (fixK (osTlIx (osCfgR m ri) + j) ps p)).fin.2.2 ::
      (osPkOf fs cert (osCfgR m ri) name fp (fixK (osTlIx (osCfgR m ri) + j) ps p)).ts).getD j 0 =
      ((osPkOf fs cert (osCfgR m ri) name fp ps).fin.2.2 :: (osPkOf fs cert (osCfgR m ri) name fp ps).ts).getD j 0 := by
    intro p
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, osPkOf]
      rw [fixK_getD (by omega), fixK_getD (by omega)]
    | succ j =>
      rw [List.getD_cons_succ, List.getD_cons_succ, osPkOf_ts_getD (by omega), osPkOf_ts_getD (by omega),
        fixK_getD (by omega)]
  have hargs : (osKidD fs cert H name Lin fp (.otr j)).args ps =
      [((osPkOf fs cert (osCfgR m ri) name fp ps).fin.2.2 :: (osPkOf fs cert (osCfgR m ri) name fp ps).ts).getD j 0,
        cur * gen ^ osCurOffA (osCfgR m ri) (osCfgR m ri).levels.length * gen ^ (2 * j),
        tlCl (H.Sp.fin.S3 (osLvA (osCfgR m ri) (osCfgR m ri).yrLevel)
          (osLvStA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel) 0) H.tcl H.Sp.tw j] := by
    rw [osKidD_args, osKVAt_otr hjt, hix, hsp]
    rfl
  rw [hargs]
  refine CompleteAtDem.monoV (CompleteAtDem.out (pr_completeAtDem A.hrf κ (osTailStA (osCfgR m ri) H.Sp j)
    (H.Sp.tw.getD j (0, 0)).1 (H.Sp.tw.getD j (0, 0)).2 _ _ _ _ fun p rd hlw hm ↦ ?_)
    fun p rets Lout Ldem ⟨hr, hlo, hd⟩ ↦ ?_) (le_max_left _ _) fun rd t r hn hv hb _ Bk' hB ↦ ?_
  · rw [osKidD_Lin] at hm
    refine ⟨?_, (H.named_ok _ rd (kidL_memC A hlw hm)).2 j hj⟩
    have hprev := (kidL_mem hm).2.2
    cases j with
    | zero =>
      -- `level_positions`' last run, or `opening_message`'s run after one squeeze
      have hlp := (osKidKs_getD_ix (mem_osKidKs_lp hyl)).2
      have hom := (osKidKs_getD_ix (mem_osKidKs_om hyl rfl)).2
      have hsq := (armLv_ok A.hm A.hri _ hyl).2.2.2.2.2.2.1
      have hm' : MemL rd (runsS fs cert (osCfgR m ri) (osLvDA (osCfgR m ri) H.Sp) (osCfgR m ri).yrLevel
          (ps.getD (osLpIx (osCfgR m ri) (osCfgR m ri).yrLevel) 0)) := fun q hq ↦
        hprev q (osPrevL_mem (by simp only [OsKidK.ix]; omega) hlp hq)
      have e0 : osTailStA (osCfgR m ri) H.Sp 0 = ((⟨(osLvDA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel).S, []⟩ : Fs).squeezeN
          ((osLvA (osCfgR m ri) (osCfgR m ri).yrLevel).squeezes - 1)).2.state := by
        simp only [osTailStA, List.take_zero, List.foldl_nil, osLvDA, ↓reduceIte, FinWD.S3, sqStateD_eq, sqStates_eq]
      have hS1 : osMsgOutA (osCfgR m ri) H.Sp = (osLvDA (osCfgR m ri) H.Sp (osCfgR m ri).yrLevel).S := by
        simp only [osMsgOutA, osLvDA, ↓reduceIte]
      rw [e0, List.getD_cons_zero]
      exact (lpLast_held hsq hm' fun _ ↦ hS1 ▸ runHeld_of_memL hprev
        (osPrevL_mem (j := osMsgIx (osCfgR m ri) (osCfgR m ri).yrLevel) (by simp only [OsKidK.ix]; omega) hom
          List.mem_cons_self)).ptrAt
    | succ j =>
      have hot := (osKidKs_getD_ix (mem_osKidKs_otr (c := osCfgR m ri) (j := j) (by omega))).2
      rw [List.getD_cons_succ, osPkOf_ts_getD (by omega)]
      exact (runHeld_of_memL hprev (osPrevL_mem (j := osTlIx (osCfgR m ri) + j) (by simp only [OsKidK.ix]; omega) hot
        List.mem_cons_self)).ptrAt
  · refine (osKidD_Out H name Lin fp (.otr j) ps p rets Lout Ldem).mpr ⟨?_, ?_, hd⟩
    · rw [hr, osKVAt_otr hjt, osPkOf_ts_getD hj, hix, fixK_getD_self]
      rfl
    · rw [hlo, OsKidK.lout, osTailStA_succ hjt]
      rfl
  · cases hB
    exact fsT osKindOf_plain rfl (A.hnamedB _ hf (by rw [osKindOf_plain]; rfl)) hn hv hb

/-- **Non-final level `l`'s `is_zero` of `λ`, complete with no demand.** -/
theorem kidOk_izl (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izl l) := by
  have hyr := arm_yr m A.hm ri
  have hl' : l < (osCfgR m ri).levels.length := by omega
  have hy : l ≠ (osCfgR m ri).yrLevel := by omega
  exact kidOk_iz A (.izl l) (mem_osKidKs_lv hl' (by simp [osLvKs, hy])) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _
    (fun _ ↦ osKVAt_izl hl' hy) fun rd t hn h Bk' hB ↦ by
      cases hB
      exact ⟨⟨fun hne ↦ absurd hn hne, h.1⟩, h.2⟩

/-- **The finish's basis row `l`'s `is_zero`, complete with no demand.** -/
theorem kidOk_izb (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izb l) :=
  kidOk_iz A (.izb l) (mem_osKidKs_izb hl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _ (fun _ ↦ osKVAt_izb hl)
    fun rd t _ h Bk' hB ↦ by
      cases hB
      exact h

/-- **Non-final level `l`'s residual's `is_zero`, complete with no demand.** -/
theorem kidOk_izr (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) {l : ℕ}
    (hl : l < (osCfgR m ri).yrLevel) :
    KidOk fs cert κ Bk H name Lin fp (.izr l) :=
  kidOk_iz A (.izr l) (mem_osKidKs_res hl (by simp)) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) rfl _ (fun _ ↦ osKVAt_izr hl)
    fun rd t _ h Bk' hB ↦ by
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
  have hSL := osSizesL_length (osCfgR m ri)
  have hf := kind_name_mem A.hm A.hri (mem_osKidKs_ffm (c := osCfgR m ri))
  have hv : ∀ fps, osKVAt fs cert H name fp fps .ffm =
      [osPtrA (osCfgR m ri) (fp + fs name) 0, osPtrA (osCfgR m ri) (fp + fs name) osIxTchA, res] :=
    fun _ ↦ rfl
  refine kidOk_of_dtbr .ffm (fun _ ↦ rfl) (fun _ ↦ rfl) (T0 := fun rd t ↦ armXT rd t ∧ t.total fs ≤ Bk t.name)
    (fun ps p ↦ ?_) (le_max_right _ _) fun rd t _ _ _ _ _ h Bk' hB ↦ ?_
  · have hargs : (osKidD fs cert H name Lin fp .ffm).args ps =
        [osPtrA (osCfgR m ri) (fp + fs name) 0, osPtrA (osCfgR m ri) (fp + fs name) osIxTchA] := by
      rw [osKidD_args, hv]; rfl
    rw [hargs, hv]
    refine (A.hnamedT _ hf _ hK rfl _ [res] _ (fun q hq t ht ↦ ?_) fun rd hl hm ↦ ?_).withTotal
    · simp only [OsKind.spec, foldFinalSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at ht
      · have h0 : (H.own.getD 0 []).length = (osCfgR m ri).yrLen := by
          rw [forall₂_getD_len H.own_len (by omega)]; rfl
        have ht' : t < (H.own.getD 0 []).length := by
          rw [h0]; exact lt_of_lt_of_le ht h2y'
        exact ⟨_, limb_ofK_addr _ t, kidL_region (regionL_lkA_buf hlen (by omega) (by decide) ht')⟩
      · have htc : osIxTchA < (osSizesL (osCfgR m ri)).length := by simp only [osIxTchA]; omega
        have h1 : (H.own.getD osIxTchA []).length = yrLogCap := by
          rw [forall₂_getD_len H.own_len htc, show osIxTchA = 9 + 1 from rfl, osSizesL_hi _ 1]
          rfl
        have ht' : t < (H.own.getD osIxTchA []).length := by
          rw [h1]; exact lt_of_lt_of_le ht hyl'
        exact ⟨_, limb_ofK_addr _ t, kidL_region (regionL_lkA_buf hlen htc
          (by simp only [osIxTchA, osIxQposA]; omega) ht')⟩
    · have hk := (kidL_mem hm).1
      exact H.ffm_ok _ rd ⟨(A.hLin rd hl (memL_lin_of_lkA hk)).1, osMemA_of_lk hlen hk⟩
  · cases hB
    exact h

end
end LeanVM.Guest.B1.Arm
