module

public import LeanVM.Guest.Fast.XmssTables
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.Common
public import LeanVM.Guest.B1.Sig.XmssSegT
public import LeanVM.Guest.B1.Sig.XmssScheme
public import LeanVM.Guest.Fast.XmssTablesCheck
public import LeanVM.Guest.B1.Sig.XmssSegSound
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«main_loop2»

/-!
# leanXMSS's signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2`
(`B1/Sig/XmssSegT.lean`: `xSeg`), so a signature is read off an iteration's frame `σ`, at the
cells the template gives:

* the leaf index from the four windows' dispatches: window `w`'s word `σ (sWin w) = g^k`,
  `k < 256` its `8` bits (`lxIndex`);
* the randomizer `ρ` (`lxRhoCell`); chain `4p + r`'s start in the arm `k` group `p`'s dispatch
  takes (its digit word `σ (.n (lxDigitBase + p)) = g^k`), at the group's base (`lxGroupBase`)
  plus its offset off the literal tables (`lxFold`, `lxRest`, `Fast/XmssTables.lean`); level `l`'s
  sibling in the arm window `l / 8` takes (`lxArmBase`, `lxSibAt`: arm `0` holds the window's
  output, the other arms one size).

`xmssSigOfA T σ` reads it off the tables `T` as arrays (`XmssTabs`: the lanes of `g^k` and the
chain-start tables), built once by the caller (`xmssTabs`); each dispatch's exponent is read once
off the lanes (`logGTWith`).

**`xmssSigOfN_eq`**: the reader is `xmssSigOf` (`B1/Sig/XmssSegSound.lean`), the signature the
check's soundness reads: the arms' bases are numbers relative to their group's (`armBase_eq`,
`lxArmOff_add`), the groups' bases `lxGroupBase` (`sSt_vb`), the chain starts the tables'
(`sStart_eq`, the tables checked in `Fast/XmssTablesCheck.lean`), the path's arms one size apart
after arm `0` (`lxArmB_zero`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1.Sig

@[expose] public section

/-- leanXMSS's tables, as arrays: the lanes of `g^k` (`gLanes`), the chain starts of group `0`
and of groups `1` to `15` (`lxFold`, `lxRest`). -/
structure XmssTabs where
  lanes : List ℕ
  fold : Array (Array ℕ)
  rest : Array (Array ℕ)

/-- **leanXMSS's tables**, built from the literals. -/
def xmssTabs : XmssTabs := ⟨gLanes, tabA lxFold, tabA lxRest⟩

/-- The randomizer's cell (`sRho`). -/
def lxRhoCell : ℕ := (val% «main_loop2» "rho")

/-- The first digit word (`sCw`'s `dg`). -/
def lxDigitBase : ℕ := (val% «main_loop2» "groups[0]")

/-- Group `p`'s base, the groups' first at `vb0`: group `0` takes `3470` values, the others
`4109`. -/
def lxGroupBase (vb0 p : ℕ) : ℕ := if p = 0 then vb0 else vb0 + 3470 + 4109 * (p - 1)

/-- Group `p`'s table of chain starts. -/
def lxGroupTab (T : XmssTabs) (p : ℕ) : Array (Array ℕ) := if p = 0 then T.fold else T.rest

/-- The arms the `16` dispatches take, their digit words from `dg`. -/
def lxArmsTaken (lanes : List ℕ) (σ : Val) (dg : ℕ) : List ℕ :=
  (List.range 16).map fun p ↦ logGTWith lanes (σ (.n (dg + p))) 256

/-- Chain `i`'s start cell, the arms taken `ks`, the groups from `vb0`. -/
def lxChainCell (T : XmssTabs) (ks : List ℕ) (vb0 i : ℕ) : ℕ :=
  lxGroupBase vb0 (i / 4) + offAtA (lxGroupTab T (i / 4)) (i % 4) (ks.getD (i / 4) 0)

/-- Window `w`'s base (`lxWindowT`'s). -/
def lxWinBase (w : ℕ) : ℕ :=
  if w = 0 then 65408 else if w = 1 then 77700 else if w = 2 then 89992 else 102284

/-- Arm `k`'s base in window `w`: arm `0` from the window's base plus `5`, its size `47` (`32` in
the top window), the others `48` (`31`). -/
def lxArmBase (w k : ℕ) : ℕ :=
  lxWinBase w + 5 +
    (if k = 0 then 0 else (if w = 3 then 32 else 47) + (if w = 3 then 31 else 48) * (k - 1))

/-- Level `r`'s hinted sibling in arm `k` of window `w`: levels `6` values apart (`4` in the
top window), the sibling the level's fourth value (its first in the top window, the last level's
third elsewhere). -/
def lxSibAt (w k r : ℕ) : ℕ :=
  if w = 3 then lxArmBase w k + 4 * r
  else if r = 7 then lxArmBase w k + 6 * r + 2 else lxArmBase w k + 6 * r + 3

/-- The leaf index from the windows' arms `kw` (`lxIndex`), below `2^32`. -/
def lxLeafOf (kw : List ℕ) : ℕ :=
  (kw.getD 0 0 + 256 * kw.getD 1 0 + 65536 * kw.getD 2 0 + 16777216 * kw.getD 3 0) % 2 ^ 32

theorem lxLeafOf_lt (kw : List ℕ) :
    lxLeafOf kw < LeanXmss.lifetime :=
  Nat.mod_lt _ (by norm_num)

/-- **The leanXMSS signature `main_loop2`'s iteration checks, off the tables `T`**, from its frame. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) : LeanXmss.SignatureFields :=
  let kw := (List.range 4).map fun w ↦ logGTWith T.lanes (σ (.n ((val% «main_loop2» "windows[0]") + w))) 256
  let ks := lxArmsTaken T.lanes σ lxDigitBase
  ⟨⟨lxLeafOf kw, lxLeafOf_lt kw⟩, xv (σ (.n lxRhoCell)),
    fun i ↦ xv (σ (.n (lxChainCell T ks (lxDigitBase + 75) i.val))),
    fun l ↦ xv (σ (.n (lxSibAt (l.val / 8) (kw.getD (l.val / 8) 0) (l.val % 8))))⟩

/-- **The leanXMSS signature `main_loop2`'s iteration checks**, off the tables built. -/
def xmssSigOfN (σ : Val) : LeanXmss.SignatureFields := xmssSigOfA xmssTabs σ

/-! ## The reader is `xmssSigOf` -/

theorem walksT_snd (W : WotsT) (slots : ℕ → ℕ → ℕ) (first k : ℕ) (stride : ℕ → ℕ) :
    ∀ m r b, (walksT W slots first k stride m r b).2 = walkBase stride k r m b
  | 0, _, _ => rfl
  | m + 1, r, b => by
      simp only [walksT_succ, walkBase]
      exact walksT_snd W slots first k stride m (r + 1) _

theorem walkBase_add (stride : ℕ → ℕ) (k : ℕ) :
    ∀ r j b c, walkBase stride k r j (b + c) = walkBase stride k r j b + c
  | _, 0, _, _ => rfl
  | r, j + 1, b, c => by
      simp only [walkBase]
      rw [show b + c + walkSize (stride r) (k / 4 ^ r % 4) = b + walkSize (stride r) (k / 4 ^ r % 4) + c by
        omega]
      exact walkBase_add stride k (r + 1) j _ c

theorem lxArmNext_add (s : ℕ → ℕ) (n : ℕ) (fold : Bool) (k b c : ℕ) :
    lxArmNext s n fold k (b + c) = lxArmNext s n fold k b + c := by
  simp only [lxArmNext, walkBase_add]
  split_ifs <;> omega

theorem lxArmOff_add (s : ℕ → ℕ) (n : ℕ) (fold : Bool) :
    ∀ k j b c, lxArmOff s n fold k j (b + c) = lxArmOff s n fold k j b + c
  | _, 0, _, _ => rfl
  | k, j + 1, b, c => by
      simp only [lxArmOff, lxArmNext_add]
      exact lxArmOff_add s n fold (k + 1) j _ c

theorem armT_next (W : WotsT) (slots : ℕ → ℕ → ℕ) (first n : ℕ) (fold : Bool)
    (prodIn encIn prodOut encOut : V) (k b : ℕ) :
    (if k = 0 then (armT W slots first n fold prodIn encIn prodOut encOut k b).2 + 2
      else (armT W slots first n fold prodIn encIn prodOut encOut k b).2) =
      lxArmNext (fun r ↦ W.size (first + r)) n fold k b := by
  have hs : armStride W first k = fun r ↦ if k = 0 then W.size (first + r) + 1 else W.size (first + r) :=
    rfl
  unfold armT lxArmNext
  rw [hs]
  dsimp only
  cases fold <;> split_ifs <;> simp_all [walksT_snd]

theorem armBase_eq (W : WotsT) (slots : ℕ → ℕ → ℕ) (first n : ℕ) (fold : Bool)
    (prodIn encIn prodOut encOut : V) :
    ∀ k j b, armBase W slots first n fold prodIn encIn prodOut encOut k j b =
      lxArmOff (fun r ↦ W.size (first + r)) n fold k j b
  | _, 0, _ => rfl
  | k, j + 1, b => by
      rw [armBase, lxArmOff, armT_next]
      exact armBase_eq W slots first n fold prodIn encIn prodOut encOut (k + 1) j _

theorem armsT_snd (W : WotsT) (slots : ℕ → ℕ → ℕ) (first n : ℕ) (fold : Bool)
    (prodIn encIn prodOut encOut : V) :
    ∀ m k b, (armsT W slots first n fold prodIn encIn prodOut encOut m k b).2 =
      armBase W slots first n fold prodIn encIn prodOut encOut k m b
  | 0, _, _ => rfl
  | m + 1, k, b => by
      simp only [armsT, armBase]
      exact armsT_snd W slots first n fold prodIn encIn prodOut encOut m (k + 1) _

/-- The sizes of group `p`'s chains' steps are the table's. -/
theorem lxSizes_eq (p : ℕ) : (fun r ↦ sSize (4 * p + r)) = lxSizes (p == 0) := by
  funext r
  rcases p with _ | p
  · simp [lxSizes]
  · simp [lxSizes, sSize]

theorem chainOff_eq (W : WotsT) (first : ℕ) :
    ∀ r, chainOff W first r = lxChainOff (fun r ↦ W.size (first + r)) r
  | 0 => rfl
  | r + 1 => by rw [chainOff, lxChainOff, chainOff_eq W first r]; rfl

/-- **The groups' bases**: group `0` takes `3470` values, the others `4109`. -/
theorem sSt_vb {W : WotsT} (hW : W.size = sSize) (vb0 : ℕ) :
    ∀ p ≤ 16, (sSt W vb0 p).2.2 = lxGroupBase vb0 p
  | 0, _ => by simp [sSt, lxGroupBase]
  | p + 1, hp => by
      have ih := sSt_vb hW vb0 p (by omega)
      have hsz : (fun r ↦ W.size (4 * p + r)) = lxSizes (p == 0) := by rw [hW]; exact lxSizes_eq p
      simp only [sSt, groupArmsT, armsT_snd, ih, show (4 : ℕ) ^ 4 = 256 from rfl]
      rw [armBase_eq, hsz, show lxGroupBase vb0 p + 6 = 6 + lxGroupBase vb0 p by omega, lxArmOff_add]
      rcases p with _ | p
      · rw [show ((0 : ℕ) == 0) = true from rfl, lxGroup0_size]
        simp [lxGroupBase]
        omega
      · have hb : (p + 1 == 0) = false := rfl
        rw [hb, lxGroup_size]
        simp [lxGroupBase]
        omega

/-- Group `p`'s table of chain starts. -/
def lxTabOf (p : ℕ) : List (List ℕ) := if p = 0 then lxFold else lxRest

theorem lxTabOf_eq (p : ℕ) : lxTabOf p = lxRows 4 (p == 0) := by
  rcases p with _ | p
  · exact lxFold_eq
  · exact lxRest_eq

theorem lxRowAux_getD (s : ℕ → ℕ) (n : ℕ) (fold : Bool) (r : ℕ) :
    ∀ m k a j, j < m →
      (lxRowAux s n fold r m k a).getD j 0 = lxStartRel s fold (k + j) (lxArmOff s n fold k j a) r
  | 0, _, _, _, h => absurd h (by omega)
  | m + 1, k, a, 0, _ => by simp [lxRowAux, lxArmOff]
  | m + 1, k, a, j + 1, h => by
      simp only [lxRowAux, List.getD_cons_succ, lxArmOff]
      rw [lxRowAux_getD s n fold r m (k + 1) _ j (by omega), show k + 1 + j = k + (j + 1) by omega]

theorem offAt_lxRows {n : ℕ} {fold : Bool} {r k : ℕ} (hr : r < n) (hk : k < 256) :
    offAt (lxRows n fold) r k =
      lxStartRel (lxSizes fold) fold k (lxArmOff (lxSizes fold) n fold 0 k 6) r := by
  unfold offAt lxRows
  have h1 : ((List.range n).map fun r ↦ lxRowAux (lxSizes fold) n fold r 256 0 6).getD r [] =
      lxRowAux (lxSizes fold) n fold r 256 0 6 := by
    simp [List.getD_eq_getElem?_getD, hr]
  rw [h1, lxRowAux_getD (lxSizes fold) n fold r 256 0 6 k hk, Nat.zero_add]

theorem armStart_cell {W : WotsT} (hW : W.size = sSize) (vb0 p r k : ℕ) (hp : p ≤ 16) :
    armStart W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) (p == 0) k
      (armBase W (slotsT W (4 * p) (p == 0) (sSt W vb0 p).2.2) (4 * p) 4 (p == 0) (sSt W vb0 p).1
        (sSt W vb0 p).2.1 (prodT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2)
        (encT W (4 * p) (p == 0) 4 (sSt W vb0 p).2.2) 0 k ((sSt W vb0 p).2.2 + 6)) r =
      .n (lxGroupBase vb0 p + lxStartRel (lxSizes (p == 0)) (p == 0) k
        (lxArmOff (lxSizes (p == 0)) 4 (p == 0) 0 k 6) r) := by
  have hsz : (fun r ↦ W.size (4 * p + r)) = lxSizes (p == 0) := by rw [hW]; exact lxSizes_eq p
  have hsr : ∀ t, W.size (4 * p + t) = lxSizes (p == 0) t := fun t ↦ congrFun hsz t
  have hst : armStride W (4 * p) k =
      fun r ↦ if k = 0 then lxSizes (p == 0) r + 1 else lxSizes (p == 0) r := by
    funext t
    show (if k = 0 then W.size (4 * p + t) + 1 else W.size (4 * p + t)) = _
    rw [hsr t]
  have hco : chainOff W (4 * p) r = lxChainOff (lxSizes (p == 0)) r := by
    rw [← hsz]; exact chainOff_eq W (4 * p) r
  rw [armBase_eq, hsz, sSt_vb hW vb0 p hp,
    show lxGroupBase vb0 p + 6 = 6 + lxGroupBase vb0 p by omega, lxArmOff_add]
  unfold armStart walkStartV lxStartRel slotsT groupStart
  rw [hst, hco, hsr r]
  generalize lxArmOff (lxSizes (p == 0)) 4 (p == 0) 0 k 6 = A
  generalize lxGroupBase vb0 p = G
  generalize (p == 0) = fold
  split_ifs <;> congr 1 <;> (try rw [walkBase_add]) <;> omega

/-- **Chain `i`'s start cell** is its group's base plus the table's offset. -/
theorem sStart_eq {W : WotsT} (hW : W.size = sSize) (σ : Val) (dg vb0 i : ℕ) (hi : i < 64) :
    sStart W σ dg vb0 i =
      .n (lxGroupBase vb0 (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) (sK σ dg (i / 4))) := by
  have hk : sK σ dg (i / 4) < 256 := sK_lt σ dg _
  rw [lxTabOf_eq, offAt_lxRows (Nat.mod_lt i (by norm_num)) hk]
  exact armStart_cell hW vb0 (i / 4) (i % 4) _ (by omega)

theorem lxArmSize_pos (w k : ℕ) (hk : k ≠ 0) : lxArmSize w k = lxArmSize w 1 := by
  simp [lxArmSize, hk]

theorem lxArmB_succ (w : ℕ) : ∀ j k b, k ≠ 0 → lxArmB w k j b = b + lxArmSize w 1 * j
  | 0, _, b, _ => by simp [lxArmB]
  | j + 1, k, b, hk => by
      rw [lxArmB, lxArmB_succ w j (k + 1) _ (by omega), lxArmSize_pos w k hk]
      ring

/-- **Arm `k`'s base in window `w`** (`lxArmB`'s, from the window's base). -/
theorem lxArmB_zero {w : ℕ} (hw : w < 4) (k : ℕ) :
    lxArmB w 0 k (lxWinBase w + 5) = lxArmBase w k := by
  rcases k with _ | j
  · simp [lxArmB, lxArmBase]
  · rw [lxArmB, lxArmB_succ w j 1 _ one_ne_zero]
    unfold lxArmBase lxArmSize lxStride lxLastNext
    interval_cases w <;> simp <;> ring

theorem lxSibF_eq (σ : Val) {w : ℕ} (hw : w < 4) (k r : ℕ) {b : ℕ} (hb : b = lxWinBase w) :
    lxSibF σ w (lxArmB w 0 k (b + 5)) r = σ (.n (lxSibAt w k r)) := by
  subst hb
  rw [lxArmB_zero hw]
  unfold lxSibF lxSibCell lxStride lxSibAt
  congr 2
  split_ifs <;> omega

/-- Window `w`'s base is the reader's. -/
theorem sWinIn_base {w : ℕ} (hw : w < 4) : (sWinIn (val% «main_loop2» "rho") w).1 = lxWinBase w := by
  have h := lxWinBases
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  interval_cases w
  exacts [h0, h1, h2, h3]

/-- Level `l`'s sibling cell. -/
theorem sSibAt_eq (σ : Val) {l : ℕ} (hl : l < 32) :
    sSibAt σ (val% «main_loop2» "rho") l = σ (.n (lxSibAt (l / 8) (sKw σ (l / 8)) (l % 8))) :=
  lxSibF_eq σ (by omega) _ _ (sWinIn_base (by omega))

theorem kw_getD (σ : Val) {w : ℕ} (hw : w < 4) :
    ((List.range 4).map fun w ↦ logGTWith gLanes (σ (.n ((val% «main_loop2» "windows[0]") + w))) 256).getD w 0 = sKw σ w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  simp only [Option.map_some, Option.getD_some]
  rw [logGTWith_gLanes, ← logG_eq_logGT _ (le_refl _)]
  rfl

theorem lxArmsTaken_getD (σ : Val) (dg : ℕ) {p : ℕ} (hp : p < 16) :
    (lxArmsTaken gLanes σ dg).getD p 0 = sK σ dg p := by
  unfold lxArmsTaken
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hp]
  simp only [Option.map_some, Option.getD_some]
  rw [logGTWith_gLanes, ← logG_eq_logGT _ (le_refl _)]
  rfl

theorem lxGroupTab_eq (p : ℕ) : lxGroupTab xmssTabs p = tabA (lxTabOf p) := by
  unfold lxGroupTab lxTabOf xmssTabs
  split_ifs <;> rfl

/-- **The reader is `xmssSigOf`**: off the tables built, the leanXMSS signature `main_loop2`'s
iteration checks is the one its soundness reads (`B1/Sig/XmssSegSound.lean`). -/
theorem xmssSigOfN_eq (σ : Val) : xmssSigOfN σ = xmssSigOf σ := by
  unfold xmssSigOfN xmssSigOfA xmssSigOf
  dsimp only
  rw [LeanXmss.SignatureFields.mk.injEq]
  refine ⟨Fin.ext ?_, rfl, funext fun i ↦ ?_, funext fun l ↦ ?_⟩
  · show lxLeafOf _ = lxIndex (sKw σ)
    have hlt := lxIndex_lt (k := sKw σ) (fun w _ ↦ sKw_lt σ w)
    unfold lxIndex at hlt ⊢
    unfold lxLeafOf
    simp only [xmssTabs]
    rw [kw_getD σ (by norm_num : 0 < 4), kw_getD σ (by norm_num : 1 < 4),
      kw_getD σ (by norm_num : 2 < 4), kw_getD σ (by norm_num : 3 < 4)]
    exact Nat.mod_eq_of_lt hlt
  · have hi : i.val < 64 := i.isLt
    rw [sStart_eq (W := sW (val% «main_loop2» "rho")) rfl σ _ _ i.val hi]
    unfold lxChainCell
    rw [lxGroupTab_eq, offAtA_tabA]
    simp only [xmssTabs]
    rw [lxArmsTaken_getD σ _ (by omega)]
    rfl
  · have hl : l.val < 32 := l.isLt
    simp only [xmssTabs]
    rw [sSibAt_eq σ hl, kw_getD σ (by omega)]

end
end LeanVM.Guest.Fast
