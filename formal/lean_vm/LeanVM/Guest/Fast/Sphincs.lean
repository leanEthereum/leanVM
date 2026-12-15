module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Fast.Owns

/-!
# leanSPHINCS's claim pointer and signature reader, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop3` and calls `sp_layer` once
a layer, so what soundness reads (`B1/Sig/SphincsSig.lean`) is read off an iteration's valuation `σ`
and the three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop3` that owns it in the link's map, each name of `sp_layer`'s (`LName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`), entry `j` owning the name `spWordName j`, `slWordName j`:

* `words`, `main_loop3`'s: the randomizer's `rnd 0`, `rnd 1` (entries `0`, `1`), each FORS tree's
  secret `fsec ch 0..1` (`2 + 2 ch`) and siblings `fsib ch 0..19` (`36 + 20 ch`), each layer's
  siblings `sib l k` (`376 + 10 l + k`), the claim's hint `h 0..4` (`436` to `440`), and the
  names layer `l`'s call's words read (`spLayerArgs`, `spLayerRetNames`, `spNameIdx`): the
  index's pieces `hx 0..13` (`441` to `454`), `signed l j` (`455 + 2 l + j`), `bb` (`461`),
  `edge 2..7` (`460 + j`), `leaf l j` (`468 + 2 l + j`), then the claim's pointer `signer` (`474`);
* `layer`, `sp_layer`'s: the digits `dig 0..39` (`0` to `39`), the counter's bytes `ctr 0..3`
  (`40` to `43`), the grid's last cell's parts `lo`, `lw` (`44`, `45`) and hinted cells `st 1..47`
  (`45 + k`), the first two chains' ends `vals 0..3` (`93` to `96`) and the chains' hinted starts
  `start 0..79` (`97` to `176`, chain `i`'s at `2 i` and `2 i + 1`).

`spSigOfA T σ τ` is `spSigOf` of the maps' names (`spSigOfA_eq`); the reader reads layer `l`'s
frame at its call's words off `σ` (`spLayerArgsA`, `spLayerRetsA`: the call's terms evaluated at the
names read, `spLayerArgsA_eq`). The claim is the five cells at the pointer `spSignerA`.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Sig

@[expose] public section

/-- leanSPHINCS's owner tables, as arrays, and the lanes of `g^k`. -/
structure SpTabs where
  lanes : List ℕ
  words : Array ℕ
  layer : Array ℕ

/-! ## The tables' layout -/

/-- The entry of FORS tree `ch`'s secret cell `j`. -/
def spFsecIdx (ch j : ℕ) : ℕ := 2 + 2 * ch + j
/-- The entry of FORS tree `ch`'s sibling cell `k`. -/
def spFsibIdx (ch k : ℕ) : ℕ := 36 + 20 * ch + k
/-- The entry of layer `l`'s sibling cell `k`. -/
def spSibIdx (l k : ℕ) : ℕ := 376 + 10 * l + k
/-- The entry of the claim's pointer. -/
def spSignerIdx : ℕ := 474
/-- The number of `words`' entries. -/
def spWordsSize : ℕ := 475

theorem ite_of_cond {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_of_not_cond {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

/-- The branches of `spWordName` or `slWordName`, taken by `omega`. -/
local macro "branches" : tactic =>
  `(tactic| simp (disch := omega) only [ite_of_cond, ite_of_not_cond])

/-- The name of `words`' entry `j`. -/
def spWordName (j : ℕ) : Option SphName :=
  if j < 2 then some (.rnd j)
  else if j < 36 then some (.fsec ((j - 2) / 2) ((j - 2) % 2))
  else if j < 376 then some (.fsib ((j - 36) / 20) ((j - 36) % 20))
  else if j < 396 then some (.sib ((j - 376) / 10) ((j - 376) % 10))
  else if j < 436 then some (.sib 2 (j - 396))
  else if j < 441 then some (.h (j - 436))
  else if j < 455 then some (.hx (j - 441))
  else if j < 461 then some (.signed ((j - 455) / 2) ((j - 455) % 2))
  else if j = 461 then some .bb
  else if j < 468 then some (.edge (j - 460))
  else if j < 474 then some (.leaf ((j - 468) / 2) ((j - 468) % 2))
  else if j = 474 then some .signer
  else none

/-- The number of the key grid's cells but the first: `st 1..47` hinted, the last from `lo` and
`lw`. -/
def slGridN : ℕ := 48

theorem slGridN_eq : slGridN = spLast - gridStart := by decide

/-- The entry of the chains' start cell `k`. -/
def slStartIdx (k : ℕ) : ℕ := 97 + k
/-- The number of `layer`'s entries. -/
def slWordsSize : ℕ := slStartIdx 80

/-- The name of `layer`'s entry `j`. -/
def slWordName (j : ℕ) : Option LName :=
  if j < 40 then some (.dig j) else if j < 44 then some (.ctr (j - 40))
  else if j = 44 then some .lo else if j = 45 then some .lw
  else if j < 93 then some (.st (j - 45)) else if j < 97 then some (.vals (j - 93))
  else if j < slWordsSize then some (.start (j - 97))
  else none

/-- The entry of a name layer `l`'s call's words read, if the table holds it. -/
def spNameIdx : SphName → Option ℕ
  | .h i => if i < 5 then some (436 + i) else none
  | .hx j => if j < 14 then some (441 + j) else none
  | .signed l j => if l < 3 ∧ j < 2 then some (455 + 2 * l + j) else none
  | .bb => some 461
  | .edge j => if 2 ≤ j ∧ j < 8 then some (460 + j) else none
  | .leaf l j => if l < 3 ∧ j < 2 then some (468 + 2 * l + j) else none
  | _ => none

theorem spNameIdx_spec {x : SphName} {j : ℕ} (h : spNameIdx x = some j) :
    j < spWordsSize ∧ spWordName j = some x := by
  cases x <;> simp only [spNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case h i =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
    unfold spWordName; branches; simp only [Option.some.injEq, SphName.h.injEq]; omega⟩
  case hx i =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
    unfold spWordName; branches; simp only [Option.some.injEq, SphName.hx.injEq]; omega⟩
  case signed l i =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
    unfold spWordName; branches; simp only [Option.some.injEq, SphName.signed.injEq]; omega⟩
  case edge i =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
    unfold spWordName; branches; simp only [Option.some.injEq, SphName.edge.injEq]; omega⟩
  case leaf l i =>
    obtain ⟨hx, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
    unfold spWordName; branches; simp only [Option.some.injEq, SphName.leaf.injEq]; omega⟩
  case bb => subst h; exact ⟨by decide, by decide⟩

/-- Layer `l`'s call's words read only names the table holds. -/
theorem spLayer_names {l : ℕ} (hl : l < 3) :
    (∀ t ∈ spLayerArgs l, ∀ x ∈ tmNames t, (spNameIdx x).isSome) ∧
      ∀ x ∈ spLayerRetNames l, (spNameIdx x).isSome := by
  have h : ∀ l < 3, ((spLayerArgs l).all fun t ↦ (tmNames t).all fun x ↦ (spNameIdx x).isSome) &&
      (spLayerRetNames l).all (fun x ↦ (spNameIdx x).isSome) = true := by decide
  have h' := h l hl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1, h'.2⟩

/-! ## The readers -/

/-- The word at the value `T.words[j]`. -/
def spWordA (T : SpTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The word at the value `T.layer[j]`, off a layer's frame `τ`. -/
def slWordA (T : SpTabs) (τ : Val) (j : ℕ) : E := τ (.n (T.layer.getD j 0))

/-- **The claim's pointer** `main_loop3`'s check reads its five cells from. -/
def spSignerA (T : SpTabs) (σ : Val) : E := spWordA T σ spSignerIdx

/-- The word of a name of `main_loop3`'s the table holds, off its frame (`0` for another). -/
def spNameA (T : SpTabs) (σ : Val) (x : SphName) : E :=
  match spNameIdx x with
  | some j => spWordA T σ j
  | none => 0

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerRetNames l).map (spNameA T σ)

/-- `R`'s bytes: `rnd[0]`'s sixteen, then the four bytes of `rnd[1]`'s limb. -/
def spRandBytesA (T : SpTabs) (σ : Val) : List UInt8 :=
  Value.Keccak.cellBytes (spWordA T σ 0) ++ (K.toBytes ((spWordA T σ 1).limb 0)).take 4

/-- In a layer's call, chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ := logGTWith T.lanes (slWordA T τ i) 16

/-- The entry of a layer's grid's name: `lo` at `44`, `lw` at `45`, `st k` at `45 + k`. -/
def slNameIdx : LName → Option ℕ
  | .lo => some 44
  | .lw => some 45
  | .st k => if 1 ≤ k ∧ k < 48 then some (45 + k) else none
  | _ => none

/-- The word of a layer's grid's name, off its frame (`0` for another name). -/
def slNameA (T : SpTabs) (τ : Val) (x : LName) : E :=
  match slNameIdx x with
  | some j => slWordA T τ j
  | none => 0

/-- In a layer's call, chain `i`'s end as the key reads it (`slEnd`). -/
def slEndA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if i / 2 = 0 then slotValue (slWordA T τ (93 + 2 * i)) (slWordA T τ (93 + 2 * i + 1))
  else gridValue (fun k ↦ (slSt k).eval (slNameA T τ)) i

/-- In a layer's call, chain `i`'s value. -/
def slChainValueA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if slDigitA T τ i = 15 then slEndA T τ i
  else slotValue (slWordA T τ (slStartIdx (2 * i))) (slWordA T τ (slStartIdx (2 * i + 1)))

/-- In a layer's call, the counter's four bytes. -/
def slCounterBytesA (T : SpTabs) (τ : Val) : List UInt8 :=
  (List.range 4).map fun j ↦ (logGTWith T.lanes (slWordA T τ (40 + j)) 256).toUInt8

/-- **The signature's bytes** (`spSigBytes`), off `main_loop3`'s frame `σ` and the layers' `τ`. -/
def spSigBytesA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : List UInt8 :=
  spRandBytesA T σ ++
    (List.range Sphincs.forsTreeCount).flatMap (fun ch ↦
      slotValue (spWordA T σ (spFsecIdx ch 0)) (spWordA T σ (spFsecIdx ch 1)) ++
      (List.range Sphincs.forsTreeHeight).flatMap fun z ↦
        slotValue (spWordA T σ (spFsibIdx ch (2 * z))) (spWordA T σ (spFsibIdx ch (2 * z + 1)))) ++
    (List.range 3).flatMap fun l ↦ slCounterBytesA T (τ l) ++
      (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA T (τ l) i) ++
      (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
        slotValue (spWordA T σ (spSibIdx l (2 * z))) (spWordA T σ (spSibIdx l (2 * z + 1)))

/-- **The leanSPHINCS signature `main_loop3`'s check reads**, off its frame and its layers'. -/
def spSigOfA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : Sphincs.Signature := .ofBytes (spSigBytesA T σ τ)

/-! ## The readers are the names' -/

/-- **The tables hold the maps' owners** of the names the readers read: `main_loop3`'s in `m`,
`sp_layer`'s in `ml`. -/
structure SphincsOwn (m : Map SphName) (ml : Map LName) (T : SpTabs) : Prop where
  lanes : T.lanes = gLanes
  words : ∀ j < spWordsSize, ∀ x, spWordName j = some x → OwnsIn m (T.words.getD j 0) x
  layer : ∀ j < slWordsSize, ∀ x, slWordName j = some x → OwnsIn ml (T.layer.getD j 0) x

/-- **`spSigOf` reads its layers below `3` only.** -/
theorem spSigOf_congr (ρ : SphName → E) {ρl ρl' : ℕ → LName → E} (h : ∀ l < 3, ρl l = ρl' l) :
    spSigOf ρ ρl = spSigOf ρ ρl' := by
  unfold spSigOf spSigBytes
  congr 2
  refine List.flatMap_congr fun l hl ↦ ?_
  rw [h l (List.mem_range.mp hl)]

theorem slNameIdx_spec {x : LName} {j : ℕ} (h : slNameIdx x = some j) :
    j < slWordsSize ∧ slWordName j = some x := by
  cases x <;> simp only [slNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case st k =>
    obtain ⟨⟨h1, h48⟩, rfl⟩ := h
    exact ⟨by unfold slWordsSize slStartIdx; omega, by
      unfold slWordName slWordsSize slStartIdx
      branches; simp only [Option.some.injEq, LName.st.injEq]; omega⟩
  case lo => subst h; exact ⟨by decide, by decide⟩
  case lw => subst h; exact ⟨by decide, by decide⟩

/-- The grid's cells a chain reads hold only names the table holds. -/
theorem slSt_names : ∀ k < slGridN + 1, ∀ x ∈ tmNames (slSt k), (slNameIdx x).isSome := by decide

/-- The grid cells a chain's value is placed over lie in the grid. -/
theorem gridIndex_lt :
    ∀ i < 40, ∀ k < placedCells (gridPlace i), (42 + 20 * i) / 16 - gridStart + k < slGridN + 1 := by
  decide

section Eq

variable {m : Map SphName} {ml : Map LName} (hd : distinct m.ent 0 = true)
  (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : Val)

include hd hT

theorem spWordA_eq {j : ℕ} (hj : j < spWordsSize) {x : SphName} (hx : spWordName j = some x) :
    spWordA T σ j = m.rho σ x :=
  (owns_rho hd σ (hT.words j hj x hx)).symm

/-- **The claim's pointer** is the check's `signer`. -/
theorem spSignerA_eq : spSignerA T σ = m.rho σ .signer :=
  spWordA_eq hd hT σ (j := 474) (x := .signer) (by decide) (by decide)

/-- A name the table holds is read at its entry. -/
theorem spNameA_eq {x : SphName} (hx : (spNameIdx x).isSome) : spNameA T σ x = m.rho σ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hn⟩ := spNameIdx_spec hj
  rw [spNameA, hj]
  exact spWordA_eq hd hT σ hl hn

/-- **Layer `l`'s call's words are the names'.** -/
theorem spLayerArgsA_eq {l : ℕ} (hl : l < 3) :
    spLayerArgsA T σ l = (spLayerArgs l).map (Tm.eval (m.rho σ)) :=
  List.map_congr_left fun t ht ↦
    tmEval_congr t fun x hx ↦ spNameA_eq hd hT σ ((spLayer_names hl).1 t ht x hx)

theorem spLayerRetsA_eq {l : ℕ} (hl : l < 3) :
    spLayerRetsA T σ l = (spLayerRetNames l).map (m.rho σ) :=
  List.map_congr_left fun x hx ↦ spNameA_eq hd hT σ ((spLayer_names hl).2 x hx)

theorem spRandBytesA_eq : spRandBytesA T σ = spRandBytes (m.rho σ) := by
  unfold spRandBytesA spRandBytes
  rw [spWordA_eq hd hT σ (j := 0) (x := .rnd 0) (by decide) (by decide),
    spWordA_eq hd hT σ (j := 1) (x := .rnd 1) (by decide) (by decide)]

theorem spFsecA_eq {ch j : ℕ} (hch : ch < 17) (hj : j < 2) :
    spWordA T σ (spFsecIdx ch j) = m.rho σ (.fsec ch j) := by
  refine spWordA_eq hd hT σ (by unfold spWordsSize spFsecIdx; omega) ?_
  unfold spWordName spFsecIdx
  branches; simp only [Option.some.injEq, SphName.fsec.injEq]; omega

theorem spFsibA_eq {ch k : ℕ} (hch : ch < 17) (hk : k < 20) :
    spWordA T σ (spFsibIdx ch k) = m.rho σ (.fsib ch k) := by
  refine spWordA_eq hd hT σ (by unfold spWordsSize spFsibIdx; omega) ?_
  unfold spWordName spFsibIdx
  branches; simp only [Option.some.injEq, SphName.fsib.injEq]; omega

theorem spSibA_eq {l k : ℕ} (hl : l < 3) (hk : k < 2 * Sphincs.layerHeights.getD l 0) :
    spWordA T σ (spSibIdx l k) = m.rho σ (.sib l k) := by
  have hk' : k < 2 * [5, 5, 20].getD l 0 := hk
  obtain _ | _ | _ | l := l
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    unfold spWordName spSibIdx
    branches; simp only [Option.some.injEq, SphName.sib.injEq]; omega
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    unfold spWordName spSibIdx
    branches; simp only [Option.some.injEq, SphName.sib.injEq]; omega
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    unfold spWordName spSibIdx
    branches; simp only [Option.some.injEq, SphName.sib.injEq, true_and]; omega
  · simp at hk'

omit hd in
include hdl in
theorem slWordA_eq {j : ℕ} (hj : j < slWordsSize) {x : LName} (hx : slWordName j = some x) :
    slWordA T τ j = ml.rho τ x :=
  (owns_rho hdl τ (hT.layer j hj x hx)).symm

omit hd in
include hdl in
theorem slLogA_eq {j : ℕ} (hj : j < slWordsSize) {x : LName} (hx : slWordName j = some x) {b : ℕ}
    (hb : b ≤ 256) : logGTWith T.lanes (slWordA T τ j) b = logG (ml.rho τ x) b := by
  rw [hT.lanes, slWordA, owns_rho hdl τ (hT.layer j hj x hx), logG_eq_logGT _ hb]
  rfl

omit hd in
include hdl in
theorem slDigitA_eq {i : ℕ} (hi : i < 40) : slDigitA T τ i = spDigit (ml.rho τ) i :=
  slLogA_eq hdl hT τ (by unfold slWordsSize slStartIdx; omega) (by simp [slWordName, hi]) (by decide)

omit hd in
include hdl in
theorem slCounterBytesA_eq : slCounterBytesA T τ = spCounterBytes (ml.rho τ) := by
  unfold slCounterBytesA spCounterBytes
  refine List.map_congr_left fun j hj ↦ ?_
  have hj : j < 4 := List.mem_range.mp hj
  rw [slLogA_eq hdl hT τ (x := .ctr j) (by unfold slWordsSize slStartIdx; omega)
    (by simp [slWordName, show ¬ 40 + j < 40 by omega, show 40 + j < 44 by omega]) le_rfl]

omit hd in
include hdl in
theorem slEndA_eq {i : ℕ} (hi : i < 40) : slEndA T τ i = slEnd (ml.rho τ) i := by
  unfold slEndA slEnd
  split
  · have hv : ∀ j < 4, slWordA T τ (93 + j) = ml.rho τ (.vals j) := fun j hj ↦
      slWordA_eq hdl hT τ (by unfold slWordsSize slStartIdx; omega)
        (by simp [slWordName, show ¬ 93 + j < 40 by omega, show ¬ 93 + j < 44 by omega,
          show 93 + j ≠ 44 by omega, show 93 + j ≠ 45 by omega, show ¬ 93 + j < 93 by omega,
          show 93 + j < 97 by omega])
    have hi2 : i < 2 := by omega
    rw [show 93 + 2 * i + 1 = 93 + (2 * i + 1) by omega, hv _ (by omega), hv _ (by omega)]
  · unfold gridValue
    have hn : ∀ x, (slNameIdx x).isSome → slNameA T τ x = ml.rho τ x := fun x hx ↦ by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
      rw [slNameA, hj]
      exact slWordA_eq hdl hT τ (slNameIdx_spec hj).1 (slNameIdx_spec hj).2
    have hst : ∀ k < slGridN + 1, (slSt k).eval (slNameA T τ) = (slSt k).eval (ml.rho τ) := fun k hk ↦
      tmEval_congr _ fun x hx ↦ hn x (slSt_names k hk x hx)
    dsimp only
    refine congrArg _ (List.map_congr_left fun k hk ↦ ?_)
    exact hst _ (gridIndex_lt i hi k (List.mem_range.mp hk))

omit hd in
include hdl in
theorem slChainValueA_eq {i : ℕ} (hi : i < 40) : slChainValueA T τ i = spChainValue (ml.rho τ) i := by
  unfold slChainValueA spChainValue
  rw [slDigitA_eq hdl hT τ hi]
  split
  · exact slEndA_eq hdl hT τ hi
  · have hs : ∀ k < 80, slWordA T τ (slStartIdx k) = ml.rho τ (.start k) := fun k hk ↦
      slWordA_eq hdl hT τ (by unfold slWordsSize slStartIdx; omega)
        (by simp [slWordName, slWordsSize, slStartIdx, show ¬ 97 + k < 40 by omega,
          show ¬ 97 + k < 44 by omega, show 97 + k ≠ 44 by omega, show 97 + k ≠ 45 by omega,
          show ¬ 97 + k < 93 by omega, show ¬ 97 + k < 97 by omega, show 97 + k < 97 + 80 by omega])
    rw [hs _ (by omega), hs _ (by omega)]

include hdl in
/-- **The signature reader is `spSigOf` of the maps' names.** -/
theorem spSigOfA_eq (τ : ℕ → Val) : spSigOfA T σ τ = spSigOf (m.rho σ) (fun l ↦ ml.rho (τ l)) := by
  unfold spSigOfA spSigOf spSigBytesA spSigBytes
  congr 1
  rw [spRandBytesA_eq hd hT σ]
  congr 1
  · congr 1
    refine List.flatMap_congr fun ch hch ↦ ?_
    have hch : ch < 17 := List.mem_range.mp hch
    rw [spFsecA_eq hd hT σ hch (by omega), spFsecA_eq hd hT σ hch (by omega)]
    congr 1
    refine List.flatMap_congr fun z hz ↦ ?_
    have hz : z < 10 := List.mem_range.mp hz
    rw [spFsibA_eq hd hT σ hch (by omega), spFsibA_eq hd hT σ hch (by omega)]
  · refine List.flatMap_congr fun l hl ↦ ?_
    have hl : l < 3 := List.mem_range.mp hl
    rw [slCounterBytesA_eq hdl hT (τ l)]
    congr 1
    · congr 1
      refine List.flatMap_congr fun i hi ↦ ?_
      exact slChainValueA_eq hdl hT (τ l) (List.mem_range.mp hi)
    · refine List.flatMap_congr fun z hz ↦ ?_
      have hz := List.mem_range.mp hz
      rw [spSibA_eq hd hT σ hl (by omega), spSibA_eq hd hT σ hl (by omega)]

end Eq

/-! ## The tables, checked -/

/-- **`SphincsOwn`'s tables, decided**: their sizes, and one pass over each. -/
def sphincsOwnB (m : Map SphName) (ml : Map LName) (T : SpTabs) : Bool :=
  decide (spWordsSize ≤ T.words.size) && ownsFrom m spWordName 0 T.words.toList &&
    decide (slWordsSize ≤ T.layer.size) && ownsFrom ml slWordName 0 T.layer.toList

/-- **The tables hold the maps' owners**, from the decided check. -/
theorem sphincsOwn_of {m : Map SphName} {ml : Map LName} {T : SpTabs} (hl : T.lanes = gLanes)
    (h : sphincsOwnB m ml T = true) : SphincsOwn m ml T := by
  simp only [sphincsOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hl, fun j hj x hx ↦ ownsFrom_array h.1.1.2 (by omega) hx,
    fun j hj x hx ↦ ownsFrom_array h.2 (by omega) hx⟩

end
end LeanVM.Guest.Fast
