module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Fast.Owns

/-!
# leanSPHINCS's claim and signature reader, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop3` and calls `sp_layer` once
a layer, so what soundness reads (`B1/Sig/SphincsEnd.lean`, `SphincsSig.lean`: the claim `spPk`,
`spMsg` of `spHint` and the signature `spSigOf`) is read off an iteration's valuation `σ` and the
three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop3` that owns it in the link's map, each name of `sp_layer`'s (`LName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`), entry `j` owning the name `spWordName j`, `slWordName j`:

* `words`, `main_loop3`'s: the hint `h 0..12` (entries `0` to `12`), the randomizer's `rnd 0`,
  `rnd 1` (`13`, `14`), the key streams' edges `edge 2..7` (`15` to `20`), the index's pieces
  `hx 0..13` (`21` to `34`), the slots layer `l` signs `signed l j` (`35 + 2 l + j`), the window
  table `bb` (`41`), the slots its call returns `leaf l j` (`42 + 2 l + j`), each FORS tree's
  secret `fsec ch 0..1` (`48 + 2 ch + j`) and siblings `fsib ch 0..19` (`82 + 20 ch + k`), and each
  layer's siblings `sib l k` (`422 + 10 l + k`);
* `layer`, `sp_layer`'s: the digits `dig 0..39` (`0` to `39`), the counter's bytes `ctr 0..3`
  (`40` to `43`), the parameters `lo`, `lw` (`44`, `45`), the key's first values `vals 0..3`
  (`46` to `49`), the grid's hinted cells `st 1..47` (`49 + k`, the last cell being `lo` and `lw`'s)
  and the chains' hinted starts `start 0..79` (`97` to `176`, chain `i`'s at `2 i` and `2 i + 1`).

`spNameA T σ` is the names' valuation off the table (`0` for a name it does not hold); the claim and
the signature are read off it (`spClaimA`, `spSigOfA`), and are those of the maps' names
(`spClaimA_eq`, `spSigOfA_eq`); the reader reads layer `l`'s frame at its call's words off `σ`
(`spLayerArgsA`, `spLayerRetsA`: the call's terms evaluated at the names read, `spLayerArgsA_eq`).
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

/-- The number of `words`' entries. -/
def spWordsSize : ℕ := 483

/-- The entry of the claim's pointer `signer`, which the decoder reads the claim's five cells at. -/
def spSignerIdx : ℕ := 482

/-- The entry of a name `main_loop3`'s reader reads: `h i` at `i`, `rnd j` at `13 + j`, `edge j` at
`13 + j`, `hx j` at `21 + j`, `signed l j` at `35 + 2 l + j`, `bb` at `41`, `leaf l j` at
`42 + 2 l + j`, `fsec ch j` at `48 + 2 ch + j`, `fsib ch k` at `82 + 20 ch + k`, `sib l k` at
`422 + 10 l + k`. -/
def spNameIdx : SphName → Option ℕ
  | .h i => if i < 13 then some i else none
  | .rnd j => if j < 2 then some (13 + j) else none
  | .edge j => if 2 ≤ j ∧ j < 8 then some (13 + j) else none
  | .hx j => if j < 14 then some (21 + j) else none
  | .signed l j => if l < 3 ∧ j < 2 then some (35 + 2 * l + j) else none
  | .bb => some 41
  | .leaf l j => if l < 3 ∧ j < 2 then some (42 + 2 * l + j) else none
  | .fsec ch j => if ch < 17 ∧ j < 2 then some (48 + 2 * ch + j) else none
  | .fsib ch k => if ch < 17 ∧ k < 20 then some (82 + 20 * ch + k) else none
  | .sib l k => if l < 3 ∧ k < 2 * Sphincs.layerHeights.getD l 0 then some (422 + 10 * l + k) else none
  | _ => none

/-- The name of `words`' entry `j`. -/
def spWordName (j : ℕ) : Option SphName :=
  if j < 13 then some (.h j) else if j < 15 then some (.rnd (j - 13))
  else if j < 21 then some (.edge (j - 13)) else if j < 35 then some (.hx (j - 21))
  else if j < 41 then some (.signed ((j - 35) / 2) ((j - 35) % 2))
  else if j = 41 then some .bb else if j < 48 then some (.leaf ((j - 42) / 2) ((j - 42) % 2))
  else if j < 82 then some (.fsec ((j - 48) / 2) ((j - 48) % 2))
  else if j < 422 then some (.fsib ((j - 82) / 20) ((j - 82) % 20))
  else if j < 442 then some (.sib ((j - 422) / 10) ((j - 422) % 10))
  else if j < 482 then some (.sib 2 (j - 442))
  else if j = 482 then some .signer
  else none

/-- The number of `layer`'s entries. -/
def slWordsSize : ℕ := 177

/-- The entry of a name a layer's reader reads: `dig i` at `i`, `ctr j` at `40 + j`, `lo` at `44`,
`lw` at `45`, `vals j` at `46 + j`, `st k` at `49 + k`, `start k` at `97 + k`. -/
def slNameIdx : LName → Option ℕ
  | .dig i => if i < 40 then some i else none
  | .ctr j => if j < 4 then some (40 + j) else none
  | .lo => some 44
  | .lw => some 45
  | .vals j => if j < 4 then some (46 + j) else none
  | .st k => if 1 ≤ k ∧ k < 48 then some (49 + k) else none
  | .start k => if k < 80 then some (97 + k) else none
  | _ => none

/-- The name of `layer`'s entry `j`. -/
def slWordName (j : ℕ) : Option LName :=
  if j < 40 then some (.dig j) else if j < 44 then some (.ctr (j - 40))
  else if j = 44 then some .lo else if j = 45 then some .lw else if j < 50 then some (.vals (j - 46))
  else if j < 97 then some (.st (j - 49)) else if j < slWordsSize then some (.start (j - 97))
  else none

/-- The table's entries are the names they are read at: the check, name by name. -/
theorem spNameIdx_spec {x : SphName} {j : ℕ} (h : spNameIdx x = some j) :
    j < spWordsSize ∧ spWordName j = some x := by
  cases x <;> simp only [spNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case bb => subst h; exact ⟨by native_decide, by native_decide⟩
  case h i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 13, i < spWordsSize ∧ spWordName i = some (.h i)) i hi
  case rnd i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 2, 13 + i < spWordsSize ∧ spWordName (13 + i) = some (.rnd i)) i hi
  case edge i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 8, 2 ≤ i → 13 + i < spWordsSize ∧ spWordName (13 + i) = some (.edge i))
      i hi.2 hi.1
  case hx i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 14, 21 + i < spWordsSize ∧ spWordName (21 + i) = some (.hx i)) i hi
  case signed l i =>
    obtain ⟨⟨hl, hi⟩, rfl⟩ := h
    exact (by native_decide : ∀ l < 3, ∀ i < 2, 35 + 2 * l + i < spWordsSize ∧
      spWordName (35 + 2 * l + i) = some (.signed l i)) l hl i hi
  case leaf l i =>
    obtain ⟨⟨hl, hi⟩, rfl⟩ := h
    exact (by native_decide : ∀ l < 3, ∀ i < 2, 42 + 2 * l + i < spWordsSize ∧
      spWordName (42 + 2 * l + i) = some (.leaf l i)) l hl i hi
  case fsec ch i =>
    obtain ⟨⟨hc, hi⟩, rfl⟩ := h
    exact (by native_decide : ∀ c < 17, ∀ i < 2, 48 + 2 * c + i < spWordsSize ∧
      spWordName (48 + 2 * c + i) = some (.fsec c i)) ch hc i hi
  case fsib ch k =>
    obtain ⟨⟨hc, hk⟩, rfl⟩ := h
    exact (by native_decide : ∀ c < 17, ∀ k < 20, 82 + 20 * c + k < spWordsSize ∧
      spWordName (82 + 20 * c + k) = some (.fsib c k)) ch hc k hk
  case sib l k =>
    obtain ⟨⟨hl, hk⟩, rfl⟩ := h
    exact (by native_decide : ∀ l < 3, ∀ k < 2 * Sphincs.layerHeights.getD l 0,
      422 + 10 * l + k < spWordsSize ∧ spWordName (422 + 10 * l + k) = some (.sib l k)) l hl k hk

/-- The layer table's entries are the names they are read at. -/
theorem slNameIdx_spec {x : LName} {j : ℕ} (h : slNameIdx x = some j) :
    j < slWordsSize ∧ slWordName j = some x := by
  cases x <;> simp only [slNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case lo => subst h; exact ⟨by native_decide, by native_decide⟩
  case lw => subst h; exact ⟨by native_decide, by native_decide⟩
  case dig i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 40, i < slWordsSize ∧ slWordName i = some (.dig i)) i hi
  case ctr i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 4, 40 + i < slWordsSize ∧ slWordName (40 + i) = some (.ctr i)) i hi
  case vals i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 4, 46 + i < slWordsSize ∧ slWordName (46 + i) = some (.vals i)) i hi
  case st i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 48, 1 ≤ i → 49 + i < slWordsSize ∧
      slWordName (49 + i) = some (.st i)) i hi.2 hi.1
  case start i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by native_decide : ∀ i < 80, 97 + i < slWordsSize ∧ slWordName (97 + i) = some (.start i)) i hi

/-! ## The readers -/

/-- The word at the value `T.words[j]`. -/
def spWordA (T : SpTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The word at the value `T.layer[j]`, off a layer's frame `τ`. -/
def slWordA (T : SpTabs) (τ : Val) (j : ℕ) : E := τ (.n (T.layer.getD j 0))

/-- **The names' valuation of `main_loop3`**, off the table: the word of a name it holds, `0` for
another. -/
def spNameA (T : SpTabs) (σ : Val) (x : SphName) : E :=
  match spNameIdx x with
  | some j => spWordA T σ j
  | none => 0

/-- **The names' valuation of `sp_layer`**, off a layer's frame, likewise. -/
def slNameA (T : SpTabs) (τ : Val) (x : LName) : E :=
  match slNameIdx x with
  | some j => slWordA T τ j
  | none => 0

/-- **The claim's pointer** the check's five cells lie at. -/
def spSignerA (T : SpTabs) (σ : Val) : E := spWordA T σ spSignerIdx

/-- **The hint's numbers** (`spHint`), off the names. -/
def spClaimA (T : SpTabs) (σ : Val) : Sphincs.PublicKey × HashSig.Message :=
  (spPk (spHint (spNameA T σ)), spMsg (spHint (spNameA T σ)))

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerRetNames l).map (spNameA T σ)

/-- In a layer's call, chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ := logGTWith T.lanes (slNameA T τ (.dig i)) 16

/-- In a layer's call, chain `i`'s end as the key reads it (`slEnd`). -/
def slEndA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if i / 2 = 0 then slotValue (slNameA T τ (.vals (2 * i))) (slNameA T τ (.vals (2 * i + 1)))
  else gridValue (fun k ↦ (slSt k).eval (slNameA T τ)) i

/-- In a layer's call, chain `i`'s value. -/
def slChainValueA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if slDigitA T τ i = 15 then slEndA T τ i
  else slotValue (slNameA T τ (.start (2 * i))) (slNameA T τ (.start (2 * i + 1)))

/-- In a layer's call, the counter's four bytes. -/
def slCounterBytesA (T : SpTabs) (τ : Val) : List UInt8 :=
  (List.range 4).map fun j ↦ (logGTWith T.lanes (slNameA T τ (.ctr j)) 256).toUInt8

/-- **The signature's bytes** (`spSigBytes`), off `main_loop3`'s frame `σ` and the layers' `τ`. -/
def spSigBytesA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : List UInt8 :=
  spRandBytes (spNameA T σ) ++
    (List.range Sphincs.forsTreeCount).flatMap (fun ch ↦
      slotValue (spNameA T σ (.fsec ch 0)) (spNameA T σ (.fsec ch 1)) ++
      (List.range Sphincs.forsTreeHeight).flatMap fun z ↦
        slotValue (spNameA T σ (.fsib ch (2 * z))) (spNameA T σ (.fsib ch (2 * z + 1)))) ++
    (List.range 3).flatMap fun l ↦ slCounterBytesA T (τ l) ++
      (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA T (τ l) i) ++
      (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
        slotValue (spNameA T σ (.sib l (2 * z))) (spNameA T σ (.sib l (2 * z + 1)))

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

/-- Layer `l`'s call's words read only names the table holds. -/
theorem spLayer_names {l : ℕ} (hl : l < 3) :
    (∀ t ∈ spLayerArgs l, ∀ x ∈ tmNames t, (spNameIdx x).isSome) ∧
      ∀ x ∈ spLayerRetNames l, (spNameIdx x).isSome := by
  have h : ∀ l < 3, ((spLayerArgs l).all fun t ↦ (tmNames t).all fun x ↦ (spNameIdx x).isSome) &&
      (spLayerRetNames l).all (fun x ↦ (spNameIdx x).isSome) = true := by native_decide
  have h' := h l hl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1, h'.2⟩

/-- The grid's cells a chain reads hold only names the table holds. -/
theorem slSt_names : ∀ k < 49, ∀ x ∈ tmNames (slSt k), (slNameIdx x).isSome := by native_decide

/-- The grid cells a chain's value is placed over lie below `49`. -/
theorem slGridIndex_lt :
    ∀ i < 40, ∀ k < placedCells (gridPlace i), (42 + 20 * i) / 16 - gridStart + k < 49 := by native_decide

section Eq

variable {m : Map SphName} {ml : Map LName} (hd : distinct m.ent 0 = true)
  (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : Val)

include hd hT

/-- A name the table holds is read at its entry. -/
theorem spNameA_eq {x : SphName} (hx : (spNameIdx x).isSome) : spNameA T σ x = m.rho σ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hn⟩ := spNameIdx_spec hj
  rw [spNameA, hj]
  exact (owns_rho hd σ (hT.words j hl x hn)).symm

/-- **The claim reader is the names'.** -/
theorem spClaimA_eq :
    spClaimA T σ = (spPk (spHint (m.rho σ)), spMsg (spHint (m.rho σ))) := by
  have hh : ∀ i < 13, wnum (spNameA T σ (.h i)) = wnum (m.rho σ (.h i)) := fun i hi ↦ by
    rw [spNameA_eq hd hT σ (by simp [spNameIdx, hi])]
  have hp : (spHint (spNameA T σ)).pBytes = (spHint (m.rho σ)).pBytes := by
    simp only [Hint.pBytes, spHint, hh 0 (by omega), hh 1 (by omega), hh 2 (by omega),
      hh 3 (by omega), hh 4 (by omega)]
  have hr : (spHint (spNameA T σ)).rootBytes = (spHint (m.rho σ)).rootBytes := by
    simp only [Hint.rootBytes, spHint, hh 5 (by omega), hh 6 (by omega), hh 7 (by omega)]
  have hm : (spHint (spNameA T σ)).msgBytes = (spHint (m.rho σ)).msgBytes := by
    simp only [Hint.msgBytes, spHint, hh 8 (by omega), hh 9 (by omega), hh 10 (by omega),
      hh 11 (by omega), hh 12 (by omega)]
  simp only [spClaimA, spPk, spMsg, hp, hr, hm]

/-- **Layer `l`'s call's words are the names'.** -/
theorem spLayerArgsA_eq {l : ℕ} (hl : l < 3) :
    spLayerArgsA T σ l = (spLayerArgs l).map (Tm.eval (m.rho σ)) :=
  List.map_congr_left fun t ht ↦
    tmEval_congr t fun x hx ↦ spNameA_eq hd hT σ ((spLayer_names hl).1 t ht x hx)

theorem spLayerRetsA_eq {l : ℕ} (hl : l < 3) :
    spLayerRetsA T σ l = (spLayerRetNames l).map (m.rho σ) :=
  List.map_congr_left fun x hx ↦ spNameA_eq hd hT σ ((spLayer_names hl).2 x hx)

omit hd in
include hdl in
/-- A layer's name the table holds is read at its entry. -/
theorem slNameA_eq {x : LName} (hx : (slNameIdx x).isSome) : slNameA T τ x = ml.rho τ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hn⟩ := slNameIdx_spec hj
  rw [slNameA, hj]
  exact (owns_rho hdl τ (hT.layer j hl x hn)).symm

omit hd in
include hdl in
theorem slLogA_eq {x : LName} (hx : (slNameIdx x).isSome) {b : ℕ} (hb : b ≤ 256) :
    logGTWith T.lanes (slNameA T τ x) b = logG (ml.rho τ x) b := by
  rw [hT.lanes, slNameA_eq hdl hT τ hx, logG_eq_logGT _ hb]
  rfl

omit hd in
include hdl in
theorem slDigitA_eq {i : ℕ} (hi : i < 40) : slDigitA T τ i = spDigit (ml.rho τ) i :=
  slLogA_eq hdl hT τ (by simp [slNameIdx, hi]) (by native_decide)

omit hd in
include hdl in
theorem slCounterBytesA_eq : slCounterBytesA T τ = spCounterBytes (ml.rho τ) := by
  unfold slCounterBytesA spCounterBytes
  refine List.map_congr_left fun j hj ↦ ?_
  have hj : j < 4 := List.mem_range.mp hj
  rw [slLogA_eq hdl hT τ (x := .ctr j) (by simp [slNameIdx, hj]) le_rfl]

omit hd in
include hdl in
theorem slChainValueA_eq {i : ℕ} (hi : i < 40) : slChainValueA T τ i = spChainValue (ml.rho τ) i := by
  have hn := fun x (hx : (slNameIdx x).isSome) ↦ slNameA_eq hdl hT τ hx
  unfold slChainValueA spChainValue slEndA slEnd
  rw [slDigitA_eq hdl hT τ hi]
  have hs : ∀ k < 80, slNameA T τ (.start k) = ml.rho τ (.start k) := fun k hk ↦
    hn _ (by simp [slNameIdx, hk])
  rw [hs _ (by omega), hs _ (by omega)]
  split
  · split
    · have hv : ∀ k < 4, slNameA T τ (.vals k) = ml.rho τ (.vals k) := fun k hk ↦
        hn _ (by simp [slNameIdx, hk])
      rw [hv _ (by omega), hv _ (by omega)]
    · unfold gridValue
      congr 1
      refine List.map_congr_left fun k hk ↦ ?_
      have hk := slGridIndex_lt i hi k (List.mem_range.mp hk)
      exact tmEval_congr _ fun x hx ↦ hn x (slSt_names _ hk x hx)
  · rfl

include hdl in
/-- **The signature reader is `spSigOf` of the maps' names.** -/
theorem spSigOfA_eq (τ : ℕ → Val) : spSigOfA T σ τ = spSigOf (m.rho σ) (fun l ↦ ml.rho (τ l)) := by
  unfold spSigOfA spSigOf spSigBytesA spSigBytes
  congr 1
  have hn := fun x (hx : (spNameIdx x).isSome) ↦ spNameA_eq hd hT σ hx
  have hr : spRandBytes (spNameA T σ) = spRandBytes (m.rho σ) := by
    simp only [spRandBytes, hn (.rnd 0) (by simp [spNameIdx]), hn (.rnd 1) (by simp [spNameIdx])]
  rw [hr]
  congr 1
  · congr 1
    refine List.flatMap_congr fun ch hch ↦ ?_
    have hch : ch < 17 := List.mem_range.mp hch
    rw [hn (.fsec ch 0) (by simp [spNameIdx, hch]), hn (.fsec ch 1) (by simp [spNameIdx, hch])]
    congr 1
    refine List.flatMap_congr fun z hz ↦ ?_
    have hz : z < 10 := List.mem_range.mp hz
    rw [hn (.fsib ch (2 * z)) (by simp [spNameIdx, hch]; omega),
      hn (.fsib ch (2 * z + 1)) (by simp [spNameIdx, hch]; omega)]
  · refine List.flatMap_congr fun l hl ↦ ?_
    have hl : l < 3 := List.mem_range.mp hl
    rw [slCounterBytesA_eq hdl hT (τ l)]
    congr 1
    · congr 1
      refine List.flatMap_congr fun i hi ↦ ?_
      exact slChainValueA_eq hdl hT (τ l) (List.mem_range.mp hi)
    · refine List.flatMap_congr fun z hz ↦ ?_
      have hz := List.mem_range.mp hz
      rw [hn (.sib l (2 * z)) (by
          simp only [spNameIdx, hl, show 2 * z < 2 * Sphincs.layerHeights.getD l 0 by omega, and_self,
            ite_true, Option.isSome_some]),
        hn (.sib l (2 * z + 1)) (by
          simp only [spNameIdx, hl, show 2 * z + 1 < 2 * Sphincs.layerHeights.getD l 0 by omega,
            and_self, ite_true, Option.isSome_some])]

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
