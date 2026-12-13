module

public import Guest.Functions.Sig.SphincsSig
public import Guest.Cost.Lang
public import Guest.Functions.Sig.SpLayerRef
public import Guest.Functions.Sig.SpNameToExpr
public import Guest.Fast.Owns

/-!
# leanSPHINCS's cells and signature reader, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop3` and calls `sp_layer` once
a layer, so what soundness reads (`Functions/Sig/SphincsSig.lean`) is read off an iteration's valuation `σ`
and the three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop3` that owns it in the link's map, each name of `sp_layer`'s (`LName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`), entry `j` owning the name `spWordName j`, `slWordName j`:

* `words`, `main_loop3`'s: the claim's cells `c 0..7` (entries `0` to `7`), the randomizer's words
  `rand 0..2` (`8` to `10`), each FORS tree's secret `fsec ch 0..1` (`11 + 2 ch`) and siblings
  `fsib ch 0..19` (`43 + 20 ch`), each layer's siblings `sib l k` (`363 + 10 l + k`), and the names
  layer `l`'s call's words read (`spLayerArgs`, `spLayerRetNames`, `spNameIdx`): the index's pieces
  `hx 0..4` (`419` to `423`), `g 0..2` (`424` to `426`), `signed l j` (`427 + 2 l + j`), `bb` (`433`),
  `leaf l j` (`434 + 2 l + j`), then the claim's hinted `c 15` (`440`), which the claim's third cell
  adds to `c 2`;
* `layer`, `sp_layer`'s: the digits `dig 0..35` (`0` to `35`), the counter's bytes `ctr 0..3`
  (`36` to `39`), the grid's edge `lane` (`40`) and hinted cells `st 1..40` (`41` to `80`), the
  grid's terms read through them (`slSt`, `slNameA`), and the hinted start's two cells
  `cv i v 0`, `cv i v 1` of chain `i` in arm `v < 15` of its digit's dispatch (`81 + 32 i + 2 v + u`).

`spSigOfA T σ τ` is `spSigOf` of the maps' names (`spSigOfA_eq`); the reader reads layer `l`'s
frame at its call's words off `σ` (`spLayerArgsA`, `spLayerRetsA`: the call's terms evaluated at the
names read, `spLayerArgsA_eq`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Functions.Sig Common.Parameters
open LeanVM.Semantics LeanVM.Guest.Ref

@[expose] public section

/-- leanSPHINCS's owner tables, as arrays, and the lanes of `g^k`. -/
structure SpTabs where
  lanes : List ℕ
  words : Array ℕ
  layer : Array ℕ

/-! ## The tables' layout -/

/-- The entry of FORS tree `ch`'s secret cell `j`. -/
def spFsecIdx (ch j : ℕ) : ℕ := 11 + 2 * ch + j
/-- The entry of FORS tree `ch`'s sibling cell `k`. -/
def spFsibIdx (ch k : ℕ) : ℕ := 43 + 20 * ch + k
/-- The entry of layer `l`'s sibling cell `k`. -/
def spSibIdx (l k : ℕ) : ℕ := 363 + 10 * l + k
/-- The number of `words`' entries. -/
def spWordsSize : ℕ := 441

/-- The name of `words`' entry `j`. -/
def spWordName (j : ℕ) : Option SphName :=
  if j < 8 then some (.c j) else if j < 11 then some (.rand (j - 8))
  else if j < 43 then some (.fsec ((j - 11) / 2) ((j - 11) % 2))
  else if j < 363 then some (.fsib ((j - 43) / 20) ((j - 43) % 20))
  else if j < 383 then some (.sib ((j - 363) / 10) ((j - 363) % 10))
  else if j < 419 then some (.sib 2 (j - 383))
  else if j < 424 then some (.hx (j - 419))
  else if j < 427 then some (.g (j - 424))
  else if j < 433 then some (.signed ((j - 427) / 2) ((j - 427) % 2))
  else if j < 434 then some .bb
  else if j < 440 then some (.leaf ((j - 434) / 2) ((j - 434) % 2))
  else if j = 440 then some (.c 15)
  else none

/-- The entry of chain `i`'s start cell `u` in arm `v`. -/
def slCvIdx (i v u : ℕ) : ℕ := 81 + 32 * i + 2 * v + u
/-- The number of `layer`'s entries. -/
def slWordsSize : ℕ := slCvIdx 36 0 0

/-- The name of `layer`'s entry `j`; a chain's start in its top arm is none. -/
def slWordName (j : ℕ) : Option LName :=
  if j < 36 then some (.dig j) else if j < 40 then some (.ctr (j - 36))
  else if j = 40 then some .lane else if j < 81 then some (.st (j - 40))
  else if j < slWordsSize then
    if (j - 81) % 32 / 2 = 15 then none
    else some (.cv ((j - 81) / 32) ((j - 81) % 32 / 2) ((j - 81) % 2))
  else none

/-- The entry of a name layer `l`'s call's words read, if the table holds it. -/
def spNameIdx : SphName → Option ℕ
  | .c i => if i < 8 then some i else none
  | .hx j => if j < 5 then some (419 + j) else none
  | .g j => if j < 3 then some (424 + j) else none
  | .signed l j => if l < 3 ∧ j < 2 then some (427 + 2 * l + j) else none
  | .bb => some 433
  | .leaf l j => if l < 3 ∧ j < 2 then some (434 + 2 * l + j) else none
  | _ => none

theorem spNameIdx_spec {x : SphName} {j : ℕ} (h : spNameIdx x = some j) :
    j < spWordsSize ∧ spWordName j = some x := by
  cases x <;> simp only [spNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case c i => obtain ⟨hi, rfl⟩ := h; exact ⟨by unfold spWordsSize; omega, by simp [spWordName, hi]⟩
  case hx i =>
    obtain ⟨hi, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
      simp [spWordName, show ¬ 419 + i < 8 by omega, show ¬ 419 + i < 11 by omega,
        show ¬ 419 + i < 43 by omega, show ¬ 419 + i < 363 by omega, show ¬ 419 + i < 383 by omega,
        show ¬ 419 + i < 419 by omega, show 419 + i < 424 by omega]⟩
  case g i =>
    obtain ⟨hi, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
      simp [spWordName, show ¬ 424 + i < 8 by omega, show ¬ 424 + i < 11 by omega,
        show ¬ 424 + i < 43 by omega, show ¬ 424 + i < 363 by omega, show ¬ 424 + i < 383 by omega,
        show ¬ 424 + i < 419 by omega, show ¬ 424 + i < 424 by omega, show 424 + i < 427 by omega]⟩
  case signed l i =>
    obtain ⟨⟨hl, hi⟩, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
      simp [spWordName, show ¬ 427 + 2 * l + i < 8 by omega, show ¬ 427 + 2 * l + i < 11 by omega,
        show ¬ 427 + 2 * l + i < 43 by omega, show ¬ 427 + 2 * l + i < 363 by omega,
        show ¬ 427 + 2 * l + i < 383 by omega, show ¬ 427 + 2 * l + i < 419 by omega,
        show ¬ 427 + 2 * l + i < 424 by omega, show ¬ 427 + 2 * l + i < 427 by omega,
        show 427 + 2 * l + i < 433 by omega, show (427 + 2 * l + i - 427) / 2 = l by omega,
        show (427 + 2 * l + i - 427) % 2 = i by omega]⟩
  case bb => subst h; exact ⟨by decide, by decide⟩
  case leaf l i =>
    obtain ⟨⟨hl, hi⟩, rfl⟩ := h
    exact ⟨by unfold spWordsSize; omega, by
      simp [spWordName, show ¬ 434 + 2 * l + i < 8 by omega, show ¬ 434 + 2 * l + i < 11 by omega,
        show ¬ 434 + 2 * l + i < 43 by omega, show ¬ 434 + 2 * l + i < 363 by omega,
        show ¬ 434 + 2 * l + i < 383 by omega, show ¬ 434 + 2 * l + i < 419 by omega,
        show ¬ 434 + 2 * l + i < 424 by omega, show ¬ 434 + 2 * l + i < 427 by omega,
        show ¬ 434 + 2 * l + i < 433 by omega, show ¬ 434 + 2 * l + i < 434 by omega,
        show 434 + 2 * l + i < 440 by omega, show (434 + 2 * l + i - 434) / 2 = l by omega,
        show (434 + 2 * l + i - 434) % 2 = i by omega]⟩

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

/-- The claim's eight cells, the third `c 2 + c 15`. -/
def spCsA (T : SpTabs) (σ : Val) : List E :=
  (List.range 8).map fun i => if i = 2 then spWordA T σ 2 + spWordA T σ 440 else spWordA T σ i

/-- The word of a name of `main_loop3`'s the table holds, off its frame (`0` for another). -/
def spNameA (T : SpTabs) (σ : Val) (x : SphName) : E :=
  match spNameIdx x with
  | some j => spWordA T σ j
  | none => 0

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerRetNames l).map (spNameA T σ)

/-- `R`'s bytes. -/
def spRandBytesA (T : SpTabs) (σ : Val) : List UInt8 :=
  (spWordA T σ 8).toBytes ++
    [(logGTWith T.lanes (spWordA T σ 9) 256).toUInt8, (logGTWith T.lanes (spWordA T σ 10) 256).toUInt8]

/-- In a layer's call, chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ := logGTWith T.lanes (slWordA T τ i) 16

/-- The entry of a layer's grid's name: `lane` at `40`, `st k` at `40 + k`. -/
def slNameIdx : LName → Option ℕ
  | .lane => some 40
  | .st k => if 1 ≤ k ∧ k ≤ 40 then some (40 + k) else none
  | _ => none

/-- The word of a layer's grid's name, off its frame (`0` for another name). -/
def slNameA (T : SpTabs) (τ : Val) (x : LName) : E :=
  match slNameIdx x with
  | some j => slWordA T τ j
  | none => 0

/-- In a layer's call, chain `i`'s value. -/
def slChainValueA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if slDigitA T τ i = 15 then gridValue (fun k ↦ (slSt k).eval (slNameA T τ)) i
  else slotValue (slWordA T τ (slCvIdx i (slDigitA T τ i) 0)) (slWordA T τ (slCvIdx i (slDigitA T τ i) 1))

/-- In a layer's call, the counter's four bytes. -/
def slCounterBytesA (T : SpTabs) (τ : Val) : List UInt8 :=
  (List.range 4).map fun j ↦ (logGTWith T.lanes (slWordA T τ (36 + j)) 256).toUInt8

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
    obtain ⟨⟨h1, h40⟩, rfl⟩ := h
    exact ⟨by unfold slWordsSize slCvIdx; omega, by
      simp [slWordName, show ¬ 40 + k < 36 by omega, show ¬ 40 + k < 40 by omega,
        show k ≠ 0 by omega, show 40 + k < 81 by omega]⟩
  case lane => subst h; exact ⟨by decide, by decide⟩

/-- The grid's cells a chain reads hold only names the table holds. -/
theorem slSt_names : ∀ k < 41, ∀ x ∈ tmNames (slSt k), (slNameIdx x).isSome := by decide

section Eq

variable {m : Map SphName} {ml : Map LName} (hd : distinct m.ent 0 = true)
  (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : Val)

include hd hT

theorem spWordA_eq {j : ℕ} (hj : j < spWordsSize) {x : SphName} (hx : spWordName j = some x) :
    spWordA T σ j = m.rho σ x :=
  (owns_rho hd σ (hT.words j hj x hx)).symm

theorem spLogA_eq {j : ℕ} (hj : j < spWordsSize) {x : SphName} (hx : spWordName j = some x) :
    logGTWith T.lanes (spWordA T σ j) 256 = logG (m.rho σ x) 256 := by
  rw [hT.lanes, spWordA, logGTWith_owns hd σ (hT.words j hj x hx)]

/-- **The cells reader is the names'.** -/
theorem spCsA_eq : spCsA T σ = spCs (m.rho σ) := by
  unfold spCsA spCs
  refine List.map_congr_left fun i hi => ?_
  have hw : ∀ j < 8, spWordA T σ j = m.rho σ (.c j) := fun j hj =>
    spWordA_eq hd hT σ (by unfold spWordsSize; omega) (by simp [spWordName, hj])
  split
  · rw [hw 2 (by omega), spWordA_eq hd hT σ (j := 440) (x := .c 15) (by decide) (by simp [spWordName])]
  · exact hw i (List.mem_range.mp hi)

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
  have hr : ∀ j < 3, spWordName (8 + j) = some (.rand j) := fun j hj ↦ by
    simp [spWordName, show ¬ 8 + j < 8 by omega, show 8 + j < 11 by omega]
  unfold spRandBytesA spRandBytes
  rw [spWordA_eq hd hT σ (j := 8 + 0) (by unfold spWordsSize; omega) (hr 0 (by omega)),
    spLogA_eq hd hT σ (j := 8 + 1) (by unfold spWordsSize; omega) (hr 1 (by omega)),
    spLogA_eq hd hT σ (j := 8 + 2) (by unfold spWordsSize; omega) (hr 2 (by omega))]

theorem spFsecA_eq {ch j : ℕ} (hch : ch < 16) (hj : j < 2) :
    spWordA T σ (spFsecIdx ch j) = m.rho σ (.fsec ch j) := by
  refine spWordA_eq hd hT σ (by unfold spWordsSize spFsecIdx; omega) ?_
  have h1 : (spFsecIdx ch j - 11) / 2 = ch := by unfold spFsecIdx; omega
  have h2 : (spFsecIdx ch j - 11) % 2 = j := by unfold spFsecIdx; omega
  simp only [spWordName, show ¬ spFsecIdx ch j < 8 by unfold spFsecIdx; omega,
    show ¬ spFsecIdx ch j < 11 by unfold spFsecIdx; omega, show spFsecIdx ch j < 43 by unfold spFsecIdx; omega,
    ite_false, ite_true, h1, h2]

theorem spFsibA_eq {ch k : ℕ} (hch : ch < 16) (hk : k < 20) :
    spWordA T σ (spFsibIdx ch k) = m.rho σ (.fsib ch k) := by
  refine spWordA_eq hd hT σ (by unfold spWordsSize spFsibIdx; omega) ?_
  have h1 : (spFsibIdx ch k - 43) / 20 = ch := by unfold spFsibIdx; omega
  have h2 : (spFsibIdx ch k - 43) % 20 = k := by unfold spFsibIdx; omega
  simp only [spWordName, show ¬ spFsibIdx ch k < 8 by unfold spFsibIdx; omega,
    show ¬ spFsibIdx ch k < 11 by unfold spFsibIdx; omega, show ¬ spFsibIdx ch k < 43 by unfold spFsibIdx; omega,
    show spFsibIdx ch k < 363 by unfold spFsibIdx; omega, ite_false, ite_true, h1, h2]

theorem spSibA_eq {l k : ℕ} (hl : l < 3) (hk : k < 2 * Sphincs.layerHeights.getD l 0) :
    spWordA T σ (spSibIdx l k) = m.rho σ (.sib l k) := by
  have hk' : k < 2 * [5, 5, 18].getD l 0 := hk
  obtain _ | _ | _ | l := l
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    simp [spWordName, spSibIdx, show ¬ 363 + k < 8 by omega, show ¬ 363 + k < 11 by omega,
      show ¬ 363 + k < 43 by omega, show ¬ 363 + k < 363 by omega, show 363 + k < 383 by omega,
      show k / 10 = 0 by omega, show k % 10 = k by omega]
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    simp [spWordName, spSibIdx, show ¬ 373 + k < 8 by omega, show ¬ 373 + k < 11 by omega,
      show ¬ 373 + k < 43 by omega, show ¬ 373 + k < 363 by omega, show 373 + k < 383 by omega,
      show (373 + k - 363) / 10 = 1 by omega, show (373 + k - 363) % 10 = k by omega]
  · refine spWordA_eq hd hT σ (by unfold spWordsSize spSibIdx; simp at hk'; omega) ?_
    simp at hk'
    simp [spWordName, spSibIdx, show ¬ 383 + k < 8 by omega, show ¬ 383 + k < 11 by omega,
      show ¬ 383 + k < 43 by omega, show ¬ 383 + k < 363 by omega, show ¬ 383 + k < 383 by omega,
      show 383 + k < 419 by omega]
  · omega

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
theorem slDigitA_eq {i : ℕ} (hi : i < 36) : slDigitA T τ i = spDigit (ml.rho τ) i :=
  slLogA_eq hdl hT τ (by unfold slWordsSize slCvIdx; omega) (by simp [slWordName, hi]) (by decide)

omit hd in
include hdl in
theorem slCounterBytesA_eq : slCounterBytesA T τ = spCounterBytes (ml.rho τ) := by
  unfold slCounterBytesA spCounterBytes
  refine List.map_congr_left fun j hj ↦ ?_
  have hj : j < 4 := List.mem_range.mp hj
  rw [slLogA_eq hdl hT τ (x := .ctr j) (by unfold slWordsSize slCvIdx; omega)
    (by simp [slWordName, show ¬ 36 + j < 36 by omega, show 36 + j < 40 by omega]) le_rfl]

omit hd in
include hdl in
theorem slChainValueA_eq {i : ℕ} (hi : i < 36) : slChainValueA T τ i = spChainValue (ml.rho τ) i := by
  unfold slChainValueA spChainValue
  rw [slDigitA_eq hdl hT τ hi]
  split
  · unfold gridValue
    have hn : ∀ x, (slNameIdx x).isSome → slNameA T τ x = ml.rho τ x := fun x hx ↦ by
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
      rw [slNameA, hj]
      exact slWordA_eq hdl hT τ (slNameIdx_spec hj).1 (slNameIdx_spec hj).2
    have hst : ∀ k < 41, (slSt k).eval (slNameA T τ) = (slSt k).eval (ml.rho τ) := fun k hk ↦
      tmEval_congr _ fun x hx ↦ hn x (slSt_names k hk x hx)
    dsimp only
    rw [hst _ (by omega), hst _ (by omega)]
  · rename_i h15
    have hv : spDigit (ml.rho τ) i < 16 := Functions.Sig.logG_lt _ (by decide)
    have hcv : ∀ u < 2, slWordA T τ (slCvIdx i (spDigit (ml.rho τ) i) u) =
        ml.rho τ (.cv i (spDigit (ml.rho τ) i) u) := fun u hu ↦ by
      refine slWordA_eq hdl hT τ (by unfold slWordsSize slCvIdx; omega) ?_
      have h1 : (slCvIdx i (spDigit (ml.rho τ) i) u - 81) / 32 = i := by unfold slCvIdx; omega
      have h2 : (slCvIdx i (spDigit (ml.rho τ) i) u - 81) % 32 / 2 = spDigit (ml.rho τ) i := by
        unfold slCvIdx; omega
      have h3 : (slCvIdx i (spDigit (ml.rho τ) i) u - 81) % 2 = u := by unfold slCvIdx; omega
      have hlt : slCvIdx i (spDigit (ml.rho τ) i) u < slWordsSize := by unfold slWordsSize slCvIdx; omega
      simp only [slWordName, show ¬ slCvIdx i (spDigit (ml.rho τ) i) u < 36 by unfold slCvIdx; omega,
        show ¬ slCvIdx i (spDigit (ml.rho τ) i) u < 40 by unfold slCvIdx; omega,
        show ¬ slCvIdx i (spDigit (ml.rho τ) i) u < 81 by unfold slCvIdx; omega,
        show slCvIdx i (spDigit (ml.rho τ) i) u ≠ 40 by unfold slCvIdx; omega, hlt, ite_false, ite_true,
        h1, h2, h3, h15]
    rw [hcv 0 (by omega), hcv 1 (by omega)]

include hdl in
/-- **The signature reader is `spSigOf` of the maps' names.** -/
theorem spSigOfA_eq (τ : ℕ → Val) : spSigOfA T σ τ = spSigOf (m.rho σ) (fun l ↦ ml.rho (τ l)) := by
  unfold spSigOfA spSigOf spSigBytesA spSigBytes
  congr 1
  rw [spRandBytesA_eq hd hT σ]
  congr 1
  · congr 1
    refine List.flatMap_congr fun ch hch ↦ ?_
    have hch : ch < 16 := List.mem_range.mp hch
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
