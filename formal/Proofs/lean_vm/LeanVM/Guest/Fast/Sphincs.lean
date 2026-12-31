module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Fast.Owns

/-!
# leanSPHINCS's claim and signature reader, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop4` and calls `sp_layer` once
a layer, so what soundness reads (`B1/Sig/SphincsEnd.lean`, `SphincsSig.lean`: the claim `spPk`,
`spMsg` of `spHint` and the signature `spSigOf`) is read off an iteration's valuation `σ` and the
three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop4` that owns it in the link's map, each name of `sp_layer`'s (`LName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`), entry `j` owning the name `spWordName j`, `slWordName j`:

* `words`, `main_loop4`'s: the hint `h 0..12` (entries `0` to `12`), the randomizer's `rnd 0`,
  `rnd 1` (`13`, `14`), the index's pieces `hx 0..13` (`15` to `28`), the word layer `l` signs
  `signed l` (`29 + l`), its counter `ctr l` (`32 + l`), the leaf its call returns `leaf l` (`35 + l`),
  each FORS tree's secret `fsec ch` (`38 + ch`) and siblings `fsib ch 0..9` (`55 + 10 ch + z`), each
  layer's siblings `sib l z` (`225 + 5 l + z`) and the claim's pointer `signer` (`255`);
* `layer`, `sp_layer`'s: the digits `dig 0..39` (`0` to `39`), the key's stream `st k` (`40 + k`) and
  the chains' hinted starts `start 0..39` after it.

`spNameA T σ` is the names' valuation off the table (`0` for a name it does not hold); the claim and
the signature are read off it (`spSigOfA`), and are those of the maps' names (`spSigOfA_eq`); the reader reads
layer `l`'s frame at its call's words off `σ` (`spLayerArgsA`, `spLayerRetsA`: the call's terms evaluated at
the names read, `spLayerArgsA_eq`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Guest.B1.Sig
open LeanVM.Core.Value.Keccak (wordValue)

@[expose] public section

/-- leanSPHINCS's owner tables, as arrays, and the lanes of `g^k`. -/
structure SpTabs where
  lanes : List ℕ
  words : Array ℕ
  layer : Array ℕ

/-! ## The tables' layout -/

/-- The number of `words`' entries. -/
def spWordsSize : ℕ := 256

/-- The entry of the claim's pointer `signer`, which the decoder reads the claim's five cells at. -/
def spSignerIdx : ℕ := 255

/-- The entry of a name `main_loop4`'s reader reads: `h i` at `i`, `rnd j` at `13 + j`, `hx j` at
`15 + j`, `signed l` at `29 + l`, `ctr l` at `32 + l`, `leaf l` at `35 + l`, `fsec ch` at `38 + ch`,
`fsib ch z` at `55 + 10 ch + z`, `sib l z` at `225 + 5 l + z`. -/
def spNameIdx : SphName → Option ℕ
  | .h i => if i < 13 then some i else none
  | .rnd j => if j < 2 then some (13 + j) else none
  | .hx j => if j < 14 then some (15 + j) else none
  | .signed l => if l < 3 then some (29 + l) else none
  | .ctr l => if l < 3 then some (32 + l) else none
  | .leaf l => if l < 3 then some (35 + l) else none
  | .fsec ch => if ch < 17 then some (38 + ch) else none
  | .fsib ch z => if ch < 17 ∧ z < 10 then some (55 + 10 * ch + z) else none
  | .sib l z => if l < 3 ∧ z < Sphincs.layerHeights.getD l 0 then some (225 + 5 * l + z) else none
  | _ => none

/-- The name of `words`' entry `j`. -/
def spWordName (j : ℕ) : Option SphName :=
  if j < 13 then some (.h j) else if j < 15 then some (.rnd (j - 13))
  else if j < 29 then some (.hx (j - 15)) else if j < 32 then some (.signed (j - 29))
  else if j < 35 then some (.ctr (j - 32)) else if j < 38 then some (.leaf (j - 35))
  else if j < 55 then some (.fsec (j - 38))
  else if j < 225 then some (.fsib ((j - 55) / 10) ((j - 55) % 10))
  else if j < 235 then some (.sib ((j - 225) / 5) ((j - 225) % 5))
  else if j < 255 then some (.sib 2 (j - 235))
  else if j = 255 then some .signer
  else none

/-- The number of `layer`'s entries. -/
def slWordsSize : ℕ := 80 + streamWords 40

/-- The entry of a name a layer's reader reads: `dig i` at `i`, `st k` at `40 + k`, `start i` after the
stream. -/
def slNameIdx : LName → Option ℕ
  | .dig i => if i < 40 then some i else none
  | .st k => if k < streamWords 40 then some (40 + k) else none
  | .start i => if i < 40 then some (40 + streamWords 40 + i) else none
  | _ => none

/-- The name of `layer`'s entry `j`. -/
def slWordName (j : ℕ) : Option LName :=
  if j < 40 then some (.dig j) else if j < 40 + streamWords 40 then some (.st (j - 40))
  else if j < slWordsSize then some (.start (j - (40 + streamWords 40)))
  else none

/-- The table's entries are the names they are read at: the check, name by name. -/
theorem spNameIdx_spec {x : SphName} {j : ℕ} (h : spNameIdx x = some j) :
    j < spWordsSize ∧ spWordName j = some x := by
  cases x <;> simp only [spNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case h i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < 13, i < spWordsSize ∧ spWordName i = some (.h i)) i hi
  case rnd i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < 2, 13 + i < spWordsSize ∧ spWordName (13 + i) = some (.rnd i)) i hi
  case hx i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < 14, 15 + i < spWordsSize ∧ spWordName (15 + i) = some (.hx i)) i hi
  case signed l =>
    obtain ⟨hl, rfl⟩ := h
    exact (by decide +kernel : ∀ l < 3, 29 + l < spWordsSize ∧ spWordName (29 + l) = some (.signed l)) l hl
  case ctr l =>
    obtain ⟨hl, rfl⟩ := h
    exact (by decide +kernel : ∀ l < 3, 32 + l < spWordsSize ∧ spWordName (32 + l) = some (.ctr l)) l hl
  case leaf l =>
    obtain ⟨hl, rfl⟩ := h
    exact (by decide +kernel : ∀ l < 3, 35 + l < spWordsSize ∧ spWordName (35 + l) = some (.leaf l)) l hl
  case fsec ch =>
    obtain ⟨hc, rfl⟩ := h
    exact (by decide +kernel : ∀ c < 17, 38 + c < spWordsSize ∧ spWordName (38 + c) = some (.fsec c)) ch hc
  case fsib ch z =>
    obtain ⟨⟨hc, hz⟩, rfl⟩ := h
    exact (by decide +kernel : ∀ c < 17, ∀ z < 10, 55 + 10 * c + z < spWordsSize ∧
      spWordName (55 + 10 * c + z) = some (.fsib c z)) ch hc z hz
  case sib l z =>
    obtain ⟨⟨hl, hz⟩, rfl⟩ := h
    exact (by decide +kernel : ∀ l < 3, ∀ z < Sphincs.layerHeights.getD l 0,
      225 + 5 * l + z < spWordsSize ∧ spWordName (225 + 5 * l + z) = some (.sib l z)) l hl z hz

/-- The layer table's entries are the names they are read at. -/
theorem slNameIdx_spec {x : LName} {j : ℕ} (h : slNameIdx x = some j) :
    j < slWordsSize ∧ slWordName j = some x := by
  cases x <;> simp only [slNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case dig i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < 40, i < slWordsSize ∧ slWordName i = some (.dig i)) i hi
  case st i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < streamWords 40, 40 + i < slWordsSize ∧
      slWordName (40 + i) = some (.st i)) i hi
  case start i =>
    obtain ⟨hi, rfl⟩ := h
    exact (by decide +kernel : ∀ i < 40, 40 + streamWords 40 + i < slWordsSize ∧
      slWordName (40 + streamWords 40 + i) = some (.start i)) i hi

/-! ## The readers -/

/-- The word at the value `T.words[j]`. -/
def spWordA (T : SpTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The word at the value `T.layer[j]`, off a layer's frame `τ`. -/
def slWordA (T : SpTabs) (τ : Val) (j : ℕ) : E := τ (.n (T.layer.getD j 0))

/-- **The names' valuation of `main_loop4`**, off the table: the word of a name it holds, `0` for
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

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerRetNames l).map (spNameA T σ)

/-- In a layer's call, chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ := logGTWith T.lanes (slNameA T τ (.dig i)) 16

/-- In a layer's call, chain `i`'s end as the key reads it (`slEnd`). -/
def slEndA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 := streamValue (fun k ↦ slNameA T τ (.st k)) i

/-- In a layer's call, chain `i`'s value. -/
def slChainValueA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 :=
  if slDigitA T τ i = 15 then slEndA T τ i else wordValue (slNameA T τ (.start i))

/-- **The signature's bytes** (`spSigBytes`), off `main_loop4`'s frame `σ` and the layers' `τ`. -/
def spSigBytesA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : List UInt8 :=
  spRandBytes (spNameA T σ) ++
    (List.range Sphincs.forsTreeCount).flatMap (fun ch ↦
      wordValue (spNameA T σ (.fsec ch)) ++
      (List.range Sphincs.forsTreeHeight).flatMap fun z ↦ wordValue (spNameA T σ (.fsib ch z))) ++
    (List.range 3).flatMap fun l ↦ spCounterBytes (spNameA T σ (.ctr l)) ++
      (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA T (τ l) i) ++
      (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
        wordValue (spNameA T σ (.sib l z))

/-- **The leanSPHINCS signature `main_loop4`'s check reads**, off its frame and its layers'. -/
def spSigOfA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : Sphincs.Signature := .ofBytes (spSigBytesA T σ τ)

/-! ## The readers are the names' -/

/-- **The tables hold the maps' owners** of the names the readers read: `main_loop4`'s in `m`,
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
      (spLayerRetNames l).all (fun x ↦ (spNameIdx x).isSome) = true := by decide
  have h' := h l hl
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  exact ⟨h'.1, h'.2⟩

/-- The stream's words a chain's end reads are the table's. -/
theorem streamCells_lt : ∀ i < 40, ∀ k ∈ streamCells id i, k < streamWords 40 := by decide

/-- The end a chain's words hold, at the words two readers agree on. -/
theorem streamValue_congr {st st' : ℕ → E} {i : ℕ} (h : ∀ k ∈ streamCells id i, st k = st' k) :
    streamValue st i = streamValue st' i := by
  unfold streamValue
  congr 1
  unfold streamCells at h ⊢
  split at h
  · next h0 => rw [ite_eq_left h0, ite_eq_left h0, h _ (by simp)]
  · next h0 => rw [ite_eq_right h0, ite_eq_right h0, h _ (by simp), h _ (by simp)]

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
  slLogA_eq hdl hT τ (by simp [slNameIdx, hi]) (by decide)

omit hd in
include hdl in
theorem slChainValueA_eq {i : ℕ} (hi : i < 40) : slChainValueA T τ i = spChainValue (ml.rho τ) i := by
  unfold slChainValueA spChainValue slEndA slEnd
  rw [slDigitA_eq hdl hT τ hi, slNameA_eq hdl hT τ (x := .start i) (by simp [slNameIdx, hi]),
    streamValue_congr fun k hk ↦ slNameA_eq hdl hT τ (x := .st k) (by simp [slNameIdx, streamCells_lt i hi k hk])]

include hdl in
/-- **The signature reader is `spSigOf` of the maps' names**. -/
theorem spSigOfA_eq (τ : ℕ → Val) :
    spSigOfA T σ τ = spSigOf (m.rho σ) (fun l ↦ ml.rho (τ l)) := by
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
    rw [hn (.fsec ch) (by simp [spNameIdx, hch])]
    congr 1
    refine List.flatMap_congr fun z hz ↦ ?_
    have hz : z < 10 := List.mem_range.mp hz
    rw [hn (.fsib ch z) (by simp [spNameIdx, hch, hz])]
  · refine List.flatMap_congr fun l hl ↦ ?_
    have hl : l < 3 := List.mem_range.mp hl
    rw [hn (.ctr l) (by simp [spNameIdx, hl])]
    congr 1
    · congr 1
      refine List.flatMap_congr fun i hi ↦ ?_
      exact slChainValueA_eq hdl hT (τ l) (List.mem_range.mp hi)
    · refine List.flatMap_congr fun z hz ↦ ?_
      have hz := List.mem_range.mp hz
      rw [hn (.sib l z) (by simp only [spNameIdx, hl, hz, and_self, ite_true, Option.isSome_some])]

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
