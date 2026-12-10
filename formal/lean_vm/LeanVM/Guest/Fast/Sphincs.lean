module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.Fast.Owns
public import LeanVM.Guest.Fast.KeccakRan
import Mathlib.Tactic.IntervalCases

/-!
# leanSPHINCS's names and hinted values, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop3` and calls `sp_layer` once
a layer, so what soundness reads (`B1/Sig/SphincsSig.lean`) is read off an iteration's valuation `σ`
and the three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop3` that owns it in the link's map, each name of `sp_layer`'s (`LName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`), entry `j` owning name `j` of a list:

* `words`, `main_loop3`'s (`spWordNames`): the claim's cells, the index windows, the FORS windows,
  the index's pieces, the FORS key's slot, the lower layers' path tops and the layers' returns; the
  arguments and returns of layer `l`'s call are read off them (`spLayerArgsA`, `spLayerRetsA`),
  which name its frame;
* `layer`, `sp_layer`'s (`slWordNames`): the digit groups and the stream's cells.

The signature's values (`SpSlot`) are in no cell: each is the hinted value of the `KECCAK` step
whose registers are its instruction's `pc` and its frame's pointer, `main_loop3`'s `fp` for `R`, the
FORS trees' values and the paths' siblings, layer `l`'s call's `fpl l` for its counter and its
chains (`spValsA`, the execution's hinted values `free`); a chain at its top digit takes the
stream's window. A slot's `pc` is static per slot and arm (`spPcIdx`), from a table of the
instructions' positions (`pcs`). `spValsA_fits`: given each layer's frame's names satisfying its
call (`SpLayerAt`) and each running slot's command holding with the value at its registers
(`SpRan`), the values read fit (`SpFits`).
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

/-! ## The names read -/

/-- The names of `main_loop3`'s the decoder reads, in `words`' order. -/
def spWordNames : List SphName :=
  (List.range 8).map .c ++ (List.range 5).map .win ++ (List.range (2 * spTrees)).map .fw ++
    (List.range 5).map .hx ++
    [.fkey 0, .fkey 1, .pt 0 8, .pt 0 9, .pt 1 8, .pt 1 9, .t 0 0, .t 0 1, .t 1 0, .t 1 1, .t 2 0, .t 2 1]

/-- The names of `sp_layer`'s the decoder reads, in `layer`'s order. -/
def slWordNames : List LName :=
  (List.range 18).map .grp ++ (List.range (spStreamCells - 1)).map .st ++ [.lane]

/-- A name's entry in `words` (`spWordNames`' index), if the decoder reads it. -/
def spWordIdx : SphName → Option ℕ
  | .c i => if i < 8 then some i else none
  | .win j => if j < 5 then some (8 + j) else none
  | .fw i => if i < 2 * spTrees then some (13 + i) else none
  | .hx j => if j < 5 then some (45 + j) else none
  | .fkey j => if j < 2 then some (50 + j) else none
  | .pt l j => if l < 2 ∧ 8 ≤ j ∧ j < 10 then some (52 + 2 * l + (j - 8)) else none
  | .t l j => if l < 3 ∧ j < 2 then some (56 + 2 * l + j) else none
  | _ => none

/-- A name's entry in `layer` (`slWordNames`' index), if the decoder reads it. -/
def slWordIdx : LName → Option ℕ
  | .grp g => if g < 18 then some g else none
  | .st m => if m < spStreamCells - 1 then some (18 + m) else none
  | .lane => some (17 + spStreamCells)
  | _ => none

theorem spWordIdx_spec {x : SphName} {j : ℕ} (h : spWordIdx x = some j) :
    j < spWordNames.length ∧ spWordNames[j]? = some x := by
  cases x <;> simp only [spWordIdx, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case c i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case win i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case fw i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case hx i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case fkey i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case pt l i => obtain ⟨⟨hl, h8, hi⟩, rfl⟩ := h; interval_cases l <;> interval_cases i <;> decide
  case t l i => obtain ⟨⟨hl, hi⟩, rfl⟩ := h; interval_cases l <;> interval_cases i <;> decide

theorem slWordIdx_spec {x : LName} {j : ℕ} (h : slWordIdx x = some j) :
    j < slWordNames.length ∧ slWordNames[j]? = some x := by
  cases x <;> simp only [slWordIdx, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case grp i => obtain ⟨hi, rfl⟩ := h; interval_cases i <;> decide
  case st i => obtain ⟨hi, rfl⟩ := h; simp only [spStreamCells] at hi; interval_cases i <;> decide
  case lane => subst h; decide

/-- The word of a name of `main_loop3`'s, at its entry's owner (`0` for a name the decoder does not
read). -/
def spNameA (T : SpTabs) (σ : Val) (x : SphName) : E :=
  match spWordIdx x with
  | some j => σ (.n (T.words.getD j 0))
  | none => 0

/-- The word of a name of `sp_layer`'s, off a frame `τ`. -/
def slNameA (T : SpTabs) (τ : Val) (x : LName) : E :=
  match slWordIdx x with
  | some j => τ (.n (T.layer.getD j 0))
  | none => 0

/-- The claim's eight cells. -/
def spCsA (T : SpTabs) (σ : Val) : List E := spCs (spNameA T σ)

/-- Index window `j`'s arm. -/
def spWinArmA (T : SpTabs) (σ : Val) (j : ℕ) : ℕ := logGTWith T.lanes (spNameA T σ (.win j)) (spWinArms j)

/-- FORS window `i`'s arm. -/
def spFwArmA (T : SpTabs) (σ : Val) (i : ℕ) : ℕ := logGTWith T.lanes (spNameA T σ (.fw i)) spArms

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := [spNameA T σ (.t l 0), spNameA T σ (.t l 1)]

/-- In a layer's call, group `g`'s byte. -/
def slGrpArmA (T : SpTabs) (τ : Val) (g : ℕ) : ℕ := logGTWith T.lanes (slNameA T τ (.grp g)) 256

/-- In a layer's call, chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ :=
  if i % 2 = 0 then slGrpArmA T τ (i / 2) / 16 else slGrpArmA T τ (i / 2) % 16

/-! ## The readers are the names' -/

/-- **The tables hold the maps' owners** of the names the readers read: `main_loop3`'s in `m`,
`sp_layer`'s in `ml`. -/
structure SphincsOwn (m : Map SphName) (ml : Map LName) (T : SpTabs) : Prop where
  lanes : T.lanes = gLanes
  words : ∀ j (hj : j < spWordNames.length), OwnsIn m (T.words.getD j 0) spWordNames[j]
  layer : ∀ j (hj : j < slWordNames.length), OwnsIn ml (T.layer.getD j 0) slWordNames[j]

/-- `logGTWith` off `gLanes` at an owned word is `logG` of its name, below `256`. -/
theorem logGTWith_owns_le {X : Type} [DecidableEq X] [Coded X] {m : Map X} (hd : distinct m.ent 0 = true)
    (σ : Val) {k : ℕ} {x : X} (h : OwnsIn m k x) {b : ℕ} (hb : b ≤ 256) :
    logGTWith gLanes (σ (.n k)) b = logG (m.rho σ x) b := by
  rw [owns_rho hd σ h, logG_eq_logGT _ hb]
  rfl

/-- A term's names. -/
def tmNames {X : Type} : Tm X → List X
  | .v x => [x]
  | .const _ => []
  | .add a b => tmNames a ++ tmNames b
  | .mul a b => tmNames a ++ tmNames b

/-- `Tm.eval` reads only a term's names. -/
theorem tmEval_congr {X : Type} {ρ ρ' : X → E} :
    ∀ t : Tm X, (∀ x ∈ tmNames t, ρ x = ρ' x) → t.eval ρ = t.eval ρ'
  | .v x, h => h x (by simp [tmNames])
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [Tm.eval]
    rw [tmEval_congr a fun x hx ↦ h x (by simp [tmNames, hx]),
      tmEval_congr b fun x hx ↦ h x (by simp [tmNames, hx])]
  | .mul a b, h => by
    simp only [Tm.eval]
    rw [tmEval_congr a fun x hx ↦ h x (by simp [tmNames, hx]),
      tmEval_congr b fun x hx ↦ h x (by simp [tmNames, hx])]

/-- Layer `l`'s call's arguments name only words the decoder reads. -/
theorem spLayerArgs_names {l : ℕ} (hl : l < 3) :
    ∀ t ∈ spLayerArgs l, ∀ x ∈ tmNames t, (spWordIdx x).isSome := by
  have h : ∀ l < 3, ((spLayerArgs l).all fun t => (tmNames t).all fun x => (spWordIdx x).isSome) = true := by
    decide
  intro t ht x hx
  have h' := h l hl
  simp only [List.all_eq_true] at h'
  exact h' t ht x hx

section Eq

variable {m : Map SphName} {ml : Map LName} (hd : distinct m.ent 0 = true)
  (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : Val)

include hd hT

theorem spNameA_eq {x : SphName} (hx : (spWordIdx x).isSome) : spNameA T σ x = m.rho σ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hg⟩ := spWordIdx_spec hj
  have h := hT.words j hl
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hg
  rw [hg] at h
  rw [spNameA, hj]
  exact (owns_rho hd σ h).symm

theorem spLogA_eq {x : SphName} (hx : (spWordIdx x).isSome) {b : ℕ} (hb : b ≤ 256) :
    logGTWith T.lanes (spNameA T σ x) b = logG (m.rho σ x) b := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hg⟩ := spWordIdx_spec hj
  have h := hT.words j hl
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hg
  rw [hg] at h
  rw [hT.lanes, spNameA, hj, logGTWith_owns_le hd σ h hb]

/-- **The cells reader is the names'.** -/
theorem spCsA_eq : spCsA T σ = spCs (m.rho σ) := by
  unfold spCsA spCs
  refine List.map_congr_left fun i hi => spNameA_eq hd hT σ ?_
  have hi : i < 8 := List.mem_range.mp hi
  simp [spWordIdx, hi]

theorem spWinArmA_eq {j : ℕ} (hj : j < 5) : spWinArmA T σ j = spWinArm (m.rho σ) j :=
  spLogA_eq hd hT σ (by simp [spWordIdx, hj]) (by unfold spWinArms; split_ifs <;> decide)

theorem spFwArmA_eq {i : ℕ} (hi : i < 2 * spTrees) : spFwArmA T σ i = spFwArm (m.rho σ) i :=
  spLogA_eq hd hT σ (by simp [spWordIdx, hi]) (by decide)

/-- **Layer `l`'s call's words are the names'.** -/
theorem spLayerArgsA_eq {l : ℕ} (hl : l < 3) :
    spLayerArgsA T σ l = (spLayerArgs l).map (Tm.eval (m.rho σ)) :=
  List.map_congr_left fun t ht =>
    tmEval_congr t fun x hx => spNameA_eq hd hT σ (spLayerArgs_names hl t ht x hx)

theorem spLayerRetsA_eq {l : ℕ} (hl : l < 3) :
    spLayerRetsA T σ l = [m.rho σ (.t l 0), m.rho σ (.t l 1)] := by
  unfold spLayerRetsA
  rw [spNameA_eq hd hT σ (by simp [spWordIdx, hl]), spNameA_eq hd hT σ (by simp [spWordIdx, hl])]

omit hd in
include hdl in
theorem slNameA_eq {x : LName} (hx : (slWordIdx x).isSome) : slNameA T τ x = ml.rho τ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hg⟩ := slWordIdx_spec hj
  have h := hT.layer j hl
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hg
  rw [hg] at h
  rw [slNameA, hj]
  exact (owns_rho hdl τ h).symm

omit hd in
include hdl in
theorem slGrpArmA_eq {g : ℕ} (hg : g < 18) : slGrpArmA T τ g = spGrpArm (ml.rho τ) g := by
  have hj : slWordIdx (.grp g) = some g := by simp [slWordIdx, hg]
  obtain ⟨hl, hgn⟩ := slWordIdx_spec hj
  have h := hT.layer g hl
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at hgn
  rw [hgn] at h
  rw [slGrpArmA, hT.lanes, slNameA, hj, logGTWith_owns_le hdl τ h le_rfl]
  rfl

omit hd in
include hdl in
theorem slDigitA_eq {i : ℕ} (hi : i < 36) : slDigitA T τ i = spDigit (ml.rho τ) i := by
  unfold slDigitA spDigit
  rw [slGrpArmA_eq hdl hT τ (by omega)]

omit hd in
include hdl in
/-- Stream cell `m`'s word is the names'. -/
theorem spSt_eval_eq {c : ℕ} (hc : c < spStreamCells) :
    (spSt c).eval (slNameA T τ) = (spSt c).eval (ml.rho τ) := by
  refine tmEval_congr _ fun x hx => slNameA_eq hdl hT τ ?_
  unfold spSt at hx
  split_ifs at hx with h40
  · simp only [tmNames, List.append_nil, List.mem_singleton] at hx
    subst hx
    rfl
  · simp only [tmNames, List.mem_singleton] at hx
    subst hx
    simp only [slWordIdx, show c < spStreamCells - 1 by omega, ↓reduceIte, Option.isSome_some]

omit hd in
include hdl in
theorem spEnd_eq {i : ℕ} (hi : i < 36) : spEnd (slNameA T τ) i = spEnd (ml.rho τ) i := by
  simp only [spEnd]
  rw [spSt_eval_eq hdl hT τ (c := (48 + 18 * i) / 16 - 3) (by simp only [spStreamCells]; omega),
    spSt_eval_eq hdl hT τ (c := (48 + 18 * i) / 16 - 3 + 1) (by simp only [spStreamCells]; omega)]

end Eq

/-! ## The tables, checked -/

/-- **`SphincsOwn`'s tables, decided**: their sizes, and one pass over each. -/
def sphincsOwnB (m : Map SphName) (ml : Map LName) (T : SpTabs) : Bool :=
  decide (spWordNames.length ≤ T.words.size) && decide (slWordNames.length ≤ T.layer.size) &&
    ownsFrom m (spWordNames[·]?) 0 T.words.toList && ownsFrom ml (slWordNames[·]?) 0 T.layer.toList

/-- **The tables hold the maps' owners**, from the decided check. -/
theorem sphincsOwn_of {m : Map SphName} {ml : Map LName} {T : SpTabs} (hl : T.lanes = gLanes)
    (h : sphincsOwnB m ml T = true) : SphincsOwn m ml T := by
  simp only [sphincsOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨hl, fun j hj => ownsFrom_array h3 (by omega) (List.getElem?_eq_getElem hj),
    fun j hj => ownsFrom_array h4 (by omega) (List.getElem?_eq_getElem hj)⟩

/-! ## The hinted values, by registers -/

/-- The paths' siblings' first entry. -/
def spSibBase : ℕ := 1 + spArms * spTrees * (spHeight + 1)

/-- The counter's entry, past the paths' `28` siblings of `256` arms each. -/
def spCtrIdx : ℕ := spSibBase + 256 * 28

/-- The entry of `pcs` holding slot `s`'s instruction's position in arm `k`: `R`'s row at `0`; FORS
tree `ch`'s secret, then its siblings; the paths' siblings, layer `l`'s at height `z` the path's
`5 l + z`-th; the counter; chain `i`'s start (the counter and the chains in `sp_layer`, whatever the
layer). -/
def spPcIdx : SpSlot → ℕ → ℕ
  | .rand, _ => 0
  | .forsSecret ch, k => 1 + spArms * ch + k
  | .forsSib ch z, k => 1 + spArms * (spTrees + spHeight * ch + z) + k
  | .sib l z, k => spSibBase + 256 * (5 * l + z) + k
  | .ctr _, _ => spCtrIdx
  | .chain _ i, k => spCtrIdx + 1 + 256 * i + k

/-- The `pc` of slot `s`'s instruction in arm `k`: `g` to its position. -/
def spPc (pcs : Array ℕ) (s : SpSlot) (k : ℕ) : K := addressOfIndex (pcs.getD (spPcIdx s k) 0)

/-- The index window holding layer `l`'s level `z + 1`: the layer's for a lower one, a top window's
for the top. -/
def spSibWin (l z : ℕ) : ℕ := if l < 2 then l else 2 + spTopWin z

/-- A slot's frame pointer: layer `l`'s call's for its counter and chains, `main_loop3`'s for the
rest. -/
def spSlotFp (fp : K) (fpl : ℕ → K) : SpSlot → K
  | .ctr l => fpl l
  | .chain l _ => fpl l
  | _ => fp

/-- A slot's arm: a FORS value's window's, a chain's group's, a path sibling's window's. -/
noncomputable def spSlotArm (ρ : SphName → E) (ρl : ℕ → LName → E) : SpSlot → ℕ
  | .rand => 0
  | .forsSecret ch => spFwArm ρ (2 * ch)
  | .forsSib ch z => if z < spHalf then spFwArm ρ (2 * ch) else spFwArm ρ (2 * ch + 1)
  | .ctr _ => 0
  | .chain l i => spGrpArm (ρl l) (i / 2)
  | .sib l z => spWinArm ρ (spSibWin l z)

/-- A slot's arm, off the frames. -/
def spSlotArmA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : SpSlot → ℕ
  | .rand => 0
  | .forsSecret ch => spFwArmA T σ (2 * ch)
  | .forsSib ch z => if z < spHalf then spFwArmA T σ (2 * ch) else spFwArmA T σ (2 * ch + 1)
  | .ctr _ => 0
  | .chain l i => slGrpArmA T (τ l) (i / 2)
  | .sib l z => spWinArmA T σ (spSibWin l z)

theorem length_spEnd (ρ' : LName → E) (i : ℕ) : (spEnd ρ' i).length = 18 := by
  simp [spEnd, streamWindow, E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  omega

/-- **The hinted values the decoder reads**: each slot's at its instruction's registers, a chain at
its top digit the stream's window. -/
def spValsA (T : SpTabs) (pcs : Array ℕ) (free : Registers K → Vector UInt8 18) (fp : K)
    (fpl : ℕ → K) (σ : Val) (τ : ℕ → Val) (s : SpSlot) : Vector UInt8 18 :=
  match s with
  | .chain l i => if slDigitA T (τ l) i = 15 then ⟨(spEnd (slNameA T (τ l)) i).toArray, by simp [length_spEnd]⟩
    else free ⟨spPc pcs s (spSlotArmA T σ τ s), spSlotFp fp fpl s⟩
  | s => free ⟨spPc pcs s (spSlotArmA T σ τ s), spSlotFp fp fpl s⟩

/-- The slots the check runs: `R`, the FORS values, each layer's counter and its chains below their
top digit, the paths' siblings. -/
noncomputable def spSlotRuns (ρl : ℕ → LName → E) : SpSlot → Prop
  | .rand => True
  | .forsSecret ch => ch < spTrees
  | .forsSib ch z => ch < spTrees ∧ z < spHeight
  | .ctr l => l < 3
  | .chain l i => l < 3 ∧ i < Sphincs.chainCount ∧ spDigit (ρl l) i ≠ 15
  | .sib l z => l < 3 ∧ z < Sphincs.layerHeights.getD l 0

/-- A slot's command holds with the value `v`: in `main_loop3`'s names `ρ`, or a counter's and a
chain's in its layer's call's `ρl l`. -/
noncomputable def SpSlotFits (ρ : SphName → E) (ρl : ℕ → LName → E) : SpSlot → Vector UInt8 18 → Prop
  | .rand, v => CmdFits ρ spDigCmd v
  | .forsSecret ch, v => CmdFits ρ (spSecretCmd ρ ch) v
  | .forsSib ch z, v => CmdFits ρ (spForsSibCmd ρ ch z) v
  | .ctr l, v => CmdFits (ρl l) spEncCmd v
  | .chain l i, v => CmdFits (ρl l) (spChainCmd (ρl l) i) v
  | .sib l z, v => CmdFits ρ (spPathCmd ρ l z) v

/-- A slot's `KECCAK` ran at its position and frame, as its command. -/
noncomputable def SpSlotRan {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ)
    (free : Registers K → Vector UInt8 18) (ρ : SphName → E) (ρl : ℕ → LName → E) (fp : K) (fpl : ℕ → K)
    (pcs : Array ℕ) : SpSlot → Prop
  | .rand => KeccakRan prog L free (pcs.getD (spPcIdx .rand 0) 0) fp ρ spDigCmd
  | .forsSecret ch => KeccakRan prog L free (pcs.getD (spPcIdx (.forsSecret ch) (spFwArm ρ (2 * ch))) 0) fp ρ
      (spSecretCmd ρ ch)
  | .forsSib ch z => KeccakRan prog L free (pcs.getD (spPcIdx (.forsSib ch z)
      (spSlotArm ρ ρl (.forsSib ch z))) 0) fp ρ (spForsSibCmd ρ ch z)
  | .ctr l => KeccakRan prog L free (pcs.getD (spPcIdx (.ctr l) 0) 0) (fpl l) (ρl l) spEncCmd
  | .chain l i => KeccakRan prog L free (pcs.getD (spPcIdx (.chain l i) (spGrpArm (ρl l) (i / 2))) 0) (fpl l)
      (ρl l) (spChainCmd (ρl l) i)
  | .sib l z => KeccakRan prog L free (pcs.getD (spPcIdx (.sib l z) (spWinArm ρ (spSibWin l z))) 0) fp ρ
      (spPathCmd ρ l z)

/-- **Each slot the check runs holds with the hinted value at its instruction's registers.** -/
def SpRan (ρ : SphName → E) (ρl : ℕ → LName → E) (free : Registers K → Vector UInt8 18) (fp : K)
    (fpl : ℕ → K) (pcs : Array ℕ) : Prop :=
  ∀ s, spSlotRuns ρl s → SpSlotFits ρ ρl s (free ⟨spPc pcs s (spSlotArm ρ ρl s), spSlotFp fp fpl s⟩)

/-- **The slots hold when each running slot's `KECCAK` ran at its position.** -/
theorem spRan_of_ran {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {free : Registers K → Vector UInt8 18} {ρ : SphName → E} {ρl : ℕ → LName → E} {fp : K} {fpl : ℕ → K}
    {pcs : Array ℕ} (h : ∀ s, spSlotRuns ρl s → SpSlotRan prog L free ρ ρl fp fpl pcs s) :
    SpRan ρ ρl free fp fpl pcs := by
  intro s hs
  have h := h s hs
  cases s <;> exact cmdFits_of_ran (by unfold SpSlotRan at h; exact h)

/-- **The decoded values fit the check's commands**, given each layer's frame's names satisfying its call. -/
theorem spValsA_fits {m : Map SphName} {ml : Map LName} (hd : distinct m.ent 0 = true)
    (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : ℕ → Val)
    {rd : Reader} {free : Registers K → Vector UInt8 18} {fp : K} {fpl : ℕ → K} {pcs : Array ℕ}
    (hL : ∀ l < 3, SpLayerAt rd (m.rho σ) l (ml.rho (τ l)))
    (h : SpRan (m.rho σ) (fun l => ml.rho (τ l)) free fp fpl pcs) :
    SpFits rd (m.rho σ) (spValsA T pcs free fp fpl σ τ) := by
  have key : ∀ s, spSlotRuns (fun l => ml.rho (τ l)) s →
      spSlotArmA T σ τ s = spSlotArm (m.rho σ) (fun l => ml.rho (τ l)) s →
      SpSlotFits (m.rho σ) (fun l => ml.rho (τ l)) s
        (free ⟨spPc pcs s (spSlotArmA T σ τ s), spSlotFp fp fpl s⟩) := by
    intro s hs ha
    rw [ha]
    exact h s hs
  refine ⟨key .rand trivial rfl, fun ch hch => ⟨key (.forsSecret ch) hch ?_, fun z hz => key (.forsSib ch z)
    ⟨hch, hz⟩ ?_⟩, fun l hl => ⟨ml.rho (τ l), hL l hl, key (.ctr l) hl rfl, fun i hi => ?_⟩,
    fun l hl z hz => key (.sib l z) ⟨hl, hz⟩ ?_⟩
  · exact spFwArmA_eq hd hT σ (by omega)
  · simp only [spSlotArmA, spSlotArm]
    split_ifs
    · exact spFwArmA_eq hd hT σ (by omega)
    · exact spFwArmA_eq hd hT σ (by omega)
  · have hi' : i < 36 := hi
    have hdig := slDigitA_eq hdl hT (τ l) hi'
    simp only [spValsA, hdig]
    split_ifs with h15
    · simp [spEnd_eq hdl hT (τ l) hi']
    · exact key (.chain l i) ⟨hl, hi, h15⟩ (slGrpArmA_eq hdl hT (τ l) (by omega))
  · have hw : spSibWin l z < 5 := by
      unfold spSibWin spTopWin
      split_ifs <;> omega
    exact spWinArmA_eq hd hT σ hw

end
end LeanVM.Guest.Fast
