module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.Fast.Xmss
public import LeanVM.Guest.LogicKeccak
import Mathlib.Tactic.IntervalCases

/-!
# leanSPHINCS's cells and signature reader, computable

The leanSPHINCS check is inline in `main`'s raw-signature loop `main_loop3` and calls `sp_layer` once
a layer, so what soundness reads (`B1/Sig/SphincsSig.lean`) is read off an iteration's valuation `σ`
and the three calls' frames `τ l`: each name of the check's reference (`SphName`) at the value of
`main_loop3` that owns it in the link's map, each name of `sp_layer`'s (`XName`) at the value of
`sp_layer` that owns it in its own, a dispatch's arm the exponent of its word (`logGTWith`). The
owners are two tables (`SpTabs`):

* `words`, `main_loop3`'s: the claim's cells `c 0..7` (entries `0` to `7`), `r0` (`8`), `rt 0, 1`
  (`9`, `10`), the windows `win 0..3` (`11` to `14`), the FORS windows `fw 0..55` (`15` to `70`), the
  index's pieces `hx 0..4` (`71` to `75`), the layers' returns `t 0..2` (`76` to `78`) and `b 0..2`
  (`79` to `81`), the FORS key's last token `fk 6` (`82`); the arguments and returns of layer `l`'s
  call are read off them (`spLayerArgsA`, `spLayerRetsA`), which name its frame;
* `layer`, `sp_layer`'s: its window `win 0` (`0`), the groups `grp 0..17` (`1` to `18`), the stream's
  cells `st 0..80` (`19` to `99`).

`spCsA_eq`, `sphincsSigOfA_eq`: the readers are `spCs` and `spSigOf` of the map's names.

The signature's hinted values (`SpSlot`) are in no cell: each is the hinted value of the `KECCAK`
row whose registers are its instruction's `pc` and its frame's pointer, `main_loop3`'s `fp` for a FORS
tree's values and the top layer's last two siblings, layer `l`'s call's `fpl l` for its counter, its
chains and its first eight siblings (`rowVal`); a chain at its top digit takes the stream's window.
A slot's `pc` is static per slot and arm (`spPcIdx`), from a table of the instructions' positions
(`pcs`). `spValsA_fits`: given each layer's frame's names satisfying its call (`SpLayerAt`) and the
generic facts that each slot's instruction is a row at those registers and that every row there
holds its `KECCAK` with the row's value (`SpRowsRun`), the values read fit (`SpFits`).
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

/-! ## `main_loop3`'s words -/

/-- The name of `words`' entry `j`. -/
def spWordName (j : ℕ) : Option SphName :=
  if j < 8 then some (.c j) else if j = 8 then some .r0 else if j < 11 then some (.rt (j - 9))
  else if j < 15 then some (.win (j - 11)) else if j < 71 then some (.fw (j - 15))
  else if j < 76 then some (.hx (j - 71)) else if j < 79 then some (.t (j - 76))
  else if j < 82 then some (.b (j - 79)) else if j = 82 then some (.fk 6) else none

/-- A name's entry in `words`, if it has one. -/
def spWordIdx : SphName → Option ℕ
  | .c i => if i < 8 then some i else none
  | .r0 => some 8
  | .rt j => if j < 2 then some (9 + j) else none
  | .win v => if v < 4 then some (11 + v) else none
  | .fw i => if i < 56 then some (15 + i) else none
  | .hx j => if j < 5 then some (71 + j) else none
  | .t l => if l < 3 then some (76 + l) else none
  | .b l => if l < 3 then some (79 + l) else none
  | .fk j => if j = 6 then some 82 else none
  | _ => none

theorem spWordName_of_idx {x : SphName} {j : ℕ} (h : spWordIdx x = some j) :
    j < 83 ∧ spWordName j = some x := by
  cases x <;> simp only [spWordIdx, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case c i =>
    obtain ⟨hi, rfl⟩ := h
    exact ⟨by omega, by rw [spWordName, ite_eq_left hi]⟩
  case r0 =>
    subst h
    exact ⟨by omega, rfl⟩
  case rt i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case win i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case fw i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
    congr 2; omega
  case hx i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case t i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case b i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [spWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case fk i =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl⟩

/-- The word of a name of `main_loop3`'s, at its entry's owner (`0` for a name with no entry). -/
def spNameA (T : SpTabs) (σ : Val) (x : SphName) : E :=
  match spWordIdx x with
  | some j => σ (.n (T.words.getD j 0))
  | none => 0

/-- The claim's eight cells. -/
def spCsA (T : SpTabs) (σ : Val) : List E := spCs (spNameA T σ)

/-- An arm below `bound ≤ 256` of a name's word. -/
def spLogA (T : SpTabs) (σ : Val) (x : SphName) (bound : ℕ) : ℕ := logGTWith T.lanes (spNameA T σ x) bound

/-- The randomizer's 18 bytes. -/
def spRBytesA (T : SpTabs) (σ : Val) : List UInt8 :=
  (spNameA T σ .r0).toBytes ++ [UInt8.ofNat (spLogA T σ (.rt 0) 256), UInt8.ofNat (spLogA T σ (.rt 1) 256)]

/-- **The leanSPHINCS signature `main_loop3`'s check reads**, off its valuation `σ` and the hinted
values `vals`. -/
def sphincsSigOfA (T : SpTabs) (σ : Val) (vals : SpSlot → List UInt8) : Sphincs.SignatureFields where
  randomizer := HashSig.ofLittleEndianBytes 18 (spRBytesA T σ)
  forsOpening ch := ⟨HashSig.ofLittleEndianBytes 18 (vals (.forsSecret ch.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.forsSib ch.val z.val))⟩
  layers l := ⟨Sphincs.ofBigEndianBytes 4 ((vals (.ctr l.val)).take 4),
    fun i => HashSig.ofLittleEndianBytes 18 (vals (.chain l.val i.val)),
    fun z => HashSig.ofLittleEndianBytes 18 (vals (.sib l.val z.val))⟩

/-- Layer `l`'s call's arguments, which with its returns name its frame. -/
def spLayerArgsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := (spLayerArgs l).map (Tm.eval (spNameA T σ))

/-- Layer `l`'s call's returns. -/
def spLayerRetsA (T : SpTabs) (σ : Val) (l : ℕ) : List E := [spNameA T σ (.t l), spNameA T σ (.b l)]

/-! ## `sp_layer`'s words -/

/-- The name of `layer`'s entry `j`. -/
def slWordName (j : ℕ) : Option XName :=
  if j = 0 then some (.win 0) else if j < 19 then some (.grp (j - 1))
  else if j < 100 then some (.st (j - 19)) else none

/-- A name's entry in `layer`, if it has one. -/
def slWordIdx : XName → Option ℕ
  | .win w => if w = 0 then some 0 else none
  | .grp g => if g < 18 then some (1 + g) else none
  | .st m => if m < 81 then some (19 + m) else none
  | _ => none

theorem slWordName_of_idx {x : XName} {j : ℕ} (h : slWordIdx x = some j) :
    j < 100 ∧ slWordName j = some x := by
  cases x <;> simp only [slWordIdx, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  case win w =>
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl⟩
  case grp g =>
    obtain ⟨hg, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [slWordName, ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega
  case st i =>
    obtain ⟨hi, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    rw [slWordName, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2; omega

/-- The word of a name of `sp_layer`'s, off a frame `τ`. -/
def slNameA (T : SpTabs) (τ : Val) (x : XName) : E :=
  match slWordIdx x with
  | some j => τ (.n (T.layer.getD j 0))
  | none => 0

/-- Group `g`'s byte. -/
def slArmA (T : SpTabs) (τ : Val) (g : ℕ) : ℕ := logGTWith T.lanes (slNameA T τ (.grp g)) 256

/-- The window's byte. -/
def slWinA (T : SpTabs) (τ : Val) : ℕ := logGTWith T.lanes (slNameA T τ (.win 0)) 256

/-- Chain `i`'s digit. -/
def slDigitA (T : SpTabs) (τ : Val) (i : ℕ) : ℕ := byteDigit (slArmA T τ (i / 4)) (i % 4)

/-- Chain `i`'s end, the stream's window. -/
def slEndA (T : SpTabs) (τ : Val) (i : ℕ) : List UInt8 := xEnd (slNameA T τ) i

/-! ## The readers are the names' -/

/-- **The tables hold the maps' owners** of every name the readers read: `main_loop3`'s in `m`,
`sp_layer`'s in `ml`. -/
structure SphincsOwn (m : Map SphName) (ml : Map XName) (T : SpTabs) : Prop where
  lanes : T.lanes = gLanes
  words : ∀ j < 83, ∀ x, spWordName j = some x → OwnsIn m (T.words.getD j 0) x
  layer : ∀ j < 100, ∀ x, slWordName j = some x → OwnsIn ml (T.layer.getD j 0) x

/-- `logGTWith` off `gLanes` is `logG`, below `256`. -/
theorem logGTWith_gLanes_eq (x : E) {bound : ℕ} (hb : bound ≤ 256) :
    logGTWith gLanes x bound = logG x bound :=
  (logG_eq_logGT x hb).symm

/-- Every name of the term satisfies `p`. -/
def tmAllV {X : Type} (p : X → Bool) : Tm X → Bool
  | .v x => p x
  | .const _ => true
  | .add a b => tmAllV p a && tmAllV p b
  | .mul a b => tmAllV p a && tmAllV p b

/-- `Tm.eval` reads only a term's names. -/
theorem tmEval_congr {X : Type} {p : X → Bool} {ρ ρ' : X → E} (h : ∀ x, p x = true → ρ x = ρ' x) :
    ∀ t : Tm X, tmAllV p t = true → t.eval ρ = t.eval ρ'
  | .v x, ht => h x ht
  | .const _, _ => rfl
  | .add a b, ht => by
    simp only [tmAllV, Bool.and_eq_true] at ht
    simp only [Tm.eval, tmEval_congr h a ht.1, tmEval_congr h b ht.2]
  | .mul a b, ht => by
    simp only [tmAllV, Bool.and_eq_true] at ht
    simp only [Tm.eval, tmEval_congr h a ht.1, tmEval_congr h b ht.2]

section Eq

variable {m : Map SphName} {ml : Map XName} (hd : distinct m.ent 0 = true)
  (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : Val)

include hd hT

theorem spNameA_eq {x : SphName} (hx : spWordIdx x ≠ none) : spNameA T σ x = m.rho σ x := by
  cases hj : spWordIdx x with
  | none => exact absurd hj hx
  | some j =>
    obtain ⟨hlt, hn⟩ := spWordName_of_idx hj
    unfold spNameA
    rw [hj]
    exact (owns_rho hd σ (hT.words j hlt x hn)).symm

theorem spLogA_eq {x : SphName} (hx : spWordIdx x ≠ none) {bound : ℕ} (hb : bound ≤ 256) :
    spLogA T σ x bound = logG (m.rho σ x) bound := by
  rw [spLogA, hT.lanes, spNameA_eq hd hT σ hx, logGTWith_gLanes_eq _ hb]

/-- **The cells reader is the names'.** -/
theorem spCsA_eq : spCsA T σ = spCs (m.rho σ) := by
  unfold spCsA spCs
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 8 := List.mem_range.mp hi
  exact spNameA_eq hd hT σ (by simp [spWordIdx, hi])

theorem spRBytesA_eq : spRBytesA T σ = spRBytes (m.rho σ) := by
  unfold spRBytesA spRBytes spRt
  rw [spNameA_eq hd hT σ (by simp [spWordIdx]), spLogA_eq hd hT σ (by simp [spWordIdx]) le_rfl,
    spLogA_eq hd hT σ (by simp [spWordIdx]) le_rfl]

/-- **The signature reader is `spSigOf` of the map's names**, for any hinted values. -/
theorem sphincsSigOfA_eq (vals : SpSlot → List UInt8) :
    sphincsSigOfA T σ vals = spSigOf (m.rho σ) vals := by
  unfold sphincsSigOfA spSigOf
  rw [spRBytesA_eq hd hT σ]

/-- **Layer `l`'s call's words are the names'.** -/
theorem spLayerArgsA_eq {l : ℕ} (hl : l < Sphincs.layerCount) :
    spLayerArgsA T σ l = (spLayerArgs l).map (Tm.eval (m.rho σ)) := by
  have hall : ∀ t ∈ spLayerArgs l, tmAllV (fun x => (spWordIdx x).isSome) t = true := by
    simp only [Sphincs.layerCount] at hl
    interval_cases l <;> decide
  unfold spLayerArgsA
  refine List.map_congr_left fun t ht => tmEval_congr (fun x hx => ?_) t (hall t ht)
  exact spNameA_eq hd hT σ (Option.isSome_iff_ne_none.mp hx)

theorem spLayerRetsA_eq {l : ℕ} (hl : l < Sphincs.layerCount) :
    spLayerRetsA T σ l = [m.rho σ (.t l), m.rho σ (.b l)] := by
  have hl : l < 3 := hl
  unfold spLayerRetsA
  rw [spNameA_eq hd hT σ (by simp [spWordIdx, hl]), spNameA_eq hd hT σ (by simp [spWordIdx, hl])]

omit hd in
include hdl in
theorem slNameA_eq {x : XName} (hx : slWordIdx x ≠ none) : slNameA T τ x = ml.rho τ x := by
  cases hj : slWordIdx x with
  | none => exact absurd hj hx
  | some j =>
    obtain ⟨hlt, hn⟩ := slWordName_of_idx hj
    unfold slNameA
    rw [hj]
    exact (owns_rho hdl τ (hT.layer j hlt x hn)).symm

omit hd in
include hdl in
theorem slArmA_eq {g : ℕ} (hg : g < 18) : slArmA T τ g = xArm (ml.rho τ) g := by
  rw [slArmA, hT.lanes, slNameA_eq hdl hT τ (by simp [slWordIdx, hg]), logGTWith_gLanes_eq _ le_rfl]
  rfl

omit hd in
include hdl in
theorem slWinA_eq : slWinA T τ = xWin (ml.rho τ) 0 := by
  rw [slWinA, hT.lanes, slNameA_eq hdl hT τ (by simp [slWordIdx]), logGTWith_gLanes_eq _ le_rfl]
  rfl

omit hd in
include hdl in
theorem slDigitA_eq {i : ℕ} (hi : i < 72) : slDigitA T τ i = xDigit (ml.rho τ) i := by
  unfold slDigitA xDigit
  rw [slArmA_eq hdl hT τ (by omega)]

omit hd in
include hdl in
theorem slEndA_eq {i : ℕ} (hi : i < 72) : slEndA T τ i = xEnd (ml.rho τ) i := by
  have hc : xEndCell i + 1 < 81 := by unfold xEndCell; omega
  unfold slEndA xEnd
  rw [slNameA_eq hdl hT τ (by simp [slWordIdx]; omega), slNameA_eq hdl hT τ (by simp [slWordIdx]; omega)]

end Eq

/-! ## The tables, checked -/

/-- **`SphincsOwn`'s tables, decided**: their sizes, and one pass over each. -/
def sphincsOwnB (m : Map SphName) (ml : Map XName) (T : SpTabs) : Bool :=
  decide (83 ≤ T.words.size) && decide (100 ≤ T.layer.size) && ownsFrom m spWordName 0 T.words.toList &&
    ownsFrom ml slWordName 0 T.layer.toList

/-- **The tables hold the maps' owners**, from the decided check. -/
theorem sphincsOwn_of {m : Map SphName} {ml : Map XName} {T : SpTabs} (hl : T.lanes = gLanes)
    (h : sphincsOwnB m ml T = true) : SphincsOwn m ml T := by
  simp only [sphincsOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hl, fun j hj x hx => ownsFrom_array h.1.2 (by omega) hx,
    fun j hj x hx => ownsFrom_array h.2 (by omega) hx⟩

/-! ## The hinted values, by registers -/

/-- The entry of `pcs` holding slot `s`'s instruction's position in arm `k`: FORS tree `ch`'s secret
at `SP_FORS_ARMS ch + k`, its sibling `z` after the secrets', the top layer's siblings `8`, `9` (in
`main_loop3`), then a layer's counter, its siblings below `8` and its chains' starts (in `sp_layer`,
whatever the layer). -/
def spPcIdx : SpSlot → ℕ → ℕ
  | .forsSecret ch, k => spArms * ch + k
  | .forsSib ch z, k => spArms * (spTrees + spHeight * ch + z) + k
  | .sib _ z, k =>
    if z < 8 then spArms * spTrees * (spHeight + 1) + 513 + 256 * z + k
    else spArms * spTrees * (spHeight + 1) + 256 * (z - 8) + k
  | .ctr _, _ => spArms * spTrees * (spHeight + 1) + 512
  | .chain _ i, k => spArms * spTrees * (spHeight + 1) + 2561 + 256 * i + k

/-- The `pc` of slot `s`'s instruction in arm `k`: `g` to its position. -/
def spPc (pcs : Array ℕ) (s : SpSlot) (k : ℕ) : K := addressOfIndex (pcs.getD (spPcIdx s k) 0)

/-- A slot's frame pointer: `main_loop3`'s for the FORS trees' values and the top layer's last two
siblings, layer `l`'s call's for the rest of its values. -/
def spSlotFp (fp : K) (fpl : ℕ → K) : SpSlot → K
  | .forsSecret _ => fp
  | .forsSib _ _ => fp
  | .ctr l => fpl l
  | .chain l _ => fpl l
  | .sib l z => if z < 8 then fpl l else fp

/-- A FORS window's arm, off the frame. -/
def spFwA (T : SpTabs) (σ : Val) (w : ℕ) : ℕ := spLogA T σ (.fw w) spArms

/-- A slot's arm, off the frames: a FORS value's window's, a chain's group's, a layer sibling's
window's, a top sibling's top window's. -/
def spSlotArmA (T : SpTabs) (σ : Val) (τ : ℕ → Val) : SpSlot → ℕ
  | .forsSecret ch => spFwA T σ (2 * ch)
  | .forsSib ch z => if z < spHalf then spFwA T σ (2 * ch) else spFwA T σ (2 * ch + 1)
  | .ctr _ => 0
  | .chain l i => slArmA T (τ l) (i / 4)
  | .sib l z => if z < 8 then slWinA T (τ l) else spLogA T σ (.win 3) 256

/-- **The hinted values the decoder reads**: each slot's at its instruction's registers, a chain at
its top digit the stream's window. -/
def spValsA (T : SpTabs) (pcs : Array ℕ) (rows : List (Registers K × Vector UInt8 18)) (fp : K)
    (fpl : ℕ → K) (σ : Val) (τ : ℕ → Val) (s : SpSlot) : List UInt8 :=
  match s with
  | .chain l i => if slDigitA T (τ l) i = 3 then slEndA T (τ l) i
    else rowVal rows (spPc pcs s (spSlotArmA T σ τ s)) (spSlotFp fp fpl s)
  | s => rowVal rows (spPc pcs s (spSlotArmA T σ τ s)) (spSlotFp fp fpl s)

/-- **The command holds at row `q` with the value `v`**: `CmdFitsG` at a named row. -/
def CmdFitsAtG {X : Type} (rd : Reader) (ρ : X → E) (c : Cmd X) (q : ℕ) (v : List UInt8) : Prop :=
  match c with
  | .keccak msgs tok outs imm flags =>
    q < rd.rows ∧ KeccakAt rd q (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags ∧
      ∃ input, keccakInput flags (cellsOf flags (msgs.map (Tm.eval ρ))) (K.ofBits imm) (rd.prev q) v =
        some input ∧ rd.out q = keccakF1600 input
  | _ => False

/-- **Some row has the registers `(pc, fp)`, and every row there holds the command `c` with its own
value.** -/
def RowsFit {X : Type} (rd : Reader) (ρ : X → E) (rows : List (Registers K × Vector UInt8 18))
    (pc fp : K) (c : Cmd X) : Prop :=
  (∃ q, ∃ hq : q < rows.length, rows[q].1 = ⟨pc, fp⟩) ∧
    ∀ q (hq : q < rows.length), rows[q].1 = ⟨pc, fp⟩ → CmdFitsAtG rd ρ c q rows[q].2.toList

/-- **The value read at the registers fits the command.** -/
theorem RowsFit.fits {X : Type} {rd : Reader} {ρ : X → E} {rows : List (Registers K × Vector UInt8 18)}
    {pc fp : K} {c : Cmd X} (h : RowsFit rd ρ rows pc fp c) : CmdFitsG rd ρ c (rowVal rows pc fp) := by
  obtain ⟨q, hq, hr, hv⟩ := rowVal_of h.1
  have ha := h.2 q hq hr
  rw [hv]
  unfold CmdFitsAtG at ha
  unfold CmdFitsG
  split at ha
  · exact ⟨q, ha⟩
  · exact ha.elim

/-- **A table's rows at an executed `KECCAK` fit its command**: the instruction at `g^pc` is the
offset-form `KECCAK` whose immediate and flags are the command's, it ran at `(g^pc, fp)` on a run
that halts (`SafeReached`), and the words at its operands are the command's terms at `ρ`; then
some row has those registers (`KeccakTable.exists_row_of_reached`) and every row there holds the
command with its own value (`KeccakTable.keccakAt_row`). -/
theorem rowsFit_of_table {X : Type} {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {rows : KeccakRows} (T : KeccakTable prog L rows) {pc k : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (hreach : SafeReached prog L (k + 1) ⟨addressOfIndex pc, fp⟩) {ρ : X → E}
    {msgs : List (Tm X)} {tokt : Tm X} {outs : List (Tm X)}
    (hmsg : ∀ c : Fin 9, flags.skips c = false → ∀ w,
      L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some w →
        w = Core.cells9 (msgs.map (Tm.eval ρ)) c)
    (htok : flags.linked = true → ∀ w, L.read (fp * addressOfIndex tok) = some w → w = tokt.eval ρ)
    (h0 : (flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
      w = (outs.map (Tm.eval ρ)).getD 0 0)
    (h1 : (flags.sw.isSome || flags.w1) = true → ∀ w,
      L.read (fp * addressOfIndex (out + 1)) = some w → w = (outs.map (Tm.eval ρ)).getD 1 0)
    (h2 : flags.more = true → ∀ w, L.read (fp * addressOfIndex (out + 2)) = some w →
      w = (outs.map (Tm.eval ρ)).getD 2 0) :
    RowsFit (KeccakTable.tableReader prog L rows) ρ rows (addressOfIndex pc) fp
      (.keccak msgs tokt outs imm flags) := by
  refine ⟨T.exists_row_of_reached hf hreach, fun q hq hr => ?_⟩
  obtain ⟨hK, hin⟩ := T.keccakAt_row hf hq hr hmsg htok h0 h1 h2
  exact ⟨by rw [T.rows_eq]; exact hq, hK, hin⟩

/-- **A slot's `KECCAK` ran at `(g^pc, fp)` as its command**: the instruction there is the
offset-form `KECCAK` with the command's immediate and flags, reached on a run that halts, and its
operands' words are the command's terms at `ρ`. What the generic route gives each slot's
instruction (`rowsFit_of_ran`). -/
def KeccakRan {X : Type} {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) (pc : ℕ) (fp : K)
    (ρ : X → E) (c : Cmd X) : Prop :=
  match c with
  | .keccak msgs tokt outs imm flags =>
    ∃ (k m0 m1 m2 m3 m4 m5 run b8 tok out : ℕ),
      prog.fetch (addressOfIndex pc) =
        some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction ∧
      SafeReached prog L (k + 1) ⟨addressOfIndex pc, fp⟩ ∧
      (∀ c : Fin 9, flags.skips c = false → ∀ w,
        L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some w →
          w = Core.cells9 (msgs.map (Tm.eval ρ)) c) ∧
      (flags.linked = true → ∀ w, L.read (fp * addressOfIndex tok) = some w → w = tokt.eval ρ) ∧
      ((flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
        w = (outs.map (Tm.eval ρ)).getD 0 0) ∧
      ((flags.sw.isSome || flags.w1) = true → ∀ w,
        L.read (fp * addressOfIndex (out + 1)) = some w → w = (outs.map (Tm.eval ρ)).getD 1 0) ∧
      (flags.more = true → ∀ w, L.read (fp * addressOfIndex (out + 2)) = some w →
        w = (outs.map (Tm.eval ρ)).getD 2 0)
  | _ => False

/-- **A slot's `KECCAK` that ran fits its rows.** -/
theorem rowsFit_of_ran {X : Type} {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {rows : KeccakRows} (T : KeccakTable prog L rows) {pc : ℕ} {fp : K} {ρ : X → E} {c : Cmd X}
    (h : KeccakRan prog L pc fp ρ c) :
    RowsFit (KeccakTable.tableReader prog L rows) ρ rows (addressOfIndex pc) fp c := by
  unfold KeccakRan at h
  split at h
  · obtain ⟨k, m0, m1, m2, m3, m4, m5, run, b8, tok, out, hf, hr, hmsg, htok, h0, h1, h2⟩ := h
    exact rowsFit_of_table T hf hr hmsg htok h0 h1 h2
  · exact h.elim

/-- A FORS sibling's window's arm: the low window's below `SP_FORS_HALF`, else the high one's. -/
noncomputable def spSibArm (ρ : SphName → E) (ch z : ℕ) : ℕ :=
  if z < spHalf then spFw ρ (2 * ch) else spFw ρ (2 * ch + 1)

/-- **Each slot's instruction is a row at its registers, and every row there fits**: the generic
facts (an executed `KECCAK` step is a row at its registers; a row's step reads its cells from the one
memory, so its `KECCAK` holds with that row's hinted value) at the slots, `main_loop3`'s names `ρ`
and frame pointer `fp`, the layers' calls' names `ρl l` and frame pointers `fpl l`, and the positions
`pcs`. A chain at its top digit has no row. -/
def SpRowsRun (rd : Reader) (ρ : SphName → E) (ρl : ℕ → XName → E)
    (rows : List (Registers K × Vector UInt8 18)) (fp : K) (fpl : ℕ → K) (pcs : Array ℕ) : Prop :=
  (∀ ch < spTrees, RowsFit rd ρ rows (spPc pcs (.forsSecret ch) (spFw ρ (2 * ch))) fp (spSecretCmd ρ ch) ∧
    ∀ z < spHeight, RowsFit rd ρ rows (spPc pcs (.forsSib ch z) (spSibArm ρ ch z)) fp (spForsSibCmd ρ ch z)) ∧
  (∀ l < Sphincs.layerCount, RowsFit rd (ρl l) rows (spPc pcs (.ctr l) 0) (fpl l) spEncCmd ∧
    (∀ i < Sphincs.chainCount, xDigit (ρl l) i ≠ 3 →
      RowsFit rd (ρl l) rows (spPc pcs (.chain l i) (xArm (ρl l) (i / 4))) (fpl l) (xChainCmd (ρl l) i)) ∧
    ∀ z < 8, RowsFit rd (ρl l) rows (spPc pcs (.sib l z) (xWin (ρl l) 0)) (fpl l)
      (spNode (xWin (ρl l) 0) (z + 1))) ∧
  ∀ z < 2, RowsFit rd ρ rows (spPc pcs (.sib 2 (8 + z)) (spTopH ρ)) fp (spTopSibCmd ρ z)

/-- **The decoded values fit their rows**, given each layer's frame's names satisfying its call. -/
theorem spValsA_fits {m : Map SphName} {ml : Map XName} (hd : distinct m.ent 0 = true)
    (hdl : distinct ml.ent 0 = true) {T : SpTabs} (hT : SphincsOwn m ml T) (σ : Val) (τ : ℕ → Val)
    {rd : Reader} {rows : List (Registers K × Vector UInt8 18)} {fp : K} {fpl : ℕ → K} {pcs : Array ℕ}
    (hL : ∀ l < Sphincs.layerCount, SpLayerAt rd (m.rho σ) l (ml.rho (τ l)))
    (hrun : SpRowsRun rd (m.rho σ) (fun l => ml.rho (τ l)) rows fp fpl pcs) :
    SpFits rd (m.rho σ) (spValsA T pcs rows fp fpl σ τ) := by
  obtain ⟨hF, hLr, hTop⟩ := hrun
  have hTr : spTrees = 28 := rfl
  have hfw : ∀ w < 56, spFwA T σ w = spFw (m.rho σ) w := fun w hw =>
    spLogA_eq hd hT σ (by simp [spWordIdx, hw]) (by decide)
  refine ⟨fun s => ?_, fun ch hch => ⟨?_, fun z hz => ?_⟩, fun l hl => ⟨_, hL l hl, ?_, fun i hi => ?_,
    fun z hz => ?_⟩, fun z hz => ?_⟩
  · cases s with
    | chain l i =>
      simp only [spValsA]
      split
      · exact length_xEnd _ _
      · exact length_rowVal _ _ _
    | _ => exact length_rowVal _ _ _
  · have h := (hF ch hch).1.fits
    simp only [spValsA, spSlotArmA, spSlotFp, hfw (2 * ch) (by omega)]
    exact h
  · have h := ((hF ch hch).2 z hz).fits
    have ha : (if z < spHalf then spFwA T σ (2 * ch) else spFwA T σ (2 * ch + 1)) = spSibArm (m.rho σ) ch z := by
      unfold spSibArm
      rw [hfw _ (by omega), hfw _ (by omega)]
    simp only [spValsA, spSlotArmA, spSlotFp, ha]
    exact h
  · exact (hLr l hl).1.fits
  · have hi' : i < 72 := hi
    have hd3 := slDigitA_eq hdl hT (τ l) hi'
    by_cases h3 : xDigit (ml.rho (τ l)) i = 3
    · rw [ite_eq_left h3]
      simp only [spValsA, hd3, h3, ↓reduceIte, slEndA_eq hdl hT (τ l) hi']
    · rw [ite_eq_right h3]
      simp only [spValsA, hd3, h3, ↓reduceIte, spSlotArmA, spSlotFp,
        slArmA_eq hdl hT (τ l) (g := i / 4) (by omega)]
      exact ((hLr l hl).2.1 i hi h3).fits
  · simp only [spValsA, spSlotArmA, spSlotFp, hz, ↓reduceIte, slWinA_eq hdl hT (τ l)]
    exact ((hLr l hl).2.2 z hz).fits
  · have h := (hTop z hz).fits
    simp only [spValsA, spSlotArmA, spSlotFp, show ¬ 8 + z < 8 by omega, ↓reduceIte]
    rwa [spLogA_eq hd hT σ (by simp [spWordIdx]) le_rfl]


/-! ## The rows from the run -/

/-- **leanSPHINCS's slots fit their rows** when each slot's `KECCAK` ran (`KeccakRan`) at its
position (`spPc`) and frame: `main_loop3`'s for the FORS values and the top's, each layer's call's
for its own. -/
theorem spRowsRun_of_ran {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {rows : KeccakRows}
    (T : KeccakTable prog L rows) {ρ : SphName → E} {ρl : ℕ → XName → E} {fp : K} {fpl : ℕ → K}
    {pcs : Array ℕ}
    (hf : ∀ ch < spTrees,
      KeccakRan prog L (pcs.getD (spPcIdx (.forsSecret ch) (spFw ρ (2 * ch))) 0) fp ρ (spSecretCmd ρ ch) ∧
      ∀ z < spHeight,
        KeccakRan prog L (pcs.getD (spPcIdx (.forsSib ch z) (spSibArm ρ ch z)) 0) fp ρ (spForsSibCmd ρ ch z))
    (hl : ∀ l < Sphincs.layerCount,
      KeccakRan prog L (pcs.getD (spPcIdx (.ctr l) 0) 0) (fpl l) (ρl l) spEncCmd ∧
      (∀ i < Sphincs.chainCount, xDigit (ρl l) i ≠ 3 →
        KeccakRan prog L (pcs.getD (spPcIdx (.chain l i) (xArm (ρl l) (i / 4))) 0) (fpl l) (ρl l)
          (xChainCmd (ρl l) i)) ∧
      ∀ z < 8, KeccakRan prog L (pcs.getD (spPcIdx (.sib l z) (xWin (ρl l) 0)) 0) (fpl l) (ρl l)
        (spNode (xWin (ρl l) 0) (z + 1)))
    (ht : ∀ z < 2, KeccakRan prog L (pcs.getD (spPcIdx (.sib 2 (8 + z)) (spTopH ρ)) 0) fp ρ (spTopSibCmd ρ z)) :
    SpRowsRun (KeccakTable.tableReader prog L rows) ρ ρl rows fp fpl pcs :=
  ⟨fun ch hch => ⟨rowsFit_of_ran T (hf ch hch).1, fun z hz => rowsFit_of_ran T ((hf ch hch).2 z hz)⟩,
    fun l hl' => ⟨rowsFit_of_ran T (hl l hl').1, fun i hi h3 => rowsFit_of_ran T ((hl l hl').2.1 i hi h3),
      fun z hz => rowsFit_of_ran T ((hl l hl').2.2 z hz)⟩,
    fun z hz => rowsFit_of_ran T (ht z hz)⟩

theorem cmdFitsAt_eq_G (rd : Reader) (ρ : XName → E) (c : Cmd XName) (q : ℕ) (v : List UInt8) :
    CmdFitsAt rd ρ c q v = CmdFitsAtG rd ρ c q v := by
  cases c <;> rfl

/-- **leanXMSS's slots fit their rows** when each running slot's `KECCAK` ran at its position. -/
theorem xRowsRun_of_ran {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {rows : KeccakRows}
    (T : KeccakTable prog L rows) {ρ : XName → E} {fp : K} {pcs : Array ℕ}
    (h : ∀ s, xSlotRuns ρ s →
      KeccakRan prog L (pcs.getD (xPcIdx s (xSlotArm ρ s)) 0) fp ρ (xSlotCmd ρ s)) :
    XRowsRun (KeccakTable.tableReader prog L rows) ρ rows fp pcs := by
  intro s hs
  obtain ⟨hex, hall⟩ := rowsFit_of_ran T (h s hs)
  exact ⟨hex, fun q hq hr => by rw [cmdFitsAt_eq_G]; exact hall q hq hr⟩

end
end LeanVM.Guest.Fast
