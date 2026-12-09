module

import LeanVM.ToMathlib.List
import LeanVM.Guest.B1.Sig.Bytes
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Ram.Lang.Rewrite

/-!
# leanSPHINCS's check, off the sites and the rows

`sphincsCheckR T d L pcs fo` reads the raw leanSPHINCS check `main_loop3`'s iteration makes off its
frame `fo`, the dictionary `d` an argument: the words of `main_loop3`'s owner table (the site
`sphincsFrame`, `spNameW`), each layer's `sp_layer` frame (its call's words off them, `layerR`) and
its words (the site `layerFrame`, `slNameW`; its call's words `layerArgsR`), the dispatches' exponents off the lane table, then
each hinted value's digest off the rows index (`rowDigR`; the counter's bytes, `rowValR`) at its
instruction's `pc` in its arm (the positions as `pc`s, `pcsK`) and its frame's pointer (`main_loop3`'s, or its layer's), eagerly, so no closure holds the
dictionary. **`sphincsCheckR_eq`**: it is `Fast.spCsA` and `Fast.sphincsSigOfA` of the frame map's
frame at the hinted values `Fast.svN` reads off the rows.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

/-- The word of a name of `main_loop3`'s, off its owners' words `ws` (`Fast.spNameA`). -/
def spNameW (ws : Array E) (x : SphName) : E :=
  match spWordIdx x with
  | some j => ws.getD j 0
  | none => 0

/-- The word of a name of `sp_layer`'s, off its owners' words `lw` (`Fast.slNameA`). -/
def slNameW (lw : Array E) (x : XName) : E :=
  match slWordIdx x with
  | some j => lw.getD j 0
  | none => 0

/-- Layer `l`'s call's arguments (`spLayerArgs`), each term evaluated at `main_loop3`'s words `ws`:
no term built. -/
def layerArgsR (ws : Array E) (l : ℕ) : List E :=
  if l = 0 then
    [spNameW ws (.c 0), spNameW ws (.c 1), spNameW ws (.hx spK0),
      spNameW ws (.hx spT0) * word (2 ^ 40) 0 + word spTreeType 0, spNameW ws (.fk 6),
      spNameW ws (.win 0)]
  else if l = 1 then
    [spNameW ws (.c 0), spNameW ws (.c 1) + spWordN (yTower * 2 ^ 16), spNameW ws (.hx spK1),
      spNameW ws (.hx spT1) * word (2 ^ 40) 0 + word spTreeType 0, spNameW ws (.t 0),
      spNameW ws (.win 1)]
  else
    [spNameW ws (.c 0), spNameW ws (.c 1) + spWordN (yTower * 2 ^ 17), spNameW ws (.hx spT1),
      word spTreeType 0 + spWordN (yTower * 2 ^ 8) * spNameW ws (.hx spH3), spNameW ws (.t 1),
      spNameW ws (.win 2)]

theorem layerArgsR_eq (ws : Array E) (l : ℕ) :
    layerArgsR ws l = (spLayerArgs l).map (Tm.eval (spNameW ws)) := by
  unfold layerArgsR spLayerArgs
  split_ifs <;> rfl

/-- **A stream's window's digest**, off its two cells' number: its `18` bytes from byte `2c`
(`windowDigR_eq`). -/
def windowDigR (c : ℕ) (a b : E) : BitVec (8 * 18) :=
  BitVec.ofFin ⟨(cellNat a + 2 ^ 128 * cellNat b) / 2 ^ (16 * c) % 2 ^ (8 * 18),
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem windowDigR_eq (c : ℕ) (hc : c < 8) (a b : E) :
    HashSig.ofLittleEndianBytes 18 (streamWindow ⟨c, hc⟩ a b) = windowDigR c a b := by
  apply BitVec.eq_of_toNat_eq
  have hN : a.toBytes ++ b.toBytes = leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16) := by
    rw [leBytes_add_mul _ _ _ _ (by have := cellNat_lt a; norm_num; omega),
      ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes]
    rfl
  have hw : ((leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16)).drop (2 * c)).take 18 =
      leBytes ((cellNat a + 256 ^ 16 * cellNat b) / 256 ^ (2 * c)) 18 := by
    rw [show 16 + 16 = 2 * c + (18 + (14 - 2 * c)) by omega, ← leBytes_append,
      List.drop_left' (length_leBytes _ _), ← leBytes_append, List.take_left' (length_leBytes _ _)]
  have h1 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
  have h2 : (256 : ℕ) ^ (2 * c) = 2 ^ (16 * c) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    ring_nf
  have h3 : (256 : ℕ) ^ 18 = 2 ^ (8 * 18) := by norm_num
  simp only [HashSig.ofLittleEndianBytes, streamWindow, windowDigR, BitVec.toNat_ofNat,
    BitVec.toNat_ofFin]
  rw [hN, hw]
  change leNat _ % _ = _
  rw [leNat_leBytes, h1, h2, h3, Nat.mod_mod]

/-- FORS trees `ch, ch + 1, …`' secrets' digests, `n` of them, at their low windows' arms (`fws`), the
positions as `pc`s (`pcsK`). -/
def forsSecretsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) : ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, ch =>
    rowDigR d (pcs.getD (spPcIdx (.forsSecret ch) (fws.getD (2 * ch) 0)) 1) fp ::
      forsSecretsR d pcs fws fp n (ch + 1)

/-- FORS tree `ch`'s siblings' digests at heights `z, z + 1, …`, `n` of them, at their windows'
arms. -/
def forsSibsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) (ch : ℕ) :
    ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, z =>
    rowDigR d (pcs.getD (spPcIdx (.forsSib ch z)
        (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)) 1) fp ::
      forsSibsR d pcs fws fp ch n (z + 1)

/-- FORS trees `ch, ch + 1, …`' siblings, `n` trees, each `forsTreeHeight`. -/
def forsPathsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) :
    ℕ → ℕ → List (Array (BitVec (8 * 18)))
  | 0, _ => []
  | n + 1, ch =>
    (forsSibsR d pcs fws fp ch Sphincs.forsTreeHeight 0).toArray :: forsPathsR d pcs fws fp n (ch + 1)

/-- Layer `l`'s chains' digests `i, i + 1, …`, `n` of them, off its words `lw` and groups' arms
`arms`: at its top digit the stream's window's, else its row's at the layer's frame `fpl`. -/
def spChainsR (d : Dict) (pcs : Array K) (lw : Array E) (arms : Array ℕ) (l : ℕ) (fpl : K) :
    ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, i =>
    (if byteDigit (arms.getD (i / 4) 0) (i % 4) = 3 then
      windowDigR (i % 8) (lw.getD (19 + xEndCell i) 0) (lw.getD (19 + (xEndCell i + 1)) 0)
    else rowDigR d (pcs.getD (spPcIdx (.chain l i) (arms.getD (i / 4) 0)) 1) fpl) ::
      spChainsR d pcs lw arms l fpl n (i + 1)

/-- Layer `l`'s siblings' digests at heights `z, z + 1, …`, `n` of them: below `8` at the layer's
window's arm `win` and frame `fpl`, above at the top window's arm `top` and `main_loop3`'s frame
`fp`. -/
def spSibsR (d : Dict) (pcs : Array K) (l win top : ℕ) (fpl fp : K) :
    ℕ → ℕ → List (BitVec (8 * 18))
  | 0, _ => []
  | n + 1, z =>
    (if z < 8 then rowDigR d (pcs.getD (spPcIdx (.sib l z) win) 1) fpl
    else rowDigR d (pcs.getD (spPcIdx (.sib l z) top) 1) fp) ::
      spSibsR d pcs l win top fpl fp n (z + 1)

/-- **Layer `l`'s values**, off `main_loop3`'s words `ws` and frame `fp`: its counter's row, its
chains' and siblings' digests, in its `sp_layer` call's frame (looked up by the call's words). -/
def layerR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K)
    (l : ℕ) : List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)) :=
  let fol := frR d (fn_idx% sp_layer) (layerArgsR ws l) [spNameW ws (.t l), spNameW ws (.b l)]
  let lw := (fwList d L fol (siteList T.layerFrame spLayerWordsList.length)).toArray
  let fpl := fol.getD 0
  let arms := (logGTList d 256 ((List.range 18).map fun g ↦ lw.getD (1 + g) 0)).toArray
  (rowValR d (pcs.getD (spPcIdx (.ctr l) 0) 1) fpl,
    (spChainsR d pcs lw arms l fpl Sphincs.chainCount 0).toArray,
    (spSibsR d pcs l (logGTR d (lw.getD 0 0) 256) (logGTR d (spNameW ws (.win 3)) 256) fpl fp
      10 0).toArray)

/-- Layers `l, l + 1, …`' values, `n` of them (`layerR`). -/
def layersR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K) :
    ℕ → ℕ → List (List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))
  | 0, _ => []
  | n + 1, l => layerR T d L pcs ws fp l :: layersR T d L pcs ws fp n (l + 1)

/-- **FORS tree `ch`'s opening**, off the trees' secrets' and paths' digests. -/
def forsOpeningR (secrets : Array (BitVec (8 * 18))) (paths : Array (Array (BitVec (8 * 18))))
    (ch : ℕ) : Sphincs.ForsTreeOpening :=
  ⟨secrets.getD ch 0, fun z ↦ (paths.getD ch #[]).getD z.val 0⟩

/-- **Layer `layer`'s signature**, off its values `v` (`layerR`'s). -/
def layerSigR (v : List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))
    (layer : Sphincs.Layer) : Sphincs.LayerSignature layer :=
  ⟨Sphincs.ofBigEndianBytes 4 (v.1.take 4), fun i ↦ v.2.1.getD i.val 0, fun z ↦ v.2.2.getD z.val 0⟩

/-- **The layers' signatures**, off their values (`layerR`'s), bottom first: `depFin3` with its
domain cast to `Sphincs.Layer`, where the layers' encoding is found. -/
def layerSigsR (lays : Array (List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))) :
    (layer : Sphincs.Layer) → Sphincs.LayerSignature layer :=
  LeanVM.Ram.Lang.depFin3 (β := fun i : Fin 3 ↦ Sphincs.LayerSignature (Fin.cast (by decide) i))
    (layerSigR (lays.getD 0 ([], #[], #[])) 0) (layerSigR (lays.getD 1 ([], #[], #[])) 1)
    (layerSigR (lays.getD 2 ([], #[], #[])) 2)

/-- The randomizer's bytes: its cell `r0`, then its last two bytes. -/
def spRBytesR (r0 : E) (rt0 rt1 : ℕ) : List UInt8 := r0.toBytes ++ [UInt8.ofNat rt0, UInt8.ofNat rt1]

/-- **The signature**, off its values: the randomizer's bytes, the FORS trees' secrets and paths,
the layers' values. -/
def sphincsSigOfR (rb : List UInt8) (secrets : Array (BitVec (8 * 18)))
    (paths : Array (Array (BitVec (8 * 18))))
    (lays : Array (List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))) :
    Sphincs.SignatureFields :=
  ⟨HashSig.ofLittleEndianBytes 18 rb, fun ch ↦ forsOpeningR secrets paths ch.val, layerSigsR lays⟩

/-- **A raw leanSPHINCS check, off `main_loop3`'s frame `fo`** (`Fast.spCsA`,
`Fast.sphincsSigOfA`): the claim's cells and the signature, its hinted values off the rows index. -/
def sphincsCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (fo : Option K) :
    List E × Sphincs.SignatureFields :=
  let ws := (fwList d L fo (siteList T.sphincsFrame spWordsList.length)).toArray
  let fp := fo.getD 0
  let fws := (logGTList d spArms ((List.range (2 * Sphincs.forsTreeCount)).map fun w ↦
    spNameW ws (.fw w))).toArray
  let secrets := (forsSecretsR d pcs fws fp Sphincs.forsTreeCount 0).toArray
  let paths := (forsPathsR d pcs fws fp Sphincs.forsTreeCount 0).toArray
  let lays := (layersR T d L pcs ws fp Sphincs.layerCount 0).toArray
  (spCs (spNameW ws), sphincsSigOfR (spRBytesR (spNameW ws .r0) (logGTR d (spNameW ws (.rt 0)) 256)
    (logGTR d (spNameW ws (.rt 1)) 256)) secrets paths lays)

/-! ## The reader is the frame map's -/

theorem forsSecretsR_eq (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) : ∀ n ch,
    forsSecretsR d pcs fws fp n ch = (List.range' ch n).map fun ch ↦
      rowDigR d (pcs.getD (spPcIdx (.forsSecret ch) (fws.getD (2 * ch) 0)) 1) fp
  | 0, _ => rfl
  | n + 1, ch => by
    rw [forsSecretsR, forsSecretsR_eq d pcs fws fp n (ch + 1), List.range'_succ, List.map_cons]

theorem forsSibsR_eq (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) (ch : ℕ) : ∀ n z,
    forsSibsR d pcs fws fp ch n z = (List.range' z n).map fun z ↦
      rowDigR d (pcs.getD (spPcIdx (.forsSib ch z)
        (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)) 1) fp
  | 0, _ => rfl
  | n + 1, z => by
    rw [forsSibsR, forsSibsR_eq d pcs fws fp ch n (z + 1), List.range'_succ, List.map_cons]

theorem forsPathsR_eq (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) : ∀ n ch,
    forsPathsR d pcs fws fp n ch = (List.range' ch n).map fun ch ↦
      (forsSibsR d pcs fws fp ch Sphincs.forsTreeHeight 0).toArray
  | 0, _ => rfl
  | n + 1, ch => by
    rw [forsPathsR, forsPathsR_eq d pcs fws fp n (ch + 1), List.range'_succ, List.map_cons]

theorem spChainsR_eq (d : Dict) (pcs : Array K) (lw : Array E) (arms : Array ℕ) (l : ℕ) (fpl : K) :
    ∀ n i, spChainsR d pcs lw arms l fpl n i = (List.range' i n).map fun i ↦
      if byteDigit (arms.getD (i / 4) 0) (i % 4) = 3 then
        windowDigR (i % 8) (lw.getD (19 + xEndCell i) 0) (lw.getD (19 + (xEndCell i + 1)) 0)
      else rowDigR d (pcs.getD (spPcIdx (.chain l i) (arms.getD (i / 4) 0)) 1) fpl
  | 0, _ => rfl
  | n + 1, i => by
    rw [spChainsR, spChainsR_eq d pcs lw arms l fpl n (i + 1), List.range'_succ, List.map_cons]

theorem spSibsR_eq (d : Dict) (pcs : Array K) (l win top : ℕ) (fpl fp : K) : ∀ n z,
    spSibsR d pcs l win top fpl fp n z = (List.range' z n).map fun z ↦
      if z < 8 then rowDigR d (pcs.getD (spPcIdx (.sib l z) win) 1) fpl
      else rowDigR d (pcs.getD (spPcIdx (.sib l z) top) 1) fp
  | 0, _ => rfl
  | n + 1, z => by
    rw [spSibsR, spSibsR_eq d pcs l win top fpl fp n (z + 1), List.range'_succ, List.map_cons]

theorem layersR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K) (ws : Array E)
    (fp : K) : ∀ n l, layersR T d L pcs ws fp n l = (List.range' l n).map (layerR T d L pcs ws fp)
  | 0, _ => rfl
  | n + 1, l => by
    rw [layersR, layersR_eq T d L pcs ws fp n (l + 1), List.range'_succ, List.map_cons]

theorem sigFields_congr {a a' : Sphincs.Randomizer} {b b' : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening}
    {c c' : (l : Sphincs.Layer) → Sphincs.LayerSignature l} (ha : a = a') (hb : b = b') (hc : c = c') :
    Sphincs.SignatureFields.mk a b c = ⟨a', b', c'⟩ := by
  subst ha hb hc
  rfl

theorem layerSig_congr {l : Sphincs.Layer} {a a' : Sphincs.EncodingCounter}
    {b b' : Sphincs.ChainIndex → Sphincs.Digest} {c c' : Fin (Sphincs.layerHeight l) → Sphincs.Digest}
    (ha : a = a') (hb : b = b') (hc : c = c') : Sphincs.LayerSignature.mk a b c = ⟨a', b', c'⟩ := by
  subst ha hb hc
  rfl

theorem spNameW_eq {ws : Array E} {σ : Val}
    (h : ∀ j < 83, ws.getD j 0 = σ (.n (spTabs.words.getD j 0))) :
    spNameW ws = spNameA spTabs σ := by
  funext x
  unfold spNameW spNameA
  cases hj : spWordIdx x with
  | none => rfl
  | some j => exact h j (spWordName_of_idx hj).1

theorem slNameW_eq {lw : Array E} {τ : Val}
    (h : ∀ j < 100, lw.getD j 0 = τ (.n (spTabs.layer.getD j 0))) :
    slNameW lw = slNameA spTabs τ := by
  funext x
  unfold slNameW slNameA
  cases hj : slWordIdx x with
  | none => rfl
  | some j => exact h j (slWordName_of_idx hj).1

/-- **Off the frame map's frame, the check is `Fast.spCsA` and `Fast.sphincsSigOfA`** at the hinted
values `Fast.svN` reads off the rows `R`, the lane table holding the first `256` powers and the
rows index the rows' (`hR`). -/
theorem sphincsCheckR_eq {d : Dict} (hl : Lanes256 d) {R : KeccakRows}
    (hR : ∀ pc fp, rowValR d pc fp = rowVal R pc fp) (L : MemoryImage κ) (pcs : Array ℕ)
    (args : List E) :
    sphincsCheckR cellTabs d L (pcsK pcs) (frR d (fn_idx% main_loop3) args []) =
      (spCsA spTabs (framesR d L (fn_idx% main_loop3) args []),
        sphincsSigOfA spTabs (framesR d L (fn_idx% main_loop3) args [])
          (svN pcs R (fun j a r ↦ (emGet d (callKey (canonIndex j) a r)).getD 0) (framesR d L)
            args)) := by
  have hlen : spWordsList.length = 83 := rfl
  have hlenl : spLayerWordsList.length = 100 := rfl
  generalize hσ' : framesR d L (fn_idx% main_loop3) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop3) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop3) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_main_loop3]
  have hfp : (emGet d (callKey (canonIndex (fn_idx% main_loop3)) args [])).getD 0 = fo.getD 0 := by
    rw [← hfo]
    rfl
  have hws : ∀ j < 83, ((fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray).getD
      j 0 = σ (.n (spTabs.words.getD j 0)) := fun j hj ↦ by
    rw [sphincsFrame_list, fwList_map, getD_toArray_map_range _ _ (hlen ▸ hj), ← hσ,
      show spTabs.words = spWordsList.toArray from rfl, List.getD_toArray]
  have hnm := spNameW_eq hws
  -- each layer's frame and words
  have hlay : ∀ l, layerR cellTabs d L (pcsK pcs)
      (fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray (fo.getD 0) l =
      (rowVal R (spPc pcs (.ctr l) 0) ((emGet d (callKey (canonIndex (fn_idx% sp_layer))
          (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l))).getD 0),
        ((List.range Sphincs.chainCount).map fun i ↦ HashSig.ofLittleEndianBytes 18
          (spValsA spTabs pcs R (fo.getD 0)
          (fun l ↦ (emGet d (callKey (canonIndex (fn_idx% sp_layer)) (spLayerArgsA spTabs σ l)
            (spLayerRetsA spTabs σ l))).getD 0) σ
          (fun l ↦ framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l))
          (.chain l i))).toArray,
        ((List.range 10).map fun z ↦ HashSig.ofLittleEndianBytes 18 (spValsA spTabs pcs R (fo.getD 0)
          (fun l ↦ (emGet d (callKey (canonIndex (fn_idx% sp_layer)) (spLayerArgsA spTabs σ l)
            (spLayerRetsA spTabs σ l))).getD 0) σ
          (fun l ↦ framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l))
          (.sib l z))).toArray) := by
    intro l
    simp only [spValsA, spSlotArmA, spSlotFp, apply_ite (HashSig.ofLittleEndianBytes 18)]
    have hargs : layerArgsR
        (fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray l =
        spLayerArgsA spTabs σ l := by rw [layerArgsR_eq, hnm]; rfl
    have hrets : [spNameW (fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray
        (.t l), spNameW (fwList d L fo (siteList cellTabs.sphincsFrame spWordsList.length)).toArray
        (.b l)] = spLayerRetsA spTabs σ l := by rw [hnm]; rfl
    set τ := framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l)
      with hτ'
    set fol := frR d (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l) with hfol
    have hτ : ∀ v, τ (.n v) = fwR d L fol (cellOf (fn_idx% sp_layer) v) := fun v ↦ by
      rw [hτ', hfol, framesR_n, canon_sp_layer]
    have hfpl : (emGet d (callKey (canonIndex (fn_idx% sp_layer)) (spLayerArgsA spTabs σ l)
        (spLayerRetsA spTabs σ l))).getD 0 = fol.getD 0 := rfl
    have hlw : ∀ j < 100, ((fwList d L fol (siteList cellTabs.layerFrame
        spLayerWordsList.length)).toArray).getD j 0 = τ (.n (spTabs.layer.getD j 0)) := fun j hj ↦ by
      rw [layerFrame_list, fwList_map, getD_toArray_map_range _ _ (hlenl ▸ hj), ← hτ,
        show spTabs.layer = spLayerWordsList.toArray from rfl, List.getD_toArray]
    have harm : ∀ g < 18, ((logGTList d 256 ((List.range 18).map fun g ↦
        ((fwList d L fol (siteList cellTabs.layerFrame spLayerWordsList.length)).toArray).getD
          (1 + g) 0)).toArray).getD g 0 = slArmA spTabs τ g := fun g hg ↦ by
      rw [logGTList_eq, List.map_map, getD_toArray_map_range _ _ hg, Function.comp_apply,
        hl.logGTR_eq le_rfl, hlw _ (by omega)]
      unfold slArmA slNameA
      simp [slWordIdx, hg, Nat.add_comm]
      rfl
    have hwin : logGTR d ((fwList d L fol (siteList cellTabs.layerFrame
        spLayerWordsList.length)).toArray.getD 0 0) 256 = slWinA spTabs τ := by
      rw [hl.logGTR_eq le_rfl, hlw 0 (by omega)]
      unfold slWinA slNameA
      simp [slWordIdx]
      rfl
    have htop : logGTR d (spNameW (fwList d L fo (siteList cellTabs.sphincsFrame
        spWordsList.length)).toArray (.win 3)) 256 = spLogA spTabs σ (.win 3) 256 := by
      rw [hl.logGTR_eq le_rfl, hnm]
      rfl
    unfold layerR
    simp only [hargs, hrets, ← hfol, hfpl]
    rw [Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨by rw [hR, getD_pcsK]; rfl, ?_, ?_⟩
    · rw [spChainsR_eq, ← List.range_eq_range']
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hi : i < 72 := List.mem_range.1 hi
      rw [harm _ (by omega)]
      have hd : byteDigit (slArmA spTabs τ (i / 4)) (i % 4) = slDigitA spTabs τ i := rfl
      rw [hd]
      split
      · rw [← windowDigR_eq _ (Nat.mod_lt _ (by decide))]
        unfold slEndA xEnd slNameA
        have hc : xEndCell i + 1 < 81 := by unfold xEndCell; omega
        simp only [slWordIdx, show xEndCell i < 81 by omega, hc, ↓reduceIte]
        rw [hlw _ (by omega), hlw _ (by omega)]
      · rw [← rowDigR_eq, hR, getD_pcsK]
        rfl
    · rw [spSibsR_eq, ← List.range_eq_range']
      congr 1
      refine List.map_congr_left fun z _ ↦ ?_
      rw [hwin, htop]
      split <;> (rw [← rowDigR_eq, hR, getD_pcsK]; rfl)
  unfold sphincsCheckR
  dsimp only
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [hnm]
    rfl
  · unfold sphincsSigOfA svN sphincsSigOfR spRBytesR
    simp only [hfp, hσ']
    rw [layersR_eq, ← List.range_eq_range', forsPathsR_eq, ← List.range_eq_range', forsSecretsR_eq,
      ← List.range_eq_range']
    simp only [hnm]
    have hfw : ∀ w < 2 * Sphincs.forsTreeCount, ((logGTList d spArms
        ((List.range (2 * Sphincs.forsTreeCount)).map fun w ↦ spNameA spTabs σ (.fw w))).toArray).getD
          w 0 = spFwA spTabs σ w := fun w hw ↦ by
      rw [logGTList_eq, List.map_map, getD_toArray_map_range _ _ hw, Function.comp_apply,
        hl.logGTR_eq (by decide)]
      rfl
    refine sigFields_congr ?_ ?_ ?_
    rotate_left
    · funext ch
      unfold forsOpeningR
      have hc : ch.val < Sphincs.forsTreeCount := ch.isLt
      have hf0 := hfw (2 * ch.val) (by omega)
      have hf1 := hfw (2 * ch.val + 1) (by omega)
      rw [getD_toArray_map_range _ _ hc, getD_toArray_map_range _ _ hc]
      refine congrArg₂ Sphincs.ForsTreeOpening.mk ?_ (funext fun z ↦ ?_)
      · rw [← rowDigR_eq]
        simp only [spValsA, spSlotArmA, spSlotFp, hf0, hR, getD_pcsK]
        rfl
      · rw [forsSibsR_eq, ← List.range_eq_range', getD_toArray_map_range _ _ z.isLt, ← rowDigR_eq]
        simp only [spValsA, spSlotArmA, spSlotFp, hf0, hf1, hR, getD_pcsK]
        rfl
    · funext l
      rcases l with ⟨n, hn⟩
      have hn3 : n < 3 := hn
      have hz : ∀ (l : Sphincs.Layer) (z : Fin (Sphincs.layerHeight l)), z.val < 10 := fun l z ↦
        z.isLt.trans_le (by unfold Sphincs.layerHeight; split <;> omega)
      interval_cases n
      all_goals
        simp only [layerSigsR, LeanVM.Ram.Lang.depFin3, layerSigR]
        rw [getD_toArray_map_range _ _ (by decide), hlay]
        refine layerSig_congr ?_ ?_ ?_
        · simp only [spValsA, spSlotArmA, spSlotFp]
          rfl
        · funext i
          rw [getD_toArray_map_range _ _ i.isLt]
        · funext z
          rw [getD_toArray_map_range _ _ (hz _ z)]
    · unfold spRBytesA spLogA
      rw [hl.logGTR_eq le_rfl, hl.logGTR_eq le_rfl]
      rfl

end

end LeanVM.Guest.DecodeR
