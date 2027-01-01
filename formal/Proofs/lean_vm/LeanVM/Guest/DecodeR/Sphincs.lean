module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Window
public import LeanVM.Guest.DecodeR.Xmss
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Main.ClaimParse
public import LeanVM.Ram.Lang.Rewrite
public import LeanVM.Ram.Decoder.Bytes
import Mathlib.Data.List.Basic

/-!
# leanSPHINCS's check, off the sites

`sphincsCheckR T d L fo` reads the raw leanSPHINCS check `main_loop4`'s iteration makes off its
frame `fo`, the dictionary `d` an argument: each word of `main_loop4`'s owner table at its cell
(`swR`, the site `sphincsFrame`), each layer's `sp_layer` frame (looked up by its call's words) and
its words (`lwR`, the site `layerFrame`), the dispatches' exponents off the lane table, the claim
off the five cells at the claim's pointer, then the signature's bytes in the statement's layout
(`Sig.spSigBytes`), eagerly, so no closure holds the dictionary: each byte written once before the
rest (`valueOnto`, a value's `20`), the signature built at its proved length
(`length_sphincsBytesR`). **`sphincsCheckR_eq`**: it is the claim at `Fast.spSignerA` and
`Fast.spSigOfA` of the frame map's frames.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located
open LeanVM.Protocol.Verifier

@[expose] public section

variable {κ : ℕ}

/-! ## The claim's cells -/

/-- The claim of the five cells from the cell at `x`. -/
def claimFromR (d : Dict) (L : MemoryImage κ) (x : K) : Node.Claim :=
  let x1 := x * Parameters.g
  let x2 := x1 * Parameters.g
  let x3 := x2 * Parameters.g
  let x4 := x3 * Parameters.g
  #v[wordR d L x, wordR d L x1, wordR d L x2, wordR d L x3, wordR d L x4]

theorem readCells_eq (d : Dict) (L : MemoryImage κ) (p : E) (n : ℕ) :
    B1.Main.readCells (rdR d L) p n = wordsFromR d L (p.limb 0) n := by
  rw [wordsFromR_eq d L, wordsFrom_eq]
  rfl

/-- A leanSPHINCS claim read off five cells is the claim of their vector. -/
theorem sphincsOfCells_claimFromR (d : Dict) (L : MemoryImage κ) (x : K) :
    Node.LeanSphincsClaim.ofCells (wordsFromR d L x 5) =
      Node.LeanSphincsClaim.ofClaim (claimFromR d L x) := by
  have h : wordsFromR d L x 5 = (claimFromR d L x).toList := rfl
  have hl := Node.length_cellBytes (claimFromR d L x)
  unfold Node.LeanSphincsClaim.ofCells Node.LeanSphincsClaim.ofClaim Node.cellsBytesRange
  rw [h]
  simp only [List.drop_zero, Nat.sub_zero]
  exact congrArg Node.LeanSphincsClaim.ofBytes (List.take_of_length_le hl.le)

/-! ## The words -/

/-- The word of entry `j` of `main_loop4`'s owner table, off its frame `fo` (`Fast.spWordA`). -/
def swR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (j : ℕ) : E :=
  fwR d L fo (siteAt T.sphincsFrame j)

/-- The word of entry `j` of `sp_layer`'s owner table, off a layer's frame `fol`
(`Fast.slWordA`). -/
def lwR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (j : ℕ) : E :=
  fwR d L fol (siteAt T.layerFrame j)

/-- The word of a name of `main_loop4`'s, off its frame (`Fast.spNameA`). -/
def snR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (x : SphName) : E :=
  match spNameIdx x with
  | some j => swR T d L fo j
  | none => 0

/-- The word of a name of `sp_layer`'s, off a layer's frame (`Fast.slNameA`). -/
def slnR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (x : LName) : E :=
  match slNameIdx x with
  | some j => lwR T d L fol j
  | none => 0

/-! ## Layer `l`'s call -/

/-- `c0` (`spC0`)'s first summand at `main_loop4`'s names. -/
def spC0LoR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  snR T d L fo (.h 0) + word (2 ^ 32) 0 * snR T d L fo (.h 1)

/-- `c0`'s second summand: a body of at most two products, which the compiler checks within the
kernel's recursion depth. -/
def spC0HiR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  word 0 1 * (snR T d L fo (.h 2) + word (2 ^ 32) 0 * snR T d L fo (.h 3))

/-- `c0` (`spC0`) at `main_loop4`'s names, in two parts. -/
def spC0R (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  spC0LoR T d L fo + spC0HiR T d L fo

/-- The sum of layer `l`'s three index pieces in `spTc`. -/
def spSumR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : E :=
  snR T d L fo (.hx (l + 2)) + snR T d L fo (.hx (l + 6)) + snR T d L fo (.hx (l + 10))

/-- Layer `0`'s hashes' cell `1` (`spTc 0`): the index's pieces' product, in its own body. -/
def spTc0HiR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  word 0 1 * (spSumR T d L fo 0 + word (2 ^ 32) 0 * snR T d L fo (.hx 1))

/-- Layer `l`'s hashes' cell `1` (`spTc l`) for a layer above `0`, its constant `c`. -/
def spTcUpR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (c l : ℕ) : E :=
  snR T d L fo (.h 4) + word c 0 + word 0 1 * spSumR T d L fo l

/-- Layer `l`'s hashes' cell `1` (`spTc`) at `main_loop4`'s names, for a layer below `3`. -/
def spTcR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : E :=
  if l = 0 then snR T d L fo (.h 4) + spTc0HiR T d L fo
  else if l = 1 then spTcUpR T d L fo (2 ^ 32) 1
  else spTcUpR T d L fo (2 ^ 33) 2

/-- Layer `l`'s hashes' word `1` with its key pair (`spTk`) at `main_loop4`'s names, for a layer below `3`. -/
def spTkR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : E :=
  if l < 2 then spTcR T d L fo l + word 0 0 (2 ^ 8) * snR T d L fo (.hx l)
  else spTcR T d L fo 2 + word 0 0 1 * (snR T d L fo (.hx 5) + snR T d L fo (.hx 9) + snR T d L fo (.hx 13))

/-- Layer `l`'s call's arguments (`spLayerArgs`), each term evaluated at `main_loop4`'s names: no
term built. -/
def layerArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : List E :=
  [spC0R T d L fo, spTkR T d L fo l, snR T d L fo (.signed l), snR T d L fo (.ctr l)]

theorem layerArgsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) {l : ℕ}
    (hl : l < 3) : layerArgsR T d L fo l = (spLayerArgs l).map (Tm.eval (snR T d L fo)) := by
  unfold layerArgsR spLayerArgs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨rfl, ?_, rfl, rfl⟩
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl

/-- Layer `l`'s `sp_layer` frame, looked up by its call's words. -/
def layerFrR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : Option K :=
  frR d (fn_idx% sp_layer) (layerArgsR T d L fo l)
    [snR T d L fo (.leaf l)]

/-! ## The bytes -/

/-- In a layer's call, chain `i`'s value's number (`Fast.slChainValueA`): at its top digit its end, in the key's
stream, else its hinted start. -/
def slChainNumR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ) : ℕ :=
  if logGTR d (slnR T d L fol (.dig i)) 16 = 15 then
    cutNat (streamCut i) (slnR T d L fol (.st (streamAt i))) (slnR T d L fol (.st (streamAt i + 1)))
  else wordNat (slnR T d L fol (.start i))

/-- In a layer's call, chains `i, i + 1, …`' bytes, `n` of them, before `tl`. -/
def slChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, i, tl => Ram.Decoder.digest20Onto (slChainNumR T d L fol i) (slChainsOnto T d L fol n (i + 1) tl)

/-- Layer `l`'s siblings' bytes at heights `z, z + 1, …`, `n` of them, before `tl`. -/
def spSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, z, tl => valueOnto (snR T d L fo (.sib l z))
      (spSibsOnto T d L fo l n (z + 1) tl)

/-- **Layer `l`'s bytes before `tl`**: its counter's, its chains', in its `sp_layer` call's frame, then its
siblings'. -/
def layerOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ)
    (tl : List UInt8) : List UInt8 :=
  let fol := layerFrR T d L fo l
  Ram.Decoder.bytesOnto 4 (wordNat (snR T d L fo (.ctr l))) (slChainsOnto T d L fol Sphincs.chainCount 0
    (spSibsOnto T d L fo l (Sphincs.layerHeights.getD l 0) 0 tl))

/-- Layers `l, l + 1, …`' bytes, `n` of them, before `tl`. -/
def layersOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, l, tl => layerOnto T d L fo l (layersOnto T d L fo n (l + 1) tl)

/-- FORS tree `ch`'s siblings' bytes at heights `z, z + 1, …`, `n` of them, before `tl`. -/
def forsSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ch : ℕ) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, z, tl => valueOnto (snR T d L fo (.fsib ch z))
      (forsSibsOnto T d L fo ch n (z + 1) tl)

/-- FORS trees `ch, ch + 1, …`' bytes, `n` of them, before `tl`: each one's secret, then its
siblings'. -/
def forsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, ch, tl => valueOnto (snR T d L fo (.fsec ch))
      (forsSibsOnto T d L fo ch Sphincs.forsTreeHeight 0 (forsOnto T d L fo n (ch + 1) tl))

/-- **The signature's bytes, off `main_loop4`'s frame `fo`** (`Fast.spSigBytesA`): `R`'s, the FORS
trees', the layers', each written once before the rest. -/
def sphincsBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List UInt8 :=
  Ram.Decoder.bytesOnto 16 (cellNat (snR T d L fo (.rnd 0)))
    (Ram.Decoder.bytesOnto 4 (kToNat ((snR T d L fo (.rnd 1)).limb 0))
      (forsOnto T d L fo Sphincs.forsTreeCount 0 (layersOnto T d L fo 3 0 [])))

/-! ## The bytes' lengths -/

theorem length_slChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n i tl, (slChainsOnto T d L fol n i tl).length = 20 * n + tl.length
  | 0, _, _ => by simp [slChainsOnto]
  | n + 1, i, tl => by
    rw [slChainsOnto, Ram.Decoder.digest20Onto_eq, Ram.Decoder.length_bytesOnto,
      length_slChainsOnto T d L fol n (i + 1)]
    ring

theorem length_spSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ∀ n z tl, (spSibsOnto T d L fo l n z tl).length = 20 * n + tl.length
  | 0, _, _ => by simp [spSibsOnto]
  | n + 1, z, tl => by
    rw [spSibsOnto, length_valueOnto, length_spSibsOnto T d L fo l n (z + 1)]
    ring

/-- A layer's bytes: its counter's `4`, its chains' and its siblings' `20` each. -/
def layerByteCount (l : ℕ) : ℕ := 4 + 20 * Sphincs.chainCount + 20 * Sphincs.layerHeights.getD l 0

theorem length_layersOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n l tl, (layersOnto T d L fo n l tl).length = ((List.range' l n).map layerByteCount).sum + tl.length
  | 0, _, _ => by simp [layersOnto]
  | n + 1, l, tl => by
    rw [layersOnto, layerOnto, Ram.Decoder.length_bytesOnto, length_slChainsOnto, length_spSibsOnto,
      length_layersOnto T d L fo n (l + 1), List.range'_succ, List.map_cons, List.sum_cons, layerByteCount]
    ring

theorem length_forsSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ch : ℕ) :
    ∀ n z tl, (forsSibsOnto T d L fo ch n z tl).length = 20 * n + tl.length
  | 0, _, _ => by simp [forsSibsOnto]
  | n + 1, z, tl => by
    rw [forsSibsOnto, length_valueOnto, length_forsSibsOnto T d L fo ch n (z + 1)]
    ring

theorem length_forsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n ch tl, (forsOnto T d L fo n ch tl).length = (20 + 20 * Sphincs.forsTreeHeight) * n + tl.length
  | 0, _, _ => by simp [forsOnto]
  | n + 1, ch, tl => by
    rw [forsOnto, length_valueOnto, length_forsSibsOnto, length_forsOnto T d L fo n (ch + 1)]
    ring

theorem length_sphincsBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (sphincsBytesR T d L fo).length = Sphincs.signatureByteCount := by
  rw [sphincsBytesR, Ram.Decoder.length_bytesOnto, Ram.Decoder.length_bytesOnto, length_forsOnto,
    length_layersOnto, List.length_nil]
  decide

/-- **A raw leanSPHINCS check, off `main_loop4`'s frame `fo`** (`Fast.spSignerA`,
`Fast.spSigOfA`): the claim of the five cells at the claim's pointer, and the signature, its bytes
at their length. -/
def sphincsCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    Node.LeanSphincsClaim × Sphincs.Signature :=
  (Node.LeanSphincsClaim.ofClaim (claimFromR d L ((swR T d L fo spSignerIdx).limb 0)),
    ⟨⟨(sphincsBytesR T d L fo).toArray, by rw [List.size_toArray, length_sphincsBytesR]⟩⟩)

/-! ## The reader is the frame map's -/

/-- A `K` word's low four bytes. -/
theorem take_toBytes (a : K) : (K.toBytes a).take 4 = leBytes (kToNat a) 4 := by
  rw [kBytes_eq, show (8 : ℕ) = 4 + 4 from rfl, ← leBytes_append, List.take_left' (length_leBytes _ _)]

theorem slChainsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n i tl, slChainsOnto T d L fol n i tl =
      (List.range' i n).flatMap (fun i ↦ leBytes (slChainNumR T d L fol i) 20) ++ tl
  | 0, _, _ => rfl
  | n + 1, i, tl => by
    rw [slChainsOnto, slChainsOnto_eq T d L fol n (i + 1), Ram.Decoder.digest20Onto_eq,
      Ram.Decoder.bytesOnto_eq_leBytes, List.range'_succ, List.flatMap_cons, List.append_assoc]

theorem spSibsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ∀ n z tl, spSibsOnto T d L fo l n z tl = (List.range' z n).flatMap (fun z ↦
      Value.Keccak.wordValue (snR T d L fo (.sib l z))) ++ tl
  | 0, _, _ => rfl
  | n + 1, z, tl => by
    rw [spSibsOnto, spSibsOnto_eq T d L fo l n (z + 1), valueOnto_eq, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem layersOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n l tl, layersOnto T d L fo n l tl = (List.range' l n).flatMap (fun l ↦ layerOnto T d L fo l []) ++ tl
  | 0, _, _ => rfl
  | n + 1, l, tl => by
    have h : ∀ tl, layerOnto T d L fo l tl = layerOnto T d L fo l [] ++ tl := fun tl ↦ by
      simp only [layerOnto, Ram.Decoder.bytesOnto_eq_leBytes, slChainsOnto_eq, spSibsOnto_eq, List.append_nil,
        List.append_assoc]
    rw [layersOnto, layersOnto_eq T d L fo n (l + 1), h, List.range'_succ, List.flatMap_cons,
      List.append_assoc]

theorem forsSibsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ch : ℕ) :
    ∀ n z tl, forsSibsOnto T d L fo ch n z tl = (List.range' z n).flatMap (fun z ↦
      Value.Keccak.wordValue (snR T d L fo (.fsib ch z))) ++ tl
  | 0, _, _ => rfl
  | n + 1, z, tl => by
    rw [forsSibsOnto, forsSibsOnto_eq T d L fo ch n (z + 1), valueOnto_eq, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem forsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n ch tl, forsOnto T d L fo n ch tl = (List.range' ch n).flatMap (fun ch ↦
      Value.Keccak.wordValue (snR T d L fo (.fsec ch)) ++
        (List.range' 0 Sphincs.forsTreeHeight).flatMap fun z ↦
          Value.Keccak.wordValue (snR T d L fo (.fsib ch z))) ++ tl
  | 0, _, _ => rfl
  | n + 1, ch, tl => by
    rw [forsOnto, forsOnto_eq T d L fo n (ch + 1), forsSibsOnto_eq, valueOnto_eq, List.range'_succ,
      List.flatMap_cons]
    simp only [List.append_assoc]

/-- **Off a layer's frame, a chain's value is `Fast.slChainValueA`**, the lane table holding the first `256`
powers. -/
theorem slChainNumR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) {fol : Option K} {τ : Val}
    (h : slnR cellTabs d L fol = slNameA spTabs τ) (i : ℕ) :
    leBytes (slChainNumR cellTabs d L fol i) 20 = slChainValueA spTabs τ i := by
  have hd : logGTR d (slnR cellTabs d L fol (.dig i)) 16 = slDigitA spTabs τ i := by
    rw [h, hl.logGTR_eq (by decide)]
    rfl
  unfold slChainNumR slChainValueA slEndA
  rw [hd, h]
  by_cases h15 : slDigitA spTabs τ i = 15
  · rw [ite_eq_left h15, ite_eq_left h15, streamValue_eq (fun k ↦ slNameA spTabs τ (.st k))]
  · rw [ite_eq_right h15, ite_eq_right h15, wordValue_eq]

/-- **Off the frame map's frames, the check is the claim at `Fast.spSignerA` and `Fast.spSigOfA`**,
the lane table holding the first `256` powers. -/
theorem sphincsCheckR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    sphincsCheckR cellTabs d L (frR d (fn_idx% main_loop4) args []) =
      (Node.LeanSphincsClaim.ofCells (B1.Main.readCells (rdR d L)
          (spSignerA spTabs (framesR d L (fn_idx% main_loop4) args [])) 5),
        spSigOfA spTabs (framesR d L (fn_idx% main_loop4) args [])
          (fun l ↦ framesR d L (fn_idx% sp_layer)
            (spLayerArgsA spTabs (framesR d L (fn_idx% main_loop4) args []) l)
            (spLayerRetsA spTabs (framesR d L (fn_idx% main_loop4) args []) l))) := by
  generalize hσ' : framesR d L (fn_idx% main_loop4) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop4) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop4) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_main_loop4]
  have hw : ∀ j < spWordsSize, swR cellTabs d L fo j = spWordA spTabs σ j := fun j hj ↦ by
    rw [swR, sphincsFrame_at hj, ← hσ]
    unfold spWordA
    rw [show spTabs.words = spWordsList.toArray from rfl, List.getD_toArray]
  have hsn : snR cellTabs d L fo = spNameA spTabs σ := by
    funext x
    unfold snR spNameA
    cases hj : spNameIdx x with
    | none => rfl
    | some j => exact hw j (spNameIdx_spec hj).1
  set τ := fun l ↦ framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l)
    with hτ
  -- each layer's bytes
  have hlay : ∀ l < 3, layerOnto cellTabs d L fo l [] =
      spCounterBytes (spNameA spTabs σ (.ctr l)) ++
        (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA spTabs (τ l) i) ++
        (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
          Value.Keccak.wordValue (spNameA spTabs σ (.sib l z)) := by
    intro l hl3
    have hfol : layerFrR cellTabs d L fo l =
        frR d (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l) := by
      unfold layerFrR spLayerArgsA spLayerRetsA
      rw [layerArgsR_eq _ _ _ _ hl3, hsn]
      rfl
    have hτl : ∀ j < slWordsSize, lwR cellTabs d L (layerFrR cellTabs d L fo l) j = slWordA spTabs (τ l) j :=
      fun j hj ↦ by
        rw [lwR, layerFrame_at hj, hfol, hτ]
        dsimp only
        rw [slWordA, framesR_n, canon_sp_layer,
          show spTabs.layer = spLayerWordsList.toArray from rfl, List.getD_toArray]
    have hsln : slnR cellTabs d L (layerFrR cellTabs d L fo l) = slNameA spTabs (τ l) := by
      funext x
      unfold slnR slNameA
      cases hj : slNameIdx x with
      | none => rfl
      | some j => exact hτl j (slNameIdx_spec hj).1
    unfold layerOnto
    dsimp only
    rw [Ram.Decoder.bytesOnto_eq_leBytes, slChainsOnto_eq, spSibsOnto_eq, List.append_nil, ← List.range_eq_range',
      ← List.range_eq_range', ← List.append_assoc, hsn, spCounterBytes, firstBytes_eq (by decide)]
    congr 1
    congr 1
    exact List.flatMap_congr fun i _ ↦ slChainNumR_eq hl L hsln i
  unfold sphincsCheckR
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have hs : swR cellTabs d L fo spSignerIdx = spSignerA spTabs σ :=
      hw _ (by unfold spWordsSize spSignerIdx; omega)
    rw [hs, readCells_eq, sphincsOfCells_claimFromR]
  · have hG : (List.range 3).flatMap (fun l ↦ layerOnto cellTabs d L fo l []) =
        (List.range 3).flatMap fun l ↦ spCounterBytes (spNameA spTabs σ (.ctr l)) ++
          (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA spTabs (τ l) i) ++
          (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
            Value.Keccak.wordValue (spNameA spTabs σ (.sib l z)) :=
      List.flatMap_congr fun l hl3 ↦ hlay l (List.mem_range.1 hl3)
    have hb : sphincsBytesR cellTabs d L fo = spSigBytesA spTabs σ τ := by
      unfold sphincsBytesR spSigBytesA spRandBytes
      rw [Ram.Decoder.bytesOnto_cell, Ram.Decoder.bytesOnto_eq_leBytes, forsOnto_eq, layersOnto_eq,
        List.append_nil, hsn, ← take_toBytes,
        ← List.range_eq_range', ← List.range_eq_range', ← List.range_eq_range']
      rw [hG]
      simp only [List.append_assoc]
    unfold spSigOfA
    rw [Ram.Decoder.sphincsOfBytes_eq, Sphincs.Signature.mk.injEq, Vector.mk.injEq, ← hb,
      List.take_left' (length_sphincsBytesR _ _ _ _)]

end

end LeanVM.Guest.DecodeR
