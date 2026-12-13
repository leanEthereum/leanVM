module

import LeanVM.ToMathlib.List
public import LeanVM.Guest.DecodeR.Cells
public import LeanVM.Ram.Lang.Rewrite
public import LeanVM.Ram.Decoder.Bytes

/-!
# leanSPHINCS's check, off the sites

`sphincsCheckR T d L fo` reads the raw leanSPHINCS check `main_loop3`'s iteration makes off its
frame `fo`, the dictionary `d` an argument: each word of `main_loop3`'s owner table at its cell
(`swR`, the site `sphincsFrame`), each layer's `sp_layer` frame (looked up by its call's words,
`swNamesR`) and its words (`lwR`, the site `layerFrame`), the dispatches' exponents off the lane
table, then the signature's bytes in the statement's layout (`Sig.spSigBytes`), eagerly, so no
closure holds the dictionary: each byte written once before the rest (`valueOnto` a value's `18`),
the signature built at its proved length (`length_sphincsBytesR`). **`sphincsCheckR_eq`**: it is
`Fast.spCsA` and `Fast.spSigOfA` of the frame map's frames.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast LeanVM.Guest.Sites LeanVM.Ram LeanVM.Guest.B1.Sig LeanVM.Guest.Located

@[expose] public section

variable {κ : ℕ}

theorem flatMap_congr_left {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]

/-- **A value's digest**, off its two cells' number: its `18` bytes from byte `2c` (`placedBytes`,
`windowDigR_eq`). -/
def windowDigR (c : ℕ) (a b : E) : BitVec (8 * 18) :=
  BitVec.ofFin ⟨(cellNat a + 2 ^ 128 * cellNat b) / 2 ^ (16 * c) % 2 ^ (8 * 18),
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A value's bytes are its two cells' number's from byte `2c`. -/
theorem placedBytes_leBytes (c : ℕ) (hc : c < 8) (a b : E) :
    placedBytes ⟨c, hc⟩ a b = leBytes ((cellNat a + 2 ^ 128 * cellNat b) / 2 ^ (16 * c)) 18 := by
  have hN : Value.Keccak.cellBytes a ++ Value.Keccak.cellBytes b =
      leBytes (cellNat a + 256 ^ 16 * cellNat b) (16 + 16) := by
    rw [leBytes_add_mul _ _ _ _ (by have := cellNat_lt a; norm_num; omega),
      ← cellBytes_eq_leBytes, ← cellBytes_eq_leBytes]
  have h2 : (2 : ℕ) ^ (16 * c) = 256 ^ (2 * c) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]
    ring_nf
  show ((Value.Keccak.cellBytes a ++ Value.Keccak.cellBytes b).drop (2 * c)).take 18 = _
  rw [hN, show 16 + 16 = 2 * c + (18 + (14 - 2 * c)) by omega, ← leBytes_append,
    List.drop_left' (length_leBytes _ _), ← leBytes_append, List.take_left' (length_leBytes _ _), h2,
    show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num]

theorem windowDigR_eq (c : ℕ) (hc : c < 8) (a b : E) :
    HashSig.ofLittleEndianBytes 18 (placedBytes ⟨c, hc⟩ a b) = windowDigR c a b := by
  apply BitVec.eq_of_toNat_eq
  rw [placedBytes_leBytes c hc]
  simp only [HashSig.ofLittleEndianBytes, windowDigR, BitVec.toNat_ofNat, BitVec.toNat_ofFin]
  change leNat _ % _ = _
  rw [leNat_leBytes, show (256 : ℕ) ^ 18 = 2 ^ (8 * 18) by norm_num, Nat.mod_mod]

/-- **A value's bytes before `tl`**: the `18` bytes from byte `2c` of two cells (`valueOnto_eq`),
written out off their window's number. -/
def valueOnto (c : ℕ) (a b : E) (tl : List UInt8) : List UInt8 :=
  Ram.Decoder.digest18Onto (windowDigR c a b).toNat tl

theorem valueOnto_eq (c : ℕ) (hc : c < 8) (a b : E) (tl : List UInt8) :
    valueOnto c a b tl = placedBytes ⟨c, hc⟩ a b ++ tl := by
  rw [valueOnto, Ram.Decoder.digest18Onto_eq, Ram.Decoder.bytesOnto_eq_leBytes, placedBytes_leBytes c hc]
  simp only [windowDigR, BitVec.toNat_ofFin]
  rw [show (2 : ℕ) ^ (8 * 18) = 256 ^ 18 by norm_num, leBytes_mod]

theorem valueOnto_zero (a b : E) (tl : List UInt8) : valueOnto 0 a b tl = slotValue a b ++ tl :=
  valueOnto_eq 0 (by decide) a b tl

theorem length_valueOnto (c : ℕ) (a b : E) (tl : List UInt8) :
    (valueOnto c a b tl).length = 18 + tl.length := by
  rw [valueOnto, Ram.Decoder.digest18Onto_eq, Ram.Decoder.length_bytesOnto]

/-- The words of entries `j, j + 1, …` of a site, `n` of them, off the frame `fo`. -/
def siteWordsR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ℕ → ℕ → List E
  | 0, _ => []
  | n + 1, j => fwR d L fo (siteAt a j) :: siteWordsR d L fo a n (j + 1)

theorem siteWordsR_eq (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) : ∀ n j,
    siteWordsR d L fo a n j = (List.range' j n).map fun j ↦ fwR d L fo (siteAt a j)
  | 0, _ => rfl
  | n + 1, j => by rw [siteWordsR, siteWordsR_eq d L fo a n (j + 1), List.range'_succ, List.map_cons]

@[simp] theorem length_siteWordsR (d : Dict) (L : MemoryImage κ) (fo : Option K) (a : Array ℕ) :
    ∀ n j, (siteWordsR d L fo a n j).length = n
  | 0, _ => rfl
  | n + 1, j => by rw [siteWordsR, List.length_cons, length_siteWordsR d L fo a n (j + 1)]

/-- Cells with `x` added to the third: a claim's `c 2 + c 15` (`Fast.spCsA`, `Fast.xCsA`). -/
def addThird : List E → E → List E
  | c₀ :: c₁ :: c₂ :: cs, x => c₀ :: c₁ :: (c₂ + x) :: cs
  | cs, _ => cs

@[simp] theorem length_addThird : ∀ (cs : List E) (x : E), (addThird cs x).length = cs.length
  | _ :: _ :: _ :: _, _ => rfl
  | [], _ | [_], _ | [_, _], _ => rfl

theorem addThird_map_range (w : ℕ → E) (x : E) :
    addThird ((List.range 8).map w) x = (List.range 8).map fun i ↦ if i = 2 then w 2 + x else w i :=
  rfl

/-- The word of entry `j` of `main_loop3`'s owner table, off its frame `fo` (`Fast.spWordA`). -/
def swR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (j : ℕ) : E :=
  fwR d L fo (siteAt T.sphincsFrame j)

/-- The word of entry `j` of `sp_layer`'s owner table, off a layer's frame `fol` (`Fast.slWordA`). -/
def lwR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (j : ℕ) : E :=
  fwR d L fol (siteAt T.layerFrame j)

/-- The word of a name of `main_loop3`'s, off its frame (`Fast.spNameA`). -/
def snR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (x : SphName) : E :=
  match spNameIdx x with
  | some j => swR T d L fo j
  | none => 0

/-- `top` (`spTop`) at `main_loop3`'s names. -/
def spTopR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  snR T d L fo (.g 0) + snR T d L fo (.g 1) + snR T d L fo (.g 2)

/-- `tree0`'s low part (`spTree0`'s first summand) at `main_loop3`'s names. -/
def spTree0LoR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  snR T d L fo (.hx 4) + word (2 ^ 8) 0 * (snR T d L fo (.hx 3) + word (2 ^ 8) 0 * snR T d L fo (.hx 4))

/-- The innermost part of `tree0`'s high part at `main_loop3`'s names: a body of at most two
products, which the compiler checks within the kernel's recursion depth. -/
def spTree0MidR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  snR T d L fo (.hx 2) + word (2 ^ 3) 0 * snR T d L fo (.hx 3)

/-- `tree0`'s high part (`spTree0`'s second summand) at `main_loop3`'s names. -/
def spTree0HiR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  word (2 ^ 16) 0 * (snR T d L fo (.hx 1) + word (2 ^ 5) 0 * spTree0MidR T d L fo)

/-- `tree0` (`spTree0`) at `main_loop3`'s names, in two parts: the compiler's check of the whole
term in one body exceeds the kernel's recursion depth. -/
def spTree0R (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : E :=
  spTree0LoR T d L fo + spTree0HiR T d L fo

/-- Layer `l`'s key cell (`spKeyTm`) at `main_loop3`'s names. -/
def spKeyR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : E :=
  if l = 0 then spTree0R T d L fo + word (2 ^ 56) 0 * snR T d L fo (.hx 0)
  else if l = 1 then spTopR T d L fo + word (2 ^ 56) 0 * snR T d L fo (.hx 1)
  else spTopR T d L fo * word (2 ^ 40) 0

/-- Layer `l`'s `ep` (`spEpTm`) at `main_loop3`'s names. -/
def spEpR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : E :=
  if l = 0 then snR T d L fo (.c 1) else snR T d L fo (.c 1) + word (l * 2 ^ 16) 0

/-- Layer `l`'s call's arguments (`spLayerArgs`), each term evaluated at `main_loop3`'s names: no
term built. -/
def layerArgsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : List E :=
  [snR T d L fo (.c 0), spEpR T d L fo l, spKeyR T d L fo l, snR T d L fo (.signed l 0),
    snR T d L fo (.signed l 1), snR T d L fo .bb]

theorem layerArgsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    layerArgsR T d L fo l = (spLayerArgs l).map (Tm.eval (snR T d L fo)) := by
  unfold layerArgsR spLayerArgs spEpR spEpTm spKeyR spKeyTm spTree0R spTree0LoR spTree0HiR spTree0MidR
    spTree0 spTopR spTop
  split_ifs <;> rfl

/-- Names' words (`snR`). -/
def snsR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List SphName → List E
  | [] => []
  | x :: xs => snR T d L fo x :: snsR T d L fo xs

theorem snsR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ xs, snsR T d L fo xs = xs.map (snR T d L fo)
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (snsR_eq T d L fo xs)

/-- Layer `l`'s `sp_layer` frame, looked up by its call's words. -/
def layerFrR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) : Option K :=
  frR d (fn_idx% sp_layer) (layerArgsR T d L fo l) (snsR T d L fo (spLayerRetNames l))

/-- The word of a layer's grid's name (`Fast.slNameA`). -/
def slnR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (x : LName) : E :=
  match slNameIdx x with
  | some j => lwR T d L fol j
  | none => 0

/-- A layer's grid cell `k`'s word (`slSt`), its term evaluated at the grid's names: no term built. -/
def slStR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (k : ℕ) : E :=
  if k = 0 then word 0 1 * slnR T d L fol .lane else slnR T d L fol (.st k)

theorem slStR_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (k : ℕ) :
    slStR T d L fol k = (slSt k).eval (slnR T d L fol) := by
  unfold slStR slSt
  split_ifs <;> rfl

/-- In a layer's call, chain `i`'s bytes before `tl` (`Fast.slChainValueA`). -/
def slChainOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ)
    (tl : List UInt8) : List UInt8 :=
  let v := logGTR d (lwR T d L fol i) 16
  if v = 15 then
    valueOnto ((4 + i) % 8) (slStR T d L fol ((8 + 18 * i) / 16)) (slStR T d L fol ((8 + 18 * i) / 16 + 1)) tl
  else valueOnto 0 (lwR T d L fol (slStartIdx (2 * i))) (lwR T d L fol (slStartIdx (2 * i + 1))) tl

/-- In a layer's call, chains `i, i + 1, …`' bytes, `n` of them, before `tl`. -/
def slChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, i, tl => slChainOnto T d L fol i (slChainsOnto T d L fol n (i + 1) tl)

/-- In a layer's call, the counter's bytes `j, j + 1, …`, `n` of them, before `tl`. -/
def slCtrOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, j, tl => (logGTR d (lwR T d L fol (36 + j)) 256).toUInt8 :: slCtrOnto T d L fol n (j + 1) tl

/-- Layer `l`'s siblings' bytes at heights `z, z + 1, …`, `n` of them, before `tl`. -/
def spSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, z, tl => valueOnto 0 (swR T d L fo (spSibIdx l (2 * z))) (swR T d L fo (spSibIdx l (2 * z + 1)))
      (spSibsOnto T d L fo l n (z + 1) tl)

/-- **Layer `l`'s bytes before `tl`**: its counter's and its chains', in its `sp_layer` call's
frame, then its siblings'. -/
def layerOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ)
    (tl : List UInt8) : List UInt8 :=
  let fol := layerFrR T d L fo l
  slCtrOnto T d L fol 4 0 (slChainsOnto T d L fol Sphincs.chainCount 0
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
  | n + 1, z, tl => valueOnto 0 (swR T d L fo (spFsibIdx ch (2 * z))) (swR T d L fo (spFsibIdx ch (2 * z + 1)))
      (forsSibsOnto T d L fo ch n (z + 1) tl)

/-- FORS trees `ch, ch + 1, …`' bytes, `n` of them, before `tl`: each one's secret, then its
siblings'. -/
def forsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ℕ → ℕ → List UInt8 → List UInt8
  | 0, _, tl => tl
  | n + 1, ch, tl => valueOnto 0 (swR T d L fo (spFsecIdx ch 0)) (swR T d L fo (spFsecIdx ch 1))
      (forsSibsOnto T d L fo ch Sphincs.forsTreeHeight 0 (forsOnto T d L fo n (ch + 1) tl))

/-- **The signature's bytes, off `main_loop3`'s frame `fo`** (`Fast.spSigBytesA`): `R`'s, the FORS
trees', the layers', each written once before the rest. -/
def sphincsBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) : List UInt8 :=
  Ram.Decoder.bytesOnto 16 (cellNat (swR T d L fo 8)) ((logGTR d (swR T d L fo 9) 256).toUInt8 ::
    (logGTR d (swR T d L fo 10) 256).toUInt8 :: forsOnto T d L fo Sphincs.forsTreeCount 0
      (layersOnto T d L fo 3 0 []))

/-! ## The bytes' lengths -/

theorem length_slChainOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ)
    (tl : List UInt8) : (slChainOnto T d L fol i tl).length = 18 + tl.length := by
  unfold slChainOnto
  dsimp only
  split <;> exact length_valueOnto _ _ _ _

theorem length_slChainsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n i tl, (slChainsOnto T d L fol n i tl).length = 18 * n + tl.length
  | 0, _, _ => by simp [slChainsOnto]
  | n + 1, i, tl => by
    rw [slChainsOnto, length_slChainOnto, length_slChainsOnto T d L fol n (i + 1)]
    ring

theorem length_slCtrOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n j tl, (slCtrOnto T d L fol n j tl).length = n + tl.length
  | 0, _, _ => by simp [slCtrOnto]
  | n + 1, j, tl => by
    rw [slCtrOnto, List.length_cons, length_slCtrOnto T d L fol n (j + 1)]
    ring

theorem length_spSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ∀ n z tl, (spSibsOnto T d L fo l n z tl).length = 18 * n + tl.length
  | 0, _, _ => by simp [spSibsOnto]
  | n + 1, z, tl => by
    rw [spSibsOnto, length_valueOnto, length_spSibsOnto T d L fo l n (z + 1)]
    ring

/-- A layer's bytes: its counter's `4`, its chains' and its siblings' `18` each. -/
def layerByteCount (l : ℕ) : ℕ := 4 + 18 * Sphincs.chainCount + 18 * Sphincs.layerHeights.getD l 0

theorem length_layersOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n l tl, (layersOnto T d L fo n l tl).length = ((List.range' l n).map layerByteCount).sum + tl.length
  | 0, _, _ => by simp [layersOnto]
  | n + 1, l, tl => by
    rw [layersOnto, layerOnto, length_slCtrOnto, length_slChainsOnto, length_spSibsOnto,
      length_layersOnto T d L fo n (l + 1), List.range'_succ, List.map_cons, List.sum_cons, layerByteCount]
    ring

theorem length_forsSibsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ch : ℕ) :
    ∀ n z tl, (forsSibsOnto T d L fo ch n z tl).length = 18 * n + tl.length
  | 0, _, _ => by simp [forsSibsOnto]
  | n + 1, z, tl => by
    rw [forsSibsOnto, length_valueOnto, length_forsSibsOnto T d L fo ch n (z + 1)]
    ring

theorem length_forsOnto (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n ch tl, (forsOnto T d L fo n ch tl).length = (18 + 18 * Sphincs.forsTreeHeight) * n + tl.length
  | 0, _, _ => by simp [forsOnto]
  | n + 1, ch, tl => by
    rw [forsOnto, length_valueOnto, length_forsSibsOnto, length_forsOnto T d L fo n (ch + 1)]
    ring

theorem length_sphincsBytesR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    (sphincsBytesR T d L fo).length = Sphincs.signatureByteCount := by
  rw [sphincsBytesR, Ram.Decoder.length_bytesOnto, List.length_cons, List.length_cons, length_forsOnto,
    length_layersOnto, List.length_nil]
  decide

/-- **A raw leanSPHINCS check, off `main_loop3`'s frame `fo`** (`Fast.spCsA`, `Fast.spSigOfA`):
the claim's cells, the third `c 2 + c 15`, and the signature, its bytes at their length. -/
def sphincsCheckR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    List E × Sphincs.Signature :=
  (addThird (siteWordsR d L fo T.sphincsFrame 8 0) (swR T d L fo 440),
    ⟨⟨(sphincsBytesR T d L fo).toArray, by rw [List.size_toArray, length_sphincsBytesR]⟩⟩)

/-! ## The reader is the frame map's -/

theorem slChainOnto_append (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) (i : ℕ)
    (tl : List UInt8) : slChainOnto T d L fol i tl = slChainOnto T d L fol i [] ++ tl := by
  unfold slChainOnto
  dsimp only
  split
  · rw [valueOnto_eq _ (Nat.mod_lt _ (by decide)), valueOnto_eq _ (Nat.mod_lt _ (by decide)),
      List.append_nil]
  · rw [valueOnto_zero, valueOnto_zero, List.append_nil]

theorem slChainsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n i tl, slChainsOnto T d L fol n i tl =
      (List.range' i n).flatMap (fun i ↦ slChainOnto T d L fol i []) ++ tl
  | 0, _, _ => rfl
  | n + 1, i, tl => by
    rw [slChainsOnto, slChainsOnto_eq T d L fol n (i + 1), slChainOnto_append, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem slCtrOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fol : Option K) :
    ∀ n j tl, slCtrOnto T d L fol n j tl =
      ((List.range' j n).map fun j ↦ (logGTR d (lwR T d L fol (36 + j)) 256).toUInt8) ++ tl
  | 0, _, _ => rfl
  | n + 1, j, tl => by
    rw [slCtrOnto, slCtrOnto_eq T d L fol n (j + 1), List.range'_succ, List.map_cons, List.cons_append]

theorem spSibsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (l : ℕ) :
    ∀ n z tl, spSibsOnto T d L fo l n z tl = (List.range' z n).flatMap (fun z ↦
      slotValue (swR T d L fo (spSibIdx l (2 * z))) (swR T d L fo (spSibIdx l (2 * z + 1)))) ++ tl
  | 0, _, _ => rfl
  | n + 1, z, tl => by
    rw [spSibsOnto, spSibsOnto_eq T d L fo l n (z + 1), valueOnto_zero, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem layersOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n l tl, layersOnto T d L fo n l tl = (List.range' l n).flatMap (fun l ↦ layerOnto T d L fo l []) ++ tl
  | 0, _, _ => rfl
  | n + 1, l, tl => by
    have h : ∀ tl, layerOnto T d L fo l tl = layerOnto T d L fo l [] ++ tl := fun tl ↦ by
      simp only [layerOnto, slCtrOnto_eq, slChainsOnto_eq, spSibsOnto_eq, List.append_nil, List.append_assoc]
    rw [layersOnto, layersOnto_eq T d L fo n (l + 1), h, List.range'_succ, List.flatMap_cons,
      List.append_assoc]

theorem forsSibsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) (ch : ℕ) :
    ∀ n z tl, forsSibsOnto T d L fo ch n z tl = (List.range' z n).flatMap (fun z ↦
      slotValue (swR T d L fo (spFsibIdx ch (2 * z))) (swR T d L fo (spFsibIdx ch (2 * z + 1)))) ++ tl
  | 0, _, _ => rfl
  | n + 1, z, tl => by
    rw [forsSibsOnto, forsSibsOnto_eq T d L fo ch n (z + 1), valueOnto_zero, List.range'_succ,
      List.flatMap_cons, List.append_assoc]

theorem forsOnto_eq (T : CellTabs) (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ n ch tl, forsOnto T d L fo n ch tl = (List.range' ch n).flatMap (fun ch ↦
      slotValue (swR T d L fo (spFsecIdx ch 0)) (swR T d L fo (spFsecIdx ch 1)) ++
        (List.range' 0 Sphincs.forsTreeHeight).flatMap fun z ↦
          slotValue (swR T d L fo (spFsibIdx ch (2 * z))) (swR T d L fo (spFsibIdx ch (2 * z + 1)))) ++ tl
  | 0, _, _ => rfl
  | n + 1, ch, tl => by
    rw [forsOnto, forsOnto_eq T d L fo n (ch + 1), forsSibsOnto_eq, valueOnto_zero, List.range'_succ,
      List.flatMap_cons]
    simp only [List.append_assoc]

/-- **Off the frame map's frames, the check is `Fast.spCsA` and `Fast.spSigOfA`**, the lane table
holding the first `256` powers. -/
theorem sphincsCheckR_eq {d : Dict} (hl : Lanes256 d) (L : MemoryImage κ) (args : List E) :
    sphincsCheckR cellTabs d L (frR d (fn_idx% main_loop3) args []) =
      (spCsA spTabs (framesR d L (fn_idx% main_loop3) args []),
        spSigOfA spTabs (framesR d L (fn_idx% main_loop3) args [])
          (fun l ↦ framesR d L (fn_idx% sp_layer)
            (spLayerArgsA spTabs (framesR d L (fn_idx% main_loop3) args []) l)
            (spLayerRetsA spTabs (framesR d L (fn_idx% main_loop3) args []) l))) := by
  generalize hσ' : framesR d L (fn_idx% main_loop3) args [] = σ
  generalize hfo : frR d (fn_idx% main_loop3) args [] = fo
  have hσ : ∀ v, σ (.n v) = fwR d L fo (cellOf (fn_idx% main_loop3) v) := fun v ↦ by
    rw [← hσ', ← hfo, framesR_n, canon_main_loop3]
  have hw : ∀ j < spWordsSize, swR cellTabs d L fo j = spWordA spTabs σ j := fun j hj ↦ by
    rw [swR, sphincsFrame_at hj, ← hσ]
    unfold spWordA
    rw [show spTabs.words = spWordsList.toArray from rfl, List.getD_toArray]
  have hlg : ∀ j < spWordsSize, logGTR d (swR cellTabs d L fo j) 256 =
      logGTWith spTabs.lanes (spWordA spTabs σ j) 256 := fun j hj ↦ by
    rw [hw j hj, hl.logGTR_eq le_rfl]
    rfl
  set τ := fun l ↦ framesR d L (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l)
    with hτ
  -- each layer's bytes
  have hlay : ∀ l < 3, layerOnto cellTabs d L fo l [] =
      slCounterBytesA spTabs (τ l) ++
        (List.range Sphincs.chainCount).flatMap (fun i ↦ slChainValueA spTabs (τ l) i) ++
        (List.range (Sphincs.layerHeights.getD l 0)).flatMap fun z ↦
          B1.Sig.slotValue (spWordA spTabs σ (spSibIdx l (2 * z))) (spWordA spTabs σ (spSibIdx l (2 * z + 1))) := by
    intro l hl3
    have hsn : snR cellTabs d L fo = spNameA spTabs σ := by
      funext x
      unfold snR spNameA
      cases hj : spNameIdx x with
      | none => rfl
      | some j => exact hw j (spNameIdx_spec hj).1
    have hfol : layerFrR cellTabs d L fo l =
        frR d (fn_idx% sp_layer) (spLayerArgsA spTabs σ l) (spLayerRetsA spTabs σ l) := by
      unfold layerFrR spLayerArgsA spLayerRetsA
      rw [layerArgsR_eq, snsR_eq, hsn]
    have hτl : ∀ j < slWordsSize, lwR cellTabs d L (layerFrR cellTabs d L fo l) j = slWordA spTabs (τ l) j :=
      fun j hj ↦ by
        rw [lwR, layerFrame_at hj, hfol, hτ]
        dsimp only
        rw [slWordA, framesR_n, canon_sp_layer,
          show spTabs.layer = spLayerWordsList.toArray from rfl, List.getD_toArray]
    unfold layerOnto
    dsimp only
    rw [slCtrOnto_eq, slChainsOnto_eq, spSibsOnto_eq, List.append_nil, ← List.range_eq_range',
      ← List.range_eq_range', ← List.range_eq_range', ← List.append_assoc]
    congr 1
    congr 1
    · unfold slCounterBytesA
      refine List.map_congr_left fun j hj ↦ ?_
      have hj := List.mem_range.1 hj
      rw [hτl _ (by unfold slWordsSize slStartIdx; omega), hl.logGTR_eq le_rfl]
      rfl
    · refine flatMap_congr_left fun i hi ↦ ?_
      have hi : i < 36 := List.mem_range.1 hi
      have hdg : logGTR d (lwR cellTabs d L (layerFrR cellTabs d L fo l) i) 16 = slDigitA spTabs (τ l) i := by
        rw [hτl _ (by unfold slWordsSize slStartIdx; omega), hl.logGTR_eq (by decide)]
        rfl
      have hv : slDigitA spTabs (τ l) i < 16 := logGTWith_lt _ _ (by decide)
      unfold slChainOnto slChainValueA
      dsimp only
      rw [hdg]
      split
      · rw [valueOnto_eq _ (Nat.mod_lt _ (by decide)), List.append_nil]
        have hsn : slnR cellTabs d L (layerFrR cellTabs d L fo l) = slNameA spTabs (τ l) := by
          funext x
          unfold slnR slNameA
          cases hj : slNameIdx x with
          | none => rfl
          | some j => exact hτl j (slNameIdx_spec hj).1
        unfold gridValue
        rw [slStR_eq, slStR_eq, hsn]
      · rw [valueOnto_zero, List.append_nil, hτl _ (by unfold slWordsSize slStartIdx; omega),
          hτl _ (by unfold slWordsSize slStartIdx; omega)]
    · refine flatMap_congr_left fun z hz ↦ ?_
      have hz : z < Sphincs.layerHeights.getD l 0 := List.mem_range.1 hz
      have hsz : spSibIdx l (2 * z + 1) < spWordsSize := by
        have : Sphincs.layerHeights.getD l 0 ≤ 18 := by
          obtain _ | _ | _ | l := l <;> simp [Sphincs.layerHeights] at hz ⊢
        unfold spSibIdx spWordsSize; omega
      unfold B1.Sig.slotValue
      rw [hw _ (by unfold spSibIdx at hsz ⊢; omega), hw _ hsz]
  unfold sphincsCheckR
  rw [Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [siteWordsR_eq, ← List.range_eq_range', addThird_map_range]
    unfold spCsA
    refine List.map_congr_left fun j hj ↦ ?_
    have hj := List.mem_range.1 hj
    split
    · exact congrArg₂ (· + ·) (hw 2 (by decide)) (hw 440 (by decide))
    · exact hw j (by unfold spWordsSize; omega)
  · have hb : sphincsBytesR cellTabs d L fo = spSigBytesA spTabs σ τ := by
      unfold sphincsBytesR spSigBytesA spRandBytesA
      rw [forsOnto_eq, layersOnto_eq, List.append_nil, Ram.Decoder.bytesOnto_cell,
        ← List.range_eq_range', ← List.range_eq_range', ← List.range_eq_range', hw 8 (by decide),
        hlg 9 (by decide), hlg 10 (by decide)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      congr 4
      · refine flatMap_congr_left fun ch hch ↦ ?_
        have hch : ch < 16 := List.mem_range.1 hch
        rw [hw _ (by unfold spFsecIdx spWordsSize; omega), hw _ (by unfold spFsecIdx spWordsSize; omega)]
        congr 1
        refine flatMap_congr_left fun z hz ↦ ?_
        have hz : z < 10 := List.mem_range.1 hz
        rw [hw _ (by unfold spFsibIdx spWordsSize; omega), hw _ (by unfold spFsibIdx spWordsSize; omega)]
      · exact flatMap_congr_left fun l hl3 ↦ hlay l (List.mem_range.1 hl3)
    unfold spSigOfA
    rw [Ram.Decoder.sphincsOfBytes_eq, Sphincs.Signature.mk.injEq, Vector.mk.injEq, ← hb,
      List.take_left' (length_sphincsBytesR _ _ _ _)]

end

end LeanVM.Guest.DecodeR
