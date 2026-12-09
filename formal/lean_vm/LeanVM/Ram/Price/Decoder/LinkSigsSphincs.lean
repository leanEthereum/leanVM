module

public import LeanVM.Ram.Price.Decoder.LinkSigsXmss
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Decoder.LinkBytes
import LeanVM.Ram.Price.Decoder.LinkWalk
import LeanVM.Ram.Price.Decoder.LinkConst
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: a raw leanSPHINCS check off its frames

`sphincsCheckR` (`Guest/DecodeR/Sphincs.lean`) reads `main_loop3`'s `83` words, the FORS windows'
exponents, `28` FORS trees' secrets and `10` siblings each, and for each of its three layers its
`sp_layer` frame's `100` words, its counter's row, `72` chains and `10` siblings:
**`sphincsCheck_le`**.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder
open LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Guest.DecodeR
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.DecodeR LeanVM.Guest.B1.Sig
open LeanVM.Ram.Lang (PrimitiveOperation)

@[expose] public section

/-! ## Names and positions -/

/-- A name whose `fk` index, if any, is a word. -/
def fkSmall : SphName → Bool
  | .fk j => decide (j < 2 ^ 64)
  | _ => true

/-- `spWordIdx x`, a `fk` name's index a word. -/
theorem spWordIdx_le (x : SphName) (hx : fkSmall x = true) :
    Auto.LeanVM.Guest.Fast.spWordIdx.c0.price x ≤ 200 := by
  rw [Auto.LeanVM.Guest.Fast.spWordIdx.c0.price_eq]
  cases x
  case fk j =>
    have : j < 2 ^ 64 := by simpa [fkSmall] using hx
    simp only []
    bound_ops
    link_norm
    split <;> omega
  all_goals
    simp only []
    bound_by [Ext.op_lt_le_word]
    (try split) <;> bound_ops <;> link_norm <;> omega

/-- **A name's word of `main_loop3`'s**, a `fk` name's index a word. -/
theorem spNameW_le (ws : Array E) (x : SphName) (hx : fkSmall x = true) :
    spNameW.c0.price ws x ≤ 400 := by
  have hw := spWordIdx_le x hx
  rw [spNameW.c0.price_eq]
  generalize Guest.Fast.spWordIdx x = o
  cases o <;> simp only [] <;> link_norm <;> omega

/-- A slot whose indices are below `2^32`. -/
def SpSmall : SpSlot → Prop
  | .forsSecret ch => ch < 2 ^ 32
  | .forsSib ch z => ch < 2 ^ 32 ∧ z < 2 ^ 32
  | .ctr _ => True
  | .chain _ i => i < 2 ^ 32
  | .sib _ z => z < 2 ^ 32

/-- `spPcIdx s k`, the slot's indices and the arm below `2^32`. -/
theorem spPcIdx_le {s : SpSlot} (hs : SpSmall s) {k : ℕ} (hk : k < 2 ^ 32) :
    Auto.LeanVM.Guest.Fast.spPcIdx.c0.price s k ≤ 400 := by
  have e1 : spArms = 32 := rfl
  have e2 : spTrees = 28 := rfl
  have e3 : spHeight = 10 := rfl
  rw [Auto.LeanVM.Guest.Fast.spPcIdx.c0.price_eq]
  cases s <;> simp only [SpSmall] at hs <;> simp only [e1, e2, e3]
  all_goals
    bound_by [Ext.op_lt_le_word]
    (try split) <;> bound_ops <;> link_norm <;> omega

/-! ## The readers -/

variable {κ : ℕ} {d : Dict} {L : MemoryImage κ} {dl₀ : K → Option ℕ} {pdl₀ : K → ℕ} {cW cL : ℕ}

/-- **FORS secrets' digests**, the windows' arms below `256`: `2000` a tree. -/
theorem forsSecretsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {fws : Array ℕ}
    (hf : ∀ j, fws.getD j 0 < 256) (fp : K) :
    ∀ n ch, ch + n < 2 ^ 30 → forsSecretsR.c0.price d pcs fws fp n ch ≤ n * 2000 + 100
  | 0, ch, _ => by
    rw [forsSecretsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, ch, hn => by
    have ih := forsSecretsR_le h pcs hf fp n (ch + 1) (by omega)
    have e1 := spPcIdx_le (s := .forsSecret ch) (show ch < 2 ^ 32 by omega)
      (k := fws.getD (2 * ch) 0) (by have := hf (2 * ch); omega)
    have e2 := rowDigR_le h (pcs.getD (Guest.Fast.spPcIdx (.forsSecret ch) (fws.getD (2 * ch) 0)) 1)
      fp
    rw [forsSecretsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize fws.getD (2 * ch) 0 = a at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **A FORS tree's siblings' digests**, the windows' arms below `256`: `2000` a sibling. -/
theorem forsSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {fws : Array ℕ}
    (hf : ∀ j, fws.getD j 0 < 256) (fp : K) {ch : ℕ} (hch : ch < 2 ^ 30) :
    ∀ n z, z + n < 2 ^ 30 → forsSibsR.c0.price d pcs fws fp ch n z ≤ n * 2000 + 100
  | 0, z, _ => by
    rw [forsSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, hn => by
    have ih := forsSibsR_le h pcs hf fp hch n (z + 1) (by omega)
    have hk : (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0) < 256 := by
      split
      · exact hf _
      · exact hf _
    have e1 := spPcIdx_le (s := .forsSib ch z) (show ch < 2 ^ 32 ∧ z < 2 ^ 32 by omega) (by omega)
      (k := if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)
    have e2 := rowDigR_le h (pcs.getD (Guest.Fast.spPcIdx (.forsSib ch z)
      (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0)) 1) fp
    have hh : spHalf < 2 ^ 32 := by decide
    rw [forsSibsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize (if z < spHalf then fws.getD (2 * ch) 0 else fws.getD (2 * ch + 1) 0) = a at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    split <;> omega

@[simp] theorem length_forsSibsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) (ch : ℕ) :
    ∀ n z, (forsSibsR d pcs fws fp ch n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (length_forsSibsR d pcs fws fp ch n (z + 1))

/-- **The FORS trees' paths**: `21000` a tree. -/
theorem forsPathsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {fws : Array ℕ}
    (hf : ∀ j, fws.getD j 0 < 256) (fp : K) :
    ∀ n ch, ch + n < 2 ^ 30 → forsPathsR.c0.price d pcs fws fp n ch ≤ n * 21000 + 100
  | 0, ch, _ => by
    rw [forsPathsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, ch, hn => by
    have ih := forsPathsR_le h pcs hf fp n (ch + 1) (by omega)
    have e1 := forsSibsR_le h pcs hf fp (ch := ch) (by omega) Sphincs.forsTreeHeight 0 (by decide)
    have e10 : Sphincs.forsTreeHeight = 10 := rfl
    rw [forsPathsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, length_forsSibsR, e10] at *
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

/-- **A layer's chains' digests**, the groups' arms below `256`: `4000` a chain, a window's or a
row's. -/
theorem spChainsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) (lw : Array E)
    {arms : Array ℕ} (harm : ∀ j, arms.getD j 0 < 256) {l : ℕ} (fpl : K) :
    ∀ n i, i + n < 2 ^ 30 → spChainsR.c0.price d pcs lw arms l fpl n i ≤ n * 4000 + 100
  | 0, i, _ => by
    rw [spChainsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, i, hn => by
    have ih := spChainsR_le h pcs lw harm (l := l) fpl n (i + 1) (by omega)
    have e1 := byteDigit_le (v := arms.getD (i / 4) 0) (j := i % 4)
      (by have := harm (i / 4); omega) (Nat.mod_lt _ (by omega))
    have e2 := xEndCell_le (i := i) (by omega)
    have e3 := windowDigR_le (c := i % 8) (Nat.mod_lt _ (by omega))
      (lw.getD (19 + xEndCell i) 0) (lw.getD (19 + (xEndCell i + 1)) 0)
    have hx : xEndCell i < 2 ^ 32 := by unfold xEndCell; omega
    have e4 := spPcIdx_le (s := .chain l i) (show i < 2 ^ 32 by omega) (k := arms.getD (i / 4) 0)
      (by have := harm (i / 4); omega)
    have e5 := rowDigR_le h (pcs.getD (Guest.Fast.spPcIdx (.chain l i) (arms.getD (i / 4) 0)) 1) fpl
    have hd : byteDigit (arms.getD (i / 4) 0) (i % 4) < 4 := by unfold byteDigit; omega
    rw [spChainsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    split <;> omega

/-- **A layer's siblings' digests**, the arms below `256`: `2000` a sibling. -/
theorem spSibsR_le (h : ReadOK d L dl₀ pdl₀ cW cL) (pcs : Array K) {l win top : ℕ}
    (hwin : win < 256) (htop : top < 256) (fpl fp : K) :
    ∀ n z, z + n < 2 ^ 30 → spSibsR.c0.price d pcs l win top fpl fp n z ≤ n * 2000 + 100
  | 0, z, _ => by
    rw [spSibsR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, z, hn => by
    have ih := spSibsR_le h pcs (l := l) hwin htop fpl fp n (z + 1) (by omega)
    have e1 := spPcIdx_le (s := .sib l z) (show z < 2 ^ 32 by omega) (k := win) (by omega)
    have e2 := spPcIdx_le (s := .sib l z) (show z < 2 ^ 32 by omega) (k := top) (by omega)
    have e3 := rowDigR_le h (pcs.getD (Guest.Fast.spPcIdx (.sib l z) win) 1) fpl
    have e4 := rowDigR_le h (pcs.getD (Guest.Fast.spPcIdx (.sib l z) top) 1) fp
    rw [spSibsR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    split <;> omega

/-! ## A layer -/

/-- A number below `2^128` as a word of `E`: its two limbs. -/
theorem spWordN_le {n : ℕ} (hn : n < 2 ^ 128) : Auto.LeanVM.Guest.B1.Sig.spWordN.c0.price n ≤ 300 := by
  have e1 := op_shl_le_128 (a := 1) (b := 64) (by norm_num) (by norm_num) (by norm_num)
  have e2 := op_mod_le_128 (a := n) (b := 2 ^ 64) hn (by norm_num)
  have e3 := op_div_le_128 (a := n) (b := 2 ^ 64) hn (by norm_num)
  have h1 : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have h2 : n / 2 ^ 64 < 2 ^ 64 := by omega
  have e4 := Ext.op_le_word (o := .bitwiseAnd) h1 (b := 18446744073709551615) (by norm_num)
  have e5 := Ext.op_le_word (o := .bitwiseAnd) h2 (b := 18446744073709551615) (by norm_num)
  rw [Auto.LeanVM.Guest.B1.Sig.spWordN.c0.price_eq]
  link_norm
  omega

/-- Layer `l`'s call's arguments: six names' words, a product. -/
theorem layerArgsR_le (ws : Array E) {l : ℕ} (hl : l < 2 ^ 32) : layerArgsR.c0.price ws l ≤ 12000 := by
  have hn : ∀ x : SphName, fkSmall x = true → spNameW.c0.price ws x ≤ 400 := spNameW_le ws
  have hw : ∀ n, n < 2 ^ 128 → Auto.LeanVM.Guest.B1.Sig.spWordN.c0.price n ≤ 300 :=
    fun n hn ↦ spWordN_le hn
  have ht : spTreeType < 2 ^ 64 := by decide
  have m1 := op_mul_le_128 (a := yTower) (b := 2 ^ 16) (by decide) (by norm_num) (by decide)
  have m2 := op_mul_le_128 (a := yTower) (b := 2 ^ 17) (by decide) (by norm_num) (by decide)
  have m3 := op_mul_le_128 (a := yTower) (b := 2 ^ 8) (by decide) (by norm_num) (by decide)
  rw [layerArgsR.c0.price_eq]
  bound_by [hn, hw]
  generalize op .multiply yTower (2 ^ 16) = q1 at *
  generalize op .multiply yTower (2 ^ 17) = q2 at *
  generalize op .multiply yTower (2 ^ 8) = q3 at *
  split_ifs <;> bound_ops <;> link_norm <;> omega

@[simp] theorem length_layerArgsR (ws : Array E) (l : ℕ) : (layerArgsR ws l).length = 6 := by
  unfold layerArgsR
  split_ifs <;> rfl

@[simp] theorem length_spChainsR (d : Dict) (pcs : Array K) (lw : Array E) (arms : Array ℕ) (l : ℕ)
    (fpl : K) : ∀ n i, (spChainsR d pcs lw arms l fpl n i).length = n
  | 0, _ => rfl
  | n + 1, i => congrArg (· + 1) (length_spChainsR d pcs lw arms l fpl n (i + 1))

@[simp] theorem length_spSibsR (d : Dict) (pcs : Array K) (l win top : ℕ) (fpl fp : K) :
    ∀ n z, (spSibsR d pcs l win top fpl fp n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (length_spSibsR d pcs l win top fpl fp n (z + 1))

theorem spLayerWordsList_price_le : Auto.LeanVM.Guest.Fast.spLayerWordsList.c0.price ≤ 6000 := by
  rw [Auto.LeanVM.Guest.Fast.spLayerWordsList.c0.price_eq]
  link_norm
  omega

theorem optionGetD_le (fo : Option K) : (Option.rec 0 (fun _ ↦ 12) fo : ℕ) ≤ 12 := by
  cases fo <;> simp

/-- **Layer `l`'s values**: its `sp_layer` frame's lookup and `100` words, its groups' exponents,
its counter's row, `72` chains and `10` siblings. -/
theorem layerR_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K) {l : ℕ} (hl : l < 3) :
    layerR.c0.price T d L pcs ws fp l ≤ 800000 := by
  have hlen : Guest.Fast.spLayerWordsList.length = 100 := rfl
  have e0 := spLayerWordsList_price_le
  have e1 := Ext.length_le Guest.Fast.spLayerWordsList (by rw [hlen]; norm_num)
  have e2 := siteMap_le hT.layerFrame (n := 100) (by norm_num)
  have ea := layerArgsR_le ws (l := l) (by omega)
  have et := spNameW_le ws (.t l) rfl
  have eb := spNameW_le ws (.b l) rfl
  have ew := spNameW_le ws (.win 3) rfl
  have ef := fr_le (h L) 23 (layerArgsR ws l) [spNameW ws (.t l), spNameW ws (.b l)] (w := 8)
    (by simp) (by omega)
  generalize hfol : frR d 23 (layerArgsR ws l) [spNameW ws (.t l), spNameW ws (.b l)] = fol at ef
  have e3 := fwList_le (h L) fol (siteList T.layerFrame 100) fun c hc ↦
    mem_siteList_lt hT.layerFrame hc
  generalize hlw : (fwList d L fol (siteList T.layerFrame 100)).toArray = lw
  have l0 := Sharp.map_le (fun g ↦ lw.getD (1 + g) 0) (fun g ↦ layerR.c0.lam0.price lw g + capture 1)
    (c := 200) (List.range 18) fun g hg ↦ by
      have := List.mem_range.1 hg
      rw [layerR.c0.lam0.price_eq]
      bound_ops
      link_norm
      omega
  have e4 := logGTList_le (h L) (b := 256) (by norm_num) ((List.range 18).map fun g ↦ lw.getD (1 + g) 0)
  have harm := logGTList_lt d (b := 256) (by norm_num) ((List.range 18).map fun g ↦ lw.getD (1 + g) 0)
  generalize harms : (logGTList d 256 ((List.range 18).map fun g ↦ lw.getD (1 + g) 0)).toArray = arms
    at harm
  have ec := spPcIdx_le (s := .ctr l) trivial (k := 0) (by norm_num)
  have er := rowValR_le (h L) (pcs.getD (Guest.Fast.spPcIdx (.ctr l) 0) 1) (fol.getD 0)
  have ech := spChainsR_le (h L) pcs lw harm (l := l) (fol.getD 0) 72 0 (by norm_num)
  have eg1 := logGTR_le (h L) (lw.getD 0 0) (b := 256) (by norm_num)
  have eg2 := logGTR_le (h L) (spNameW ws (.win 3)) (b := 256) (by norm_num)
  have hw1 := logGTR_lt d (lw.getD 0 0) (b := 256) (by norm_num)
  have hw2 := logGTR_lt d (spNameW ws (.win 3)) (b := 256) (by norm_num)
  have esb := spSibsR_le (h L) pcs (l := l) hw1 hw2 (fol.getD 0) fp 10 0 (by norm_num)
  have hfo := optionGetD_le fol
  have hcc : Sphincs.chainCount = 72 := rfl
  rw [layerR.c0.price_eq]
  simp only [hlen, hfol, hlw, harms, hcc]
  bound_by [Sharp.rangeLoop_le]
  simp only [length_fwList, length_siteList, length_spChainsR, length_spSibsR, logGTList_eq,
    List.length_map, List.length_range] at *
  link_norm
  omega

/-- **Layers `l, …`' values**, `n` of them, `l + n ≤ 3`. -/
theorem layersR_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) (ws : Array E) (fp : K) :
    ∀ n l, l + n ≤ 3 → layersR.c0.price T d L pcs ws fp n l ≤ n * 810000 + 100
  | 0, l, _ => by
    rw [layersR.c0.price_eq]
    simp only [Nat.rec_zero]
    bound_ops
    link_norm
    omega
  | n + 1, l, hn => by
    have ih := layersR_le h hT L pcs ws fp n (l + 1) (by omega)
    have := layerR_le h hT L pcs ws fp (l := l) (by omega)
    rw [layersR.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    bound_ops
    link_norm
    rw [Nat.succ_mul]
    omega

@[simp] theorem length_layersR (T : CellTabs) (d : Dict) (L : MemoryImage κ) (pcs : Array K)
    (ws : Array E) (fp : K) : ∀ n l, (layersR T d L pcs ws fp n l).length = n
  | 0, _ => rfl
  | n + 1, l => congrArg (· + 1) (length_layersR T d L pcs ws fp n (l + 1))

@[simp] theorem length_forsSecretsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) :
    ∀ n ch, (forsSecretsR d pcs fws fp n ch).length = n
  | 0, _ => rfl
  | n + 1, ch => congrArg (· + 1) (length_forsSecretsR d pcs fws fp n (ch + 1))

@[simp] theorem length_forsPathsR (d : Dict) (pcs : Array K) (fws : Array ℕ) (fp : K) :
    ∀ n ch, (forsPathsR d pcs fws fp n ch).length = n
  | 0, _ => rfl
  | n + 1, ch => congrArg (· + 1) (length_forsPathsR d pcs fws fp n (ch + 1))

/-! ## The signature -/

/-- **A FORS tree's opening**, off the digests. -/
theorem forsOpeningR_le (secrets : Array (BitVec (8 * 18))) (paths : Array (Array (BitVec (8 * 18))))
    (ch : ℕ) : forsOpeningR.c0.price secrets paths ch ≤ 8000 := by
  have e4 := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
  have h10 := Sharp.ofFnFrom_le_const (n := Sphincs.forsTreeHeight) (by decide)
    (fun z ↦ (paths.getD ch #[]).getD z.val 0) (fun z ↦ forsOpeningR.c0.lam0.price paths ch z + capture 2)
    (c := 100) fun z ↦ by
      rw [forsOpeningR.c0.lam0.price_eq]
      link_norm
      omega
  have e10 : Sphincs.forsTreeHeight = 10 := rfl
  rw [forsOpeningR.c0.price_eq, length_ofFnFrom]
  simp only [e10] at *
  link_norm
  omega

/-- **A layer's signature**, off its values: the counter's four bytes, `72` chains, at most `10`
siblings. -/
theorem layerSigR_le (v : List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))
    (layer : Sphincs.Layer) : layerSigR.c0.price v layer ≤ 60000 := by
  have e4 := op_and_le_192 (a := 0) (b := 2 ^ (8 * 18) - 1) (by norm_num) (by norm_num)
  have hlh : Sphincs.layerHeight layer ≤ 10 := by
    unfold Sphincs.layerHeight; split <;> decide
  have hh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    have hl := layer.isLt
    have hlc : Sphincs.layerCount = 3 := rfl
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    simp only [ite_self]
    dl_ops; dl_omega
  have h72 : ∀ (f : Sphincs.ChainIndex → BitVec (8 * 18)),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun i ↦ layerSigR.c0.lam0.price v i + capture 1) 0 ≤
          Sphincs.chainCount * (100 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun i ↦ by
      rw [layerSigR.c0.lam0.price_eq]
      link_norm
      omega
  have h10 := Sharp.ofFnFrom_le_const (n := Sphincs.layerHeight layer) (by omega)
    (fun z ↦ v.2.2.getD z.val 0) (fun z ↦ layerSigR.c0.lam1.price v layer z + capture 2)
    (c := 100) fun z ↦ by
      rw [layerSigR.c0.lam1.price_eq]
      link_norm
      omega
  have et := take_le 4 v.1 (by norm_num)
  have hl4 : (List.take 4 v.1).length ≤ 4 := by simp
  have er := reverseAux_le (List.take 4 v.1) []
  have hl4' : (List.take 4 v.1).reverse.length ≤ 4 := by simp
  have en := leNum_le (List.take 4 v.1).reverse (by omega)
  have hn := leNum_lt (List.take 4 v.1).reverse
  have hp : 256 ^ (List.take 4 v.1).reverse.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by omega) hl4'
  have hcc : Sphincs.chainCount = 72 := rfl
  rw [layerSigR.c0.price_eq, length_ofFnFrom, length_ofFnFrom]
  bound_by [h72]
  have e1 := Ext.op_le_word (o := .multiply) (a := 8) (b := 4) (by norm_num) (by norm_num)
  have e2 := op_shl_one_le_word (k := 8 * 4) (by norm_num)
  have e3 := Ext.op_le_word (o := .modulo) (a := leNum (List.take 4 v.1).reverse) (b := 2 ^ (8 * 4))
    (by omega) (by norm_num)
  link_norm
  omega

theorem finOfNat_le {k : ℕ} (hk : k < 3) : Auto.Fin.ofNat.c3.price k ≤ 200 := by
  have := Ext.op_le_word (o := .modulo) (a := k) (b := Sphincs.layerCount) (by omega) (by decide)
  rw [Auto.Fin.ofNat.c3.price_eq]
  link_norm
  omega

/-- **The signature off its values**: the randomizer's `18` bytes, `28` FORS openings, three
layers. -/
theorem sphincsSigOfR_le {rb : List UInt8} (hrb : rb.length ≤ 18) (secrets : Array (BitVec (8 * 18)))
    (paths : Array (Array (BitVec (8 * 18))))
    (lays : Array (List UInt8 × Array (BitVec (8 * 18)) × Array (BitVec (8 * 18)))) :
    sphincsSigOfR.c0.price rb secrets paths lays ≤ 500000 := by
  have e1 := leNum_le rb hrb
  have hn := leNum_lt rb
  have hp : 256 ^ rb.length ≤ 256 ^ 18 := Nat.pow_le_pow_right (by omega) hrb
  have e2 := Ext.op_le_word (o := .multiply) (a := 8) (b := 18) (by norm_num) (by norm_num)
  have e3 := op_shl_144_le
  have e4 := op_mod_le_192 (a := leNum rb) (b := 2 ^ (8 * 18)) (by omega) (by norm_num)
  have h28 : ∀ (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening),
      LeanVM.Ram.Auto.LeanVM.Ram.Lang.Rewrite.ofFnFrom.c0.price f
        (fun ch ↦ sphincsSigOfR.c0.lam0.price secrets paths ch + capture 2) 0 ≤
          Sphincs.forsTreeCount * (8200 + Ext.step) + last := fun f ↦
    Sharp.ofFnFrom_le_const (by decide) f _ fun ch ↦ by
      have := forsOpeningR_le secrets paths ch.val
      rw [sphincsSigOfR.c0.lam0.price_eq]
      link_norm
      omega
  have f0 := finOfNat_le (k := 0) (by norm_num)
  have f1 := finOfNat_le (k := 1) (by norm_num)
  have f2 := finOfNat_le (k := 2) (by norm_num)
  have l0 := layerSigR_le (lays.getD 0 ([], #[], #[])) 0
  have l1 := layerSigR_le (lays.getD 1 ([], #[], #[])) 1
  have l2 := layerSigR_le (lays.getD 2 ([], #[], #[])) 2
  have h28c : Sphincs.forsTreeCount = 28 := rfl
  rw [sphincsSigOfR.c0.price_eq, length_ofFnFrom]
  bound_by [h28]
  link_norm
  omega

theorem length_spRBytesR (r0 : E) (a b : ℕ) : (spRBytesR r0 a b).length = 18 := by
  have : (E.toBytes r0).length = 16 := rfl
  simp [spRBytesR, this]

/-- The randomizer's bytes: a cell's, two more. -/
theorem spRBytesR_le (r0 : E) {a b : ℕ} (ha : a < 256) (hb : b < 256) :
    spRBytesR.c0.price r0 a b ≤ 7000 := by
  have e1 := eToBytes_price r0
  have e2 := append_c0_le r0.toBytes [UInt8.ofNat a, UInt8.ofNat b]
  have : (E.toBytes r0).length = 16 := rfl
  rw [spRBytesR.c0.price_eq]
  bound_ops
  simp only [this] at e2
  link_norm
  omega

theorem spWordsList_price_le : Auto.LeanVM.Guest.Fast.spWordsList.c0.price ≤ 6000 := by
  rw [Auto.LeanVM.Guest.Fast.spWordsList.c0.price_eq]
  link_norm
  omega

/-- **A raw leanSPHINCS check off its frame**: `83` words read, `56` FORS windows' exponents,
`28` FORS trees' secrets and paths, three layers, the claim's cells, the randomizer. -/
theorem sphincsCheck_le {Dl : ℕ} (h : Reads d κ dl₀ pdl₀ Dl) {T : CellTabs} (hT : TabsSmall T)
    (L : MemoryImage κ) (pcs : Array K) (fo : Option K) :
    sphincsCheckRC.price T d L pcs fo ≤ 4100000 := by
  have hlen : Guest.Fast.spWordsList.length = 83 := rfl
  have e0 := spWordsList_price_le
  have e1 := Ext.length_le Guest.Fast.spWordsList (by rw [hlen]; norm_num)
  have e2 := siteMap_le hT.sphincsFrame (n := 83) (by norm_num)
  have e3 := fwList_le (h L) fo (siteList T.sphincsFrame 83) fun c hc ↦
    mem_siteList_lt hT.sphincsFrame hc
  generalize hws : (fwList d L fo (siteList T.sphincsFrame 83)).toArray = ws
  have hmap : ∀ (n : ℕ) (f : ℕ → E) (pf : ℕ → ℕ), (∀ x < n, pf x ≤ 600) →
      List.map.c0.price f pf (List.range n) ≤ n * (600 + Ext.step) + (case + body) := by
    intro n f pf hpf
    simpa using Sharp.map_le f pf (c := 600) (List.range n) fun x hx ↦
      (hpf x (List.mem_range.1 hx)).trans (by unfold room; link_norm; omega)
  have l0 := hmap (2 * Sphincs.forsTreeCount) (fun w ↦ spNameW ws (.fw w))
    (fun w ↦ sphincsCheckRC.lam0.price ws w + capture 1) fun w hw ↦ by
      have := spNameW_le ws (.fw w) rfl
      rw [sphincsCheckRC.lam0.price_eq]
      link_norm
      omega
  have l1 := hmap 8 (fun i ↦ spNameW ws (.c i)) (fun i ↦ sphincsCheckRC.lam1.price ws i + capture 1)
    fun i hi ↦ by
      have := spNameW_le ws (.c i) rfl
      rw [sphincsCheckRC.lam1.price_eq]
      link_norm
      omega
  have e4 := logGTList_le (h L) (b := spArms) (by decide)
    ((List.range (2 * Sphincs.forsTreeCount)).map fun w ↦ spNameW ws (.fw w))
  have hfw := logGTList_lt d (b := spArms) (by decide)
    ((List.range (2 * Sphincs.forsTreeCount)).map fun w ↦ spNameW ws (.fw w))
  generalize hfws : (logGTList d spArms ((List.range (2 * Sphincs.forsTreeCount)).map fun w ↦
    spNameW ws (.fw w))).toArray = fws at hfw
  have hfw' : ∀ j, fws.getD j 0 < 256 := fun j ↦ (hfw j).trans (by decide)
  have e5 := forsSecretsR_le (h L) pcs hfw' (fo.getD 0) Sphincs.forsTreeCount 0 (by decide)
  have e6 := forsPathsR_le (h L) pcs hfw' (fo.getD 0) Sphincs.forsTreeCount 0 (by decide)
  have e7 := layersR_le h hT L pcs ws (fo.getD 0) Sphincs.layerCount 0 (by decide)
  have n1 := spNameW_le ws .r0 rfl
  have n2 := spNameW_le ws (.rt 0) rfl
  have n3 := spNameW_le ws (.rt 1) rfl
  have g1 := logGTR_le (h L) (spNameW ws (.rt 0)) (b := 256) (by norm_num)
  have g2 := logGTR_le (h L) (spNameW ws (.rt 1)) (b := 256) (by norm_num)
  have r1 := logGTR_lt d (spNameW ws (.rt 0)) (b := 256) (by norm_num)
  have r2 := logGTR_lt d (spNameW ws (.rt 1)) (b := 256) (by norm_num)
  have e8 := spRBytesR_le (spNameW ws .r0) r1 r2
  have e9 := sphincsSigOfR_le (length_spRBytesR (spNameW ws .r0) (logGTR d (spNameW ws (.rt 0)) 256)
      (logGTR d (spNameW ws (.rt 1)) 256)).le
    (forsSecretsR d pcs fws (fo.getD 0) Sphincs.forsTreeCount 0).toArray
    (forsPathsR d pcs fws (fo.getD 0) Sphincs.forsTreeCount 0).toArray
    (layersR T d L pcs ws (fo.getD 0) Sphincs.layerCount 0).toArray
  have hfo := optionGetD_le fo
  have h28 : Sphincs.forsTreeCount = 28 := rfl
  have h3 : Sphincs.layerCount = 3 := rfl
  rw [sphincsCheckRC.price_eq]
  simp only [hlen, hws, hfws]
  bound_by [Sharp.rangeLoop_le]
  simp only [length_fwList, length_siteList, length_forsSecretsR, length_forsPathsR, length_layersR,
    logGTList_eq, List.length_map, List.length_range, h28, h3] at *
  bound_ops
  link_norm
  omega

end

end LeanVM.Ram.Price.Dec
