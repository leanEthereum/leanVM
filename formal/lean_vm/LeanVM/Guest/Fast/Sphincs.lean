module

import LeanVM.Guest.Fast.SpWotsTablesCheck
import LeanVM.ToMathlib.List
public import LeanVM.Guest.Fast.Common
public import LeanVM.Guest.Fast.FunctionNames
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.SpWotsTables
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Ram.Lang.Rewrite

/-!
# leanSPHINCS's signature reader, computable

`verify_sig_lean_sphincs` hints the randomizer, each FORS tree's and each layer's window words,
in each arm of a window the secret and the siblings of its levels, and each layer's counter's
marks, and calls `sp_wots` once a layer, whose frame holds the layer's chain starts in the arms its
groups' digit words name. The reader takes `verify_sig_lean_sphincs`' valuation `σ` and the three
`sp_wots` frames `w0`, `w1`, `w2`, and reads each value at the cell the literal tables give
(`Fast/SpWotsTables.lean`), a window's arm the exponent of its word (`logGTWith`):

* `forsOpeningA T σ c`: FORS tree `c`'s opening;
* `layerA T σ w l layer`: layer `l`'s counter, its chain starts off `sp_wots`' frame `w`
  (`chainA`), its path (`layerSibA`);
* `sphincsSigOfA T σ w0 w1 w2`, its layers by `depFin3` (the compiler's dependent function of
  `Fin 3`); `spWotsArgs σ l`, `spWotsRets σ l`: the words of layer `l`'s call of `sp_wots`, by
  which the frame map finds its frame;
* **`sphincsSigOfN_eq`**: off the frame map re-keyed by index, the reader is B1's witness
  `sphincsSigOf` (`B1/Sig/SphincsSig.lean`): each table's entry owns its name
  (`Fast/SpWotsTablesCheck.lean`), so it holds the name's word.

`SpTabs`, `spTabs`: the tables as arrays, built once by the caller.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Sig

@[expose] public section

/-- `verify_sig_lean_sphincs`' and `sp_wots`' tables, as arrays: the lanes of `g^k` (`gLanes`), the
windows' words and the arms' offsets from them, the counters' marks, `sp_wots`' groups' words and
the chain starts' offsets from them. -/
structure SpTabs where
  lanes : List ℕ
  fwin : Array ℕ
  secRel : Array ℕ
  forsRel : Array (Array ℕ)
  lwin : Array ℕ
  layerRel : Array (Array ℕ)
  ctr : Array ℕ
  groups : Array ℕ
  startRel : Array (Array ℕ)

/-- **The tables**, built from the literals. -/
def spTabs : SpTabs := ⟨gLanes, spFwin.toArray, spSecRel.toArray, tabA spForsRel, spLwin.toArray,
  tabA spLayerRel, spCtrPos.toArray, spGroups.toArray, tabA spStartRel⟩

/-- The 18-byte value of two cells, as the statement's digest (`valueOf`). -/
def digestOf (lo tail : E) : Sphincs.Digest := valueOf lo tail

/-- The 18-byte value of the cells `k` and `k + 1`. -/
def valAt (σ : Val) (k : ℕ) : Sphincs.Digest := digestOf (σ (.n k)) (σ (.n (k + 1)))

/-- The arm a window's word at `b` names, below `n`. -/
def armA (T : SpTabs) (σ : Val) (b n : ℕ) : ℕ := logGTWith T.lanes (σ (.n b)) n

/-- **FORS tree `c`'s opening**, off `verify_sig_lean_sphincs`' valuation. -/
def forsOpeningA (T : SpTabs) (σ : Val) (c : ℕ) : Sphincs.ForsTreeOpening :=
  ⟨valAt σ (T.fwin.getD (3 * c) 0 + T.secRel.getD (armA T σ (T.fwin.getD (3 * c) 0) 16) 0),
    fun z ↦ valAt σ (T.fwin.getD (3 * c + pathWin z.val) 0 + offAtA T.forsRel z.val
      (armA T σ (T.fwin.getD (3 * c + pathWin z.val) 0) 16))⟩

/-- Layer `l`'s counter: its four bytes' marks' exponents, the first the most significant. -/
def counterA (T : SpTabs) (σ : Val) (l : ℕ) : Sphincs.EncodingCounter :=
  BitVec.ofNat 32 (armA T σ (T.ctr.getD (4 * l) 0) 256 * 2 ^ 24 +
    armA T σ (T.ctr.getD (4 * l + 1) 0) 256 * 2 ^ 16 +
    armA T σ (T.ctr.getD (4 * l + 2) 0) 256 * 2 ^ 8 +
    armA T σ (T.ctr.getD (4 * l + 3) 0) 256)

/-- Layer `l`'s sibling at height `z`. -/
def layerSibA (T : SpTabs) (σ : Val) (l z : ℕ) : Sphincs.Digest :=
  valAt σ (T.lwin.getD (3 * l + pathWin z) 0 + offAtA T.layerRel (10 * l + z)
    (armA T σ (T.lwin.getD (3 * l + pathWin z) 0) (winArms (layerHeightN l) (pathWin z))))

/-- Chain `i`'s start, off `sp_wots`' frame `w`. -/
def chainA (T : SpTabs) (w : Val) (i : ℕ) : Sphincs.Digest :=
  valAt w (T.groups.getD (i / 3) 0 + offAtA T.startRel (3 * spTabIdx (i / 3) + i % 3)
    (armA T w (T.groups.getD (i / 3) 0) 64))

/-- **Layer `l`'s signature**: its counter, its chain starts off its `sp_wots` frame `w`, its
path. -/
def layerA (T : SpTabs) (σ w : Val) (l : ℕ) (layer : Sphincs.Layer) :
    Sphincs.LayerSignature layer :=
  ⟨counterA T σ l, fun i ↦ chainA T w i.val, fun j ↦ layerSibA T σ l j.val⟩

/-- Layer `l`'s call of `sp_wots`: its arguments' words and its returns'. -/
def spWotsArgs (σ : Val) (l : ℕ) : List E := (spCallArgs.getD l []).map fun k ↦ σ (.n k)
def spWotsRets (σ : Val) (l : ℕ) : List E := (spCallRets.getD l []).map fun k ↦ σ (.n k)

/-- **The layers as the reader builds them** (`LeanVM.Ram.Lang.depFin3`, a dependent function of
`Fin 3`), encoded as the statement encodes a signature's layers: the array of their values
(`depFinEncoding`). Stated here, at `Fin 3`: `depFin3`'s domain is `Fin 3`, which instance search
does not unify with `Sphincs.Layer = Fin layerCount` (`layerCount` is not reducible), so neither
`depFinEncoding` nor the statement's encoding of a layer's signature is found for it; and
`Ram/Lang/Rewrite.lean`, where `depFin3` is, does not see the statement's schemes. -/
instance layersEncodingFin3 :
    LeanVM.Ram.Lang.MachineEncoding ((i : Fin 3) → Sphincs.LayerSignature i) :=
  @LeanVM.Ram.Lang.depFinEncoding 3 (fun i ↦ Sphincs.LayerSignature i)
    fun i ↦ LeanVM.Ram.Lang.instMachineEncodingLayerSignature i

/-- **The leanSPHINCS signature `verify_sig_lean_sphincs` checks**, off its valuation `σ` and its
three `sp_wots` frames. -/
def sphincsSigOfA (T : SpTabs) (σ w0 w1 w2 : Val) : Sphincs.SignatureFields :=
  ⟨valAt σ spRandPos, fun c ↦ forsOpeningA T σ c.val,
    LeanVM.Ram.Lang.depFin3 (layerA T σ w0 0 0) (layerA T σ w1 1 1) (layerA T σ w2 2 2)⟩

/-- **The signature off the frame map keyed by index**: `sp_wots` is function `fn_idx% sp_wots`. -/
def sphincsSigOfN (σ : Val) (Vn : NFrames) : Sphincs.SignatureFields :=
  sphincsSigOfA spTabs σ (Vn (fn_idx% sp_wots) (spWotsArgs σ 0) (spWotsRets σ 0))
    (Vn (fn_idx% sp_wots) (spWotsArgs σ 1) (spWotsRets σ 1))
    (Vn (fn_idx% sp_wots) (spWotsArgs σ 2) (spWotsRets σ 2))

/-! ## The reader is the witness's -/

theorem forsTreeOpening_ext {a b : Sphincs.ForsTreeOpening} (h1 : a.secret = b.secret)
    (h2 : a.path = b.path) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem layerSignature_ext {l : Sphincs.Layer} {a b : Sphincs.LayerSignature l}
    (h1 : a.counter = b.counter) (h2 : a.chainValues = b.chainValues)
    (h3 : a.authenticationPath = b.authenticationPath) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

theorem signature_ext {a b : Sphincs.SignatureFields} (h1 : a.randomizer = b.randomizer)
    (h2 : a.forsOpening = b.forsOpening) (h3 : a.layers = b.layers) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; rfl

/-- A window's arm off the lanes is `logG` of its owner's word. -/
theorem armA_eq (σ : Val) {b n : ℕ} {x : SphName} (h : ownsAt sphMap b x = true) (hn : n ≤ 256) :
    armA spTabs σ b n = logG (sphMap.rho σ x) n := by
  rw [sph_rho_at σ h, logG_eq_logGT _ hn]
  rfl

/-- Two cells owning a name's two cells are its value. -/
theorem valAt_eq (σ : Val) {b : ℕ} {x : ℕ → SphName} (h0 : ownsAt sphMap (b + 0) (x 0) = true)
    (h1 : ownsAt sphMap (b + 1) (x 1) = true) :
    valAt σ b = valueOf (sphMap.rho σ (x 0)) (sphMap.rho σ (x 1)) := by
  rw [sph_rho_at σ h0, sph_rho_at σ h1, Nat.add_zero]
  rfl

theorem forsOpeningA_eq (σ : Val) {c : ℕ} (hc : c < 28) :
    forsOpeningA spTabs σ c = sphForsOpening (sphMap.rho σ) c := by
  have eF : spTabs.fwin = spFwin.toArray := rfl
  apply forsTreeOpening_ext
  · have ho : ownsAt sphMap (spFwin.getD (3 * c) 0) (.fwin c 0) = true := by
      simpa using spFwin_owns c hc 0 (by omega)
    have hk := logG_lt (sphMap.rho σ (.fwin c 0)) (by omega : 0 < 16)
    unfold forsOpeningA
    dsimp only
    rw [eF, show spTabs.secRel = spSecRel.toArray from rfl, List.getD_toArray, List.getD_toArray,
      armA_eq σ ho (by omega)]
    exact valAt_eq σ (x := fun j ↦ .fsec c (logG (sphMap.rho σ (.fwin c 0)) 16) j)
      (spSec_owns c hc _ hk 0 (by omega)) (spSec_owns c hc _ hk 1 (by omega))
  · funext z
    have hz : z.val < 10 := z.isLt
    have hw : pathWin z.val < 3 := by unfold pathWin; omega
    have hk := logG_lt (sphMap.rho σ (.fwin c (pathWin z.val))) (by omega : 0 < 16)
    unfold forsOpeningA
    dsimp only
    rw [eF, show spTabs.forsRel = tabA spForsRel from rfl, List.getD_toArray, offAtA_tabA,
      armA_eq σ (spFwin_owns c hc _ hw) (by omega)]
    exact valAt_eq σ
      (x := fun j ↦ .fsib c z.val (logG (sphMap.rho σ (.fwin c (pathWin z.val))) 16) j)
      (spFors_owns_at c hc z.val hz _ hk 0 (by omega))
      (spFors_owns_at c hc z.val hz _ hk 1 (by omega))

theorem counterA_eq (σ : Val) {l : ℕ} (hl : l < 3) :
    counterA spTabs σ l = sphCounter (sphMap.rho σ) l := by
  have h : ∀ t < 4, armA spTabs σ (spTabs.ctr.getD (4 * l + t) 0) 256 =
      logG (sphMap.rho σ (.ctr l t)) 256 := fun t ht ↦ by
    rw [show spTabs.ctr = spCtrPos.toArray from rfl, List.getD_toArray]
    exact armA_eq σ (spCtr_owns l hl t ht) le_rfl
  have h0 := h 0 (by omega)
  rw [Nat.add_zero] at h0
  simp only [counterA, sphCounter, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  rfl

/-- A layer's window has at most `16` arms. -/
theorem winArms_le : ∀ l < 3, ∀ z < 10, winArms (layerHeightN l) (pathWin z) ≤ 16 := by decide

theorem layerSibA_eq (σ : Val) {l z : ℕ} (hl : l < 3) (hz : z < layerHeightN l) :
    layerSibA spTabs σ l z = sphLayerSib (sphMap.rho σ) l z := by
  have hz' : z < 10 := by unfold layerHeightN at hz; split at hz <;> omega
  have hw : pathWin z < 3 := by unfold pathWin; omega
  have hn := winArms_le l hl z hz'
  have hk := logG_lt (sphMap.rho σ (.lwin l (pathWin z)))
    (show 0 < winArms (layerHeightN l) (pathWin z) by unfold winArms; positivity)
  unfold layerSibA
  rw [show spTabs.lwin = spLwin.toArray from rfl, show spTabs.layerRel = tabA spLayerRel from rfl,
    List.getD_toArray, offAtA_tabA, armA_eq σ (spLwin_owns l hl _ hw) (by omega)]
  exact valAt_eq σ (x := fun j ↦ .lsib l z (logG (sphMap.rho σ (.lwin l (pathWin z)))
      (winArms (layerHeightN l) (pathWin z))) j)
    (spLayer_owns l hl z hz _ hk 0 (by omega)) (spLayer_owns l hl z hz _ hk 1 (by omega))

/-- `sp_wots`' chain starts off its frame's tables are the starts its names hold. -/
theorem chainA_eq (w : Val) {i : ℕ} (hi : i < 72) : chainA spTabs w i = spChainOf w i := by
  have hp : i / 3 < 24 := by omega
  have ha : armA spTabs w (spTabs.groups.getD (i / 3) 0) 64 = spArm (spMap.rho w) (i / 3) := by
    rw [show spTabs.groups = spGroups.toArray from rfl, List.getD_toArray, spArm,
      sp_rho_at w (spGroups_owns _ hp), logG_eq_logGT _ (by omega)]
    rfl
  have hk : spArm (spMap.rho w) (i / 3) < 64 := logG_lt _ (by omega)
  have e : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  have h0 := spStarts_owns_at (i / 3) hp (i % 3) (by omega) _ hk 0 (by omega)
  have h1 := spStarts_owns_at (i / 3) hp (i % 3) (by omega) _ hk 1 (by omega)
  rw [e, Nat.add_zero] at h0
  rw [e] at h1
  unfold chainA spChainOf valAt
  rw [ha, show spTabs.groups = spGroups.toArray from rfl, List.getD_toArray,
    show spTabs.startRel = tabA spStartRel from rfl, offAtA_tabA, offAt, sp_rho_at w h0,
    sp_rho_at w h1]
  rfl

theorem layerA_eq (σ : Val) (V : FrameMap) (l : Sphincs.Layer) :
    layerA spTabs σ (V fn_idx% «sp_wots» (spWotsArgs σ l.val) (spWotsRets σ l.val)) l.val l =
      sphLayerOf σ V l := by
  have hl : l.val < 3 := l.isLt
  have hf : V fn_idx% «sp_wots» (spWotsArgs σ l.val) (spWotsRets σ l.val) =
      sphWotsFrame σ V l.val := by
    rw [sphWotsFrame, spCalls_eq l.val hl, List.map_map, List.map_map]
    rfl
  apply layerSignature_ext
  · exact counterA_eq σ hl
  · funext i
    show chainA spTabs _ i.val = spChainOf _ i.val
    rw [hf]
    exact chainA_eq _ i.isLt
  · funext j
    have hj := j.isLt
    exact layerSibA_eq σ hl (by unfold Sphincs.layerHeight at hj; unfold layerHeightN; exact hj)

/-- **The readers are equal**: off the frame map read through `canonIndex`, the reader is the
witness `sphincsSigOf` (`B1/Sig/SphincsSig.lean`). -/
theorem sphincsSigOfN_eq (σ : Val) (V : FrameMap) :
    sphincsSigOfN σ (fun k ↦ V (canonIndex k)) = sphincsSigOf σ V := by
  apply signature_ext
  · exact valAt_eq σ (x := fun j ↦ .rand j) (by simpa using spRand_owns.1) spRand_owns.2
  · exact funext fun c ↦ forsOpeningA_eq σ c.isLt
  · funext l
    simp only [sphincsSigOfN, sphincsSigOfA, sphincsSigOf, canon_sp_wots]
    match l with
    | ⟨0, _⟩ => exact layerA_eq σ V 0
    | ⟨1, _⟩ => exact layerA_eq σ V 1
    | ⟨2, _⟩ => exact layerA_eq σ V 2

end
end LeanVM.Guest.Fast
