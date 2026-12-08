module

import LeanVM.ToMathlib.List
import LeanVM.Guest.B1.Sig.XmssLinksR
public import LeanVM.Guest.Fast.XmssTablesCheck
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.Common
public import LeanVM.Guest.B1.Sig.XmssSound

/-!
# leanXMSS's signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2` (`xSeg`,
`B1/Sig/XmssLinks.lean`), so a signature is read off an iteration's valuation `σ`, each value at
the cell the literal tables give (`Fast/XmssTables.lean`), a dispatch's arm the exponent of its word
(`logGTWith`):

* the leaf index from the five windows' arms (`lxWinA`, `lxIndexOf`);
* the randomizer's two cells;
* chain `i`'s start in the arm its group `i / 3`'s digit word names;
* level `z`'s sibling in the arm its window's word names.

`xmssSigOfA T σ` reads it off the tables `T` as arrays (`XmssTabs`), built once by the caller
(`xmssTabs`). **`xmssSigOfN_eq`**: the reader is `xmssSigOf` (`B1/Sig/XmssSound.lean`), the
signature the check's soundness reads: each table's entry owns its name (`Fast/XmssTablesCheck.lean`),
so it holds the name's word.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig HashSig

@[expose] public section

/-- leanXMSS's tables, as arrays: the lanes of `g^k` (`gLanes`), the words, the chain starts' bases
and offsets, the siblings' bases and offsets. -/
structure XmssTabs where
  lanes : List ℕ
  words : Array ℕ
  startBase : Array ℕ
  startRel : Array (Array ℕ)
  sibBase : Array ℕ
  sibRel : Array (Array ℕ)

/-- **leanXMSS's tables**, built from the literals. -/
def xmssTabs : XmssTabs :=
  ⟨gLanes, lxWords.toArray, lxStartBase.toArray, tabA lxStartRel, lxSibBase.toArray, tabA lxSibRel⟩

/-- The 18-byte value of the cells `k` and `k + 1`, as a number. -/
def lxNatAt (σ : Val) (k : ℕ) : ℕ := (valueOf (σ (.n k)) (σ (.n (k + 1)))).toNat

/-- The arm the word at `b` names, below `n`. -/
def lxArmA (T : XmssTabs) (σ : Val) (b n : ℕ) : ℕ := logGTWith T.lanes (σ (.n b)) n

/-- The arm window `w`'s dispatch takes. -/
def lxWinA (T : XmssTabs) (σ : Val) (w : ℕ) : ℕ := lxArmA T σ (T.words.getD w 0) (lxWinArms w)

/-- Chain `i`'s start. -/
def lxStartA (T : XmssTabs) (σ : Val) (i : ℕ) : ℕ :=
  lxNatAt σ (T.startBase.getD (i / 3) 0 + offAtA T.startRel (3 * lxTabIdx (i / 3) + i % 3)
    (lxArmA T σ (T.words.getD (7 + i / 3) 0) 64))

/-- Level `z`'s sibling. -/
def lxSibA (T : XmssTabs) (σ : Val) (z : ℕ) : ℕ :=
  lxNatAt σ (T.sibBase.getD (lxSibWin z) 0 + offAtA T.sibRel (lxSibIdx z) (lxWinA T σ (lxSibWin z)))

/-- **The leanXMSS signature `main_loop2`'s check reads**, off its valuation `σ`. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) : LeanXmss.SignatureFields where
  leafIndex := ⟨lxIndexOf (lxWinA T σ) % LeanXmss.lifetime, Nat.mod_lt _ (by simp [LeanXmss.lifetime])⟩
  randomizer :=
    BitVec.ofNat digestBits (valueOf (σ (.n (T.words.getD 5 0))) (σ (.n (T.words.getD 6 0)))).toNat
  chainValues i := BitVec.ofNat digestBits (lxStartA T σ i)
  authenticationPath z := BitVec.ofNat digestBits (lxSibA T σ z)

/-- **The signature off `main_loop2`'s valuation**, off the literal tables. -/
def xmssSigOfN (σ : Val) : LeanXmss.SignatureFields := xmssSigOfA xmssTabs σ

/-! ## The reader is the witness's -/

/-- A name's word is its owner's. -/
theorem lx_rho_at (σ : Val) {k : ℕ} {x : LxName} (h : lxOwns k x = true) :
    lxMap.rho σ x = σ (.n k) :=
  Map.rho_owner x_distinct σ (lxOwns_spec h)

/-- A word's arm off the lanes is `logG` of its owner's. -/
theorem lxArmA_eq (σ : Val) {b n : ℕ} {x : LxName} (h : lxOwns b x = true) (hn : n ≤ 256) :
    lxArmA xmssTabs σ b n = logG (lxMap.rho σ x) n := by
  rw [lx_rho_at σ h, logG_eq_logGT _ hn]
  rfl

theorem lxWinArms_le : ∀ w < 5, lxWinArms w ≤ 256 := by decide

theorem lxWinA_eq (σ : Val) {w : ℕ} (hw : w < 5) :
    lxWinA xmssTabs σ w = lxWinArm (lxMap.rho σ) w := by
  unfold lxWinA
  rw [show xmssTabs.words = lxWords.toArray from rfl, List.getD_toArray,
    lxArmA_eq σ (lxWin_owns w hw) (lxWinArms_le w hw)]
  rfl

theorem lxNatAt_eq (σ : Val) {b : ℕ} {x : ℕ → LxName} (h0 : lxOwns (b + 0) (x 0) = true)
    (h1 : lxOwns (b + 1) (x 1) = true) :
    lxNatAt σ b = (valueOf (lxMap.rho σ (x 0)) (lxMap.rho σ (x 1))).toNat := by
  rw [lx_rho_at σ h0, lx_rho_at σ h1, Nat.add_zero]
  rfl

theorem lxStartA_eq (σ : Val) {i : ℕ} (hi : i < 72) :
    lxStartA xmssTabs σ i = lxStartV (lxMap.rho σ) i := by
  have hp : i / 3 < 24 := by omega
  have ha : lxArmA xmssTabs σ (xmssTabs.words.getD (7 + i / 3) 0) 64 = lxArmOf (lxMap.rho σ) (i / 3) := by
    rw [show xmssTabs.words = lxWords.toArray from rfl, List.getD_toArray,
      lxArmA_eq σ (lxGrp_owns _ hp) (by omega)]
    rfl
  have hk : lxArmOf (lxMap.rho σ) (i / 3) < 64 := logG_lt _ (by omega)
  have e : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3
  have h0 := lxStarts_owns_at (i / 3) hp (i % 3) (by omega) _ hk 0 (by omega)
  have h1 := lxStarts_owns_at (i / 3) hp (i % 3) (by omega) _ hk 1 (by omega)
  rw [e] at h0 h1
  unfold lxStartA
  rw [ha, show xmssTabs.startBase = lxStartBase.toArray from rfl, List.getD_toArray,
    show xmssTabs.startRel = tabA lxStartRel from rfl, offAtA_tabA, offAt,
    lxNatAt_eq σ (x := fun j ↦ .start i (lxArmOf (lxMap.rho σ) (i / 3)) j) h0 h1]
  rfl

theorem lxSibWin_eq (z : ℕ) : lxSibWin z = lxWinOf z := rfl

theorem lxWinArms_sib : ∀ z < 32, lxWinArms (lxWinOf z) = lxSibArms z := by decide

theorem lxSibA_eq (σ : Val) {z : ℕ} (hz : z < 32) :
    lxSibA xmssTabs σ z = lxSibV (lxMap.rho σ) (lxWinOf z) (lxWinArm (lxMap.rho σ) (lxWinOf z))
      (z - 7 * lxWinOf z) := by
  have hw : lxWinOf z < 5 := by unfold lxWinOf; split <;> omega
  have hk : lxWinArm (lxMap.rho σ) (lxWinOf z) < lxSibArms z := by
    rw [← lxWinArms_sib z hz]
    exact logG_lt _ (by unfold lxWinArms; split <;> positivity)
  have h0 := lxSibs_owns z hz _ hk 0 (by omega)
  have h1 := lxSibs_owns z hz _ hk 1 (by omega)
  unfold lxSibA
  rw [lxSibWin_eq] at h0 h1 ⊢
  rw [lxWinA_eq σ hw, show xmssTabs.sibBase = lxSibBase.toArray from rfl, List.getD_toArray,
    show xmssTabs.sibRel = tabA lxSibRel from rfl, offAtA_tabA, offAt,
    lxNatAt_eq σ (x := fun j ↦ .sib (lxWinOf z) (lxWinArm (lxMap.rho σ) (lxWinOf z))
      (z - 7 * lxWinOf z) j) h0 h1]
  rfl

theorem xmssSignature_ext {a b : LeanXmss.SignatureFields} (h1 : a.leafIndex = b.leafIndex)
    (h2 : a.randomizer = b.randomizer) (h3 : a.chainValues = b.chainValues)
    (h4 : a.authenticationPath = b.authenticationPath) : a = b := by
  cases a; cases b; cases h1; cases h2; cases h3; cases h4; rfl

/-- **The readers are equal**: off the literal tables, the reader is the witness `xmssSigOf`
(`B1/Sig/XmssSound.lean`). -/
theorem xmssSigOfN_eq (σ : Val) : xmssSigOfN σ = xmssSigOf σ := by
  have hw : ∀ w < 5, lxWinA xmssTabs σ w = lxWinArm (lxMap.rho σ) w := fun _ h ↦ lxWinA_eq σ h
  have hr : (valueOf (σ (.n (xmssTabs.words.getD 5 0))) (σ (.n (xmssTabs.words.getD 6 0)))).toNat =
      lxRhoV (lxMap.rho σ) := by
    rw [show xmssTabs.words = lxWords.toArray from rfl, List.getD_toArray, List.getD_toArray,
      ← lx_rho_at σ lxRho_owns.1, ← lx_rho_at σ lxRho_owns.2]
    rfl
  have hs : ∀ i : LeanXmss.ChainIndex, lxStartA xmssTabs σ i = lxStartV (lxMap.rho σ) i :=
    fun i ↦ lxStartA_eq σ i.isLt
  have hp : ∀ z : Fin LeanXmss.logLifetime, lxSibA xmssTabs σ z =
      lxSibV (lxMap.rho σ) (lxWinOf z) (lxWinArm (lxMap.rho σ) (lxWinOf z)) (z - 7 * lxWinOf z) :=
    fun z ↦ lxSibA_eq σ z.isLt
  unfold xmssSigOfN xmssSigOf
  generalize lxMap.rho σ = ρ at hw hr hs hp
  apply xmssSignature_ext
  · show Fin.mk _ _ = Fin.mk _ _
    rw [Fin.mk.injEq, lxIndexOf_eq, lxIndexOf_eq, hw 0 (by omega), hw 1 (by omega),
      hw 2 (by omega), hw 3 (by omega), hw 4 (by omega)]
  · show BitVec.ofNat _ _ = BitVec.ofNat _ _
    rw [hr]
  · funext i
    show BitVec.ofNat _ _ = BitVec.ofNat _ _
    rw [hs i]
  · funext z
    show BitVec.ofNat _ _ = BitVec.ofNat _ _
    rw [hp z]

end
end LeanVM.Guest.Fast
