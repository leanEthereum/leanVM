module

public import Guest.Functions.Sig.XmssSig
public import Guest.Functions.Sig.XmssRef
public import Guest.Fast.Owns

/-!
# leanXMSS's cells, key and signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2`, so what soundness reads
(`Functions/Sig/XmssSig.lean`) is read off an iteration's valuation `σ`, each name of the check's reference
(`XName`) at the value of `main_loop2` that owns it in the link's map, a dispatch's arm the exponent
of its word (`logGTWith`). The owners are a table (`XmssTabs.words`, `xWordName`): the claim's
cells `c 0..7` (entries `0` to `7`), the windows `win 0..3` (`8` to `11`), the groups `grp 0..17`
(`12` to `29`), the grid's edges `edge 0` (`30`), `edge 1` (`111`) and hinted cells `st 1..80`
(`31` to `110`), the grid's terms read through them (`xGrid`, `xNameA`), the randomizer's words
`rand 0..2` (`112` to `114`), the siblings' cells `sib 0..63` (`115` to `178`), and the hinted start's two
cells `cv i v 0`, `cv i v 1` of chain `i` in arm `v` of its group's dispatch, for each arm whose
digit for the chain is not its top (`179 + 512 i + 2 v + u`), then the claim's hinted `c 15`
(`xC15Idx`), which the claim's third cell adds to `c 2`. `xmssSigOfA T σ` is `xSigOf` of the
map's names (`xmssSigOfA_eq`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Functions.Sig
open Common.Parameters

@[expose] public section

/-- leanXMSS's owner table, as an array, and the lanes of `g^k`. -/
structure XmssTabs where
  lanes : List ℕ
  words : Array ℕ

/-- The entry of chain `i`'s start cell `u` in arm `v`. -/
def xCvIdx (i v u : ℕ) : ℕ := 179 + 512 * i + 2 * v + u

/-- The entry of the claim's hinted `c 15`, after the chains'. -/
def xC15Idx : ℕ := xCvIdx 72 0 0

/-- The number of entries. -/
def xWordsSize : ℕ := xCvIdx 72 0 0 + 1

/-- The word at the value `T.words[j]`. -/
def xWordA (T : XmssTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The claim's eight cells, the third `c 2 + c 15`. -/
def xCsA (T : XmssTabs) (σ : Val) : List E :=
  (List.range 8).map fun i => if i = 2 then xWordA T σ 2 + xWordA T σ xC15Idx else xWordA T σ i

/-- Window `w`'s bits. -/
def xWinA (T : XmssTabs) (σ : Val) (w : ℕ) : ℕ := logGTWith T.lanes (xWordA T σ (8 + w)) 256

/-- Group `g`'s byte. -/
def xArmA (T : XmssTabs) (σ : Val) (g : ℕ) : ℕ := logGTWith T.lanes (xWordA T σ (12 + g)) 256

/-- The leaf index the windows spell. -/
def xIdxA (T : XmssTabs) (σ : Val) : ℕ :=
  xWinA T σ 0 + 2 ^ 8 * xWinA T σ 1 + 2 ^ 16 * xWinA T σ 2 + 2 ^ 24 * xWinA T σ 3

/-- Chain `i`'s digit. -/
def xDigitA (T : XmssTabs) (σ : Val) (i : ℕ) : ℕ := byteDigit (xArmA T σ (i / 4)) (i % 4)

/-- The entry of a grid's name: `edge 0` at `30`, `st k` at `30 + k`, `edge 1` at `111`. -/
def xNameIdx : XName → Option ℕ
  | .edge j => if j < 2 then some (30 + 81 * j) else none
  | .st k => if 1 ≤ k ∧ k ≤ 80 then some (30 + k) else none
  | _ => none

/-- The word of a grid's name, off the frame (`0` for another name). -/
def xNameA (T : XmssTabs) (σ : Val) (x : XName) : E :=
  match xNameIdx x with
  | some j => xWordA T σ j
  | none => 0

/-- Chain `i`'s value: its end in the grid at its top digit, else its hinted start in its arm. -/
def xChainValueA (T : XmssTabs) (σ : Val) (i : ℕ) : List UInt8 :=
  if xDigitA T σ i = 3 then gridValue (fun k ↦ (xGrid k).eval (xNameA T σ)) i
  else slotValue (xWordA T σ (xCvIdx i (xArmA T σ (i / 4)) 0))
    (xWordA T σ (xCvIdx i (xArmA T σ (i / 4)) 1))

/-- The randomizer's bytes. -/
def xRandBytesA (T : XmssTabs) (σ : Val) : List UInt8 :=
  (xWordA T σ 112).toBytes ++
    [(logGTWith T.lanes (xWordA T σ 113) 256).toUInt8, (logGTWith T.lanes (xWordA T σ 114) 256).toUInt8]

/-- **The leanXMSS signature `main_loop2`'s check reads**, off its valuation `σ`. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) : LeanXmss.SignatureFields :=
  ⟨⟨xIdxA T σ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩,
    HashSig.ofLittleEndianBytes 18 (xRandBytesA T σ),
    fun i ↦ HashSig.ofLittleEndianBytes 18 (xChainValueA T σ i.val),
    fun z ↦ HashSig.ofLittleEndianBytes 18
      (slotValue (xWordA T σ (115 + 2 * z.val)) (xWordA T σ (115 + (2 * z.val + 1))))⟩

/-! ## The readers are the names' -/

theorem xSigFields_congr {a a' : LeanXmss.LeafIndex} {b b' : HashSig.Randomizer}
    {c c' : LeanXmss.ChainIndex → HashSig.Digest} {e e' : Fin LeanXmss.logLifetime → HashSig.Digest}
    (ha : a = a') (hb : b = b') (hc : c = c') (he : e = e') :
    LeanXmss.SignatureFields.mk a b c e = ⟨a', b', c', e'⟩ := by
  subst ha hb hc he
  rfl

/-- The name of `words`' entry `j`; a chain's start in an arm at the chain's top digit is none. -/
def xWordName (j : ℕ) : Option XName :=
  if j < 8 then some (.c j) else if j < 12 then some (.win (j - 8))
  else if j < 30 then some (.grp (j - 12)) else if j = 30 then some (.edge 0)
  else if j < 111 then some (.st (j - 30)) else if j = 111 then some (.edge 1)
  else if j < 115 then some (.rand (j - 112)) else if j < 179 then some (.sib (j - 115))
  else if j = xC15Idx then some (.c 15)
  else if j < xWordsSize then
    let i := (j - 179) / 512
    let v := (j - 179) % 512 / 2
    if byteDigit v (i % 4) = 3 then none else some (.cv i v ((j - 179) % 2))
  else none

/-- **The tables hold the map's owners** of every name the readers read. -/
structure XmssOwn (m : Map XName) (T : XmssTabs) : Prop where
  lanes : T.lanes = gLanes
  words : ∀ j < xWordsSize, ∀ x, xWordName j = some x → OwnsIn m (T.words.getD j 0) x

theorem xNameIdx_spec {x : XName} {j : ℕ} (h : xNameIdx x = some j) :
    j < xWordsSize ∧ xWordName j = some x := by
  cases x <;> simp only [xNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h
  case edge e =>
    obtain ⟨he, rfl⟩ := h
    obtain _ | _ | e := e
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
    · omega
  case st k =>
    obtain ⟨⟨h1, h80⟩, rfl⟩ := h
    exact ⟨by unfold xWordsSize xCvIdx; omega, by
      simp [xWordName, show ¬ 30 + k < 8 by omega, show ¬ 30 + k < 12 by omega,
        show ¬ 30 + k < 30 by omega, show k ≠ 0 by omega, show 30 + k < 111 by omega]⟩

/-- The grid's cells a chain reads hold only names the table holds. -/
theorem xGrid_names : ∀ k < 82, ∀ x ∈ tmNames (xGrid k), (xNameIdx x).isSome := by decide

section Eq

variable {m : Map XName} (hd : distinct m.ent 0 = true) {T : XmssTabs} (hT : XmssOwn m T)
  (σ : Val)

include hd hT

theorem xWordA_eq {j : ℕ} (hj : j < xWordsSize) {x : XName} (hx : xWordName j = some x) :
    xWordA T σ j = m.rho σ x :=
  (owns_rho hd σ (hT.words j hj x hx)).symm

/-- A word's arm off the lanes is `logG` of its name. -/
theorem xLogA_eq {j : ℕ} (hj : j < xWordsSize) {x : XName} (hx : xWordName j = some x) :
    logGTWith T.lanes (xWordA T σ j) 256 = logG (m.rho σ x) 256 := by
  rw [hT.lanes, xWordA, logGTWith_owns hd σ (hT.words j hj x hx)]

/-- **The cells reader is the names'.** -/
theorem xCsA_eq : xCsA T σ = xCs (m.rho σ) := by
  have hw : ∀ j < 8, xWordA T σ j = m.rho σ (.c j) := fun j hj =>
    xWordA_eq hd hT σ (by unfold xWordsSize xCvIdx; omega) (by simp [xWordName, hj])
  have h15 : xWordA T σ xC15Idx = m.rho σ (.c 15) :=
    xWordA_eq hd hT σ (by unfold xWordsSize xC15Idx; omega) (by decide)
  simp only [xCsA, xCs, xClaimCells, xC2, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, Tm.eval, hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
    hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega), h15,
    Nat.reduceEqDiff, ↓reduceIte]

theorem xWinA_eq {w : ℕ} (hw : w < 4) : xWinA T σ w = xWin (m.rho σ) w :=
  xLogA_eq hd hT σ (by unfold xWordsSize xCvIdx; omega)
    (by simp [xWordName, show ¬ 8 + w < 8 by omega, show 8 + w < 12 by omega])

theorem xArmA_eq {g : ℕ} (hg : g < 18) : xArmA T σ g = xArm (m.rho σ) g :=
  xLogA_eq hd hT σ (by unfold xWordsSize xCvIdx; omega)
    (by simp [xWordName, show ¬ 12 + g < 8 by omega, show ¬ 12 + g < 12 by omega,
      show 12 + g < 30 by omega])

theorem xIdxA_eq : xIdxA T σ = xIdx (m.rho σ) := by
  unfold xIdxA xIdx
  rw [xWinA_eq hd hT σ (by omega), xWinA_eq hd hT σ (by omega), xWinA_eq hd hT σ (by omega),
    xWinA_eq hd hT σ (by omega)]

theorem xDigitA_eq {i : ℕ} (hi : i < 72) : xDigitA T σ i = xDigit (m.rho σ) i := by
  unfold xDigitA xDigit
  rw [xArmA_eq hd hT σ (by omega)]

theorem xNameA_eq {x : XName} (hx : (xNameIdx x).isSome) : xNameA T σ x = m.rho σ x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hn⟩ := xNameIdx_spec hj
  rw [xNameA, hj]
  exact xWordA_eq hd hT σ hl hn

theorem xGridA_eq {k : ℕ} (hk : k < 82) : (xGrid k).eval (xNameA T σ) = (xGrid k).eval (m.rho σ) :=
  tmEval_congr _ fun x hx ↦ xNameA_eq hd hT σ (xGrid_names k hk x hx)

theorem xSibA_eq {k : ℕ} (hk : k < 64) : xWordA T σ (115 + k) = m.rho σ (.sib k) :=
  xWordA_eq hd hT σ (by unfold xWordsSize xCvIdx; omega)
    (by simp [xWordName, show ¬ 115 + k < 8 by omega, show ¬ 115 + k < 12 by omega,
      show ¬ 115 + k < 30 by omega, show 115 + k ≠ 30 by omega, show ¬ 115 + k < 111 by omega,
      show 115 + k ≠ 111 by omega, show ¬ 115 + k < 115 by omega, show 115 + k < 179 by omega])

theorem xCvA_eq {i v u : ℕ} (hi : i < 72) (hv : v < 256) (hu : u < 2) (h3 : byteDigit v (i % 4) ≠ 3) :
    xWordA T σ (xCvIdx i v u) = m.rho σ (.cv i v u) := by
  have h1 : (xCvIdx i v u - 179) / 512 = i := by unfold xCvIdx; omega
  have h2 : (xCvIdx i v u - 179) % 512 / 2 = v := by unfold xCvIdx; omega
  have h4 : (xCvIdx i v u - 179) % 2 = u := by unfold xCvIdx; omega
  refine xWordA_eq hd hT σ (by unfold xWordsSize xCvIdx; omega) ?_
  have hlt : xCvIdx i v u < xWordsSize := by unfold xWordsSize xCvIdx; omega
  have hge : 179 ≤ xCvIdx i v u := by unfold xCvIdx; omega
  simp only [xWordName, show ¬ xCvIdx i v u < 8 by omega, show ¬ xCvIdx i v u < 12 by omega,
    show ¬ xCvIdx i v u < 30 by omega, show xCvIdx i v u ≠ 30 by omega,
    show ¬ xCvIdx i v u < 111 by omega, show xCvIdx i v u ≠ 111 by omega,
    show ¬ xCvIdx i v u < 115 by omega, show ¬ xCvIdx i v u < 179 by omega,
    show xCvIdx i v u ≠ xC15Idx by unfold xC15Idx xCvIdx; omega, hlt, ite_false, ite_true,
    h1, h2, h4, h3]

theorem xChainValueA_eq {i : ℕ} (hi : i < 72) : xChainValueA T σ i = xChainValue (m.rho σ) i := by
  unfold xChainValueA xChainValue
  rw [xDigitA_eq hd hT σ hi, xArmA_eq hd hT σ (by omega)]
  split
  · unfold gridValue
    dsimp only
    have hc : (8 + 18 * i) / 16 + 1 < 82 := by omega
    rw [xGridA_eq hd hT σ (by omega), xGridA_eq hd hT σ hc]
  · rename_i h3
    have hv : xArm (m.rho σ) (i / 4) < 256 := Functions.Sig.logG_lt _ (by decide)
    rw [xCvA_eq hd hT σ hi hv (by decide) h3, xCvA_eq hd hT σ hi hv (by decide) h3]

theorem xRandBytesA_eq : xRandBytesA T σ = xRandBytes (m.rho σ) := by
  have hr : ∀ j < 3, xWordName (112 + j) = some (.rand j) := fun j hj ↦ by
    simp [xWordName, show ¬ 112 + j < 8 by omega, show ¬ 112 + j < 12 by omega,
      show ¬ 112 + j < 30 by omega, show 112 + j ≠ 30 by omega, show ¬ 112 + j < 111 by omega,
      show 112 + j ≠ 111 by omega, show 112 + j < 115 by omega]
  unfold xRandBytesA xRandBytes
  rw [xWordA_eq hd hT σ (j := 112 + 0) (by unfold xWordsSize xCvIdx; omega) (hr 0 (by omega)),
    xLogA_eq hd hT σ (j := 112 + 1) (by unfold xWordsSize xCvIdx; omega) (hr 1 (by omega)),
    xLogA_eq hd hT σ (j := 112 + 2) (by unfold xWordsSize xCvIdx; omega) (hr 2 (by omega))]

/-- **The signature reader is `xSigOf` of the map's names.** -/
theorem xmssSigOfA_eq : xmssSigOfA T σ = xSigOf (m.rho σ) := by
  unfold xmssSigOfA xSigOf
  refine xSigFields_congr (Fin.ext (congrArg (· % LeanXmss.lifetime) (xIdxA_eq hd hT σ)))
    (by rw [xRandBytesA_eq hd hT σ]) (funext fun i ↦ ?_) (funext fun z ↦ ?_)
  · rw [xChainValueA_eq hd hT σ i.isLt]
  · have hz : z.val < 32 := z.isLt
    rw [xSibA_eq hd hT σ (by omega), xSibA_eq hd hT σ (by omega)]

end Eq

/-! ## The table, checked -/

/-- **`XmssOwn`'s table, decided**: its size, and one pass over it. -/
def xmssOwnB (m : Map XName) (T : XmssTabs) : Bool :=
  decide (xWordsSize ≤ T.words.size) && ownsFrom m xWordName 0 T.words.toList

/-- **The table holds the map's owners**, from the decided check. -/
theorem xmssOwn_of {m : Map XName} {T : XmssTabs} (hl : T.lanes = gLanes) (h : xmssOwnB m T = true) :
    XmssOwn m T := by
  simp only [xmssOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨hl, fun j hj x hx => ownsFrom_array h.2 (by omega) hx⟩

end
end LeanVM.Guest.Fast
