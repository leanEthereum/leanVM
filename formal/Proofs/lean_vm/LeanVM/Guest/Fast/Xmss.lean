module

public import LeanVM.Guest.B1.Sig.XmssSound
public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.Owners
public import LeanVM.Guest.Fast.Owns

/-!
# leanXMSS's claim, leaf index and signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop3`, so what soundness reads
(`B1/Sig/XmssSound.lean`: `xClaimOf`, `xSigOf` of the names' words, the signature's leaf index among them) is read off an
iteration's valuation `σ`, each name of the check's reference (`XName`) at the value of `main_loop3`
that owns it in the link's map (`xMap`). The owners are a table (`XmssTabs.words`), entry `j`
holding the owner of the name `xWordName j`: the hint `h 0..12` (entries `0` to `12`), the
randomizer's `rnd 0`, `rnd 1` (`13`, `14`), `his 0` (`15`), the digest `dig` (`16`), the one-time key's
stream `st 0..91` (`17` to `108`), the chains' hinted starts `start 0..79` (`109` to `188`) and the
siblings `sib 0..31` (`189` to `220`). `xNameA T σ` is the names' valuation, off the
table (`0` for a name it does not hold), and the readers are `xClaimOf` and `xSigOf` of
it: they read only the names the table holds (`xClaimOf_congr`, `xSigOf_congr`), so they are those
of the map's names (`xmssClaimA_eq`, `xmssSigOfA_eq`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Guest.B1.Sig LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Node LeanXmss HashSig

@[expose] public section

/-- leanXMSS's owner table, as an array. -/
structure XmssTabs where
  words : Array ℕ

/-- The number of entries. -/
def xWordsSize : ℕ := 221

/-- The word at the value `T.words[j]`. -/
def xWordA (T : XmssTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The entry of a name: `h i` at `i`, `rnd j` at `13 + j`, `his 0` at `15`, `dig` at `16`, `st k` at
`17 + k`, `start i` at `109 + i`, `sib z` at `189 + z`. -/
def xNameIdx : XName → Option ℕ
  | .h i => if i < 13 then some i else none
  | .rnd j => if j < 2 then some (13 + j) else none
  | .his w => if w = 0 then some 15 else none
  | .dig => some 16
  | .st k => if k < 92 then some (17 + k) else none
  | .start i => if i < 80 then some (109 + i) else none
  | .sib z => if z < 32 then some (189 + z) else none
  | _ => none

/-- The name of `words`' entry `j`. -/
def xWordName (j : ℕ) : Option XName :=
  if j < 13 then some (.h j) else if j < 15 then some (.rnd (j - 13))
  else if j = 15 then some (.his 0) else if j = 16 then some .dig
  else if j < 109 then some (.st (j - 17)) else if j < 189 then some (.start (j - 109))
  else if j < xWordsSize then some (.sib (j - 189)) else none

/-- **The names' valuation**, off the table: the word of a name it holds, `0` for another. -/
def xNameA (T : XmssTabs) (σ : Val) (x : XName) : E :=
  match xNameIdx x with
  | some j => xWordA T σ j
  | none => 0

/-- **The claim `main_loop3`'s check reads**, off its valuation `σ`. -/
def xmssClaimA (T : XmssTabs) (σ : Val) : LeanXmssClaim := xClaimOf (xNameA T σ)

/-- **The signature `main_loop3`'s check reads**, off its valuation `σ`. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) : Signature := xSigOf (xNameA T σ)

/-! ## The readers read only the table's names -/

theorem xNameIdx_spec {x : XName} {j : ℕ} (h : xNameIdx x = some j) :
    j < xWordsSize ∧ xWordName j = some x := by
  cases x <;> simp only [xNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h <;> unfold xWordName xWordsSize <;>
    (refine ⟨by omega, ?_⟩; split_ifs <;> first | omega | (simp; done) | (simp; omega))

/-- A name's agreement. -/
abbrev XAgree (ρ ρ' : XName → E) : Prop := ∀ x, (xNameIdx x).isSome → ρ x = ρ' x

namespace XAgree

variable {ρ ρ' : XName → E}

theorem h' (h : XAgree ρ ρ') {i : ℕ} (hi : i < 13) : ρ (.h i) = ρ' (.h i) :=
  h _ (by simp [xNameIdx, hi])
theorem rnd (h : XAgree ρ ρ') {j : ℕ} (hj : j < 2) : ρ (.rnd j) = ρ' (.rnd j) :=
  h _ (by simp [xNameIdx, hj])
theorem his (h : XAgree ρ ρ') : ρ (.his 0) = ρ' (.his 0) := h _ (by simp [xNameIdx])
theorem dig (h : XAgree ρ ρ') : ρ .dig = ρ' .dig := h _ (by simp [xNameIdx])
theorem st (h : XAgree ρ ρ') {k : ℕ} (hk : k < 92) : ρ (.st k) = ρ' (.st k) :=
  h _ (by simp [xNameIdx, hk])
theorem start (h : XAgree ρ ρ') {i : ℕ} (hi : i < 80) : ρ (.start i) = ρ' (.start i) :=
  h _ (by simp [xNameIdx, hi])
theorem sib (h : XAgree ρ ρ') {z : ℕ} (hz : z < 32) : ρ (.sib z) = ρ' (.sib z) :=
  h _ (by simp [xNameIdx, hz])

theorem digest (h : XAgree ρ ρ') : xgDigest ρ = xgDigest ρ' := congrArg wordValue h.dig

theorem chainEnd (h : XAgree ρ ρ') {i : ℕ} (hi : i < 80) : xChainEnd ρ i = xChainEnd ρ' i := by
  have hat : streamAt i + 1 < 92 ∨ streamCut i = 0 ∧ streamAt i < 92 := by
    unfold streamAt streamCut
    split_ifs <;> omega
  unfold xChainEnd streamValue streamCells
  dsimp only
  split
  · rw [h.st (k := streamAt i) (by omega)]
  · rw [h.st (k := streamAt i) (by omega), h.st (k := streamAt i + 1) (by omega)]

theorem chainVal (h : XAgree ρ ρ') {i d : ℕ} (hi : i < 80) : xChainVal ρ i d = xChainVal ρ' i d := by
  unfold xChainVal
  rw [h.start hi, h.chainEnd hi]

theorem sibl (h : XAgree ρ ρ') {z : ℕ} (hz : z < 32) : xSibl ρ z = xSibl ρ' z :=
  congrArg wordValue (h.sib hz)

end XAgree

theorem sigBytes_congr {e : ℕ} {R : List UInt8} {cv cv' sb sb' : ℕ → List UInt8}
    (hc : ∀ i < 80, cv i = cv' i) (hs : ∀ z < 32, sb z = sb' z) :
    sigBytes e R cv sb = sigBytes e R cv' sb' := by
  unfold sigBytes sigTail
  rw [List.flatMap_congr fun i hi ↦ hc i (List.mem_range.mp hi),
    List.flatMap_congr fun i hi ↦ hs i (List.mem_range.mp hi)]

/-- **`xIndexOf` reads only the table's names.** -/
theorem xIndexOf_congr {ρ ρ' : XName → E} (h : XAgree ρ ρ') : xIndexOf ρ = xIndexOf ρ' := by
  simp only [xIndexOf, h.his]

/-- **`xSigOf` reads only the table's names.** -/
theorem xSigOf_congr {ρ ρ' : XName → E} (h : XAgree ρ ρ') : xSigOf ρ = xSigOf ρ' := by
  have hn : xRn ρ = xRn ρ' := by simp only [xRn, h.rnd (by omega : 1 < 2)]
  have hb := sigBytes_congr (e := (xIndexOf ρ').val)
    (R := cellBytes (ρ' (.rnd 0)) ++ leBytes (xRn ρ') 4)
    (cv := fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i))
    (cv' := fun i ↦ xChainVal ρ' i (xDigit (xgDigest ρ') i))
    (fun i hi ↦ by rw [h.digest]; exact h.chainVal hi) (fun z hz ↦ h.sibl hz)
  simp only [xSigOf, sigOfHint, hn, h.rnd (by omega : 0 < 2), xIndexOf_congr h, hb]

/-- **`xClaimOf` reads only the table's names.** -/
theorem xClaimOf_congr {ρ ρ' : XName → E} (h : XAgree ρ ρ') : xClaimOf ρ = xClaimOf ρ' := by
  have hh : ∀ i < 13, kToNat ((ρ (.h i)).limb 0) = kToNat ((ρ' (.h i)).limb 0) := fun i hi ↦ by
    rw [h.h' hi]
  have hp : (xHintOf ρ).pBytes = (xHintOf ρ').pBytes := by
    simp only [Hint.pBytes, xHintOf, hh 0 (by omega), hh 1 (by omega), hh 2 (by omega),
      hh 3 (by omega), hh 4 (by omega)]
  have hr : (xHintOf ρ).rootBytes = (xHintOf ρ').rootBytes := by
    simp only [Hint.rootBytes, xHintOf, hh 5 (by omega), hh 6 (by omega), hh 7 (by omega)]
  have hm : (xHintOf ρ).msgBytes = (xHintOf ρ').msgBytes := by
    simp only [Hint.msgBytes, xHintOf, hh 8 (by omega), hh 9 (by omega), hh 10 (by omega),
      hh 11 (by omega), hh 12 (by omega)]
  simp only [xClaimOf, pkOfHint, msgOfHint, hp, hr, hm]

/-- **The table holds the map's owners** of every name the readers read. -/
structure XmssOwn (m : Map XName) (T : XmssTabs) : Prop where
  words : ∀ j < xWordsSize, ∀ x, xWordName j = some x → OwnsIn m (T.words.getD j 0) x

section Eq

variable {m : Map XName} (hd : distinct m.ent 0 = true) {T : XmssTabs} (hT : XmssOwn m T) (σ : Val)

include hd hT

/-- **The names' valuation is the map's** on the names the table holds. -/
theorem xNameA_agree : XAgree (xNameA T σ) (m.rho σ) := fun x hx ↦ by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨hl, hn⟩ := xNameIdx_spec hj
  rw [xNameA, hj]
  exact (owns_rho hd σ (hT.words j hl x hn)).symm

/-- **The claim reader is `xClaimOf` of the map's names.** -/
theorem xmssClaimA_eq : xmssClaimA T σ = xClaimOf (m.rho σ) :=
  xClaimOf_congr (xNameA_agree hd hT σ)

/-- **The signature reader is `xSigOf` of the map's names.** -/
theorem xmssSigOfA_eq : xmssSigOfA T σ = xSigOf (m.rho σ) :=
  xSigOf_congr (xNameA_agree hd hT σ)

end Eq

/-! ## The table, checked -/

/-- **`XmssOwn`'s table, decided**: its size, and one pass over it. -/
def xmssOwnB (m : Map XName) (T : XmssTabs) : Bool :=
  decide (xWordsSize ≤ T.words.size) && ownsFrom m xWordName 0 T.words.toList

/-- **The table holds the map's owners**, from the decided check. -/
theorem xmssOwn_of {m : Map XName} {T : XmssTabs} (h : xmssOwnB m T = true) : XmssOwn m T := by
  simp only [xmssOwnB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun j hj x hx => ownsFrom_array h.2 (by omega) hx⟩

end
end LeanVM.Guest.Fast
