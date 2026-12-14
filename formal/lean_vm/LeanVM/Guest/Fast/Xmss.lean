module

public import LeanVM.Guest.B1.Sig.XmssSound
public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.Owners
public import LeanVM.Guest.Fast.Owns

/-!
# leanXMSS's claim, leaf index and signature reader, computable

The leanXMSS check is inline in `main`'s raw-signature loop `main_loop2`, so what soundness reads
(`B1/Sig/XmssSound.lean`: `xClaimOf`, `xIndexOf`, `xSigOf` of the names' words) is read off an
iteration's valuation `σ`, each name of the check's reference (`XName`) at the value of `main_loop2`
that owns it in the link's map (`xMap`). The owners are a table (`XmssTabs.words`), entry `j`
holding the owner of the name `xWordName j`: the hint `h 0..12` (entries `0` to `12`), the
randomizer's `rnd 0`, `rnd 1` (`13`, `14`), `his 0` (`15`), the digest `dig 0`, `dig 1` (`16`,
`17`), the grid's edges `edge 0`, `edge 1` (`18`, `19`) and hinted cells `st 1..97` (`20` to `116`),
the chains' hinted starts `start 0..159` (`117` to `276`, chain `i`'s at `2 i` and `2 i + 1`) and
the siblings' cells `sib 0..63` (`277` to `340`). `xNameA T σ` is the names' valuation, off the
table (`0` for a name it does not hold), and the readers are `xClaimOf`, `xIndexOf` and `xSigOf` of
it: they read only the names the table holds (`xClaimOf_congr`, `xIndexOf_congr`,
`xSigOf_congr`), so they are those of the map's names (`xmssClaimA_eq`, `xmssIndexA_eq`,
`xmssSigOfA_eq`).
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Sig LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Node LeanXmss HashSig

@[expose] public section

/-- leanXMSS's owner table, as an array. -/
structure XmssTabs where
  words : Array ℕ

/-- The number of entries. -/
def xWordsSize : ℕ := 341

/-- The word at the value `T.words[j]`. -/
def xWordA (T : XmssTabs) (σ : Val) (j : ℕ) : E := σ (.n (T.words.getD j 0))

/-- The entry of a name: `h i` at `i`, `rnd j` at `13 + j`, `his 0` at `15`, `dig j` at `16 + j`,
`edge j` at `18 + j`, `st k` at `19 + k`, `start k` at `117 + k`, `sib k` at `277 + k`. -/
def xNameIdx : XName → Option ℕ
  | .h i => if i < 13 then some i else none
  | .rnd j => if j < 2 then some (13 + j) else none
  | .his w => if w = 0 then some 15 else none
  | .dig j => if j < 2 then some (16 + j) else none
  | .edge j => if j < 2 then some (18 + j) else none
  | .st k => if 1 ≤ k ∧ k < 98 then some (19 + k) else none
  | .start k => if k < 160 then some (117 + k) else none
  | .sib k => if k < 64 then some (277 + k) else none
  | _ => none

/-- The name of `words`' entry `j`. -/
def xWordName (j : ℕ) : Option XName :=
  if j < 13 then some (.h j) else if j < 15 then some (.rnd (j - 13))
  else if j = 15 then some (.his 0) else if j < 18 then some (.dig (j - 16))
  else if j < 20 then some (.edge (j - 18)) else if j < 117 then some (.st (j - 19))
  else if j < 277 then some (.start (j - 117)) else if j < xWordsSize then some (.sib (j - 277))
  else none

/-- **The names' valuation**, off the table: the word of a name it holds, `0` for another. -/
def xNameA (T : XmssTabs) (σ : Val) (x : XName) : E :=
  match xNameIdx x with
  | some j => xWordA T σ j
  | none => 0

/-- **The claim `main_loop2`'s check reads**, off its valuation `σ`. -/
def xmssClaimA (T : XmssTabs) (σ : Val) : LeanXmssClaim := xClaimOf (xNameA T σ)

/-- **The leaf index `main_loop2`'s check reads**, off its valuation `σ`. -/
def xmssIndexA (T : XmssTabs) (σ : Val) : LeafIndex := xIndexOf (xNameA T σ)

/-- **The signature `main_loop2`'s check reads**, off its valuation `σ`. -/
def xmssSigOfA (T : XmssTabs) (σ : Val) : Signature := xSigOf (xNameA T σ)

/-! ## The readers read only the table's names -/

theorem xNameIdx_spec {x : XName} {j : ℕ} (h : xNameIdx x = some j) :
    j < xWordsSize ∧ xWordName j = some x := by
  cases x <;> simp only [xNameIdx, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at h <;> obtain ⟨hx, rfl⟩ := h <;> (try subst hx) <;> unfold xWordName xWordsSize <;>
    (refine ⟨by omega, ?_⟩; split_ifs <;> first | omega | simp)

/-- A name's agreement. -/
abbrev XAgree (ρ ρ' : XName → E) : Prop := ∀ x, (xNameIdx x).isSome → ρ x = ρ' x

namespace XAgree

variable {ρ ρ' : XName → E}

theorem h' (h : XAgree ρ ρ') {i : ℕ} (hi : i < 13) : ρ (.h i) = ρ' (.h i) :=
  h _ (by simp [xNameIdx, hi])
theorem rnd (h : XAgree ρ ρ') {j : ℕ} (hj : j < 2) : ρ (.rnd j) = ρ' (.rnd j) :=
  h _ (by simp [xNameIdx, hj])
theorem his (h : XAgree ρ ρ') : ρ (.his 0) = ρ' (.his 0) := h _ (by simp [xNameIdx])
theorem dig (h : XAgree ρ ρ') {j : ℕ} (hj : j < 2) : ρ (.dig j) = ρ' (.dig j) :=
  h _ (by simp [xNameIdx, hj])
theorem start (h : XAgree ρ ρ') {k : ℕ} (hk : k < 160) : ρ (.start k) = ρ' (.start k) :=
  h _ (by simp [xNameIdx, hk])
theorem sib (h : XAgree ρ ρ') {k : ℕ} (hk : k < 64) : ρ (.sib k) = ρ' (.sib k) :=
  h _ (by simp [xNameIdx, hk])

set_option maxRecDepth 4096 in
/-- The grid's cells a chain reads hold only names the table holds. -/
theorem xGrid_names : ∀ k < 98, ∀ x ∈ tmNames (xGrid k), (xNameIdx x).isSome := by decide

theorem grid (h : XAgree ρ ρ') {k : ℕ} (hk : k < 98) : (xGrid k).eval ρ = (xGrid k).eval ρ' :=
  tmEval_congr _ fun x hx ↦ h x (xGrid_names k hk x hx)

set_option maxRecDepth 4096 in
/-- The grid cells a chain's value is placed over lie below `98`. -/
theorem gridIndex_lt :
    ∀ i < 80, ∀ k < placedCells (gridPlace i), (42 + 20 * i) / 16 - gridStart + k < 98 := by
  decide

theorem gridValue (h : XAgree ρ ρ') {i : ℕ} (hi : i < 80) :
    LeanVM.Guest.B1.Sig.gridValue (fun k ↦ (xGrid k).eval ρ) i =
      LeanVM.Guest.B1.Sig.gridValue (fun k ↦ (xGrid k).eval ρ') i := by
  unfold LeanVM.Guest.B1.Sig.gridValue
  congr 1
  refine List.map_congr_left fun k hk ↦ ?_
  exact h.grid (gridIndex_lt i hi k (List.mem_range.mp hk))

theorem digest (h : XAgree ρ ρ') : xgDigest ρ = xgDigest ρ' := by
  simp only [xgDigest, h.dig (by omega : 0 < 2), h.dig (by omega : 1 < 2)]

theorem chainVal (h : XAgree ρ ρ') {i d : ℕ} (hi : i < 80) : xChainVal ρ i d = xChainVal ρ' i d := by
  unfold xChainVal
  rw [h.start (by omega), h.start (by omega), h.gridValue hi]

theorem sibl (h : XAgree ρ ρ') {z : ℕ} (hz : z < 32) : xSibl ρ z = xSibl ρ' z := by
  unfold xSibl
  rw [h.sib (by omega), h.sib (by omega)]

end XAgree

theorem sigBytes_congr {R : List UInt8} {cv cv' sb sb' : ℕ → List UInt8}
    (hc : ∀ i < 80, cv i = cv' i) (hs : ∀ z < 32, sb z = sb' z) :
    sigBytes R cv sb = sigBytes R cv' sb' := by
  unfold sigBytes
  rw [List.flatMap_congr fun i hi ↦ hc i (List.mem_range.mp hi),
    List.flatMap_congr fun i hi ↦ hs i (List.mem_range.mp hi)]

/-- **`xSigOf` reads only the table's names.** -/
theorem xSigOf_congr {ρ ρ' : XName → E} (h : XAgree ρ ρ') : xSigOf ρ = xSigOf ρ' := by
  have hn : xRn ρ = xRn ρ' := by simp only [xRn, h.rnd (by omega : 1 < 2)]
  have hb := sigBytes_congr (R := cellBytes (ρ' (.rnd 0)) ++ leBytes (xRn ρ') 4)
    (cv := fun i ↦ xChainVal ρ i (xDigit (xgDigest ρ) i))
    (cv' := fun i ↦ xChainVal ρ' i (xDigit (xgDigest ρ') i))
    (fun i hi ↦ by rw [h.digest]; exact h.chainVal hi) (fun z hz ↦ h.sibl hz)
  simp only [xSigOf, sigOfHint, hn, h.rnd (by omega : 0 < 2), hb]

/-- **`xIndexOf` reads only the table's names.** -/
theorem xIndexOf_congr {ρ ρ' : XName → E} (h : XAgree ρ ρ') : xIndexOf ρ = xIndexOf ρ' := by
  simp only [xIndexOf, h.his]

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

/-- **The leaf index reader is `xIndexOf` of the map's names.** -/
theorem xmssIndexA_eq : xmssIndexA T σ = xIndexOf (m.rho σ) :=
  xIndexOf_congr (xNameA_agree hd hT σ)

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
