/-
  LeanVM.Guest.B1.LeanPcs.BytePlaced

  `lean_pcs_lane`, `lean_pcs_reverse` and `lean_pcs_element`, placed: on the window table, within their frames, by
  trees that pop nothing and are exact.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Obs
public import LeanVM.Guest.B1.LeanPcs.ByteFns
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.B1.Common.Layout
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Core.Vc
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Exact.Ok
import LeanVM.Guest.LitRef
import Mathlib.Tactic.NormNum

/-!
# The claim's byte functions, placed

`lean_pcs_lane`, `lean_pcs_reverse` and `lean_pcs_element` (`LeanVM/Guest/Program/`) hint a word's bytes in the
exponent (`hint_windows_exponent`), range check each below `256` and read its word in the window
table. Their bodies are atoms and a `ret`. Each is complete placed within its frame, on a memory
defined below `2^16` that holds the exponent table, by a tree that pops nothing and is exact at
its node: its window hints hold the bytes of the word, which is what the honest prover writes.

The honest valuation comes from the forward condition of the function with its hints' cells and
its loads' pointers as parameters (`Obs.lean`): the hinted cells are `g^b` for the word's bytes
`b`, and the pointers `tabs·g^b`.

* `byteWin_low`: a hinted byte's range check and table read, on a memory defined below `2^16`;
* **`lean_pcs_lane_complete`**: `lean_pcs_lane(tabs, r)` returns `lanePieces r`, `r < 2^64`;
* **`lean_pcs_reverse_complete`**: `lean_pcs_reverse(tabs, k)` returns `reverseK k`;
* **`lean_pcs_element_complete`**: `lean_pcs_element(tabs, x)` returns `elementPieces x`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Prover.Exec (wordNat)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## The window table and a hinted byte -/

/-- **The window table of a memory that holds the exponent table**, at
`g_squares · g^WIN_TAB_AT`. -/
theorem winTabs_of_memL {rd : Reader} {sqE : ℕ} {Lin : Main.Layout}
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hm : MemL rd Lin) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hall : ∀ o < lit% expTabN, LoadHolds rd (ptr sqE) o (expTabWord o) := fun o ho ↦ by
    have h := hm _ hsq o (by rw [length_expTabAllWords]; exact ho)
    rw [← List.getD_eq_getElem _ (0 : E), expTabAllWords_getD, ite_pos' ho] at h
    exact h
  intro n hn
  rw [loadHolds_mul_gen_pow]
  exact ((expTabAll_iff rd _).mpr hall).2.1 n hn

/-- **A word of the window table is among the words of a layout that holds the exponent
table.** -/
theorem tab_region {sqE : ℕ} {Lin : Main.Layout} (hsq : (sqE, expTabAllWords) ∈ Lin) {b : ℕ}
    (hb : b < 256) :
    (ptr sqE * gen ^ winTabAt * gen ^ b).limb 0 * addressOfIndex 0 =
        addressOfIndex (sqE + (winTabAt + b) + 0) ∧ RegionL Lin (sqE + (winTabAt + b) + 0) := by
  have hlen := length_expTabAllWords
  have h : winTabAt + 256 ≤ lit% expTabN := by decide
  refine ⟨?_, regionL_of_mem hsq (by omega) (by omega)⟩
  rw [mul_assoc, ← pow_add]
  exact VerifySub.ptr_mul_gen_limb sqE (winTabAt + b) 0

/-- **A hinted byte on a memory defined below `2^16`** (`byte_value`): the range check of `g^b`
below `256` and its word in the window table, `b < 256`. -/
theorem byteWin_low {rd : Reader} (hl : LowDef 16 rd) {tabs : E} (ht : WinTabs rd tabs) {b : ℕ}
    (hb : b < 256) {Q : E → Prop} (hq : Q (word b 0)) :
    ∃ y t1, LoadHolds rd (gen ^ b) 0 t1 ∧ word 9223372036854810629 0 = gen ^ b * y ∧
      ∃ t2, LoadHolds rd y 0 t2 ∧ ∃ d, LoadHolds rd (tabs * gen ^ b) 0 d ∧ Q d := by
  obtain ⟨h1, hk, h2⟩ := rc_complete_low hl (K := 256) (by norm_num) hb
  refine ⟨_, _, by rw [gen_pow_eq_ofK]; exact h1, by rw [word_bound256, gen_pow_eq_ofK]; exact hk,
    _, h2, word b 0, ?_, hq⟩
  rw [loadHolds_mul_gen_pow, word_eOfNat]
  exact ht b (lt_of_lt_of_le hb (by decide))

/-- The words of a number's eight bytes in the exponent, and their pointers in the window table:
what a window hint of eight bytes and its table reads hold. -/
def byteObs (tabs : E) (bs : List ℕ) : List E := bs.map (gen ^ ·) ++ bs.map (tabs * gen ^ ·)

/-- A pointer of the window table at a byte. -/
def TabPtr (tabs : E) (w : E) : Prop := ∃ b < 256, w = tabs * gen ^ b

theorem tabPtr_of_bytes {tabs : E} {bs : List ℕ} (h : ∀ b ∈ bs, b < 256) :
    ∀ w ∈ bs.map (tabs * gen ^ ·), TabPtr tabs w := by
  intro w hw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
  exact ⟨b, h b hb, rfl⟩

/-- **The loads of a byte function are in the exponent table**: at the offset `0` through pointers
of the window table. -/
theorem tab_loads {σ : Val} {pre : List Stmt} {sqE : ℕ} {Lin : Main.Layout}
    (hsq : (sqE, expTabAllWords) ∈ Lin)
    (h : ∀ q ∈ pre.filterMap Stmt.loadS, q.2 = 0 ∧ TabPtr (ptr sqE * gen ^ winTabAt) (σ q.1)) :
    ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i,
      (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧ RegionL Lin i := by
  intro q hq
  obtain ⟨h0, b, hb, hw⟩ := h q hq
  rw [h0, hw]
  exact ⟨_, tab_region hsq hb⟩

/-- The number of a word of `K` given by its number. -/
theorem wordNat_word {r : ℕ} (hr : r < 2 ^ 64) : wordNat (word r 0) = r := by
  rw [word_eOfNat]
  exact LeanVM.Guest.Memory.wordNat_eOfNat hr

/-! ## `lean_pcs_lane` -/

/-- `lean_pcs_lane`'s statements before its `ret`. -/
noncomputable def lanePre : List Stmt := (Fn.body fn% «lean_pcs_lane»).dropLast

theorem lane_split : Fn.body fn% «lean_pcs_lane» = lanePre ⧺ [.ret (retOf (Fn.body fn% «lean_pcs_lane»))] :=
  body_split (by decide +kernel)

theorem lane_params : Fn.params fn% «lean_pcs_lane» = [.n 0, .n 1] := rfl

theorem lane_straight : lanePre.all Memory.Stmt.straight = true := by decide +kernel

theorem lane_plain : lanePre.filterMap Memory.Stmt.allocSz = [] ∧
    lanePre.filterMap Memory.Stmt.addrS = [] ∧ lanePre.filterMap Memory.Stmt.callS = [] := by
  decide +kernel

theorem lane_noWit : Stmt.noWitList (Fn.body fn% «lean_pcs_lane») = true := by decide +kernel

theorem lane_pin : Stmt.blockNextOk (fun a ↦ isComputed a && !isWinB a) pinsInverse
    (Fn.body fn% «lean_pcs_lane») = true := by
  decide +kernel

/-- `lean_pcs_lane`'s loads are at `0` through its last eight observed values. -/
theorem lane_loads : ((lanePre.filterMap Stmt.loadS).all fun q ↦
    decide (q.2 = 0) && decide (q.1 ∈ (fnObs fn% «lean_pcs_lane»).drop 8)) = true := by
  decide +kernel

/-- `lean_pcs_lane`'s window hint: the eight bytes of its argument, into its first eight observed
values. -/
theorem lane_wins : winHints lanePre = [(.n 1, 0, 8, 8, (fnObs fn% «lean_pcs_lane»).take 8)] := by
  decide +kernel

/-- **`lean_pcs_lane`'s observed function on the honest words**: the bytes of `r` in the exponent and
their pointers in the window table. -/
theorem lean_pcs_lane_sem {rd : Reader} (hl : LowDef 16 rd) {tabs : E} (ht : WinTabs rd tabs) {r : ℕ}
    (hr : r < 2 ^ 64) (C : CallRel) :
    (obsFn fn% «lean_pcs_lane» (fnObs fn% «lean_pcs_lane»)).Sem C rd
      ([tabs, word r 0] ++ byteObs tabs (digits8 r)) (lanePieces r) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hd, hn⟩ :=
    exists_digits8 hr
  rw [hd]
  simp only [leNat] at hn
  show (obsFn fn% «lean_pcs_lane» (fnObs fn% «lean_pcs_lane»)).Sem C rd
    [tabs, word r 0, gen ^ b0, gen ^ b1, gen ^ b2, gen ^ b3, gen ^ b4, gen ^ b5, gen ^ b6,
      gen ^ b7, tabs * gen ^ b0, tabs * gen ^ b1, tabs * gen ^ b2, tabs * gen ^ b3,
      tabs * gen ^ b4, tabs * gen ^ b5, tabs * gen ^ b6, tabs * gen ^ b7] (lanePieces r)
  vc []
  refine byteWin_low hl ht h0 ?_
  refine byteWin_low hl ht h1 ?_
  refine byteWin_low hl ht h2 ?_
  refine byteWin_low hl ht h3 ?_
  refine byteWin_low hl ht h4 ?_
  refine byteWin_low hl ht h5 ?_
  refine byteWin_low hl ht h6 ?_
  refine byteWin_low hl ht h7 ?_
  simp (disch := omega) only [word_add_shl 8 (c := 256) (by norm_num),
    word_add_shl 16 (c := 65536) (by norm_num), word_add_shl 24 (c := 16777216) (by norm_num),
    word_add_shl 48 (c := 281474976710656) (by norm_num)]
  rw [e_add_eq_zero_iff, lanePieces]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; omega)

/-- **`lean_pcs_lane`, placed**: on a layout that holds the exponent table, at a lane `r < 2^64`, the
call is complete within its frame, returns `lanePieces r`, pops nothing and is exact. -/
theorem lean_pcs_lane_complete {r : ℕ} (hr : r < 2 ^ 64) (sqE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_lane» Lin
      [ptr sqE * gen ^ winTabAt, word r 0] (Returns (lanePieces r)) (PopsExact [])
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane») := by
  refine leaf_complete (find% «lean_pcs_lane») (by decide +kernel) lane_split lane_straight
    lane_plain.1 lane_plain.2.1 lane_plain.2.2 lane_noWit lane_pin fun rd hl hm ↦ ?_
  obtain ⟨σ, hp, ho, hh⟩ := sem_obs (args := [ptr sqE * gen ^ winTabAt, word r 0]) rfl
    (lean_pcs_lane_sem hl (winTabs_of_memL hsq hm) hr fun _ _ _ ↦ True)
  have hx : σ (.n 1) = word r 0 := by
    rw [lane_params] at hp
    exact (List.cons.inj (List.cons.inj hp).2).1
  have hlen : ((digits8 r).map (gen ^ ·)).length = 8 := by simp
  refine ⟨σ, hp, hh, tab_loads hsq (loads_in lane_loads ?_ (tabPtr_of_bytes (digits8_lt r))),
    fun w hw ↦ ?_⟩
  · rw [List.map_drop, ho, byteObs, List.drop_left' hlen]
  · rw [lane_wins, List.mem_singleton] at hw
    subst hw
    show ((fnObs fn% «lean_pcs_lane»).take 8).map σ = winWords (σ (.n 1)) 0 8 8
    rw [List.map_take, ho, byteObs, List.take_left' hlen, hx, winWords_bytes, Nat.shiftRight_zero,
      wordNat_word hr]

/-! ## `lean_pcs_reverse` -/

/-- `lean_pcs_reverse`'s statements before its `ret`. -/
noncomputable def reversePre : List Stmt := (Fn.body fn% «lean_pcs_reverse»).dropLast

theorem reverse_split :
    Fn.body fn% «lean_pcs_reverse» = reversePre ⧺ [.ret (retOf (Fn.body fn% «lean_pcs_reverse»))] :=
  body_split (by decide +kernel)

theorem reverse_params : Fn.params fn% «lean_pcs_reverse» = [.n 0, .n 1] := rfl

theorem reverse_straight : reversePre.all Memory.Stmt.straight = true := by decide +kernel

theorem reverse_plain : reversePre.filterMap Memory.Stmt.allocSz = [] ∧
    reversePre.filterMap Memory.Stmt.addrS = [] ∧ reversePre.filterMap Memory.Stmt.callS = [] := by
  decide +kernel

theorem reverse_noWit : Stmt.noWitList (Fn.body fn% «lean_pcs_reverse») = true := by decide +kernel

theorem reverse_pin : Stmt.blockNextOk (fun a ↦ isComputed a && !isWinB a) pinsInverse
    (Fn.body fn% «lean_pcs_reverse») = true := by
  decide +kernel

/-- `lean_pcs_reverse`'s loads are at `0` through its last eight observed values. -/
theorem reverse_loads : ((reversePre.filterMap Stmt.loadS).all fun q ↦
    decide (q.2 = 0) && decide (q.1 ∈ (fnObs fn% «lean_pcs_reverse»).drop 8)) = true := by
  decide +kernel

/-- `lean_pcs_reverse`'s window hint: the eight bytes of its argument, into its first eight observed
values. -/
theorem reverse_wins :
    winHints reversePre = [(.n 1, 0, 8, 8, (fnObs fn% «lean_pcs_reverse»).take 8)] := by
  decide +kernel

/-- **`lean_pcs_reverse`'s observed function on the honest words.** -/
theorem lean_pcs_reverse_sem {rd : Reader} (hl : LowDef 16 rd) {tabs : E} (ht : WinTabs rd tabs)
    {r : ℕ} (hr : r < 2 ^ 64) (C : CallRel) :
    (obsFn fn% «lean_pcs_reverse» (fnObs fn% «lean_pcs_reverse»)).Sem C rd
      ([tabs, word r 0] ++ byteObs tabs (digits8 r)) [ofK (reverseK ((word r 0).limb 0))] := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, hd, hn⟩ :=
    exists_digits8 hr
  rw [hd]
  show (obsFn fn% «lean_pcs_reverse» (fnObs fn% «lean_pcs_reverse»)).Sem C rd
    [tabs, word r 0, gen ^ b0, gen ^ b1, gen ^ b2, gen ^ b3, gen ^ b4, gen ^ b5, gen ^ b6,
      gen ^ b7, tabs * gen ^ b0, tabs * gen ^ b1, tabs * gen ^ b2, tabs * gen ^ b3,
      tabs * gen ^ b4, tabs * gen ^ b5, tabs * gen ^ b6, tabs * gen ^ b7]
    [ofK (reverseK ((word r 0).limb 0))]
  vc []
  refine byteWin_low hl ht h0 ?_
  refine byteWin_low hl ht h1 ?_
  refine byteWin_low hl ht h2 ?_
  refine byteWin_low hl ht h3 ?_
  refine byteWin_low hl ht h4 ?_
  refine byteWin_low hl ht h5 ?_
  refine byteWin_low hl ht h6 ?_
  refine byteWin_low hl ht h7 ?_
  rw [horner8 h0 h1 h2 h3 h4 h5 h6 h7, horner2 h1 h0, horner6 h7 h6 h5 h4 h3 h2,
    tail_join h1 h0 h7 h6 h5 h4 h3 h2, e_add_eq_zero_iff]
  subst hn
  exact ⟨rfl, by rw [reverseK_word h0 h1 h2 h3 h4 h5 h6 h7]⟩

/-- `lean_pcs_reverse` at a word given by its number. -/
theorem lean_pcs_reverse_complete_nat {r : ℕ} (hr : r < 2 ^ 64) (sqE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_reverse» Lin
      [ptr sqE * gen ^ winTabAt, word r 0] (Returns [ofK (reverseK ((word r 0).limb 0))])
      (PopsExact []) (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_reverse») := by
  refine leaf_complete (find% «lean_pcs_reverse») (by decide +kernel) reverse_split reverse_straight
    reverse_plain.1 reverse_plain.2.1 reverse_plain.2.2 reverse_noWit reverse_pin
    fun rd hl hm ↦ ?_
  obtain ⟨σ, hp, ho, hh⟩ := sem_obs (args := [ptr sqE * gen ^ winTabAt, word r 0]) rfl
    (lean_pcs_reverse_sem hl (winTabs_of_memL hsq hm) hr fun _ _ _ ↦ True)
  have hx : σ (.n 1) = word r 0 := by
    rw [reverse_params] at hp
    exact (List.cons.inj (List.cons.inj hp).2).1
  have hlen : ((digits8 r).map (gen ^ ·)).length = 8 := by simp
  refine ⟨σ, hp, hh, tab_loads hsq (loads_in reverse_loads ?_ (tabPtr_of_bytes (digits8_lt r))),
    fun w hw ↦ ?_⟩
  · rw [List.map_drop, ho, byteObs, List.drop_left' hlen]
  · rw [reverse_wins, List.mem_singleton] at hw
    subst hw
    show ((fnObs fn% «lean_pcs_reverse»).take 8).map σ = winWords (σ (.n 1)) 0 8 8
    rw [List.map_take, ho, byteObs, List.take_left' hlen, hx, winWords_bytes, Nat.shiftRight_zero,
      wordNat_word hr]

/-- **`lean_pcs_reverse`, placed**: on a layout that holds the exponent table, at a word `k` of `K`,
the call is complete within its frame, returns `k` with its bytes reversed, pops nothing and is
exact. -/
theorem lean_pcs_reverse_complete (k : K) (sqE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_reverse» Lin
      [ptr sqE * gen ^ winTabAt, ofK k] (Returns [ofK (reverseK k)]) (PopsExact [])
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_reverse») := by
  have h := lean_pcs_reverse_complete_nat (cert := cert) (kToNat_lt k) sqE Lin hsq
  have hk : word (kToNat k) 0 = ofK k := (word_kToNat (ofK_isInK k)).symm
  rw [hk] at h
  exact h

/-! ## `lean_pcs_element` -/

/-- The bytes of a word's number, shifted by whole limbs, are its limbs' bytes. -/
theorem digits8_add_mul {a : ℕ} (ha : a < 2 ^ 64) (b : ℕ) :
    digits8 (a + 2 ^ 64 * b) = digits8 a := by
  rw [digits8_eq, digits8_eq]
  have h : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have ha' : a < 18446744073709551616 := h ▸ ha
  rw [h]
  refine List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩

/-- **The bytes a window hint of eight bytes reads at a limb of a word** are that limb's. -/
theorem digits8_wordNat (x : E) :
    digits8 (wordNat x >>> 0) = digits8 (kToNat (x.limb 0)) ∧
      digits8 (wordNat x >>> 64) = digits8 (kToNat (x.limb 1)) ∧
      digits8 (wordNat x >>> 128) = digits8 (kToNat (x.limb 2)) := by
  have e : wordNat x =
      kToNat (x.limb 0) + 2 ^ 64 * kToNat (x.limb 1) + 2 ^ 128 * kToNat (x.limb 2) := rfl
  have h0 := kToNat_lt (x.limb 0)
  have h1 := kToNat_lt (x.limb 1)
  have h2 := kToNat_lt (x.limb 2)
  rw [e]
  generalize kToNat (x.limb 0) = l0 at h0 ⊢
  generalize kToNat (x.limb 1) = l1 at h1 ⊢
  generalize kToNat (x.limb 2) = l2 at h2 ⊢
  have s0 : (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2) >>> 0 = l0 + 2 ^ 64 * (l1 + 2 ^ 64 * l2) := by
    rw [Nat.shiftRight_zero]
    omega
  have s1 : (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2) >>> 64 = l1 + 2 ^ 64 * l2 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have s2 : (l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2) >>> 128 = l2 + 2 ^ 64 * 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [s0, s1, s2]
  exact ⟨digits8_add_mul h0 _, digits8_add_mul h1 _, digits8_add_mul h2 _⟩

/-- `lean_pcs_element`'s statements before its `ret`. -/
noncomputable def elementPre : List Stmt := (Fn.body fn% «lean_pcs_element»).dropLast

theorem element_split :
    Fn.body fn% «lean_pcs_element» = elementPre ⧺ [.ret (retOf (Fn.body fn% «lean_pcs_element»))] :=
  body_split (by decide +kernel)

theorem element_params : Fn.params fn% «lean_pcs_element» = [.n 0, .n 1] := rfl

theorem element_straight : elementPre.all Memory.Stmt.straight = true := by decide +kernel

theorem element_plain : elementPre.filterMap Memory.Stmt.allocSz = [] ∧
    elementPre.filterMap Memory.Stmt.addrS = [] ∧ elementPre.filterMap Memory.Stmt.callS = [] := by
  decide +kernel

theorem element_noWit : Stmt.noWitList (Fn.body fn% «lean_pcs_element») = true := by decide +kernel

theorem element_pin : Stmt.blockNextOk (fun a ↦ isComputed a && !isWinB a) pinsInverse
    (Fn.body fn% «lean_pcs_element») = true := by
  decide +kernel

/-- The observed values of `lean_pcs_element` that are pointers: eight after each window hint's
eight. -/
noncomputable def elementPtrs : List V :=
  ((fnObs fn% «lean_pcs_element»).drop 8).take 8 ++ (((fnObs fn% «lean_pcs_element»).drop 24).take 8 ++
    ((fnObs fn% «lean_pcs_element»).drop 40).take 8)

theorem element_loads : ((elementPre.filterMap Stmt.loadS).all fun q ↦
    decide (q.2 = 0) && decide (q.1 ∈ elementPtrs)) = true := by
  decide +kernel

/-- `lean_pcs_element`'s three window hints: the eight bytes of each limb of its argument. -/
theorem element_wins : winHints elementPre =
    [(.n 1, 0, 8, 8, (fnObs fn% «lean_pcs_element»).take 8),
      (.n 1, 64, 8, 8, ((fnObs fn% «lean_pcs_element»).drop 16).take 8),
      (.n 1, 128, 8, 8, ((fnObs fn% «lean_pcs_element»).drop 32).take 8)] := by
  decide +kernel

/-- The honest words of `lean_pcs_element`'s observed values: each limb's bytes in the exponent and
their pointers, the low limb first. -/
def elementObs (tabs : E) (da db dc : List ℕ) : List E :=
  byteObs tabs da ++ (byteObs tabs db ++ byteObs tabs dc)

/-- **`lean_pcs_element`'s observed function on the honest words.** -/
theorem lean_pcs_element_sem {rd : Reader} (hl : LowDef 16 rd) {tabs : E} (ht : WinTabs rd tabs)
    (x : E) (C : CallRel) :
    (obsFn fn% «lean_pcs_element» (fnObs fn% «lean_pcs_element»)).Sem C rd
      ([tabs, x] ++ elementObs tabs (digits8 (kToNat (x.limb 0))) (digits8 (kToNat (x.limb 1)))
        (digits8 (kToNat (x.limb 2)))) (elementPieces x) := by
  have hx := word_limbs_kToNat x
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hdA, hA⟩ :=
    exists_digits8 (kToNat_lt (x.limb 0))
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hdB, hB⟩ :=
    exists_digits8 (kToNat_lt (x.limb 1))
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hdC, hC⟩ :=
    exists_digits8 (kToNat_lt (x.limb 2))
  rw [hdA, hdB, hdC]
  rw [hA, hB, hC] at hx
  show (obsFn fn% «lean_pcs_element» (fnObs fn% «lean_pcs_element»)).Sem C rd
    [tabs, x, gen ^ a0, gen ^ a1, gen ^ a2, gen ^ a3, gen ^ a4, gen ^ a5, gen ^ a6, gen ^ a7,
      tabs * gen ^ a0, tabs * gen ^ a1, tabs * gen ^ a2, tabs * gen ^ a3, tabs * gen ^ a4, tabs *
      gen ^ a5, tabs * gen ^ a6, tabs * gen ^ a7, gen ^ b0, gen ^ b1, gen ^ b2, gen ^ b3, gen ^
      b4, gen ^ b5, gen ^ b6, gen ^ b7, tabs * gen ^ b0, tabs * gen ^ b1, tabs * gen ^ b2, tabs *
      gen ^ b3, tabs * gen ^ b4, tabs * gen ^ b5, tabs * gen ^ b6, tabs * gen ^ b7, gen ^ c0, gen
      ^ c1, gen ^ c2, gen ^ c3, gen ^ c4, gen ^ c5, gen ^ c6, gen ^ c7, tabs * gen ^ c0, tabs *
      gen ^ c1, tabs * gen ^ c2, tabs * gen ^ c3, tabs * gen ^ c4, tabs * gen ^ c5, tabs * gen ^
      c6, tabs * gen ^ c7]
    (elementPieces x)
  vc []
  refine byteWin_low hl ht ha0 ?_
  refine byteWin_low hl ht ha1 ?_
  refine byteWin_low hl ht ha2 ?_
  refine byteWin_low hl ht ha3 ?_
  refine byteWin_low hl ht ha4 ?_
  refine byteWin_low hl ht ha5 ?_
  refine byteWin_low hl ht ha6 ?_
  refine byteWin_low hl ht ha7 ?_
  refine byteWin_low hl ht hb0 ?_
  refine byteWin_low hl ht hb1 ?_
  refine byteWin_low hl ht hb2 ?_
  refine byteWin_low hl ht hb3 ?_
  refine byteWin_low hl ht hb4 ?_
  refine byteWin_low hl ht hb5 ?_
  refine byteWin_low hl ht hb6 ?_
  refine byteWin_low hl ht hb7 ?_
  refine byteWin_low hl ht hc0 ?_
  refine byteWin_low hl ht hc1 ?_
  refine byteWin_low hl ht hc2 ?_
  refine byteWin_low hl ht hc3 ?_
  refine byteWin_low hl ht hc4 ?_
  refine byteWin_low hl ht hc5 ?_
  refine byteWin_low hl ht hc6 ?_
  refine byteWin_low hl ht hc7 ?_
  exact (element_sums ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
      hc0 hc1 hc2 hc3
    hc4 hc5 hc6 hc7 x _).mpr ⟨hx, rfl⟩

/-- **`lean_pcs_element`, placed**: on a layout that holds the exponent table, the call is complete
within its frame, returns the four pieces of `x`'s bytes, pops nothing and is exact. -/
theorem lean_pcs_element_complete (x : E) (sqE : ℕ) (Lin : Main.Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «lean_pcs_element» Lin
      [ptr sqE * gen ^ winTabAt, x] (Returns (elementPieces x)) (PopsExact [])
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element») := by
  refine leaf_complete (find% «lean_pcs_element») (by decide +kernel) element_split element_straight
    element_plain.1 element_plain.2.1 element_plain.2.2 element_noWit element_pin
    fun rd hl hm ↦ ?_
  obtain ⟨σ, hp, ho, hh⟩ := sem_obs (args := [ptr sqE * gen ^ winTabAt, x]) rfl
    (lean_pcs_element_sem hl (winTabs_of_memL hsq hm) x fun _ _ _ ↦ True)
  have hx : σ (.n 1) = x := by
    rw [element_params] at hp
    exact (List.cons.inj (List.cons.inj hp).2).1
  obtain ⟨e0, e1, e2⟩ := digits8_wordNat x
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hdA, -⟩ :=
    exists_digits8 (kToNat_lt (x.limb 0))
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hdB, -⟩ :=
    exists_digits8 (kToNat_lt (x.limb 1))
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hdC, -⟩ :=
    exists_digits8 (kToNat_lt (x.limb 2))
  rw [hdA, hdB, hdC] at ho
  rw [hdA] at e0
  rw [hdB] at e1
  rw [hdC] at e2
  have ba := forall_mem8 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have bb := forall_mem8 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have bc := forall_mem8 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  refine ⟨σ, hp, hh, tab_loads hsq (loads_in element_loads
    (Rp := ([a0, a1, a2, a3, a4, a5, a6, a7] ++ ([b0, b1, b2, b3, b4, b5, b6, b7] ++
      [c0, c1, c2, c3, c4, c5, c6, c7])).map (ptr sqE * gen ^ winTabAt * gen ^ ·)) ?_
    (tabPtr_of_bytes ?_)), fun w hw ↦ ?_⟩
  · rw [elementPtrs, List.map_append, List.map_append, List.map_take, List.map_take,
      List.map_take, List.map_drop, List.map_drop, List.map_drop, ho]
    rfl
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ba b hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact bb b hb
      · exact bc b hb
  · rw [element_wins] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · show ((fnObs fn% «lean_pcs_element»).take 8).map σ = winWords (σ (.n 1)) 0 8 8
      rw [List.map_take, ho, hx, winWords_bytes, e0]
      rfl
    · show (((fnObs fn% «lean_pcs_element»).drop 16).take 8).map σ = winWords (σ (.n 1)) 64 8 8
      rw [List.map_take, List.map_drop, ho, hx, winWords_bytes, e1]
      rfl
    · show (((fnObs fn% «lean_pcs_element»).drop 32).take 8).map σ = winWords (σ (.n 1)) 128 8 8
      rw [List.map_take, List.map_drop, ho, hx, winWords_bytes, e2]
      rfl

end
end LeanVM.Guest.B1.LeanPcs
