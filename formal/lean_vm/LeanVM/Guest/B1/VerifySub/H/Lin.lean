/-
  LeanVM.Guest.B1.VerifySub.H.Lin

  The words `verify_sub`'s callees read on an honest child: slices of the caller's words (the
  exponent tables) and of `verify_sub`'s own buffers (the stream's segments among them).
-/

module

public import LeanVM.Guest.B1.Tables.VtC.ADefs
public import LeanVM.Guest.B1.VerifySub.H.Runs
public import LeanVM.Guest.B1.VerifySub.H.Vt
public import LeanVM.Guest.B1.Tables.VtC.SShared
public import LeanVM.Guest.B1.VerifySub.C.Own
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.LitRef

/-!
# The own buffers and the oracle

`ChildSegs.ownW`: the eighteen own buffers' honest words, in allocation order (`vs_allocs`, the
first words `vb bs i` of `H/Kids`): `claim_pool` (`verify_tables`' pool words), the stream
padded, `table_rows`, `dims_g`, `kappa_base`, `zeta` (the bus point), `ood_z` (the out-of-domain
point), `ood_value`, `fp_w` (the slot weights), `chi`, `idx_tab`, `bc_point` (the slot point),
`z_vals` and `slices` (the Keccak reduction's), `rho`, `shift_weights`, the ring map's challenges,
`c_table`. `vs_own_mem`: buffer `i` at its base.

`vsW kw bs outs`: the oracle (`C/Hon`'s `w`): an allocation's value is the pointer to its buffer,
an inlined grind's window the honest one of its permutation's cell, a call's return its callee's
result in `outs` (`vsRetVars`, callee by callee in call order), any other value (a `KECCAK`
output, a free reader's) `kw`'s.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

theorem bases_length : ∀ (b : ℕ) (sizes : List ℕ), (bases b sizes).length = sizes.length
  | _, [] => rfl
  | b, s :: sizes => by simp [bases, bases_length (b + s) sizes]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The ring map's coefficients. -/
noncomputable def ctab : List E :=
  ringCoefficients (S.rchs.take ringMapWidth) (S.rchs.drop ringMapWidth)

/-- `rho`'s words: the shift's point, then the reduction's first challenge. -/
noncomputable def rhoW : List E :=
  S.sh.1 ++ ((⟨S.sSh.state, [(S.sh.2.2.2, dsObserve)]⟩ : Fs).squeezeN 1).1

/-- `shift_weights`' words. -/
noncomputable def shW : List E := vshWts S.s5.state (shiftIn S.claims).1 S.sh.1

/-- **The own buffers' honest words**, in allocation order. -/
noncomputable def ownW : List (List E) :=
  [S.H.poolW, vsStreamW (Coverage.childStream bytecode iv c), S.rowsN.map eOfNat, vsDimsW S.logMem S.hs,
    vsKbW S.logMem S.hs, S.rG.2.1, S.oodZ, [S.oodV], S.wb.1, S.H.chiW, Tables.vtIdxcW, S.H.slots,
    S.kc.2.1, S.kc.2.2, S.rhoW, S.shW, S.rchs, S.ctab]

theorem ownW_length : S.ownW.length = 18 := rfl

/-- The heights as `count` are their powers. -/
theorem hs_count (hbl : bytecode.length = 2 ^ 23) : S.hs.map Hints.count = S.hs.map (gen ^ ·) :=
  List.map_congr_left fun x hx ↦ by
    have := (S.hs_bounds hbl).1 x hx
    rw [Hints.count, LeanVM.Protocol.Verifier.gpow]

theorem kbW_eq (hbl : bytecode.length = 2 ^ 23) :
    vsKbW S.logMem S.hs = 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·) := by
  rw [vsKbW, S.hs_count hbl]

end ChildSegs

/-- **The own buffers at the bump allocator's positions.** -/
theorem vs_own_mem {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)
    (b : ℕ) {i : ℕ} (hi : i < 18) :
    ((bases b (vsSizes)).getD i 0, S.ownW.getD i []) ∈ bufL b (vsSizes) S.ownW := by
  have hl : (bases b (vsSizes)).length = 18 := by rw [bases_length]; rfl
  rw [bufL, List.mem_iff_getElem]
  refine ⟨i, by simp [hl, S.ownW_length, hi], ?_⟩
  rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by rw [S.ownW_length]; omega)]

/-! ## The oracle -/

/-- The callees' return values, callee by callee in call order. -/
def vsRetVars : List (List ℕ) :=
  [[42], [50], [192], [203, 204], [205], [273], [277, 278, 279, 280], [289], [341, 342, 343],
    [383, 384, 385, 386, 387, 388], [398, 399, 400, 401], [404, 405], [1041],
    [1540, 1541, 1542, 1543, 1544], []]

/-- The out-of-domain grind's window values, and the ring map grind's. -/
def vsWin1 : ℕ := 218
def vsWin2 : ℕ := 412

/-- **The oracle**: an allocation's pointer, a grind's window (of its permutation's cell), a
callee's return, else a `KECCAK` output's word `kw`. -/
noncomputable def vsW (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) (n : ℕ) : E :=
  if n ∈ vsAllocVars then ofK (addressOfIndex (bs.getD (vsAllocVars.idxOf n) 0))
  else if vsWin1 ≤ n ∧ n ≤ vsWin1 + gcW 15 then gcWin 15 (kw 216) (n - vsWin1)
  else if vsWin2 ≤ n ∧ n ≤ vsWin2 + gcW 13 then gcWin 13 (kw 410) (n - vsWin2)
  else if vsRetVars.any (n ∈ ·) then (outs.getD (vsRetVars.findIdx (n ∈ ·)) ([], [])).1.getD
    ((vsRetVars.getD (vsRetVars.findIdx (n ∈ ·)) []).idxOf n) 0
  else kw n

theorem vsAllocVars_idx : ∀ i < 18, vsAllocVars.getD i 0 ∈ vsAllocVars ∧
    vsAllocVars.idxOf (vsAllocVars.getD i 0) = i := by decide

theorem vsW_alloc (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) {i : ℕ} (hi : i < 18) :
    vsW kw bs outs (vsAllocVars.getD i 0) = ofK (addressOfIndex (bs.getD i 0)) := by
  obtain ⟨h1, h2⟩ := vsAllocVars_idx i hi
  simp only [vsW, h1, ↓reduceIte, h2]

theorem vsRetVars_idx : ∀ j < 15, ∀ k < (vsRetVars.getD j []).length,
    (vsRetVars.getD j []).getD k 0 ∉ vsAllocVars ∧
      ¬ (vsWin1 ≤ (vsRetVars.getD j []).getD k 0 ∧ (vsRetVars.getD j []).getD k 0 ≤ vsWin1 + gcW 15) ∧
      ¬ (vsWin2 ≤ (vsRetVars.getD j []).getD k 0 ∧ (vsRetVars.getD j []).getD k 0 ≤ vsWin2 + gcW 13) ∧
      vsRetVars.any (((vsRetVars.getD j []).getD k 0) ∈ ·) = true ∧
      vsRetVars.findIdx (((vsRetVars.getD j []).getD k 0) ∈ ·) = j ∧
      (vsRetVars.getD j []).idxOf ((vsRetVars.getD j []).getD k 0) = k := by decide

theorem vsW_ret (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) {j k : ℕ} (hj : j < 15)
    (hk : k < (vsRetVars.getD j []).length) :
    vsW kw bs outs ((vsRetVars.getD j []).getD k 0) = (outs.getD j ([], [])).1.getD k 0 := by
  obtain ⟨h1, g1, g2, h0, h2, h3⟩ := vsRetVars_idx j hj k hk
  simp only [vsW, h1, g1, g2, h0, ↓reduceIte, h2, h3]

theorem vsW_win1 (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) :
    ∀ j ≤ gcW 15, vsW kw bs outs (vsWin1 + j) = gcWin 15 (kw 216) j := by
  intro j hj
  have hn : vsWin1 + j ∉ vsAllocVars := by
    rw [show gcW 15 = 4 by decide] at hj; interval_cases j <;> decide
  simp only [vsW, hn, ↓reduceIte, show vsWin1 ≤ vsWin1 + j ∧ vsWin1 + j ≤ vsWin1 + gcW 15 by omega,
    and_self, Nat.add_sub_cancel_left]

theorem vsW_win2 (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) :
    ∀ j ≤ gcW 13, vsW kw bs outs (vsWin2 + j) = gcWin 13 (kw 410) j := by
  intro j hj
  have hn : vsWin2 + j ∉ vsAllocVars := by
    rw [show gcW 13 = 4 by decide] at hj; interval_cases j <;> decide
  simp only [vsW, hn, ↓reduceIte, show ¬ (vsWin1 ≤ vsWin2 + j ∧ vsWin2 + j ≤ vsWin1 + gcW 15) by
    rw [show gcW 15 = 4 by decide]; simp only [vsWin1, vsWin2]; omega,
    show vsWin2 ≤ vsWin2 + j ∧ vsWin2 + j ≤ vsWin2 + gcW 13 by omega, and_self, Nat.add_sub_cancel_left]

/-- The values the `KECCAK` oracle answers: neither allocations, windows nor returns. -/
def vsKeyB (n : ℕ) : Bool :=
  !(vsAllocVars.contains n) && !(decide (vsWin1 ≤ n ∧ n ≤ vsWin1 + gcW 15)) &&
    !(decide (vsWin2 ≤ n ∧ n ≤ vsWin2 + gcW 13)) && !(vsRetVars.any (n ∈ ·))

theorem vsW_key (kw : ℕ → E) (bs : List ℕ) (outs : List (List E × Main.Layout)) {n : ℕ}
    (h : vsKeyB n = true) : vsW kw bs outs n = kw n := by
  simp only [vsKeyB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [vsW, h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true]

end
end LeanVM.Guest.B1.VerifySub

/-!
# The callees' words

`SubOf L q`: `q`'s words are a slice of an entry of `L`; a memory holding `L` reads them
(`subOf_memL`), and they lie in `L`'s region (`subOf_region`). The exponent tables' sections
(`expTableWords`, its squares and rank keys, `Tables.expTableWordsW`, the window table) are slices of the
caller's `expTabAllWords` (`subOf_exp`). `ChildSegs.stream_eq`: the stream buffer's words are the
segments, so each segment the callees read at its cursor is a slice of the own buffers
(`sub_stream`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- `q`'s words are a slice of an entry of `L`. -/
def SubOf (L : Main.Layout) (q : ℕ × List E) : Prop :=
  ∃ q' ∈ L, ∃ off, q.1 = q'.1 + off ∧ off + q.2.length ≤ q'.2.length ∧
    q.2 = (q'.2.drop off).take q.2.length

theorem subOf_self {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) : SubOf L q :=
  ⟨q, hq, 0, by simp, by simp, by simp⟩

theorem subOf_memL {rd : Reader} {L : Main.Layout} (hL : Main.MemL rd L) {q : ℕ × List E}
    (h : SubOf L q) : ReadsAt rd (ofK (addressOfIndex q.1)) q.2 := by
  obtain ⟨q', hq', off, h1, h2, h3⟩ := h
  have hr := hL q' hq'
  intro k hk
  have := hr (off + k) (by omega)
  rw [h1, ← ofK_addr_mul_gen_pow, loadHolds_mul_gen_pow]
  have e : q.2[k] = q'.2[off + k] := by
    have : q.2[k] = ((q'.2.drop off).take q.2.length)[k]'(by rw [← h3]; exact hk) := by
      congr 1
    rw [this, List.getElem_take, List.getElem_drop]
  rw [e]; exact this

theorem subOf_region {L : Main.Layout} {q : ℕ × List E} (h : SubOf L q) {i : ℕ} (h1 : q.1 ≤ i)
    (h2 : i < q.1 + q.2.length) : Main.RegionL L i := by
  obtain ⟨q', hq', off, e1, e2, -⟩ := h
  exact ⟨q', hq', by omega, by omega⟩

/-- A slice of an entry. -/
theorem subOf_slice {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) (off : ℕ)
    (ys : List E) (hl : off + ys.length ≤ xs.length) (hy : ys = (xs.drop off).take ys.length) :
    SubOf L (b + off, ys) :=
  ⟨(b, xs), hq, off, rfl, hl, hy⟩

/-- A middle piece of an entry's words. -/
theorem subOf_mid {L : Main.Layout} {b : ℕ} {P X R : List E} (hq : (b, P ++ X ++ R) ∈ L) :
    SubOf L (b + P.length, X) :=
  subOf_slice hq _ _ (by simp) (by rw [List.append_assoc, List.drop_left, List.take_left])

/-! ## The exponent tables -/

theorem winTabAt_eq : winTabAt = 236 := rfl

theorem expTabAll_prefix : expTabAllWords.take winTabAt = expTableWords := by
  rw [winTabAt_eq]
  apply List.ext_getElem (by simp [length_expTabAllWords, expTableWords, length_etWordsN])
  intro k h1 h2
  simp only [List.getElem_take]
  have hk : k < 236 := by simp at h1; omega
  rw [← List.getD_eq_getElem _ 0, expTabAllWords_getD, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    expTabWord, ite_eq_left_of_eq_true _ _ (eq_true hk), List.getD_eq_getElem _ _ h2]

theorem expTabAll_win : (expTabAllWords.drop winTabAt).take (2 ^ winTabBits) =
    (List.range (2 ^ winTabBits)).map eOfNat := by
  rw [winTabAt_eq]
  apply List.ext_getElem (by simp [length_expTabAllWords, winTabBits])
  intro k h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  have hk : k < 2048 := by simpa [winTabBits] using h2
  rw [← List.getD_eq_getElem _ 0, expTabAllWords_getD, ite_eq_left_of_eq_true _ _ (eq_true (by omega)),
    expTabWord, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
    ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.add_sub_cancel_left]

theorem expTabAll_W : expTabAllWords.take (winTabAt + 2 ^ winTabBits) = Tables.expTableWordsW := by
  rw [winTabAt_eq]
  have hl : expTableWords.length = 236 := by simp [expTableWords, length_etWordsN]
  apply List.ext_getElem (by rw [Tables.length_expTableWordsW, winTabAt_eq]; simp [length_expTabAllWords, winTabBits])
  intro k h1 h2
  simp only [List.getElem_take]
  have hk2 : k < 2284 := by simp [length_expTabAllWords, winTabBits] at h1; omega
  rw [← List.getD_eq_getElem _ 0, expTabAllWords_getD,
    ite_eq_left_of_eq_true _ _ (eq_true (lt_of_lt_of_le hk2 (by decide : 2284 ≤ lit% expTabN))), expTabWord]
  by_cases hk : k < 236
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
    simp only [Tables.expTableWordsW]
    rw [List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk), ite_eq_left_of_eq_true _ _ (eq_true hk2)]
    simp only [Tables.expTableWordsW]
    rw [List.getElem_append_right (by omega)]
    simp [hl]

/-- A section of the caller's exponent tables at `off`. -/
theorem subOf_exp {Lin : Main.Layout} {sqE : ℕ} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) (off : ℕ)
    (ys : List E) (hl : off + ys.length ≤ winTabAt + 2 ^ winTabBits)
    (hy : ys = (expTabAllWords.drop off).take ys.length) : SubOf Lin (sqE + off, ys) :=
  subOf_slice (hexp _ List.mem_cons_self) off ys
    (by rw [length_expTabAllWords]; rw [winTabAt_eq] at hl; simp only [winTabBits] at hl; omega) hy

theorem subOf_expTableWords {Lin : Main.Layout} {sqE : ℕ}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) : SubOf Lin (sqE, expTableWords) := by
  have := subOf_exp hexp 0 expTableWords (by simp [expTableWords, length_etWordsN])
    (by rw [List.drop_zero, show expTableWords.length = winTabAt by
      simp [expTableWords, length_etWordsN], expTabAll_prefix])
  simpa using this

theorem subOf_expTableWordsW {Lin : Main.Layout} {sqE : ℕ}
    (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) : SubOf Lin (sqE, Tables.expTableWordsW) := by
  have := subOf_exp hexp 0 Tables.expTableWordsW (by rw [Tables.length_expTableWordsW]; simp [winTabBits])
    (by rw [List.drop_zero, Tables.length_expTableWordsW, expTabAll_W])
  simpa using this

theorem subOf_winTab {Lin : Main.Layout} {sqE : ℕ} (hexp : ∀ q ∈ vsExpLin sqE, q ∈ Lin) :
    SubOf Lin (sqE + winTabAt, winTabWords) :=
  subOf_exp hexp winTabAt winTabWords (by simp [winTabWords, winTabBits])
    (by rw [show winTabWords.length = 2 ^ winTabBits by simp [winTabWords], expTabAll_win]; rfl)

/-! ## The stream -/

/-- The stream buffer's padding. -/
def streamPad (stream : List E) : List E :=
  List.replicate (Coverage.childStreamCap - stream.length) 0

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The stream buffer's words**: the segments, then the padding. -/
theorem stream_eq (hbl : bytecode.length = 2 ^ 23) : vsStreamW (Coverage.childStream bytecode iv c) =
    sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++ S.xsG ++
      S.xsT ++ S.xsSh ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c) := by
  rw [vsStreamW, streamPad, S.hstream, S.ood_inv.1, (S.bus_inv hbl).1, S.ring_inv.1, S.hxsK]
  simp only [List.append_assoc]

theorem sizeWords_length : (sizeWords S.logMem S.rowsN S.rate).length = 8 := by
  simp [sizeWords, S.hrowsL]

variable (b : ℕ)

/-- A segment of the stream, at its offset in the stream buffer. -/
theorem sub_stream {P X R : List E} (h : vsStreamW (Coverage.childStream bytecode iv c) = P ++ X ++ R) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 1 + P.length, X) := by
  have hm := vs_own_mem S b (i := 1) (by norm_num)
  rw [show S.ownW.getD 1 [] = vsStreamW (Coverage.childStream bytecode iv c) from rfl, h] at hm
  exact subOf_mid hm

/-- A segment of the stream from the stream's cut: its offset `P`'s length. -/
theorem sub_seg (hbl : bytecode.length = 2 ^ 23) (P X R : List E)
    (h : sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++ S.xsG ++
      S.xsT ++ S.xsSh ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c) =
      P ++ X ++ R) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 1 + P.length, X) :=
  S.sub_stream b (by rw [S.stream_eq hbl, h])

/-- The out-of-domain value and the bus grind's nonce, at `stream + 11`. -/
theorem sub_omWords (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 1 + 11, [S.oodV, S.busN]) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN]) [S.oodV, S.busN]
    (S.xsG ++ S.xsT ++ S.xsSh ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  rwa [List.length_append, List.length_append, S.sizeWords_length] at h

/-- The GKR's words at its cursor. -/
theorem sub_xsG (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (cG (bases b (vsSizes)), S.xsG) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN])
    S.xsG (S.xsT ++ S.xsSh ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  exact h

/-- The tables' words at their cursor. -/
theorem sub_xsT (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cT (bases b (vsSizes)), S.xsT) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG) S.xsT (S.xsSh ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length) =
    S.cT (bases b (vsSizes)) by simp only [ChildSegs.cT, cG]; omega] at h

/-- The shift's words at its cursor. -/
theorem sub_xsSh (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cSh (bases b (vsSizes)), S.xsSh) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG ++ S.xsT) S.xsSh (S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length) =
    S.cSh (bases b (vsSizes)) by simp only [ChildSegs.cSh, ChildSegs.cT, cG]; omega] at h

/-- The Keccak reduction's words at their cursor. -/
theorem sub_xsKk (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cK (bases b (vsSizes)), S.xsKk) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG ++ S.xsT ++ S.xsSh) S.xsKk ([S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length + S.xsSh.length) =
    S.cK (bases b (vsSizes)) by simp only [ChildSegs.cK, ChildSegs.cSh, ChildSegs.cT, cG]; omega] at h

/-- The opening's words at their cursor. -/
theorem sub_xsW (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cW (bases b (vsSizes)), S.xsW) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG ++ S.xsT ++ S.xsSh ++ S.xsKk ++ [S.ringN]) S.xsW (streamPad (Coverage.childStream bytecode iv c))
    rfl
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length + S.xsSh.length +
    S.xsKk.length + 1) = S.cW (bases b (vsSizes)) by
    simp only [ChildSegs.cW, ChildSegs.cR, ChildSegs.cSh, ChildSegs.cT, cG, S.ring_inv.1, S.hxsK,
      List.length_append, List.length_cons, List.length_nil]; omega] at h

/-- Own buffer `i`. -/
theorem sub_own {i : ℕ} (hi : i < 18) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) i, S.ownW.getD i []) :=
  subOf_self (vs_own_mem S b hi)

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
