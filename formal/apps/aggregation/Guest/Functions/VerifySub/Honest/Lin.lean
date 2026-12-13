/-
  Guest.Functions.VerifySub.Honest.Lin

  The words `verify_sub`'s callees read on an honest child: slices of the caller's words (the
  exponent tables) and of `verify_sub`'s own buffers (the stream's segments among them).
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ADefs
public import Guest.Functions.VerifySub.Honest.Runs
public import Guest.Functions.VerifySub.Honest.Defs
public import Guest.Functions.VerifySub.Completeness.Own
public import Guest.Hints
public import Guest.Functions.VerifySub.Honest.SubOf
public import Guest.Functions.VerifySub.CSig
import Guest.Functions.Gkr.SpecInv
import Guest.LitRef

/-!
# The own buffers

`vs_own_mem`: own buffer `i`'s honest words (`ChildSegs.ownW`) at its base. `kbW_eq`: `kappa_base`'s
words as powers.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.Parameters
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

theorem bases_length : ∀ (b : ℕ) (sizes : List ℕ), (bases b sizes).length = sizes.length
  | _, [] => rfl
  | b, s :: sizes => by simp [bases, bases_length (b + s) sizes]

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The heights as `count` are their powers. -/
theorem hs_pow (hbl : bytecode.length = 2 ^ 23) : S.hs.map Hints.count = S.hs.map (gen ^ ·) :=
  List.map_congr_left fun x hx ↦ by
    have := (S.hs_bounds hbl).1 x hx
    rw [Hints.count, Iop.gpow]

theorem kbW_eq (hbl : bytecode.length = 2 ^ 23) :
    vsKbW S.logMem S.hs = 1 :: gen ^ S.logMem :: S.hs.map (gen ^ ·) := by
  rw [vsKbW, S.hs_pow hbl]

/-- The `KECCAK` claims' batch reads no stream word. -/
theorem xsKc_nil : S.xsKc = [] := by
  obtain ⟨_, -, h⟩ := Tables.RunsTo.toT S.runKc []
  unfold keccakClaims at h
  obtain ⟨_, st1, h1, h2⟩ := Tables.runT_bind_some h
  rw [Tables.runT_sampleN] at h1
  dsimp only at h2
  obtain ⟨-, e⟩ := Tables.runT_pure_some h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  rw [← h1.2] at e
  simpa using (congrArg Tables.TSt.stream e).symm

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

end
end LeanVM.Guest.Functions.VerifySub
/-!
# The callees' words

The exponent tables' sections (`expTableWords`, `Tables.expTableWordsW`, the window table) are slices of the
caller's `expTabAllWords` (`subOf_exp`). `ChildSegs.stream_eq`: the stream buffer's words are the segments, so
each segment the callees read at its cursor is a slice of the own buffers (`sub_stream`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Parameters
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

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
      S.xsT ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c) := by
  rw [vsStreamW, streamPad, S.hstream, S.ood_inv.1, (S.bus_inv hbl).1, S.ring_inv.1, S.hxsK, S.xsKc_nil]
  simp only [List.append_assoc, List.nil_append]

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
      S.xsT ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c) =
      P ++ X ++ R) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 1 + P.length, X) :=
  S.sub_stream b (by rw [S.stream_eq hbl, h])

/-- The out-of-domain value and the bus grind's nonce, at `stream + 11`. -/
theorem sub_omWords (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) 1 + 11, [S.oodV, S.busN]) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN]) [S.oodV, S.busN]
    (S.xsG ++ S.xsT ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  rwa [List.length_append, List.length_append, S.sizeWords_length] at h

/-- The GKR's words at its cursor. -/
theorem sub_xsG (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (cG (bases b (vsSizes)), S.xsG) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN])
    S.xsG (S.xsT ++ S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  exact h

/-- The tables' words at their cursor. -/
theorem sub_xsT (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cT (bases b (vsSizes)), S.xsT) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG) S.xsT (S.xsKk ++ [S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length) =
    S.cT (bases b (vsSizes)) by simp only [ChildSegs.cT, cG]; omega] at h

/-- The Keccak reduction's words at their cursor. -/
theorem sub_xsKk (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cK (bases b (vsSizes)), S.xsKk) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG ++ S.xsT) S.xsKk ([S.ringN] ++ S.xsW ++ streamPad (Coverage.childStream bytecode iv c))
    (by simp)
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length) =
    S.cK (bases b (vsSizes)) by simp only [ChildSegs.cK, ChildSegs.cT, cG]; omega] at h

/-- The opening's words at their cursor. -/
theorem sub_xsW (hbl : bytecode.length = 2 ^ 23) :
    SubOf (bufL b (vsSizes) S.ownW) (S.cW (bases b (vsSizes)), S.xsW) := by
  have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++ [S.busN] ++
    S.xsG ++ S.xsT ++ S.xsKk ++ [S.ringN]) S.xsW (streamPad (Coverage.childStream bytecode iv c))
    rfl
  simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at h
  rwa [show vb (bases b (vsSizes)) 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length +
    S.xsKk.length + 1) = S.cW (bases b (vsSizes)) by
    simp only [ChildSegs.cW, ChildSegs.cR, ChildSegs.cK, ChildSegs.cT, cG, S.ring_inv.1, S.hxsK, S.xsKc_nil,
      List.length_append, List.length_cons, List.length_nil]; omega] at h

/-- Own buffer `i`. -/
theorem sub_own {i : ℕ} (hi : i < 18) :
    SubOf (bufL b (vsSizes) S.ownW) (vb (bases b (vsSizes)) i, S.ownW.getD i []) :=
  subOf_self (vs_own_mem S b hi)

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
