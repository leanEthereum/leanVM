/-
  LeanVM.Guest.B1.VerifySub.Front

  `verify_sub`'s front sections: the seed, the announced words, the root's words, and the lemmas
  every section uses.
-/

module

import LeanVM.Guest.B1.Common.MemSize
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Word
public import LeanVM.Guest.CoreKeccak
import LeanVM.Protocol.KeccakHash
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The front of `verify_sub`

* `vsHeadT_holds`, `vs_seed`: the seed's `KECCAK` (`keccak_cells([iv_0, iv_1, pi_0, pi_1], sp,
  final=0)`) on a table's reader: its token names `keccakF (seedInput iv pi)`, the digests read off
  the four cells;
* `vsReadsT_holds`, `vs_reads`: the eight announced words read from the stream; from the seed's
  token, the first permutation leaves the sponge `absorbAll` of them, the last four waiting;
* `vsRootsT_holds`: the last four words' permutation, the root's two words read;
* `vsTabsT_holds`: `tabs = g_squares·g^WIN_TAB_AT`;
* `mem_size_le`, `winTab_kappa`: a memory image holding `n` words at one pointer has at least `n`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## Atoms -/

theorem holds_ld1 {d p off : ℕ} {X : Prop} :
    Stmt.HoldsList C rd σ [vsLd d p off] X kret ↔ LoadHolds rd (σ (.n p)) off (σ (.n d)) ∧ X :=
  Iff.rfl

theorem holds_cons1 {s : Stmt} {l : List Stmt} {X : Prop} :
    Stmt.HoldsList C rd σ (s :: l) X kret ↔
      Stmt.HoldsList C rd σ [s] (Stmt.HoldsList C rd σ l X kret) kret :=
  Iff.rfl

theorem holds_atom1 {a : Atom} {X : Prop} :
    Stmt.HoldsList C rd σ [.atom a] X kret ↔ a.Holds rd σ ∧ X := Iff.rfl

theorem readsAt_ext {p : E} {xs ys : List E} (hl : xs.length = ys.length)
    (hx : ReadsAt rd p xs) (hy : ReadsAt rd p ys) : xs = ys :=
  List.ext_getElem hl fun k h1 h2 ↦ loadHolds_unique (hx k h1) (hy k h2)

/-! ## The window table -/

set_option maxRecDepth 100000 in
/-- `tabs = g_squares · g^WIN_TAB_AT`'s word. -/
theorem vsWinWord_eq : vsWinWord = gen ^ winTabAt := by
  rw [vsWinWord, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound winTabAt; omega)]
  congr 1

/-- `tabs` into `d`: `g_squares · g^WIN_TAB_AT`. -/
theorem vsTabsT_holds {c d : ℕ} {X : Prop}
    (h : Stmt.HoldsList C rd σ (vsTabsT c d) X kret) : σ (.n d) = σ (.n 4) * gen ^ winTabAt ∧ X := by
  simp only [vsTabsT, vsConst, vsMul, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hc, hm, hX⟩ := h
  exact ⟨by rw [hm, hc, vsWinWord_eq], hX⟩

/-! ## The seed -/

/-- The seed's `KECCAK` atom. -/
abbrev vsSeedAtom : Atom :=
  .keccak [.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8] (.n 8) (vsRun 10 3) 0 seedFlags

/-- The head: the padding run, the seed's atom. -/
theorem vsHeadT_holds (h : Stmt.HoldsList C rd σ vsHeadT next kret) :
    PadRunOk σ 7 ∧ vsSeedAtom.Holds rd σ ∧ next := by
  rw [vsHeadT, holdsList_append, holdsList_append] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hp, hk, -, -, -, hn⟩ := (holds_padRunT 7 _ _).1 h
  exact ⟨hp, hk, hn⟩

/-- **The seed**, on a table's reader: the four cells are two digests' halves, and the token the
atom writes names the seed state. -/
theorem vs_seed (hf : rd.free = false) (hpad : PadRunOk σ 7) (hk : vsSeedAtom.Holds rd σ) :
    ∃ iv pi : Digest256, (σ (.n 2), σ (.n 3)) = digestHalves iv ∧
      (σ (.n 0), σ (.n 1)) = digestHalves pi ∧
      rd.TokenOf (σ (.n 12)) (keccakF1600 (seedInput iv pi)) := by
  obtain ⟨-, -, hK⟩ := hk
  obtain ⟨p, hp, hK⟩ := hK.resolve_left (by rw [hf]; decide)
  obtain ⟨-, h8, h9⟩ := hpad
  refine ⟨digestFromHalves (σ (.n 2), σ (.n 3)), digestFromHalves (σ (.n 0), σ (.n 1)),
    (digestScalars_digestOfScalars _).symm, (digestScalars_digestOfScalars _).symm, ?_⟩
  have ht := hK.tokenOf_more hp rfl
  have hcells : withImmediate (cells9 (([.n 2, .n 3, .n 0, .n 1, .n 8, .n 8, .n 8, .n 9, .n 8] :
      List V).map σ)) (K.ofBits 0) = Keccak.blockMsg [σ (.n 2), σ (.n 3), σ (.n 0), σ (.n 1)] := by
    rw [Keccak.withImmediate_zero]
    funext c
    fin_cases c <;> simp [cells9, Keccak.blockMsg, h8, h9]
  have hseed := Keccak.absorbChunks_seed (digestFromHalves (σ (.n 2), σ (.n 3)))
    (digestFromHalves (σ (.n 0), σ (.n 1)))
  rw [digestScalars_digestOfScalars, digestScalars_digestOfScalars] at hseed
  rw [Keccak.absorbChunks, Keccak.absorbChunks, Keccak.absorbBlock_take, Keccak.absorbBlock_eq] at hseed
  rw [hK.out_fresh (by decide) (by decide) (odd := false) (by decide) hcells, Keccak.absorbBlock_eq] at ht
  have e : keccakF1600 (Keccak.xorRate zeroState
      (Keccak.blockBytes false [σ (.n 2), σ (.n 3), σ (.n 0), σ (.n 1)])) =
      keccakF1600 (seedInput (digestFromHalves (σ (.n 2), σ (.n 3)))
        (digestFromHalves (σ (.n 0), σ (.n 1)))) := by
    rw [← hseed]
    rfl
  rw [← e]
  exact ht

/-! ## The announced words -/

/-- The stream word at offset `off` read into `b`, packed (`fs_next`). -/
def WordAt (rd : Reader) (σ : Val) (off b : ℕ) : Prop :=
  LoadHolds rd (σ (.n 13)) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve

theorem vsRead_holds {k : ℕ} {X : Prop} (h : Stmt.HoldsList C rd σ (vsRead k) X kret) :
    WordAt rd σ k (vsRB k) ∧ (1 ≤ k → k ≤ Tables.nTables → LoadHolds rd (σ (.n 14)) (k - 1) (σ (.n (vsRB k)))) ∧
      X := by
  rw [vsRead, holdsList_append, holds_fsNextT] at h
  obtain ⟨hw, h⟩ := h
  split at h
  · obtain ⟨hl, hX⟩ := holds_ld1.1 h
    exact ⟨hw, fun _ _ ↦ hl, hX⟩
  · rename_i hn
    exact ⟨hw, fun h1 h2 ↦ absurd (And.intro h1 h2) hn, h⟩

/-- The two permutations' message words. -/
def vsMsgs (σ : Val) (i : ℕ) : List E := (vsRateOf i ++ [V.n 8]).map σ

theorem vsReadsT_holds (h : Stmt.HoldsList C rd σ vsReadsT next kret) :
    (∀ k < 8, WordAt rd σ k (vsRB k)) ∧
      (∀ k < Tables.nTables, LoadHolds rd (σ (.n 14)) k (σ (.n (vsRB (k + 1))))) ∧
      PermR rd (σ (.n 12)) (vsMsgs σ 0) (σ (.n 27)) (σ (.n 28)) (σ (.n 29)) ∧ next := by
  rw [vsReadsT, show (List.range 4).flatMap vsRead = vsRead 0 ++ (vsRead 1 ++ (vsRead 2 ++ vsRead 3))
      by simp [List.range_succ],
    show (List.range 4).flatMap (fun k ↦ vsRead (4 + k)) =
      vsRead 4 ++ (vsRead 5 ++ (vsRead 6 ++ vsRead 7)) by simp [List.range_succ]] at h
  simp only [holdsList_append, List.append_assoc] at h
  obtain ⟨w0, -, h⟩ := vsRead_holds h
  obtain ⟨w1, r1, h⟩ := vsRead_holds h
  obtain ⟨w2, r2, h⟩ := vsRead_holds h
  obtain ⟨w3, r3, h⟩ := vsRead_holds h
  obtain ⟨p0, h⟩ := (holds_permA (by rfl) _ _).1 h
  obtain ⟨w4, r4, h⟩ := vsRead_holds h
  obtain ⟨w5, r5, h⟩ := vsRead_holds h
  obtain ⟨w6, r6, h⟩ := vsRead_holds h
  obtain ⟨w7, -, hn⟩ := vsRead_holds h
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, p0, hn⟩
  · interval_cases k
    exacts [w0, w1, w2, w3, w4, w5, w6, w7]
  · change k < 6 at hk
    interval_cases k
    · exact r1 le_rfl (by decide)
    · exact r2 (by decide) (by decide)
    · exact r3 (by decide) (by decide)
    · exact r4 (by decide) (by decide)
    · exact r5 (by decide) (by decide)
    · exact r6 (by decide) (by decide)

/-- The eight announced words' values. -/
def vsWords (σ : Val) : List E := (List.range 8).map fun k ↦ σ (.n (vsRB k))

theorem vsMsgs_eq (hw : ∀ k < 8, WordAt rd σ k (vsRB k)) (hz : σ (.n 8) = 0) {i : ℕ} (hi : i < 2) :
    vsMsgs σ i = tagMsgs (((vsWords σ).drop (4 * i)).take 4 |>.map (·, dsObserve)) := by
  have hc := fun k hk ↦ (hw k hk).2
  obtain ⟨a0, b0⟩ : σ (.n 16) = σ (.n 15) ∧ σ (.n 17) = word 0 dsObserve := hc 0 (by decide)
  obtain ⟨a1, b1⟩ : σ (.n 19) = σ (.n 18) ∧ σ (.n 20) = word 0 dsObserve := hc 1 (by decide)
  obtain ⟨a2, b2⟩ : σ (.n 22) = σ (.n 21) ∧ σ (.n 23) = word 0 dsObserve := hc 2 (by decide)
  obtain ⟨a3, b3⟩ : σ (.n 25) = σ (.n 24) ∧ σ (.n 26) = word 0 dsObserve := hc 3 (by decide)
  obtain ⟨a4, b4⟩ : σ (.n 31) = σ (.n 30) ∧ σ (.n 32) = word 0 dsObserve := hc 4 (by decide)
  obtain ⟨a5, b5⟩ : σ (.n 34) = σ (.n 33) ∧ σ (.n 35) = word 0 dsObserve := hc 5 (by decide)
  obtain ⟨a6, b6⟩ : σ (.n 37) = σ (.n 36) ∧ σ (.n 38) = word 0 dsObserve := hc 6 (by decide)
  obtain ⟨a7, b7⟩ : σ (.n 40) = σ (.n 39) ∧ σ (.n 41) = word 0 dsObserve := hc 7 (by decide)
  interval_cases i
  · show [σ (.n 16), σ (.n 17), σ (.n 19), σ (.n 20), σ (.n 22), σ (.n 23), σ (.n 25), σ (.n 26),
      σ (.n 8)] = _
    rw [a0, b0, a1, b1, a2, b2, a3, b3, hz]
    rfl
  · show [σ (.n 31), σ (.n 32), σ (.n 34), σ (.n 35), σ (.n 37), σ (.n 38), σ (.n 40), σ (.n 41),
      σ (.n 8)] = _
    rw [a4, b4, a5, b5, a6, b6, a7, b7, hz]
    rfl

/-- **The announced words absorbed**, on a table's reader: from the seed's token naming `S`, the
first permutation's token names the state of `absorbAll` of the eight words, the last four
waiting. -/
theorem vs_reads (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    (hw : ∀ k < 8, WordAt rd σ k (vsRB k)) (hz : σ (.n 8) = 0)
    (p0 : PermR rd (σ (.n 12)) (vsMsgs σ 0) (σ (.n 27)) (σ (.n 28)) (σ (.n 29)))
    {S : KeccakState} (ht : rd.TokenOf (σ (.n 12)) S) :
    rd.TokenOf (σ (.n 29)) ((⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve).state ∧
      ((⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve).pend =
        ((vsWords σ).drop 4).map (·, dsObserve) := by
  rw [vsMsgs_eq hw hz (by decide)] at p0
  have hm : MsgR rd (((vsWords σ).take 4).map (·, dsObserve)) (σ (.n 12)) (σ (.n 27)) (σ (.n 28))
      (σ (.n 29)) := p0
  obtain ⟨-, -, hT⟩ := MsgR.sound hf hrows hm ht
  have e : (⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve =
      ⟨(⟨S, []⟩ : Fs).absorbPairs (((vsWords σ).take 4).map (·, dsObserve)) |>.perm,
        ((vsWords σ).drop 4).map (·, dsObserve)⟩ := by
    simp [vsWords, vsRB, List.range_succ, Fs.absorbAll, Fs.absorbPairs, Fs.absorb, rateScalars]
  rw [e]
  exact ⟨hT, rfl⟩

/-! ## The root -/

theorem vsRootsT_holds (h : Stmt.HoldsList C rd σ vsRootsT next kret) :
    PermR rd (σ (.n 29)) (vsMsgs σ 1) (σ (.n 194)) (σ (.n 195)) (σ (.n 196)) ∧
      WordAt rd σ 8 197 ∧ WordAt rd σ 9 200 ∧ next := by
  rw [vsRootsT, holdsList_append, holds_cons1] at h
  obtain ⟨p1, h⟩ := (holds_permA (by rfl) _ _).1 h
  rw [holds_fsNextT, holds_fsNextT] at h
  exact ⟨p1, h⟩

/-! ## Memory sizes -/

/-- A memory image holding `xs` at one pointer has at least `|xs|` words. -/
theorem mem_size_le {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {p : E} {xs : List E}
    (h : ReadsAt L.read p xs) : xs.length ≤ 2 ^ 32 := by
  by_contra hlt
  have hb := mem_size_big hκ L (n := 2 ^ 32 + 1) (by norm_num)
    (fun j hj ↦ ⟨xs[j]'(by omega), h j (by omega)⟩)
  have : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hκ
  omega

/-- The window table at `g_squares·g^WIN_TAB_AT` gives the memory at least `2^11` words. -/
theorem winTab_kappa {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) {q : E} (h : ExpWinTab L.read q) :
    winTabBits ≤ κ := by
  have hs := mem_size hκ L (p := q * gen ^ winTabAt) (n := 2 ^ winTabBits) (by norm_num)
    (fun j hj ↦ ⟨_, by rw [loadHolds_mul_gen_pow]; exact h j hj⟩)
  by_contra hlt
  have : 2 ^ κ < 2 ^ winTabBits := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

end
end LeanVM.Guest.B1.VerifySub
