/-
  LeanVM.Guest.B1.VerifySub.Front

  `verify_sub`'s front sections: the seed, the announced words, the root's words, and the lemmas
  every section uses.
-/

module

import LeanVM.Guest.B1.Common.MemSize
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.Value.KeccakSponge
import LeanVM.Guest.Value.KeccakLayout
import LeanVM.Guest.Value.KeccakConst
import LeanVM.Semantics.KeccakCells
public import LeanVM.Guest.Word
public import LeanVM.Guest.B1.Tables.Perms
public import LeanVM.Protocol.KeccakHash
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The front of `verify_sub`

* `vsHeadT_holds`, `vs_seed`: the seed's `KECCAK` (`keccak_cells([iv_0, iv_1, pi_0, pi_1], sp,
  final=0)`, over the zero state): its output run is a run of `keccakF (seedInput iv pi)`, the
  digests read off the four cells;
* `vsReadsT_holds`, `vs_reads`: the eight announced words read from the stream; from the seed's
  run, the first permutation's run is the sponge `absorbAll` of them, the last four waiting;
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
    (h : Stmt.HoldsList C rd σ (vsTabsT c d) X kret) : σ (.n d) = σ (.n (val% «verify_sub» "g_squares")) * gen ^ winTabAt ∧ X := by
  simp only [vsTabsT, vsConst, vsMul, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hc, hm, hX⟩ := h
  exact ⟨by rw [hm, hc, vsWinWord_eq], hX⟩

/-! ## The seed -/

/-- The seed's permutation's read values: the IV's and the public input's cells, zeros. -/
abbrev vsSeedIns : List V := [.n (val% «verify_sub» "iv_0"), .n (val% «verify_sub» "iv_1"), .n (val% «verify_sub» "pi_0"), .n (val% «verify_sub» "pi_1"), .n (val% «verify_sub» "s3#0[1]"), .n (val% «verify_sub» "s3#0[2]"), .n (val% «verify_sub» "s3#0[3]"), .n (val% «verify_sub» "s3#0[4]"), .n (val% «verify_sub» "s3#0[1]"), .n (val% «verify_sub» "s3#0[1]"), .n (val% «verify_sub» "s3#0[2]"), .n (val% «verify_sub» "s3#0[3]"), .n (val% «verify_sub» "s3#0[4]")]

/-- The head: the padding run, the seed's permutation. -/
theorem vsHeadT_holds (h : Stmt.HoldsList C rd σ vsHeadT next kret) :
    PadRunOk σ 7 ∧ Tables.PermHolds σ vsSeedIns 12 ∧ (∀ v ∈ vsSeedIns, (σ v).limb 2 = 0) ∧ next := by
  rw [vsHeadT, holdsList_append, holdsList_append] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hp, h⟩ := (holds_padRunT 7 _ _).1 h
  rw [holds_cons1] at h
  have hl := Tables.permLimbs_of (by simp) h
  obtain ⟨hk, -, -, -, hn⟩ := Tables.permHolds_of (by simp) h
  exact ⟨hp, hk, hl, hn⟩

/-- Thirteen cells holding two digests' halves, then zeros, hold the seed input. -/
theorem stateOfCells_seed (iv pi : Digest256) :
    stateOfCells (fun c : Fin 13 ↦ [(digestHalves iv).1, (digestHalves iv).2, (digestHalves pi).1,
      (digestHalves pi).2, 0, 0, 0, 0, 0, 0, 0, 0, 0].getD c.val 0) false = Compile.seedInput iv pi := by
  rw [stateOfCells_eq_ofFn, Keccak.seedInput_eq]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  interval_cases i <;> simp [cellLane, digestHalves, LeanVM.Semantics.laneCell,
    LeanVM.Semantics.laneLimb, limb_zero]

/-- **The seed**: the four cells are two digests' halves, and the permutation's output run is a
run of the seed state. -/
theorem vs_seed (hpad : PadRunOk σ 7) (hk : Tables.PermHolds σ vsSeedIns 12)
    (hl : ∀ v ∈ vsSeedIns, (σ v).limb 2 = 0) :
    ∃ iv pi : Digest256, (σ (.n (val% «verify_sub» "iv_0")), σ (.n (val% «verify_sub» "iv_1"))) = digestHalves iv ∧
      (σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1"))) = digestHalves pi ∧
      RunOf σ (vRun 12 13) (keccakF1600 (Compile.seedInput iv pi)) := by
  obtain ⟨-, h8, h9, h10, h11⟩ := hpad
  have hins : vsSeedIns.map σ = [σ (.n (val% «verify_sub» "iv_0")), σ (.n (val% «verify_sub» "iv_1")), σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1")), 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    have h8' : σ (.n (val% «verify_sub» "s3#0[1]")) = 0 := h8
    have h9' : σ (.n (val% «verify_sub» "s3#0[2]")) = 0 := h9
    have h10' : σ (.n (val% «verify_sub» "s3#0[3]")) = 0 := h10
    have h11' : σ (.n (val% «verify_sub» "s3#0[4]")) = 0 := h11
    simp [vsSeedIns, h8', h9', h10', h11']
  refine ⟨digestFromHalves (σ (.n (val% «verify_sub» "iv_0")), σ (.n (val% «verify_sub» "iv_1"))), digestFromHalves (σ (.n (val% «verify_sub» "pi_0")), σ (.n (val% «verify_sub» "pi_1"))),
    (digestScalars_digestOfScalars _ (hl _ (by simp)) (hl _ (by simp))).symm,
    (digestScalars_digestOfScalars _ (hl _ (by simp)) (hl _ (by simp))).symm, ?_⟩
  refine runOf_of_holds (by simp) fun c ↦ ?_
  rw [hk c, permOf, hins, ← stateOfCells_seed,
    digestScalars_digestOfScalars _ (hl _ (by simp)) (hl _ (by simp)),
    digestScalars_digestOfScalars _ (hl _ (by simp)) (hl _ (by simp))]
  rfl

/-! ## The announced words -/

/-- The stream word at offset `off` read into `b`, packed (`fs_next`). -/
def WordAt (rd : Reader) (σ : Val) (off b : ℕ) : Prop :=
  LoadHolds rd (σ (.n (val% «verify_sub» "stream"))) off (σ (.n b)) ∧ FsPackOk σ (.n b) (b + 1) dsObserve

theorem vsRead_holds {k : ℕ} {X : Prop} (h : Stmt.HoldsList C rd σ (vsRead k) X kret) :
    WordAt rd σ k (vsRB k) ∧ (1 ≤ k → k ≤ Tables.nTables → LoadHolds rd (σ (.n (val% «verify_sub» "table_rows"))) (k - 1) (σ (.n (vsRB k)))) ∧
      X := by
  rw [vsRead, holdsList_append, holds_fsNextT] at h
  obtain ⟨hw, h⟩ := h
  split at h
  · obtain ⟨hl, hX⟩ := holds_ld1.1 h
    exact ⟨hw, fun _ _ ↦ hl, hX⟩
  · rename_i hn
    exact ⟨hw, fun h1 h2 ↦ absurd (And.intro h1 h2) hn, h⟩

theorem vsReadsT_holds (h : Stmt.HoldsList C rd σ vsReadsT next kret) :
    (∀ k < 8, WordAt rd σ k (vsRB k)) ∧
      (∀ k < Tables.nTables, LoadHolds rd (σ (.n (val% «verify_sub» "table_rows"))) k (σ (.n (vsRB (k + 1))))) ∧
      Tables.PermHolds σ (vsRateOf 0 ++ vRun 20 5) 63 ∧ (∀ v ∈ vsRateOf 0, (σ v).limb 2 = 0) ∧
      next := by
  rw [vsReadsT, show (List.range 4).flatMap vsRead = vsRead 0 ++ (vsRead 1 ++ (vsRead 2 ++ vsRead 3))
      by simp [List.range_succ],
    show (List.range 4).flatMap (fun k ↦ vsRead (4 + k)) =
      vsRead 4 ++ (vsRead 5 ++ (vsRead 6 ++ vsRead 7)) by simp [List.range_succ]] at h
  simp only [holdsList_append, List.append_assoc] at h
  obtain ⟨w0, -, h⟩ := vsRead_holds h
  obtain ⟨w1, r1, h⟩ := vsRead_holds h
  obtain ⟨w2, r2, h⟩ := vsRead_holds h
  obtain ⟨w3, r3, h⟩ := vsRead_holds h
  have z0 := Tables.permLimbs_of (by simp [vsRateOf]) h
  obtain ⟨p0, h⟩ := Tables.permHolds_of (by simp [vsRateOf]) h
  obtain ⟨w4, r4, h⟩ := vsRead_holds h
  obtain ⟨w5, r5, h⟩ := vsRead_holds h
  obtain ⟨w6, r6, h⟩ := vsRead_holds h
  obtain ⟨w7, -, hn⟩ := vsRead_holds h
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, p0, fun v hv ↦ z0 v (List.mem_append_left _ hv), hn⟩
  · interval_cases k
    exacts [w0, w1, w2, w3, w4, w5, w6, w7]
  · change k < 6 at hk
    interval_cases k
    · exact r1 le_rfl (by native_decide)
    · exact r2 (by native_decide) (by native_decide)
    · exact r3 (by native_decide) (by native_decide)
    · exact r4 (by native_decide) (by native_decide)
    · exact r5 (by native_decide) (by native_decide)
    · exact r6 (by native_decide) (by native_decide)

/-- The eight announced words' values. -/
def vsWords (σ : Val) : List E := (List.range 8).map fun k ↦ σ (.n (vsRB k))

/-- The announced words `4 i .. 4 i + 3`, waiting. -/
def vsChunk (σ : Val) (i : ℕ) : List (E × ℕ) := (((vsWords σ).drop (4 * i)).take 4).map (·, dsObserve)

/-- The rate cells of announced words `4 i .. 4 i + 3` are the rate of the four waiting, the cells
being `KECCAK` cells. -/
theorem vsRateOf_eq (hw : ∀ k < 8, WordAt rd σ k (vsRB k)) {i : ℕ} (hi : i < 2)
    (hz : ∀ v ∈ vsRateOf i, (σ v).limb 2 = 0) :
    (vsRateOf i).map σ = rateOf (vsChunk σ i) := by
  have hc : ∀ j < 4, (σ (.n (vsRB (4 * i + j) + 6)), σ (.n (vsRB (4 * i + j) + 8))) =
      Keccak.scalarCells (σ (.n (vsRB (4 * i + j)))) dsObserve := fun j hj ↦
    fsPackT_cells (hw _ (by omega)).2
      (hz _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_self⟩))
  rw [← tagRate_eq _ (by simp [vsChunk])]
  interval_cases i <;>
  · simp only [vsRateOf, vsChunk, vsWords, tagRate, pendCells, List.range_succ, List.range_zero,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.drop, List.take, List.cons_append, List.length_cons, List.length_nil]
    rw [← hc 0 (by native_decide), ← hc 1 (by native_decide), ← hc 2 (by native_decide), ← hc 3 (by native_decide)]
    rfl

/-- **The announced words absorbed**: from the seed's run, a run of `S`, the first permutation's run
is a run of the state of `absorbAll` of the eight words, the last four waiting. -/
theorem vs_reads (hw : ∀ k < 8, WordAt rd σ k (vsRB k))
    (p0 : Tables.PermHolds σ (vsRateOf 0 ++ vRun 20 5) 63) (z0 : ∀ v ∈ vsRateOf 0, (σ v).limb 2 = 0)
    {S : KeccakState} (hS : RunOf σ (vRun 12 13) S) :
    RunOf σ (vRun 63 13) ((⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve).state ∧
      ((⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve).pend = vsChunk σ 1 := by
  have hr := Tables.perm_next_of (b := 12) (vsRateOf_eq hw (i := 0) (by native_decide) z0) hS p0
  have e : (⟨S, []⟩ : Fs).absorbAll (vsWords σ) dsObserve =
      ⟨(⟨S, vsChunk σ 0⟩ : Fs).perm, vsChunk σ 1⟩ := by
    simp [vsWords, vsChunk, vsRB, List.range_succ, Fs.absorbAll, Fs.absorb, rateScalars]
  rw [e]
  exact ⟨hr, rfl⟩

/-! ## The root -/

/-- A root half at stream offset `off` read into `b`, packed as a cell (`fs_next_cell`). -/
def HalfAt (rd : Reader) (σ : Val) (off b : ℕ) : Prop :=
  LoadHolds rd (σ (.n (val% «verify_sub» "stream"))) off (σ (.n b)) ∧ FsPackCellOk σ (.n b) (b + 1) dsObserve

theorem vsRootsT_holds (h : Stmt.HoldsList C rd σ vsRootsT next kret) :
    Tables.PermHolds σ (vsRateOf 1 ++ vRun 71 5) 318 ∧ (∀ v ∈ vsRateOf 1, (σ v).limb 2 = 0) ∧
      HalfAt rd σ 8 331 ∧ HalfAt rd σ 9 334 ∧ next := by
  rw [vsRootsT, holdsList_append, holds_cons1] at h
  have z1 := Tables.permLimbs_of (by simp [vsRateOf]) h
  obtain ⟨p1, h⟩ := Tables.permHolds_of (by simp [vsRateOf]) h
  rw [holds_fsNextCellT, holds_fsNextCellT] at h
  exact ⟨p1, fun v hv ↦ z1 v (List.mem_append_left _ hv), h⟩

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
