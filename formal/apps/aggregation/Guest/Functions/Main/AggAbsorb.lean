/-
  Guest.Functions.Main.AggAbsorb

  `aggregate_claims`' absorbing loop (`aggregate_claims_loop0`): one child's words absorbed into the
  batching's sponge, row by row.
-/

module

public import Guest.Functions.Main.AggFs
public import Guest.Functions.FiatShamir.Steps
public import Guest.Functions.Digest.Steps
import Guest.Functions.Common.Vc
import Guest.Functions.Common.Find
import Guest.Vc
import Common.KernelRfl
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `aggregate_claims_loop0`: the children's words

`aggregate_claims` (`guests/lean_ethereum.py`) keeps the batching's sponge in rows of nine words
(`absorb`, `RowR`: a pointer naming its state, then four waiting scalars' rate cells). Iteration
`x = g^c` (`aggregate_claims_loop0`) permutes row `c`'s four waiting scalars over the five words
loaded through its pointer, writes the child's pointers `child_fresh·x^24`,
`child_carried·x^24` into the tables `lf`, `lc`, absorbs
the child's `52` words (its public input's two cells at `child_pi·x^2`, its fresh claim's `24` cells,
its carried claim's `24`, then two zeros) in twelve more permutations, and writes row `c + 1`, the
last four words waiting and a pointer to the last state's run (`fs_store`) first (`l25_step`,
`L25Step`).

`vc` computes its body's condition: the row's nine words read, its permutation from the five
words loaded through its pointer (`PermFrom`), the pointers stored, twelve blocks of four words read
and permuted (`L25Blocks`), the last block and the next row (`L25Tail`, the last run's address
`RetRun`), the loop's next call. `L25V` is that condition, which the kernel compares with
the computed one (`l25_iff`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open LeanVM.Protocol Snark.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.Digest
open Common

@[expose] public section

/-! ## The condition -/

/-- `x^9` as the loop computes it. -/
def p9 (x : E) : E := x * x * (x * x) * (x * x * (x * x)) * x

/-- `x^24` as the loop computes it. -/
def p24 (x : E) : E :=
  x * x * x * (x * x * x) * (x * x * x * (x * x * x)) *
    (x * x * x * (x * x * x) * (x * x * x * (x * x * x)))

theorem p9_eq (x : E) : p9 x = x ^ 9 := by unfold p9; ring

theorem p24_eq (x : E) : p24 x = x ^ 24 := by unfold p24; ring

/-- Where word `w < 50` of the child at `x` is read: its public input's two cells at
`child_pi·x^2`, its fresh claim's `24` at `child_fresh·x^24`, its carried claim's `24` at
`child_carried·x^24`. -/
def l25Src (cpi cf cc x : E) (w : ℕ) : E × ℕ :=
  if w < 2 then (cpi * (x * x), w) else if w < 26 then (cf * p24 x, w - 2) else (cc * p24 x, w - 26)

/-- `n` blocks of four words from block `k`, each read at `src` and permuted over the cells
`8..12` of the state `S` before it, then `K` of the last state, as `vc` computes them. -/
def L25Blocks (rd : Reader) (src : ℕ → E × ℕ) (K : KeccakState → Prop) : ℕ → ℕ → KeccakState → Prop
  | _, 0, S => K S
  | k, n + 1, S =>
    ∃ a, LoadHolds rd (src (4 * k)).1 (src (4 * k)).2 a ∧
    ∃ b, LoadHolds rd (src (4 * k + 1)).1 (src (4 * k + 1)).2 b ∧
    ∃ c, LoadHolds rd (src (4 * k + 2)).1 (src (4 * k + 2)).2 c ∧
    ∃ e, LoadHolds rd (src (4 * k + 3)).1 (src (4 * k + 3)).2 e ∧
      L25Blocks rd src K (k + 1) n (keccakF1600 (stateOfCells (cells13
        (tagRate [(a, dsObserve), (b, dsObserve), (c, dsObserve), (e, dsObserve)] ++ capOf S)) false))

/-- The last block's two words read, the next row written (the address of the last state's run,
then the four waiting scalars' cells), the loop's next call. -/
def L25Tail (rd : Reader) (d : ℕ) (x N absorb cf lf cc lc cpi : E) (S : KeccakState) : Prop :=
  ∃ a, LoadHolds rd (cc * p24 x) 22 a ∧ ∃ b, LoadHolds rd (cc * p24 x) 23 b ∧
    RetRun rd S fun q ↦
    LoadHolds rd (absorb * p9 x) 9 q ∧ LoadHolds rd (absorb * p9 x) 10 a ∧
    LoadHolds rd (absorb * p9 x) 11 (word 0 1) ∧ LoadHolds rd (absorb * p9 x) 12 b ∧
    LoadHolds rd (absorb * p9 x) 13 (word 0 1) ∧ LoadHolds rd (absorb * p9 x) 14 0 ∧
    LoadHolds rd (absorb * p9 x) 15 (word 0 1) ∧ LoadHolds rd (absorb * p9 x) 16 0 ∧
    LoadHolds rd (absorb * p9 x) 17 (word 0 1) ∧ IsInK (x * gen + N) ∧
    (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «aggregate_claims_loop0»
      [x * gen, N, absorb, cf, lf, cc, lc, cpi] []) ∧ True

/-- **An iteration of `aggregate_claims_loop0` at depth `d + 1`**, as `vc` computes it: row `c`'s
pointer and rate cells read, its permutation from the five words loaded through the pointer, the
pointers stored, twelve blocks, the tail. -/
def L25V (rd : Reader) (d : ℕ) (x N absorb cf lf cc lc cpi : E) : Prop :=
  ∃ q, LoadHolds rd (absorb * p9 x) 0 q ∧
  ∃ r0, LoadHolds rd (absorb * p9 x) 1 r0 ∧ ∃ r1, LoadHolds rd (absorb * p9 x) 2 r1 ∧
  ∃ r2, LoadHolds rd (absorb * p9 x) 3 r2 ∧ ∃ r3, LoadHolds rd (absorb * p9 x) 4 r3 ∧
  ∃ r4, LoadHolds rd (absorb * p9 x) 5 r4 ∧ ∃ r5, LoadHolds rd (absorb * p9 x) 6 r5 ∧
  ∃ r6, LoadHolds rd (absorb * p9 x) 7 r6 ∧ ∃ r7, LoadHolds rd (absorb * p9 x) 8 r7 ∧
  PermFrom rd q [r0, r1, r2, r3, r4, r5, r6, r7] none fun S ↦
    LoadHolds rd (lf * x) 0 (cf * p24 x) ∧ LoadHolds rd (lc * x) 0 (cc * p24 x) ∧
    L25Blocks rd (l25Src cpi cf cc x) (L25Tail rd d x N absorb cf lf cc lc cpi) 0 12 S

/-- **An iteration of `aggregate_claims_loop0` is its condition.** -/
theorem l25_iff (rd : Reader) (d : ℕ) (x N absorb cf lf cc lc cpi : E) :
    coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop0» [x, N, absorb, cf, lf, cc, lc, cpi] [] ↔
      L25V rd d x N absorb cf lf cc lc cpi := by
  rw [Functions.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «aggregate_claims_loop0»)
    (f := fn% «aggregate_claims_loop0») (by kernel_rfl) (by kernel_rfl))]
  vc [Functions.word_gen, word_zero, word_one]
  kernel_rfl

/-! ## Its meaning -/

/-- Word `w` of the child at `x`: the memory's at its source (`l25Src`), zero from `50`. -/
noncomputable def l25Word (rd : Reader) (cpi cf cc x : E) (w : ℕ) : E :=
  if w < 50 then memAt rd (l25Src cpi cf cc x w).1 (l25Src cpi cf cc x w).2 else 0

/-- The child's `52` words. -/
noncomputable def l25Words (rd : Reader) (cpi cf cc x : E) : List E :=
  (List.range 52).map (l25Word rd cpi cf cc x)

/-- Block `j` of the child's words. -/
noncomputable def l25Blk (rd : Reader) (cpi cf cc x : E) (j : ℕ) : List E :=
  (List.range 4).map fun c ↦ l25Word rd cpi cf cc x (4 * j + c)

theorem l25Words_eq (rd : Reader) (cpi cf cc x : E) :
    l25Words rd cpi cf cc x = ((List.range' 0 12).map (l25Blk rd cpi cf cc x)).flatten ++
      [l25Word rd cpi cf cc x 48, l25Word rd cpi cf cc x 49, 0, 0] := rfl

variable {rd : Reader}

/-- A block's words, read at their sources, are the child's block. -/
theorem l25Blk_eq {cpi cf cc x : E} {k : ℕ} (hk : 4 * k + 3 < 50) {a b c e : E}
    (ha : LoadHolds rd (l25Src cpi cf cc x (4 * k)).1 (l25Src cpi cf cc x (4 * k)).2 a)
    (hb : LoadHolds rd (l25Src cpi cf cc x (4 * k + 1)).1 (l25Src cpi cf cc x (4 * k + 1)).2 b)
    (hc : LoadHolds rd (l25Src cpi cf cc x (4 * k + 2)).1 (l25Src cpi cf cc x (4 * k + 2)).2 c)
    (he : LoadHolds rd (l25Src cpi cf cc x (4 * k + 3)).1 (l25Src cpi cf cc x (4 * k + 3)).2 e) :
    l25Blk rd cpi cf cc x k = [a, b, c, e] := by
  have hw : ∀ i < 4, l25Word rd cpi cf cc x (4 * k + i) =
      memAt rd (l25Src cpi cf cc x (4 * k + i)).1 (l25Src cpi cf cc x (4 * k + i)).2 :=
    fun i hi ↦ ite_pos' (by omega)
  simp only [l25Blk, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), Nat.add_zero,
    memAt_of_load ha, memAt_of_load hb, memAt_of_load hc, memAt_of_load he]

/-- **Blocks of words read and permuted**: from block `k`, `K` of the chain of the blocks'
permutations on the words at their sources. -/
theorem l25Blocks_sound {cpi cf cc x : E} {K : KeccakState → Prop} :
    ∀ {n k : ℕ} {S : KeccakState}, 4 * (k + n) ≤ 50 →
      L25Blocks rd (l25Src cpi cf cc x) K k n S →
      K (blkChain dsObserve ((List.range' k n).map (l25Blk rd cpi cf cc x)) S)
  | 0, _, _, _, h => h
  | n + 1, k, S, hn, ⟨a, ha, b, hb, c, hc, e, he, h⟩ => by
    have h' := l25Blocks_sound (k := k + 1) (by omega) h
    rw [perm_block, ← l25Blk_eq (by omega) ha hb hc he] at h'
    simpa only [List.range'_succ, List.map_cons, blkChain, List.foldl_cons] using h'

/-- **Child `x`'s absorption**: its pointers in the tables `lf`, `lc`; from a row at
`absorb·x^9` carrying a sponge with four waiting scalars, the row after it carries the sponge after
the child's words. -/
def L25Step (rd : Reader) (absorb cf lf cc lc cpi x : E) : Prop :=
  LoadHolds rd (lf * x) 0 (cf * x ^ 24) ∧ LoadHolds rd (lc * x) 0 (cc * x ^ 24) ∧
  ∀ st : Fs, RowR rd (absorb * x ^ 9) st →
    RowR rd (absorb * x ^ 9 * gen ^ 9) (st.absorbAll (l25Words rd cpi cf cc x) dsObserve)

theorem reads8 {p r0 r1 r2 r3 r4 r5 r6 r7 : E}
    (h1 : LoadHolds rd p 1 r0) (h2 : LoadHolds rd p 2 r1) (h3 : LoadHolds rd p 3 r2)
    (h4 : LoadHolds rd p 4 r3) (h5 : LoadHolds rd p 5 r4) (h6 : LoadHolds rd p 6 r5)
    (h7 : LoadHolds rd p 7 r6) (h8 : LoadHolds rd p 8 r7) :
    ReadsAt rd (p * gen) [r0, r1, r2, r3, r4, r5, r6, r7] := by
  intro i hi
  rw [← pow_one gen, loadHolds_mul_gen_pow]
  have hi' : i < 8 := by simpa using hi
  interval_cases i
  exacts [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The eight words after `p`, one at a time. -/
theorem loads8 {p r0 r1 r2 r3 r4 r5 r6 r7 : E} (h : ReadsAt rd (p * gen) [r0, r1, r2, r3, r4, r5, r6, r7]) :
    LoadHolds rd p 1 r0 ∧ LoadHolds rd p 2 r1 ∧ LoadHolds rd p 3 r2 ∧ LoadHolds rd p 4 r3 ∧
      LoadHolds rd p 5 r4 ∧ LoadHolds rd p 6 r5 ∧ LoadHolds rd p 7 r6 ∧ LoadHolds rd p 8 r7 := by
  have H : ∀ k (hk : k < 8), LoadHolds rd p (1 + k) ([r0, r1, r2, r3, r4, r5, r6, r7][k]'(by simpa using hk)) :=
    fun k hk => (loadHolds_mul_gen_pow rd p 1 k _).mp (by rw [pow_one]; exact h k (by simpa using hk))
  exact ⟨H 0 (by omega), H 1 (by omega), H 2 (by omega), H 3 (by omega), H 4 (by omega), H 5 (by omega),
    H 6 (by omega), H 7 (by omega)⟩

/-- **A row's permutation**: from a row at `p` carrying `st`, its rate cells `r` and the five words
loaded through its pointer permute to `st.perm`. -/
theorem row_perm {p q : E} {st : Fs} (hrow : RowR rd p st) (hq : LoadHolds rd p 0 q)
    {r0 r1 r2 r3 r4 r5 r6 r7 : E} (hr : ReadsAt rd (p * gen) [r0, r1, r2, r3, r4, r5, r6, r7])
    {ws : List E} (hw : CapAt rd q ws) :
    keccakF1600 (stateOfCells (cells13 ([r0, r1, r2, r3, r4, r5, r6, r7] ++ ws)) false) = st.perm := by
  obtain ⟨-, ⟨q', hq', hptr⟩, hreads⟩ := hrow
  obtain rfl : q = q' := loadHolds_unique hq hq'
  rw [← readsAt_unique hreads hr (by simp [rateOf]), hw.eq_capOf hptr]
  exact permOf_carried st.state st.pend

/-- **An iteration of `aggregate_claims_loop0`**: child `x`'s absorption, and the next iteration
unless the loop ends. -/
theorem l25_step {d : ℕ} {x N absorb cf lf cc lc cpi : E}
    (h : coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop0» [x, N, absorb, cf, lf, cc, lc, cpi] []) :
    L25Step rd absorb cf lf cc lc cpi x ∧ (x * gen + N ≠ 0 →
      coreProgram.relN rd d fn_idx% «aggregate_claims_loop0» [x * gen, N, absorb, cf, lf, cc, lc, cpi] []) := by
  rw [l25_iff] at h
  obtain ⟨q, hq, r0, h1, r1, h2, r2, h3, r3, h4, r4, h5, r5, h6, r6, h7, r7, h8, w0, g0, w1, g1, w2, g2,
    w3, g3, w4, g4, hlf, hlc, hB⟩ := h
  have hws : CapAt rd q [w0, w1, w2, w3, w4] := capAt_iff.mpr ⟨_, _, _, _, _, rfl, g0, g1, g2, g3, g4⟩
  obtain ⟨a, ha, b, hb, q', hq'K, hst, s9, s10, s11, s12, s13, s14, s15, s16, s17, -, hnext, -⟩ :=
    l25Blocks_sound (k := 0) (by omega) hB
  rw [p24_eq] at hlf hlc
  refine ⟨⟨hlf, hlc, fun st hrow ↦ ?_⟩, hnext⟩
  have hp4 := hrow.1
  rw [← p9_eq] at hrow ⊢
  have hperm := row_perm hrow hq (reads8 h1 h2 h3 h4 h5 h6 h7 h8) hws
  have hlast : [l25Word rd cpi cf cc x 48, l25Word rd cpi cf cc x 49, 0, 0] = [a, b, 0, 0] := by
    rw [show l25Word rd cpi cf cc x 48 = memAt rd (cc * p24 x) 22 from rfl,
      show l25Word rd cpi cf cc x 49 = memAt rd (cc * p24 x) 23 from rfl, memAt_of_load ha,
      memAt_of_load hb]
  rw [l25Words_eq, hlast, absorb_blocks rfl dsObserve hp4 (fun bl hbl ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbl
    simp [l25Blk])]
  refine ⟨rfl, ⟨q', ?_, ?_⟩, ?_⟩
  · rw [loadHolds_mul_gen_pow]
    exact s9
  · rw [← hperm]
    exact (stateAt_iff.mpr ⟨hq'K, hst⟩).ptrOf
  · rw [rateOf_four _ _ rfl]
    intro i hi
    rw [mul_assoc, ← pow_succ, loadHolds_mul_gen_pow]
    have hi' : i < 8 := by simpa using hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append]
    interval_cases i
    exacts [s10, s11, s12, s13, s14, s15, s16, s17]

end
end LeanVM.Guest.Functions.Main
