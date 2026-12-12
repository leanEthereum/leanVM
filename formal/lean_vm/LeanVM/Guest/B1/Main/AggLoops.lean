/-
  LeanVM.Guest.B1.Main.AggLoops

  `aggregate_claims`' loops and `batch_sumcheck__L23`, complete at the honest words.
-/

module

public import LeanVM.Guest.B1.Main.AggAbsorb
public import LeanVM.Guest.B1.Sumcheck.MeaningP
import LeanVM.Guest.B1.Sumcheck.Batch
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import LeanVM.KernelRfl
import Mathlib.Tactic.IntervalCases

/-!
# `aggregate_claims`' callees, completely

A permutation's outputs are the words of the cells it reads, so each holds at the honest words:
the rows hold pointers to the thirteen cells of their sponges' states (`RowAt`).

* `l26_iff`, `l27_iff`: an iteration of `aggregate_claims_loop1` (the records of `bc_chain`) and
  of `aggregate_claims_loop2` (the weights) is its condition, as `vc` computes it.
* `l25_complete`: `aggregate_claims_loop0` from `1` below `g^m`, on rows of the absorbing table
  holding the sponges after the count and each child's words (`RowAt`: a pointer to the cells of
  the state, then the waiting scalars' rate cells) and the children's words.
* `l26_complete`: `aggregate_claims_loop1`, on records `[P c, A c]` that follow the loop's
  recurrence.
* `l27_complete`: `aggregate_claims_loop2`, on weights `W c` that follow the loop's recurrence
  (`eqProd`, the equality factors `x + (1 + r)` multiplied in order).
* `bs_complete`: `batch_sumcheck__L23` from a pointer to a state, on rounds whose words the memory
  holds and whose challenges (`bsRun`'s) it holds at the point, returning a run of its last state
  and `bsRun`'s claim.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## The conditions -/

/-- **An iteration of `aggregate_claims_loop1` at depth `d + 1`**, as `vc` computes it: record `x`
of `bc_chain` (the power `pw`, the running claim `acc`), the next record, the loop's next call. -/
def L26V (rd : Reader) (d : ℕ) (x N ch lf lc lsq lam : E) : Prop :=
  ∃ pw, LoadHolds rd (ch * (x * x)) 0 pw ∧ ∃ pf, LoadHolds rd (lf * x) 0 pf ∧
  ∃ pc, LoadHolds rd (lc * x) 0 pc ∧ LoadHolds rd (ch * (x * x)) 2 (pw * lsq) ∧
  ∃ acc, LoadHolds rd (ch * (x * x)) 1 acc ∧ ∃ fv, LoadHolds rd pf 23 fv ∧
  ∃ cv, LoadHolds rd pc 23 cv ∧ LoadHolds rd (ch * (x * x)) 3 (acc + pw * (fv + lam * cv)) ∧
  IsInK (x * gen + N) ∧
  (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «aggregate_claims_loop1» [x * gen, N, ch, lf, lc, lsq, lam] []) ∧
  True

theorem l26_iff (rd : Reader) (d : ℕ) (x N ch lf lc lsq lam : E) :
    coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop1» [x, N, ch, lf, lc, lsq, lam] [] ↔
      L26V rd d x N ch lf lc lsq lam := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «aggregate_claims_loop1»)
    (f := fn% «aggregate_claims_loop1») (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-- From coordinate `k`, `n` coordinates of the point plus one (`pt1`) and of the claims' points
(`pf`, `pc`) read, the equality factors multiplied into `ef` and `ec`, then `K`. -/
def L27C (rd : Reader) (pt1 pf pc : E) (K : E → E → Prop) : ℕ → ℕ → E → E → Prop
  | _, 0, ef, ec => K ef ec
  | k, n + 1, ef, ec => ∃ a, LoadHolds rd pt1 k a ∧ ∃ b, LoadHolds rd pf k b ∧
      ∃ c, LoadHolds rd pc k c ∧ L27C rd pt1 pf pc K (k + 1) n (ef * (b + a)) (ec * (c + a))

/-- The weight at `x` of `bc_wsum` and the next one, then the loop's next call. -/
def L27Tail (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) (ef ec : E) : Prop :=
  ∃ s, LoadHolds rd (w * x) 0 s ∧ ∃ pw, LoadHolds rd (ch * (x * x)) 0 pw ∧
    LoadHolds rd (w * x) 1 (s + pw * (ef + lam * ec)) ∧ IsInK (x * gen + N) ∧
    (x * gen + N ≠ 0 →
      coreProgram.relN rd d fn_idx% «aggregate_claims_loop2» [x * gen, N, lf, lc, pt1, ch, w, lam] []) ∧ True

/-- **An iteration of `aggregate_claims_loop2` at depth `d + 1`**, as `vc` computes it. -/
def L27V (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) : Prop :=
  ∃ pf, LoadHolds rd (lf * x) 0 pf ∧ ∃ pc, LoadHolds rd (lc * x) 0 pc ∧
  ∃ a, LoadHolds rd pt1 0 a ∧ ∃ b, LoadHolds rd pf 0 b ∧ ∃ c, LoadHolds rd pc 0 c ∧
    L27C rd pt1 pf pc (L27Tail rd d x N lf lc pt1 ch w lam) 1 22 (b + a) (c + a)

theorem l27_iff (rd : Reader) (d : ℕ) (x N lf lc pt1 ch w lam : E) :
    coreProgram.relN rd (d + 1) fn_idx% «aggregate_claims_loop2» [x, N, lf, lc, pt1, ch, w, lam] [] ↔
      L27V rd d x N lf lc pt1 ch w lam := by
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_nth (j := idx% «aggregate_claims_loop2»)
    (f := fn% «aggregate_claims_loop2») (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-! ## The honest words -/

/-- **The row at `p` holds the sponge `s`**: a pointer to the thirteen cells of its state, then
its waiting scalars' rate cells. -/
def RowAt (rd : Reader) (p : E) (s : Fs) : Prop :=
  ∃ q, LoadHolds rd p 0 q ∧ ReadsAt rd q (cellsList s.state) ∧ ReadsAt rd (p * gen) (rateOf s.pend)

/-- The factors `u_j + v_j` for `j` in `range' k n` multiplied into `e`, in order. -/
def eqFold (u v : List E) (k n : ℕ) (e : E) : E :=
  (List.range' k n).foldl (fun e j => e * (u.getD j 0 + v.getD j 0)) e

/-- The equality factors `u_j + v_j` of `u`'s coordinates multiplied in order, from the first. -/
def eqProd (u v : List E) : E := eqFold u v 1 (u.length - 1) (u.getD 0 0 + v.getD 0 0)

variable {rd : Reader}

theorem readsAt_load {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ} (hk : k < ws.length) :
    LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem gen_last_add (m : ℕ) (hm : 0 < m) : gen ^ (m - 1) * gen + gen ^ m = 0 := by
  rw [← pow_succ, Nat.sub_add_cancel hm, e_add_self]

theorem isInK_step (c m : ℕ) : IsInK (gen ^ c * gen + gen ^ m) := by
  rw [← pow_succ]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)

private theorem congr2 {I : ℕ → ℕ → Prop} {a b a' b' : ℕ} (h : I a b) (ha : a = a') (hb : b = b') :
    I a' b' := ha ▸ hb ▸ h

/-- A loop from `1` below `g^m`: its iterations `c < m` at depth `m - c`, each from the next. -/
theorem loop_complete {m : ℕ} (hm0 : 0 < m) {I : ℕ → ℕ → Prop}
    (hstep : ∀ c < m, (c + 1 < m → I (m - (c + 1)) (c + 1)) → I (m - c) c) : I m 0 := by
  have key : ∀ t < m, I (t + 1) (m - 1 - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact congr2 (hstep (m - 1) (by omega) fun h => absurd h (by omega)) (by omega) (by omega)
    | succ t ih =>
      intro ht
      exact congr2 (hstep (m - 1 - (t + 1)) (by omega) fun _ =>
        congr2 (ih (by omega)) (by omega) (by omega)) (by omega) (by omega)
  exact congr2 (key (m - 1) (by omega)) (by omega) (by omega)

/-! ## `aggregate_claims_loop0` -/

/-- Every word of a run of the state's cells is its cell. -/
theorem cells_of_reads {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) :
    ∀ j < 13, ∀ w : E, rd (q.limb 0 * addressOfIndex j) = some w → w = (cellsList S).getD j 0 :=
  fun j hj w hw ↦ by
    have := (hq j (by simpa [cellsList] using hj)).2
    rw [hw] at this
    rw [Option.some.inj this, List.getD_eq_getElem _ _ (by simpa [cellsList] using hj)]

/-- **A run of the state's cells, its address returned**. -/
theorem retRun_of_reads {q : E} {S : KeccakState} {k : E → Prop} (hq : ReadsAt rd q (cellsList S))
    (hk : k q) : RetRun rd S k :=
  ⟨q, (hq 0 (by simp [cellsList])).1, cells_of_reads hq, hk⟩

/-- A run of the state's cells holds its `capOf` at `8..12`. -/
theorem ptrAt_of_reads {q : E} {S : KeccakState} (hq : ReadsAt rd q (cellsList S)) : PtrAt rd q S := by
  intro j hj
  interval_cases j
  exacts [hq 8 (by simp [cellsList]), hq 9 (by simp [cellsList]), hq 10 (by simp [cellsList]),
    hq 11 (by simp [cellsList]), hq 12 (by simp [cellsList])]

/-- **A permutation from a pointer to the state's cells**: the five words loaded through it are its
`capOf`, `KECCAK` cells. -/
theorem permFrom_of_reads {q : E} {S : KeccakState} {rate : List E} {k : KeccakState → Prop}
    (hq : ReadsAt rd q (cellsList S)) (hz : ∀ w ∈ rate, w.limb 2 = 0)
    (hk : k (keccakF1600 (stateOfCells (cells13 (rate ++ capOf S)) false))) : PermFrom rd q rate none k := by
  refine ⟨_, hq 8 (by simp [cellsList]), _, hq 9 (by simp [cellsList]), _, hq 10 (by simp [cellsList]),
    _, hq 11 (by simp [cellsList]), _, hq 12 (by simp [cellsList]), (topsZero_iff _ _).mpr ⟨fun w hw ↦ ?_, hk⟩⟩
  rcases List.mem_append.mp hw with hw | hw
  · exact hz w hw
  · simp only [cellsList, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact cellsOfState_limb2 _ _ _

/-- **Packed blocks read and permuted, completely**: on the words at the sources and their honest
top limbs, `K` of the chain of the blocks' permutations. -/
theorem l25Blocks_complete {cpi cf cc x : E} {K : KeccakState → Prop} :
    ∀ {n k : ℕ} {S : KeccakState}, 4 * (k + n) ≤ 50 →
      (∀ w, 4 * k ≤ w → w < 4 * (k + n) →
        ∃ v, LoadHolds rd (l25Src cpi cf cc x w).1 (l25Src cpi cf cc x w).2 v) →
      K (blkChain dsObserve ((List.range' k n).map (l25Blk rd cpi cf cc x)) S) →
      L25Blocks rd (l25Src cpi cf cc x) K k n S
  | 0, _, _, _, _, hK => hK
  | n + 1, k, S, hn, hs, hK => by
    obtain ⟨a, ha⟩ := hs (4 * k) (by omega) (by omega)
    obtain ⟨b, hb⟩ := hs (4 * k + 1) (by omega) (by omega)
    obtain ⟨c, hc⟩ := hs (4 * k + 2) (by omega) (by omega)
    obtain ⟨e, he⟩ := hs (4 * k + 3) (by omega) (by omega)
    refine ⟨a, ha, _, ofK_isInK _, ofK_isInK _, b, hb, _, ofK_isInK _, ofK_isInK _, c, hc, _, ofK_isInK _,
      ofK_isInK _, e, he, _, ofK_isInK _, ofK_isInK _, perm_packed4_complete (l25Blocks_complete (by omega)
      (fun w h1 h2 ↦ hs w (by omega) (by omega)) ?_)⟩
    rw [← l25Blk_eq (by omega) ha hb hc he]
    simpa only [List.range'_succ, List.map_cons, blkChain, List.foldl_cons] using hK

/-- **The first block and the packed ones, completely**: on the words at the sources, the public
input's two with zero top limbs. -/
theorem l25Head_complete {cpi cf cc x : E} {K : KeccakState → Prop} {S : KeccakState}
    (hs : ∀ w, w < 48 → ∃ v, LoadHolds rd (l25Src cpi cf cc x w).1 (l25Src cpi cf cc x w).2 v)
    (hpi : ∀ w < 2, ∀ v, LoadHolds rd (cpi * (x * x)) w v → v.limb 2 = 0)
    (hK : K (blkChain dsObserve ((List.range' 0 12).map (l25Blk rd cpi cf cc x)) S)) :
    L25Head rd cpi cf x (L25Blocks rd (l25Src cpi cf cc x) K 1 11) S := by
  obtain ⟨a, ha⟩ := hs 0 (by omega)
  obtain ⟨b, hb⟩ := hs 1 (by omega)
  obtain ⟨c, hc⟩ := hs 2 (by omega)
  obtain ⟨e, he⟩ := hs 3 (by omega)
  have h0 := l25Blk_eq (k := 0) (by omega) ha hb hc he
  refine ⟨a, ha, b, hb, c, hc, _, ofK_isInK _, ofK_isInK _, e, he, _, ofK_isInK _, ofK_isInK _,
    perm_head_complete (hpi 0 (by omega) a ha) (hpi 1 (by omega) b hb)
      (l25Blocks_complete (by omega) (fun w _ h2 ↦ hs w (by omega)) ?_)⟩
  rw [← h0]
  simpa only [List.range'_succ, List.map_cons, blkChain, List.foldl_cons] using hK

/-- **`aggregate_claims_loop0`, completely**: on `m` children whose words the memory holds from
`cpi·g^(2c)`, `cf·g^(24c)`, `cc·g^(24c)`, the pointer tables `lf`, `lc`, and rows of the
absorbing table at `ab` holding the sponges `st c`, four scalars waiting, each the one before after
its child's words, the public inputs' words with zero top limbs. -/
theorem l25_complete {m : ℕ} (hm0 : 0 < m) {ab cf lf cc lc cpi : E} {st : ℕ → Fs}
    (hpi : ∀ c < m, ∀ k < 2, ∃ v, LoadHolds rd cpi (2 * c + k) v ∧ v.limb 2 = 0)
    (hfr : ∀ c < m, ∀ k < 24, ∃ v, LoadHolds rd (cf * gen ^ (24 * c)) k v)
    (hcr : ∀ c < m, ∀ k < 24, ∃ v, LoadHolds rd (cc * gen ^ (24 * c)) k v)
    (hlf : ∀ c < m, LoadHolds rd (lf * gen ^ c) 0 (cf * gen ^ (24 * c)))
    (hlc : ∀ c < m, LoadHolds rd (lc * gen ^ c) 0 (cc * gen ^ (24 * c)))
    (hrow : ∀ c ≤ m, RowAt rd (ab * gen ^ (9 * c)) (st c))
    (hp4 : ∀ c ≤ m, (st c).pend.length = 4)
    (hst : ∀ c < m, st (c + 1) = (st c).absorbAll (l25Words rd cpi cf cc (gen ^ c)) dsObserve) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop0» [1, gen ^ m, ab, cf, lf, cc, lc, cpi] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop0»
      [gen ^ 0, gen ^ m, ab, cf, lf, cc, lc, cpi] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop0»
    [gen ^ c, gen ^ m, ab, cf, lf, cc, lc, cpi] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l25_iff]
  have hx9 : ab * p9 (gen ^ c) = ab * gen ^ (9 * c) := by rw [p9_eq, ← pow_mul, Nat.mul_comm]
  have hx24 : p24 (gen ^ c) = gen ^ (24 * c) := by rw [p24_eq, ← pow_mul, Nat.mul_comm]
  obtain ⟨q, hq, hqs, hrate⟩ := hrow c hc.le
  obtain ⟨q', hq', hqs', hrate'⟩ := hrow (c + 1) hc
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, hr⟩ : ∃ r0 r1 r2 r3 r4 r5 r6 r7,
      rateOf (st c).pend = [r0, r1, r2, r3, r4, r5, r6, r7] := by
    have hrl : (rateOf (st c).pend).length = 8 := by simp [rateOf]
    match rateOf (st c).pend, hrl with
    | [r0, r1, r2, r3, r4, r5, r6, r7], _ => exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  rw [hr] at hrate
  have R : ∀ k < 8, LoadHolds rd (ab * p9 (gen ^ c)) (k + 1) ([r0, r1, r2, r3, r4, r5, r6, r7].getD k 0) :=
    fun k hk => by
      rw [hx9, show k + 1 = 1 + k by omega, ← loadHolds_mul_gen_pow, pow_one]
      exact readsAt_load hrate (by simpa using hk)
  have hrow' : ∀ {k : ℕ} {v : E}, LoadHolds rd (ab * gen ^ (9 * (c + 1))) k v →
      LoadHolds rd (ab * p9 (gen ^ c)) (9 + k) v := fun h => by
    rw [hx9, ← loadHolds_mul_gen_pow, mul_assoc, ← pow_add, show 9 * c + 9 = 9 * (c + 1) by ring]
    exact h
  have R' : ∀ k < 8, LoadHolds rd (ab * p9 (gen ^ c)) (9 + (k + 1)) ((rateOf (st (c + 1)).pend).getD k 0) :=
    fun k hk => hrow' (by
      rw [show k + 1 = 1 + k by omega, ← loadHolds_mul_gen_pow, pow_one]
      exact readsAt_load hrate' (by simpa [rateOf] using hk))
  have C : ∀ k < 24, ∃ v, LoadHolds rd (cc * p24 (gen ^ c)) k v := fun k hk => by
    rw [hx24]; exact hcr c hc k hk
  have hsrc : ∀ w, w < 48 → ∃ v, LoadHolds rd
      (l25Src cpi cf cc (gen ^ c) w).1 (l25Src cpi cf cc (gen ^ c) w).2 v := by
    intro w hw
    unfold l25Src srcOf
    split_ifs with h1 h2
    · obtain ⟨v, hv, -⟩ := hpi c hc w h1
      exact ⟨v, by rw [← pow_add, ← two_mul, loadHolds_mul_gen_pow]; exact hv⟩
    · obtain ⟨v, hv⟩ := hfr c hc (w - 2) (by omega)
      exact ⟨v, by rw [hx24]; exact hv⟩
    · exact C (w - 26) (by omega)
  have hpi' : ∀ w < 2, ∀ v, LoadHolds rd (cpi * (gen ^ c * gen ^ c)) w v → v.limb 2 = 0 := by
    intro w hw v hv
    obtain ⟨v', hv', hz⟩ := hpi c hc w hw
    rw [← pow_add, ← two_mul, loadHolds_mul_gen_pow] at hv
    rwa [loadHolds_unique hv hv']
  -- the next sponge: the row's permutation, the child's blocks, its last two words waiting
  obtain ⟨a, ha⟩ := C 22 (by omega)
  obtain ⟨b, hb⟩ := C 23 (by omega)
  have hlast : [l25Word rd cpi cf cc (gen ^ c) 48, l25Word rd cpi cf cc (gen ^ c) 49, 0, 0] = [a, b, 0, 0] := by
    rw [show l25Word rd cpi cf cc (gen ^ c) 48 = memAt rd (cc * p24 (gen ^ c)) 22 from rfl,
      show l25Word rd cpi cf cc (gen ^ c) 49 = memAt rd (cc * p24 (gen ^ c)) 23 from rfl,
      memAt_of_load ha, memAt_of_load hb]
  have hnxt := hst c hc
  rw [l25Words_eq, hlast, absorb_blocks rfl dsObserve (hp4 c hc.le) (fun bl hbl ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbl
    simp [l25Blk])] at hnxt
  have hrr : rateOf ([a, b, 0, 0].map (·, dsObserve)) =
      [a + y * y * ofK (a.limb 2), ofK (a.limb 2) + word 0 1, b + y * y * ofK (b.limb 2),
        ofK (b.limb 2) + word 0 1, 0, word 0 1, 0, word 0 1] := by
    obtain ⟨-, za, za'⟩ := fsPack_honest a 1
    obtain ⟨-, zb, zb'⟩ := fsPack_honest b 1
    refine (tail_cells (ofK_isInK _) (ofK_isInK _) ?_).symm
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [za, za', zb, zb', limb_zero 2, rfl, limb_zero 2, rfl]
  have hS : (st (c + 1)).state =
      blkChain dsObserve ((List.range' 0 12).map (l25Blk rd cpi cf cc (gen ^ c))) (st c).perm := by
    rw [hnxt]
  have hP : (st (c + 1)).pend = [a, b, 0, 0].map (·, dsObserve) := by rw [hnxt]
  rw [hS] at hqs'
  rw [hP] at R'
  simp only [hrr] at R'
  have hperm : keccakF1600 (stateOfCells (cells13 ([r0, r1, r2, r3, r4, r5, r6, r7] ++
      capOf (st c).state)) false) = (st c).perm := by
    rw [← hr]; exact permOf_carried (st c).state (st c).pend
  have hK : L25Tail rd (m - (c + 1)) (gen ^ c) (gen ^ m) ab cf lf cc lc cpi
      (blkChain dsObserve ((List.range' 0 12).map (l25Blk rd cpi cf cc (gen ^ c))) (st c).perm) := by
    refine ⟨a, ha, ofK (a.limb 2), ofK_isInK _, ofK_isInK _, b, hb, ofK (b.limb 2), ofK_isInK _, ofK_isInK _, ?_⟩
    refine retRun_of_reads hqs' ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hne => ?_, trivial⟩
    · have h9 := hrow' hq'
      rw [Nat.add_zero] at h9
      exact h9
    · exact R' 0 (by omega)
    · exact R' 1 (by omega)
    · exact R' 2 (by omega)
    · exact R' 3 (by omega)
    · exact R' 4 (by omega)
    · exact R' 5 (by omega)
    · exact R' 6 (by omega)
    · exact R' 7 (by omega)
    · exact isInK_step c m
    rw [← pow_succ]
    refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
    rw [show c = m - 1 by omega]; exact gen_last_add m hm0
  refine ⟨q, by rw [hx9]; exact hq, r0, R 0 (by omega), r1, R 1 (by omega), r2, R 2 (by omega),
    r3, R 3 (by omega), r4, R 4 (by omega), r5, R 5 (by omega), r6, R 6 (by omega), r7, R 7 (by omega),
    permFrom_of_reads hqs (by rw [← hr]; exact rateOf_limb2 (by rw [hp4 c hc.le]))
      ⟨by rw [hx24]; exact hlf c hc, by rw [hx24]; exact hlc c hc, ?_⟩⟩
  rw [hperm]
  exact l25Head_complete hsrc hpi' hK

/-! ## `aggregate_claims_loop1` -/

/-- **`aggregate_claims_loop1`, completely**: on the pointer tables `lf`, `lc` at the claims
`pf c`, `pc c` whose values (word `23`) are `fv c`, `cv c`, and records `[P c, A c]` of
`bc_chain` at `ch` that follow the loop: `P (c + 1) = P c · lsq`, `A (c + 1) = A c + P c (fv c + λ cv c)`. -/
theorem l26_complete {m : ℕ} (hm0 : 0 < m) {ch lf lc lsq lam : E}
    {pf pc fv cv P A : ℕ → E}
    (hlf : ∀ c < m, LoadHolds rd (lf * gen ^ c) 0 (pf c))
    (hlc : ∀ c < m, LoadHolds rd (lc * gen ^ c) 0 (pc c))
    (hfv : ∀ c < m, LoadHolds rd (pf c) 23 (fv c)) (hcv : ∀ c < m, LoadHolds rd (pc c) 23 (cv c))
    (hrec : ∀ c ≤ m, ReadsAt rd (ch * gen ^ (2 * c)) [P c, A c])
    (hP : ∀ c < m, P (c + 1) = P c * lsq) (hA : ∀ c < m, A (c + 1) = A c + P c * (fv c + lam * cv c)) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop1» [1, gen ^ m, ch, lf, lc, lsq, lam] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop1»
      [gen ^ 0, gen ^ m, ch, lf, lc, lsq, lam] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop1»
    [gen ^ c, gen ^ m, ch, lf, lc, lsq, lam] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l26_iff]
  have hx : ch * (gen ^ c * gen ^ c) = ch * gen ^ (2 * c) := by rw [← pow_add, two_mul]
  have R : ∀ k < 2, LoadHolds rd (ch * (gen ^ c * gen ^ c)) k ([P c, A c].getD k 0) := fun k hk => by
    rw [hx]; exact readsAt_load (hrec c (by omega)) (by simpa using hk)
  have R' : ∀ k < 2, LoadHolds rd (ch * (gen ^ c * gen ^ c)) (2 + k) ([P (c + 1), A (c + 1)].getD k 0) := by
    intro k hk
    rw [hx, ← loadHolds_mul_gen_pow, mul_assoc, ← pow_add, show 2 * c + 2 = 2 * (c + 1) by ring]
    exact readsAt_load (hrec (c + 1) (by omega)) (by simpa using hk)
  have r2 := R' 0 (by omega)
  have r3 := R' 1 (by omega)
  simp only [List.getD_cons_zero, List.getD_cons_succ, hP c hc, hA c hc] at r2 r3
  refine ⟨_, R 0 (by omega), _, hlf c hc, _, hlc c hc, r2, _, R 1 (by omega), _, hfv c hc, _, hcv c hc, r3,
    isInK_step c m, fun hne => ?_, trivial⟩
  rw [← pow_succ]
  refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
  rw [show c = m - 1 by omega]; exact gen_last_add m hm0

/-! ## `aggregate_claims_loop2` -/

/-- The coordinates from `k` read, completely: `K` of the factors multiplied in. -/
theorem l27C_complete {pt1 pf pc : E} {r1 fp cp : List E} {K : E → E → Prop} :
    ∀ {n k : ℕ} {ef ec : E},
      (∀ j < n, LoadHolds rd pt1 (k + j) (r1.getD (k + j) 0) ∧
        LoadHolds rd pf (k + j) (fp.getD (k + j) 0) ∧ LoadHolds rd pc (k + j) (cp.getD (k + j) 0)) →
      K (eqFold fp r1 k n ef) (eqFold cp r1 k n ec) → L27C rd pt1 pf pc K k n ef ec
  | 0, _, _, _, _, hK => hK
  | n + 1, k, ef, ec, hl, hK => by
    obtain ⟨h1, h2, h3⟩ := hl 0 (by omega)
    simp only [Nat.add_zero] at h1 h2 h3
    refine ⟨_, h1, _, h2, _, h3, l27C_complete (r1 := r1) (fp := fp) (cp := cp) (fun j hj => ?_) hK⟩
    have := hl (j + 1) (by omega)
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

/-- **`aggregate_claims_loop2`, completely**: on the pointer tables `lf`, `lc` at the claims
`pf c`, `pc c` whose points (`23` words) are `fp c`, `cp c`, the point plus one `r1` at `pt1`, the
records' powers `P c` of `bc_chain` at `ch`, and weights `W c` at `w` that follow the loop:
`W (c + 1) = W c + P c (eqProd (fp c) r1 + λ eqProd (cp c) r1)`. -/
theorem l27_complete {m : ℕ} (hm0 : 0 < m) {lf lc pt1 ch w lam : E}
    {pf pc P W : ℕ → E} {fp cp : ℕ → List E} {r1 : List E} (hr1 : ReadsAt rd pt1 r1) (hr1l : r1.length = 23)
    (hlf : ∀ c < m, LoadHolds rd (lf * gen ^ c) 0 (pf c))
    (hlc : ∀ c < m, LoadHolds rd (lc * gen ^ c) 0 (pc c))
    (hfp : ∀ c < m, (fp c).length = 23 ∧ ReadsAt rd (pf c) (fp c))
    (hcp : ∀ c < m, (cp c).length = 23 ∧ ReadsAt rd (pc c) (cp c))
    (hrec : ∀ c < m, LoadHolds rd (ch * gen ^ (2 * c)) 0 (P c))
    (hw : ∀ c ≤ m, LoadHolds rd (w * gen ^ c) 0 (W c))
    (hW : ∀ c < m, W (c + 1) = W c + P c * (eqProd (fp c) r1 + lam * eqProd (cp c) r1)) :
    coreProgram.Rel rd fn_idx% «aggregate_claims_loop2» [1, gen ^ m, lf, lc, pt1, ch, w, lam] [] := by
  suffices h : coreProgram.relN rd m fn_idx% «aggregate_claims_loop2»
      [gen ^ 0, gen ^ m, lf, lc, pt1, ch, w, lam] [] from ⟨_, by rwa [pow_zero] at h⟩
  refine loop_complete (I := fun d c => coreProgram.relN rd d fn_idx% «aggregate_claims_loop2»
    [gen ^ c, gen ^ m, lf, lc, pt1, ch, w, lam] []) hm0 fun c hc hnext => ?_
  beta_reduce at hnext ⊢
  rw [show m - c = (m - (c + 1)) + 1 by omega, l27_iff]
  obtain ⟨hfl, hfr⟩ := hfp c hc
  obtain ⟨hcl, hcr⟩ := hcp c hc
  have L : ∀ j < 23, LoadHolds rd pt1 j (r1.getD j 0) ∧ LoadHolds rd (pf c) j ((fp c).getD j 0) ∧
      LoadHolds rd (pc c) j ((cp c).getD j 0) := fun j hj =>
    ⟨readsAt_load hr1 (by omega), readsAt_load hfr (by omega), readsAt_load hcr (by omega)⟩
  have hw1 : LoadHolds rd (w * gen ^ c) 1 (W (c + 1)) :=
    (loadHolds_mul_gen_pow rd w c 1 (W (c + 1))).mpr
      ((loadHolds_mul_gen_pow rd w (c + 1) 0 (W (c + 1))).mp (hw (c + 1) (by omega)))
  have hx : ch * (gen ^ c * gen ^ c) = ch * gen ^ (2 * c) := by rw [← pow_add, two_mul]
  have e1 : eqProd (fp c) r1 = eqFold (fp c) r1 1 22 ((fp c).getD 0 0 + r1.getD 0 0) := by rw [eqProd, hfl]
  have e2 : eqProd (cp c) r1 = eqFold (cp c) r1 1 22 ((cp c).getD 0 0 + r1.getD 0 0) := by rw [eqProd, hcl]
  rw [hW c hc, e1, e2] at hw1
  have hK : L27Tail rd (m - (c + 1)) (gen ^ c) (gen ^ m) lf lc pt1 ch w lam
      (eqFold (fp c) r1 1 22 ((fp c).getD 0 0 + r1.getD 0 0))
      (eqFold (cp c) r1 1 22 ((cp c).getD 0 0 + r1.getD 0 0)) := by
    refine ⟨_, hw c (by omega), _, by rw [hx]; exact hrec c hc, hw1, isInK_step c m, fun hne => ?_, trivial⟩
    rw [← pow_succ]
    refine hnext (Nat.lt_of_le_of_ne (by omega) fun he => hne ?_)
    rw [show c = m - 1 by omega]; exact gen_last_add m hm0
  exact ⟨_, hlf c hc, _, hlc c hc, _, (L 0 (by omega)).1, _, (L 0 (by omega)).2.1, _, (L 0 (by omega)).2.2,
    l27C_complete (r1 := r1) (fp := fp c) (cp := cp c) (fun j hj => L (1 + j) (by omega)) hK⟩

/-! ## `batch_sumcheck__L23` -/

/-- **`batch_sumcheck__L23`, completely**: from a pointer to the cells `8..12` of `S`, on the `23`
rounds' words at `msgs`, `bsRun`'s challenges at `point` and a run of its last state at `p'`,
returning `p'` and `bsRun`'s claim. -/
theorem bs_complete {rounds : List (E × E)} (hl : rounds.length = 23)
    {p msgs point claim p' : E} {S : KeccakState} (hp : PtrAt rd p S)
    (hm : ReadsAt rd msgs (rounds.flatMap fun g ↦ [g.1, g.2]))
    (hpt : ReadsAt rd point (bsRun rounds claim ⟨S, []⟩).1.1)
    (hp' : StateAt rd p' (bsRun rounds claim ⟨S, []⟩).2.state) :
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23» [p, msgs, claim, point]
      [p', (bsRun rounds claim ⟨S, []⟩).1.2] := by
  obtain ⟨g, rest, rfl⟩ : ∃ g rest, rounds = g :: rest :=
    match rounds, hl with
    | g :: rest, _ => ⟨g, rest, rfl⟩
  have e := (sim_ofWords S).bsRun_cons g rest claim
  exact (batch_sumcheck_holds rd _ _).mpr ⟨_, hl, hm, capOf S, hp.capAt, by rw [Fs.ofWords] at e ⊢; rw [e]; exact hpt,
    p', by rw [Fs.ofWords] at e ⊢; rw [e]; exact hp', by rw [Fs.ofWords] at e ⊢; rw [e]⟩

end
end LeanVM.Guest.B1.Main
