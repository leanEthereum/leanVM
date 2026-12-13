/-
  Guest.Functions.Gkr.GlC

  A radix-four layer `gkr_layer__L{p}_L{o}` and its loop are complete: their `vc` conditions hold
  on a memory holding the honest words and the honest states at the pointers.
-/

module

public import Guest.Functions.Gkr.GlLayerS
public import Guest.Functions.Gkr.Walk
public import Guest.Functions.Gkr.GlCLayers
import Mathlib.Data.List.GetD
import Guest.Functions.Tables.Basic
import Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# Radix-four layers, completely

Every `KECCAK` of a layer holds at the honest thirteen cells: a permutation from a pointer loads the
capacity of the state the pointer names (`PtrAt`), and a pointer a layer stores is a run of the
state it names (`StateAt`), what an honest memory holds.

* `gkLoopV_of_run`, `gkLoopV_of_ptrAt`: rounds of `GkLoopV` from a state or from a pointer naming
  it, on the words of `gkrRun` from it;
* `glIter_complete`, `glLoop_complete`: the loop `gkr_layer__L{p}_L{o}_loop0` from `g^k` to `g^m`
  on its iterations' records (`GlItM`);
* `gkRunL`, `gkSeg`, `seg_mem`: a step's rounds in pieces (the head's `2 (j % 4)`, eight an
  iteration, the tail's `2 - o`) and their words in memory;
* `glKids_complete`: the children, the check and the next slot;
* `gl_complete`: layer `j`'s memory (`GlM`) gives `gkr_layer__L{j % 4}_L{o}`'s relation (`GlLay`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters Common.Transcript Iop
open Common

@[expose] public section

/-! ## Rounds -/

theorem tb_list4_eq {l : List E} (h : l.length = 4) : ∃ a b c e, l = [a, b, c, e] := by
  match l, h with
  | [a, b, c, e], _ => exact ⟨a, b, c, e, rfl⟩

/-- **Rounds from a state, completely**: the rounds' words at `cur·g^(4q)`, their eq factors at
`pt·g^q`, the challenges of the run from `⟨S, []⟩` at `npt·g^(noff + q)` and `post` of its end give
`GkLoopV` from `S`. -/
theorem gkLoopV_of_run {rd : Reader} {t cur pt npt : E} {noff : ℕ} {post : E → KeccakState → Prop}
    {S : KeccakState} {cs : List (List E)} {es : List E} {n q : ℕ} {claim : E}
    (hn : cs.length = n) (hl : cs.length = es.length) (h4 : ∀ c ∈ cs, c.length = 4)
    (hc : ReadsAt rd (cur * gen ^ (4 * q)) cs.flatten) (he : ReadsAt rd (pt * gen ^ q) es)
    (hr : ReadsAt rd (npt * gen ^ (noff + q)) (gkrRun cs es claim ⟨S, []⟩).1)
    (hp : post (gkrRun cs es claim ⟨S, []⟩).2.1 (gkrRun cs es claim ⟨S, []⟩).2.2.state) :
    GkLoopV rd t cur pt npt noff post q n claim (some S) :=
  (gkLoopV_some_iff rd t cur pt npt noff post n q claim S).mpr
    ⟨cs, es, hn, h4, hc, hl.symm.trans hn, he, hr, hp⟩

/-- **Rounds from a pointer, completely**: at least one round, from a pointer whose cells `8..12`
hold the capacity of `S`, the rounds of `gkLoopV_of_run` give `GkLoopV` from the pointer. -/
theorem gkLoopV_of_ptrAt {rd : Reader} {t cur pt npt : E} {noff : ℕ}
    {post : E → KeccakState → Prop} {S : KeccakState} (hS : PtrAt rd t S) {cs : List (List E)}
    {es : List E} {n q : ℕ} {claim : E} (hn : cs.length = n + 1) (hl : es.length = n + 1)
    (h4 : ∀ c ∈ cs, c.length = 4) (hc : ReadsAt rd (cur * gen ^ (4 * q)) cs.flatten)
    (he : ReadsAt rd (pt * gen ^ q) es)
    (hr : ReadsAt rd (npt * gen ^ (noff + q)) (gkrRun cs es claim ⟨S, []⟩).1)
    (hp : post (gkrRun cs es claim ⟨S, []⟩).2.1 (gkrRun cs es claim ⟨S, []⟩).2.2.state) :
    GkLoopV rd t cur pt npt noff post q (n + 1) claim none := by
  obtain ⟨c, cs', rfl⟩ : ∃ c cs', cs = c :: cs' :=
    match cs, hn with
    | c :: cs', _ => ⟨c, cs', rfl⟩
  obtain ⟨e, es', rfl⟩ : ∃ e es', es = e :: es' :=
    match es, hl with
    | e :: es', _ => ⟨e, es', rfl⟩
  rw [← gkrRun_cons_sim (sim_ofWords S)] at hr hp
  exact (gkLoopV_none_iff ..).mpr ⟨_, _, hn, h4, hc, hl, he, capOf S, hS.capAt, hr, hp⟩

/-! ## The loop -/

/-- **Iteration `i`'s memory**: the record at `head·g^(3i)` (a pointer naming `S`, cursor, claim),
eight rounds' words at its cursor, their eq factors at `qrow·g^(8i)`, the challenges of the run
from `⟨S, []⟩` at `nqrow·g^(8i)`, and the next record: a run of the run's last state, the cursor
`32` words on, the final claim. -/
def GlItM (rd : Reader) (head qrow nqrow : E) (i : ℕ) : Prop :=
  ∃ (t cur claim t' : E) (cs : List (List E)) (es : List E) (S : KeccakState),
    cs.length = 8 ∧ es.length = 8 ∧ (∀ c ∈ cs, c.length = 4) ∧
    LoadHolds rd head (3 * i) t ∧ PtrAt rd t S ∧ LoadHolds rd head (3 * i + 1) cur ∧
    LoadHolds rd head (3 * i + 2) claim ∧ ReadsAt rd cur cs.flatten ∧
    ReadsAt rd (qrow * gen ^ (8 * i)) es ∧
    ReadsAt rd (nqrow * gen ^ (8 * i)) (gkrRun cs es claim ⟨S, []⟩).1 ∧
    LoadHolds rd head (3 * i + 3) t' ∧ StateAt rd t' (gkrRun cs es claim ⟨S, []⟩).2.2.state ∧
    LoadHolds rd head (3 * i + 4) (cur * gen ^ 32) ∧
    LoadHolds rd head (3 * i + 5) (gkrRun cs es claim ⟨S, []⟩).2.1

theorem tb_isInK_y (i : ℕ) (xm : E) (hx : IsInK xm) : IsInK (gen ^ i * gen + xm) :=
  isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1)) hx

/-- **An iteration, completely**, at `y = g^i`, given the next call under `C` when the guard
passes. -/
theorem glIter_complete {C : CallRel} {rd : Reader} {nm : FnId} {i : ℕ}
    {xm head qrow nqrow tabs : E} (hx : IsInK xm) (hI : GlItM rd head qrow nqrow i)
    (hnext : gen ^ i * gen + xm ≠ 0 → C nm [gen ^ i * gen, xm, head, qrow, nqrow, tabs] []) :
    GlIterV C rd nm (gen ^ i) xm head qrow nqrow tabs := by
  obtain ⟨t, cur, claim, t', cs, es, S, hl, hel, h4, ht, hS, hcur, hcl, hcs, hes, hrs, ht', hst',
    hc', hf'⟩ := hI
  have e3 : gen ^ i * gen ^ i * gen ^ i = gen ^ (3 * i) := by ring
  have e8 : gen ^ i * gen ^ i * (gen ^ i * gen ^ i) * (gen ^ i * gen ^ i * (gen ^ i * gen ^ i)) =
      gen ^ (8 * i) := by ring
  unfold GlIterV
  simp only [e3, e8, loadHolds_mul_gen_pow, word_g32]
  refine ⟨t, by simpa using ht, cur, hcur, claim, hcl, ?_⟩
  exact gkLoopV_of_ptrAt (n := 7) hS hl hel h4 (by simpa using hcs) (by simpa using hes)
    (by simpa using hrs) (retRun_iff.mpr ⟨t', hst', ht', hc', hf', tb_isInK_y i xm hx, hnext, trivial⟩)

/-- **The loop, completely**: from `g^k` below `x_m = g^m`, every iteration's memory gives
`gkr_layer__L{p}_L{o}_loop0`. -/
theorem glLoop_complete {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader}
    {k m : ℕ} (hkm : k < m) {head qrow nqrow tabs : E}
    (hI : ∀ i, k ≤ i → i < m → GlItM rd head qrow nqrow i) :
    coreProgram.Rel rd (glLoopName p o) [gen ^ k, gen ^ m, head, qrow, nqrow, tabs] [] := by
  have key : ∀ t, t < m - k → coreProgram.relN rd (t + 1) (glLoopName p o)
      [gen ^ (m - 1 - t), gen ^ m, head, qrow, nqrow, tabs] [] := by
    intro t
    induction t with
    | zero =>
      intro _
      refine (glLoop_iff p o hp ho rd 0 _ _ _ _ _ _).mpr
        (glIter_complete (gen_pow_isInK _) (hI _ (by omega) (by omega)) fun hne => ?_)
      rw [← pow_succ, show m - 1 - 0 + 1 = m by omega, e_add_self] at hne
      exact absurd rfl hne
    | succ t ih =>
      intro ht
      refine (glLoop_iff p o hp ho rd (t + 1) _ _ _ _ _ _).mpr
        (glIter_complete (gen_pow_isInK _) (hI _ (by omega) (by omega)) fun _ => ?_)
      rw [← pow_succ, show m - 1 - (t + 1) + 1 = m - 1 - t by omega]
      exact ih (by omega)
  have := key (m - 1 - k) (by omega)
  rw [show m - 1 - (m - 1 - k) = k by omega] at this
  exact ⟨_, this⟩

/-! ## Runs of rounds in pieces -/

/-- A step's first `k` rounds from its combiner: challenges, claim, sponge. -/
def gkRunL (s : Fs) (st : GkrState) (D : GkStepD) (k : ℕ) : List E × E × Fs :=
  gkrRun (D.cs.take k) (st.point.take k) (polyEval st.values s.squeeze.1) s.squeeze.2

/-- Rounds `a .. a + n` of a step, from the run of its first `a`. -/
def gkSeg (s : Fs) (st : GkrState) (D : GkStepD) (a n : ℕ) : List E × E × Fs :=
  gkrRun ((D.cs.drop a).take n) ((st.point.drop a).take n) (gkRunL s st D a).2.1
    (gkRunL s st D a).2.2

theorem gkRunL_add {s : Fs} {st : GkrState} {D : GkStepD} (hl : D.cs.length = st.point.length)
    {a n : ℕ} (h : a + n ≤ st.point.length) :
    gkRunL s st D (a + n) = ((gkRunL s st D a).1 ++ (gkSeg s st D a n).1, (gkSeg s st D a n).2) := by
  unfold gkRunL gkSeg
  rw [List.take_add, List.take_add]
  exact gkrRun_append _ _ _ _ _ _ (by simp; omega)

theorem gkRunL_length {s : Fs} {st : GkrState} {D : GkStepD} (hl : D.cs.length = st.point.length)
    {a : ℕ} (h : a ≤ st.point.length) : (gkRunL s st D a).1.length = a := by
  unfold gkRunL
  rw [tb_gkrRun_length _ _ _ _ (by simp; omega)]
  simp; omega

theorem gkRunL_run {s : Fs} {st : GkrState} {D : GkStepD} (hl : D.cs.length = st.point.length) :
    gkRunL s st D st.point.length = D.run s st := by
  unfold gkRunL GkStepD.run
  rw [List.take_of_length_le (by omega), List.take_of_length_le le_rfl]

/-- **A segment's facts**: its final claim and sponge are the prefix run's, and its challenges sit
`a` into the step's. -/
theorem gkSeg_facts {s : Fs} {st : GkrState} {D : GkStepD} (hl : D.cs.length = st.point.length)
    {a n : ℕ} (h : a + n ≤ st.point.length) :
    (gkSeg s st D a n).2 = (gkRunL s st D (a + n)).2 ∧
      ∃ rest, (D.run s st).1 = (gkRunL s st D a).1 ++ (gkSeg s st D a n).1 ++ rest := by
  refine ⟨by rw [gkRunL_add hl h], ?_⟩
  have e := gkRunL_add (s := s) hl (a := a + n) (n := st.point.length - (a + n)) (by omega)
  rw [show a + n + (st.point.length - (a + n)) = st.point.length by omega, gkRunL_run hl,
    gkRunL_add hl h] at e
  exact ⟨_, by rw [e]⟩

/-- A step's prefix run ends with nothing waiting. -/
theorem gkRunL_eta (s : Fs) (st : GkrState) (D : GkStepD) (a : ℕ) :
    (gkRunL s st D a).2.2 = ⟨(gkRunL s st D a).2.2.state, []⟩ :=
  fs_eta_nil (gkrRun_pend _ _ _ _ rfl)

/-! ## Memory runs in pieces -/

theorem readsAt_get {rd : Reader} {p : E} {ws : List E} (h : ReadsAt rd p ws) {k : ℕ}
    (hk : k < ws.length) : LoadHolds rd p k (ws.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem readsAt_mid {rd : Reader} {p : E} {xs ys zs : List E} (h : ReadsAt rd p (xs ++ ys ++ zs)) :
    ReadsAt rd (p * gen ^ xs.length) ys :=
  (tbReadsAt_append.mp (tbReadsAt_append.mp h).1).2

theorem readsAt_seg {rd : Reader} {p : E} {es : List E} (h : ReadsAt rd p es) {a : ℕ}
    (ha : a ≤ es.length) (n : ℕ) : ReadsAt rd (p * gen ^ a) ((es.drop a).take n) := by
  have e : es = es.take a ++ (es.drop a).take n ++ (es.drop a).drop n := by simp
  rw [e] at h
  have := readsAt_mid h
  rwa [List.length_take, Nat.min_eq_left ha] at this

theorem readsAt_chunks {rd : Reader} {p : E} {cs : List (List E)} (h4 : ∀ c ∈ cs, c.length = 4)
    (h : ReadsAt rd p cs.flatten) {a : ℕ} (ha : a ≤ cs.length) (n : ℕ) :
    ReadsAt rd (p * gen ^ (4 * a)) ((cs.drop a).take n).flatten := by
  have e : cs = cs.take a ++ (cs.drop a).take n ++ (cs.drop a).drop n := by simp
  rw [e, List.flatten_append, List.flatten_append] at h
  have := readsAt_mid h
  rwa [flatten_length_four (fun c hc => h4 c (List.mem_of_mem_take hc)), List.length_take,
    Nat.min_eq_left ha] at this

/-- At an odd `o`, the zero after the last challenges. -/
theorem oddPad_of {rd : Reader} {o : ℕ} (ho : o < 2) {n : E} {P : Prop}
    (hz : o = 1 → LoadHolds rd n 1 0) (h : P) : oddPad rd o n P := by
  match o, ho with
  | 0, _ => exact h
  | 1, _ => exact ⟨hz rfl, h⟩

theorem tb_prod4 (a b c e : E) : prodE [a, b, c, e] = a * b * c * e := by
  simp [prodE]

/-- **The children, completely**: from the state `ST` the last round wrote, the twelve children at
`tcur·g^(4(2 - o))`, the claim their combination, the two new coordinates in the next row's cells
and the next slot's words, its pointer a run of the last state, give `GlKidsV`. -/
theorem glKids_complete {rd : Reader} {o : ℕ} {L row pos xm lam tt tcur c tok : E}
    {ST : KeccakState} {ch0 ch1 ch2 : List E} (h0 : ch0.length = 4) (h1 : ch1.length = 4)
    (h2 : ch2.length = 4) (hk : ReadsAt rd (tcur * gen ^ (4 * (2 - o))) (ch0 ++ (ch1 ++ ch2)))
    (hc : c = polyEval [prodE ch0, prodE ch1, prodE ch2] lam)
    (hy : ReadsAt rd (row * gen ^ 40) (((((⟨ST, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1
      dsObserve).absorbAll ch2 dsObserve).squeezeN 2).1)
    (hst : StateAt rd tok (((((⟨ST, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1
      dsObserve).absorbAll ch2 dsObserve).squeezeN 2).2.state)
    (hL : ReadsAt rd (L * gen ^ 12) [tok, tcur * gen ^ (4 * (2 - o) + 12),
      multilinearEval ch0 (((((⟨ST, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1
        dsObserve).absorbAll ch2 dsObserve).squeezeN 2).1,
      multilinearEval ch1 (((((⟨ST, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1
        dsObserve).absorbAll ch2 dsObserve).squeezeN 2).1,
      multilinearEval ch2 (((((⟨ST, []⟩ : Fs).absorbAll ch0 dsObserve).absorbAll ch1
        dsObserve).absorbAll ch2 dsObserve).squeezeN 2).1,
      pos * (sqE (xm * gen) * (xm * gen))]) :
    GlKidsV rd o L row pos xm lam tt tcur c ST := by
  rw [kids_eq _ _ _ _ h0 h1 h2] at hy hst hL
  obtain ⟨e0, e1, e2, e3, rfl⟩ := tb_list4_eq h0
  obtain ⟨e4, e5, e6, e7, rfl⟩ := tb_list4_eq h1
  obtain ⟨e8, e9, e10, e11, rfl⟩ := tb_list4_eq h2
  dsimp only [obsPend, List.map] at hy hst hL
  have K := fun k (hk' : k < 12) => readsAt_get hk (k := k) (by simpa using hk')
  simp only [loadHolds_mul_gen_pow, List.cons_append, List.nil_append] at K
  have N := fun k (hk' : k < 6) => readsAt_get hL (k := k) (by simpa using hk')
  simp only [loadHolds_mul_gen_pow] at N
  have Y := fun k (hk' : k < 2) => readsAt_get hy (k := k) (by simpa using hk')
  simp only [loadHolds_mul_gen_pow] at Y
  unfold GlKidsV
  rw [word_two_pow (by omega)]
  refine ⟨e0, by simpa using K 0 (by omega), e1, by simpa using K 1 (by omega),
    e2, by simpa using K 2 (by omega), e3, by simpa using K 3 (by omega), ?_⟩
  rw [permFrom_iff (pend := [(e0, dsObserve), (e1, dsObserve), (e2, dsObserve), (e3, dsObserve)])
    (by simp), startOf_some]
  refine ⟨e4, by simpa using K 4 (by omega), e5, by simpa using K 5 (by omega),
    e6, by simpa using K 6 (by omega), e7, by simpa using K 7 (by omega), ?_⟩
  rw [permFrom_iff (pend := [(e4, dsObserve), (e5, dsObserve), (e6, dsObserve), (e7, dsObserve)])
    (by simp), startOf_some]
  refine ⟨e8, by simpa using K 8 (by omega), e9, by simpa using K 9 (by omega),
    e10, by simpa using K 10 (by omega), e11, by simpa using K 11 (by omega), ?_, ?_⟩
  · rw [hc, tb_prod4, tb_prod4, tb_prod4]
    have hx : polyEval [e0 * e1 * e2 * e3, e4 * e5 * e6 * e7, e8 * e9 * e10 * e11] lam =
        e0 * e1 * e2 * e3 + lam * (e4 * e5 * e6 * e7 + lam * (e8 * e9 * e10 * e11 + lam * 0)) := by
      simp only [polyEval, List.foldr]; ring
    rw [hx]
    exact e_add_self _
  rw [permFrom_iff (pend := [(e8, dsObserve), (e9, dsObserve), (e10, dsObserve), (e11, dsObserve)])
    (by simp), startOf_some, permFrom_iff (pend := []) (by simp), startOf_some]
  refine ⟨by simpa using Y 0 (by omega), by simpa using Y 1 (by omega),
    retRun_iff.mpr ⟨tok, hst, by simpa using N 0 (by omega), by simpa using N 1 (by omega), ?_, ?_, ?_,
      by simpa using N 5 (by omega), trivial⟩⟩
  · rw [glVal_eq]; simpa using N 2 (by omega)
  · rw [glVal_eq]; simpa using N 3 (by omega)
  · rw [glVal_eq]; simpa using N 4 (by omega)

/-! ## A layer -/

/-- **Layer `j`'s memory** at the parity `o` (`L = 2j + 2 - o` rounds), on the step `D` from the
sponge `s` (nothing waiting) and the state `st`: the slot of point length `L` in `layers` (a pointer
`tl L` whose cells `8..12` hold the capacity of `s`'s state, the cursor `cur`, the values, the
position `g^(3P)`), the point in row `j + 1` of `pts` and the next point in row `j + 2` (a zero
after it at an odd `o`), the step's words at the cursor, the `j / 4 + 1` round records from record
`P` (a pointer `tr (P + i)` to a run of the state after `2 (j % 4) + 8i` rounds, the cursor and the
claim after them), and the next slot, its pointer `tl (L + 2)` a run of the step's last state. -/
structure GlM (rd : Reader) (o j : ℕ) (layers rounds pts cur : E) (s : Fs) (st : GkrState)
    (D : GkStepD) (P : ℕ) (tl tr : ℕ → E) : Prop where
  ok : D.Ok s st 2
  pend : s.pend = []
  plen : st.point.length = 2 * j + 2 - o
  vlen : st.values.length = 3
  slot : ReadsAt rd (layers * gen ^ (6 * (2 * j + 2 - o)))
    ([tl (2 * j + 2 - o), cur] ++ st.values ++ [gen ^ (3 * P)])
  sptr : PtrAt rd (tl (2 * j + 2 - o)) s.state
  row : ReadsAt rd (pts * gen ^ (40 * (j + 1))) st.point
  nrow : ReadsAt rd (pts * gen ^ (40 * (j + 2))) (D.st' s st 2).point
  pad : o = 1 → LoadHolds rd (pts * gen ^ (40 * (j + 2))) (2 * j + 4 - o) 0
  words : ReadsAt rd cur D.xs
  recs : ∀ i ≤ j / 4, ReadsAt rd (rounds * gen ^ (3 * (P + i)))
    [tr (P + i), cur * gen ^ (4 * (2 * (j % 4) + 8 * i)), (gkRunL s st D (2 * (j % 4) + 8 * i)).2.1]
  rptr : ∀ i ≤ j / 4, PtrAt rd (tr (P + i)) (gkRunL s st D (2 * (j % 4) + 8 * i)).2.2.state
  rst : ∀ i ≤ j / 4, StateAt rd (tr (P + i)) (gkRunL s st D (2 * (j % 4) + 8 * i)).2.2.state
  next : ReadsAt rd (layers * gen ^ (6 * (2 * j + 4 - o)))
    ([tl (2 * j + 4 - o), cur * gen ^ (4 * (2 * j + 2 - o) + 12)] ++ (D.st' s st 2).values ++
      [gen ^ (3 * (P + j / 4 + 1))])
  nst : StateAt rd (tl (2 * j + 4 - o)) (D.s' s st 2).state

theorem tb_ys_length (D : GkStepD) (s : Fs) (st : GkrState) : (D.ys s st 2).length = 2 := rfl

/-- **A segment of a step's rounds in memory**: rounds `a .. a + n`, their words, eq factors and
challenges. -/
theorem seg_mem {rd : Reader} {s : Fs} {st : GkrState} {D : GkStepD}
    (hcl : D.cs.length = st.point.length) (h4 : ∀ c ∈ D.cs, c.length = 4) {a n : ℕ}
    (h : a + n ≤ st.point.length) {cur row : E} (hwc : ReadsAt rd cur D.cs.flatten)
    (hrow : ReadsAt rd row st.point) (hnrow : ReadsAt rd (row * gen ^ 40) (D.st' s st 2).point) :
    ((D.cs.drop a).take n).length = n ∧
      ((D.cs.drop a).take n).length = ((st.point.drop a).take n).length ∧
      (∀ c ∈ (D.cs.drop a).take n, c.length = 4) ∧
      ReadsAt rd (cur * gen ^ (4 * a)) ((D.cs.drop a).take n).flatten ∧
      ReadsAt rd (row * gen ^ a) ((st.point.drop a).take n) ∧
      ReadsAt rd (row * gen ^ (42 + a)) (gkSeg s st D a n).1 := by
  refine ⟨by simp; omega, by simp; omega,
    fun c hc => h4 c (List.mem_of_mem_drop (List.mem_of_mem_take hc)),
    readsAt_chunks h4 hwc (by omega) n, readsAt_seg hrow (by omega) n, ?_⟩
  obtain ⟨-, rest, hr⟩ := gkSeg_facts (s := s) hcl h
  have e : (D.st' s st 2).point = (D.ys s st 2 ++ (gkRunL s st D a).1) ++ (gkSeg s st D a n).1 ++ rest := by
    show D.ys s st 2 ++ (D.run s st).1 = _
    rw [hr]; simp
  rw [e] at hnrow
  have := readsAt_mid hnrow
  rwa [List.length_append, tb_ys_length, gkRunL_length hcl (by omega), mul_assoc, ← pow_add,
    ← Nat.add_assoc] at this

theorem tb_list3_eq {l : List E} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem tb_gkRunL_zero (s : Fs) (st : GkrState) (D : GkStepD) :
    gkRunL s st D 0 = ([], polyEval st.values s.squeeze.1, s.squeeze.2) := rfl

/-- A segment's rounds run from the state the prefix run ends at, nothing waiting. -/
theorem gkSeg_eq (s : Fs) (st : GkrState) (D : GkStepD) (a n : ℕ) :
    gkSeg s st D a n = gkrRun ((D.cs.drop a).take n) ((st.point.drop a).take n)
      (gkRunL s st D a).2.1 ⟨(gkRunL s st D a).2.2.state, []⟩ := by
  unfold gkSeg
  exact congrArg _ (gkRunL_eta s st D a)

/-- **A radix-four layer, completely**: layer `j`'s memory gives `gkr_layer__L{j % 4}_L{o}` at
`x_m = g^(j / 4)`, `x_j = g^j`, `start_g = g^(2 - o)`. -/
theorem gl_complete {rd : Reader} {o j : ℕ} (ho : o < 2)
    {layers rounds pts cur gmu tabs stream : E} {s : Fs} {st : GkrState} {D : GkStepD} {P : ℕ}
    {tl tr : ℕ → E} (h : GlM rd o j layers rounds pts cur s st D P tl tr) :
    GlLay rd o layers rounds pts (gen ^ (2 - o)) gmu tabs stream j := by
  obtain ⟨hok, hpend, hplen, hvlen, hslot, hsptr, hrow, hnrow, hpad, hwords, hrecs, hrptr, hrst,
    hnext, hnst⟩ := h
  obtain ⟨hcl, h4, hc0l, hc1l, hc2l, hchk⟩ := hok
  obtain ⟨v0, v1, v2, hv⟩ := tb_list3_eq hvlen
  have hp : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold GlLay
  rw [glLayer_iff (j % 4) o hp ho]
  have hj : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
  generalize j / 4 = m at hrecs hrptr hrst hnext hj ⊢
  generalize j % 4 = p at hrecs hrptr hrst hnext hj hp ⊢
  generalize hk : 2 - o = k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk2 : k' + 1 ≤ 2 := by omega
  have hℓ : 2 * j + 2 - o = 2 * p + 8 * m + (k' + 1) := by omega
  rw [hℓ] at hplen hslot hsptr
  rw [show 2 * j + 4 - o = 2 * p + 8 * m + (k' + 1) + 2 by omega] at hnext hpad hnst
  rw [show 4 * (2 * j + 2 - o) + 12 = 4 * (2 * p + 8 * m + (k' + 1)) + 12 by omega] at hnext
  have hW : ReadsAt rd cur (D.cs.flatten ++ (D.ch0 ++ (D.ch1 ++ D.ch2))) := hwords
  have hwc := (tbReadsAt_append.mp hW).1
  have hwk := (tbReadsAt_append.mp hW).2
  rw [flatten_length_four h4, hcl, hplen] at hwk
  have eL : layers * sqE (sqE (gen ^ j * gen ^ j * gen ^ (k' + 1)) *
      (gen ^ j * gen ^ j * gen ^ (k' + 1))) = layers * gen ^ (6 * (2 * p + 8 * m + (k' + 1))) := by
    rw [show 2 * p + 8 * m + (k' + 1) = 2 * j + (k' + 1) by omega]; simp only [sqE]; ring
  have eR : pts * pow40 (gen ^ j * gen) = pts * gen ^ (40 * (j + 1)) := by
    simp only [pow40, sqE]; ring
  have eN : pts * gen ^ (40 * (j + 2)) = pts * gen ^ (40 * (j + 1)) * gen ^ 40 := by ring
  rw [eN] at hnrow hpad
  unfold GlLayerV
  simp only [eL, eR, mulG_eq (show 2 * p < 64 by omega), mulG_eq (show 8 * p < 64 by omega),
    word_two_pow (show 42 + 2 * p < 64 by omega)]
  generalize pts * gen ^ (40 * (j + 1)) = row at hrow hnrow hpad ⊢
  have SL := fun i (hi : i < 6) => readsAt_get hslot (k := i) (by simpa [hv] using hi)
  simp only [hv, List.cons_append, List.nil_append] at SL
  have R := fun i (hi : i ≤ m) q (hq : q < 3) => readsAt_get (hrecs i hi) (k := q) (by simpa using hq)
  simp only [loadHolds_mul_gen_pow] at R
  have Rh : ∀ i ≤ m, ∀ q < 3, LoadHolds rd (rounds * gen ^ (3 * P)) (3 * i + q)
      ([tr (P + i), cur * gen ^ (4 * (2 * p + 8 * i)), (gkRunL s st D (2 * p + 8 * i)).2.1].getD q 0) :=
    fun i hi q hq => by
      rw [loadHolds_mul_gen_pow, show 3 * P + (3 * i + q) = 3 * (P + i) + q by ring]
      exact R i hi q hq
  have hc0 : v0 + s.squeeze.1 * (v1 + s.squeeze.1 * v2) = (gkRunL s st D 0).2.1 := by
    rw [tb_gkRunL_zero, hv]; simp only [polyEval, List.foldr]; ring
  have hlam : cellsOfState s.perm false 0 = s.squeeze.1 := cellsOfState_zero _
  refine ⟨tl (2 * p + 8 * m + (k' + 1)), by simpa using SL 0 (by omega), cur,
    by simpa using SL 1 (by omega), ?_⟩
  -- the combiner, from the five words loaded through the slot's pointer
  rw [permFrom_iff (pend := []) (by simp)]
  simp only [StartOf]
  refine ⟨capOf s.state, hsptr.capAt, ?_⟩
  rw [perm_congr_capOf (capOf_ofCap_capOf s.state) [], ← fs_eta_nil hpend, hlam]
  refine ⟨v0, by simpa using SL 2 (by omega), v1, by simpa using SL 3 (by omega),
    v2, by simpa using SL 4 (by omega), gen ^ (3 * P), by simpa using SL 5 (by omega), ?_⟩
  rw [hc0]
  -- the head rounds: `2p` of them, from the combiner's state
  obtain ⟨sl, sl', s4, sw, se, sc⟩ := seg_mem (s := s) hcl h4 (a := 0) (n := 2 * p)
    (by omega) hwc hrow hnrow
  have hs0 : (gkSeg s st D 0 (2 * p)).2 = (gkRunL s st D (2 * p)).2 := by
    rw [(gkSeg_facts hcl (show 0 + 2 * p ≤ st.point.length by omega)).1, Nat.zero_add]
  refine gkLoopV_of_run (S := (gkRunL s st D 0).2.2.state) sl sl' s4 sw se
    (by rw [← gkSeg_eq]; exact sc) ?_
  rw [← gkSeg_eq, hs0]
  refine retRun_iff.mpr ⟨tr P, by simpa using hrst 0 (Nat.zero_le _),
    by simpa using Rh 0 (Nat.zero_le _) 0 (by omega),
    by simpa [show 4 * (2 * p) = 8 * p by ring] using Rh 0 (Nat.zero_le _) 1 (by omega),
    by simpa using Rh 0 (Nat.zero_le _) 2 (by omega),
    isInK_add (by simpa using gen_pow_isInK 0) (gen_pow_isInK _), fun hne => ?_, ?_⟩
  · -- the loop
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact absurd (by rw [h0, pow_zero, e_add_self]) hne
      · exact h0
    rw [show (1 : E) = gen ^ 0 from (pow_zero _).symm]
    refine glLoop_complete hp ho hm0 fun i _ hi => ?_
    obtain ⟨il, il', i4, iw, ie, ic⟩ := seg_mem (s := s) hcl h4 (a := 2 * p + 8 * i) (n := 8)
      (by omega) hwc hrow hnrow
    have hsg := (gkSeg_facts (s := s) hcl (show 2 * p + 8 * i + 8 ≤ st.point.length by omega)).1
    rw [gkSeg_eq] at hsg ic
    refine ⟨tr (P + i), cur * gen ^ (4 * (2 * p + 8 * i)), (gkRunL s st D (2 * p + 8 * i)).2.1,
      tr (P + (i + 1)), _, _, (gkRunL s st D (2 * p + 8 * i)).2.2.state, il,
      by rw [← il']; exact il, i4, by simpa using Rh i hi.le 0 (by omega), hrptr i hi.le,
      by simpa using Rh i hi.le 1 (by omega), by simpa using Rh i hi.le 2 (by omega), iw, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← pow_add]; simpa [Nat.add_comm] using ie
    · rw [mul_assoc, ← pow_add, show 42 + 2 * p + 8 * i = 42 + (2 * p + 8 * i) by ring]
      exact ic
    · simpa [show 3 * i + 3 = 3 * (i + 1) + 0 by ring] using Rh (i + 1) (by omega) 0 (by omega)
    · rw [hsg, show 2 * p + 8 * i + 8 = 2 * p + 8 * (i + 1) by ring]
      exact hrst (i + 1) (by omega)
    · rw [show 3 * i + 4 = 3 * (i + 1) + 1 by ring, mul_assoc, ← pow_add,
        show 4 * (2 * p + 8 * i) + 32 = 4 * (2 * p + 8 * (i + 1)) by ring]
      simpa using Rh (i + 1) (by omega) 1 (by omega)
    · rw [show 3 * i + 5 = 3 * (i + 1) + 2 by ring, hsg, show 2 * p + 8 * i + 8 = 2 * p + 8 * (i + 1) by ring]
      simpa using Rh (i + 1) (by omega) 2 (by omega)
  · -- the tail: `2 - o` rounds from record `P + m`, then the children
    have e3 : sqE (gen ^ m) * gen ^ m = gen ^ (3 * m) := by simp only [sqE]; ring
    have e8 : sqE (sqE (sqE (gen ^ m))) = gen ^ (8 * m) := by simp only [sqE]; ring
    simp only [e3, e8]
    obtain ⟨tl', tl'', t4, tw, te, tc⟩ := seg_mem (s := s) hcl h4 (a := 2 * p + 8 * m) (n := k' + 1)
      (by omega) hwc hrow hnrow
    have hrunT : (gkSeg s st D (2 * p + 8 * m) (k' + 1)).2 = (D.run s st).2 := by
      rw [(gkSeg_facts hcl (show 2 * p + 8 * m + (k' + 1) ≤ st.point.length by omega)).1,
        show 2 * p + 8 * m + (k' + 1) = st.point.length by omega, gkRunL_run hcl]
    rw [gkSeg_eq] at tc hrunT
    refine ⟨tr (P + m), by rw [loadHolds_mul_gen_pow]; simpa using Rh m le_rfl 0 (by omega),
      cur * gen ^ (4 * (2 * p + 8 * m)),
      by rw [loadHolds_mul_gen_pow]; simpa using Rh m le_rfl 1 (by omega),
      (gkRunL s st D (2 * p + 8 * m)).2.1,
      by rw [loadHolds_mul_gen_pow]; simpa using Rh m le_rfl 2 (by omega), ?_⟩
    rw [hk]
    refine gkLoopV_of_ptrAt (n := k') (q := 0) (hrptr m le_rfl) tl' (tl''.symm.trans tl') t4
      (by rw [Nat.mul_zero, pow_zero, mul_one]; exact tw) ?_ ?_ ?_
    · rw [pow_zero, mul_one, mul_assoc, ← pow_add]; exact te
    · rw [Nat.add_zero, pow_zero, mul_one, mul_assoc, ← pow_add,
        show 42 + 2 * p + 8 * m = 42 + (2 * p + 8 * m) by ring]
      exact tc
    · rw [hrunT]
      have hrunEta : (D.run s st).2.2 = ⟨(D.run s st).2.2.state, []⟩ :=
        fs_eta_nil (gkrRun_pend _ _ _ _ rfl)
      have hsb : D.sb s st = (((⟨(D.run s st).2.2.state, []⟩ : Fs).absorbAll D.ch0 dsObserve).absorbAll
          D.ch1 dsObserve).absorbAll D.ch2 dsObserve := by
        unfold GkStepD.sb
        rw [hrunEta]
      have hy : ReadsAt rd (row * gen ^ 40) ((D.sb s st).squeezeN 2).1 := (tbReadsAt_append.mp hnrow).1
      have hst : StateAt rd (tl (2 * p + 8 * m + (k' + 1) + 2)) ((D.sb s st).squeezeN 2).2.state := hnst
      have hvs : (D.st' s st 2).values = [multilinearEval D.ch0 ((D.sb s st).squeezeN 2).1,
          multilinearEval D.ch1 ((D.sb s st).squeezeN 2).1,
          multilinearEval D.ch2 ((D.sb s st).squeezeN 2).1] := rfl
      rw [hvs] at hnext
      rw [hsb] at hy hst hnext
      refine oddPad_of ho (fun ho1 => ?_) (glKids_complete (tok := tl (2 * p + 8 * m + (k' + 1) + 2))
        hc0l hc1l hc2l ?_ hchk hy hst ?_)
      · have := hpad ho1
        rw [loadHolds_mul_gen_pow] at this
        rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow]
        rw [show 42 + 2 * p + (8 * m + 1) = 40 + (2 * p + 8 * m + (k' + 1) + 2) by omega]
        exact this
      · rw [mul_assoc, ← pow_add, hk,
          show 4 * (2 * p + 8 * m) + 4 * (k' + 1) = 4 * (2 * p + 8 * m + (k' + 1)) by ring]
        exact hwk
      · have e1 : layers * gen ^ (6 * (2 * p + 8 * m + (k' + 1))) * gen ^ 12 =
            layers * gen ^ (6 * (2 * p + 8 * m + (k' + 1) + 2)) := by ring
        have e2 : cur * gen ^ (4 * (2 * p + 8 * m)) * gen ^ (4 * (2 - o) + 12) =
            cur * gen ^ (4 * (2 * p + 8 * m + (k' + 1)) + 12) := by rw [hk]; ring
        have e3 : gen ^ (3 * P) * (sqE (gen ^ m * gen) * (gen ^ m * gen)) = gen ^ (3 * (P + m + 1)) := by
          simp only [sqE]; ring
        rw [e1, e2, e3]
        simpa using hnext

end
end LeanVM.Guest.Functions.Tables
