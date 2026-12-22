/-
  LeanVM.Guest.B1.Pcs.OpenSound

  B1 for `pcs_open`, soundly: one opening of leanPCS runs on the scalars and the phases the witness
  reads off its frames.
-/

module

public import LeanVM.Guest.B1.Pcs.StatementSound
public import LeanVM.Guest.B1.Pcs.OpenChain
public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.B1.Pcs.Glued
import LeanVM.Guest.B1.Eq.EqPrefix
import LeanVM.Guest.B1.Eq.PlusOne
import LeanVM.Guest.B1.Terminal.EqMath
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.B1.VerifySub.Front
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_open»
import Mathlib.Tactic.Ring

/-!
# `pcs_open`, soundly

From a call of `pcs_open` on a claim's record (`OpenBody.lean`'s template), under a call relation
that unfolds at a frame map, the whole opening runs (`OpenRun`):

* `openSeed_sound`: the seed's permutation and the first squeeze are the sponge's of the claim's
  seed, the batching challenge its first challenge;
* `openRecord_sound`: level `0`'s start lies at the chain;
* `openLoop0_calls`, `openLoop1_calls`: the two loops call `pcs_level` and `pcs_glued` on each
  level's cells;
* `eq_pair`: two eq chains give a point's eq weight at the closing point rotated left by level
  `0`'s folds;
* **`pcs_open_soundW`**: `OpenSoundW` from the callees' roles: the levels chain (`LevelsRun`), the
  final level runs, the glued weights' loop adds the chain's sums (`glued_chain`), and the
  assertion is the terminal's equation (`openRun_of_levels`), on the scalars at the stream and the
  phases `pcsLevelOf` reads.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

variable {rd : Reader} {C : CallRel} {V : FrameMap}

/-! ## Small facts -/

/-- A power of a power of `g`, the stride first. -/
theorem gen_pow_stride (s j : ℕ) : gen ^ (s * j) = (gen ^ j) ^ s := by
  rw [← pow_mul, Nat.mul_comm]

/-- Three words of `K` packed on the tower are the word of these limbs. -/
theorem tower3 (a b c : K) :
    ofK a + word 0 1 * ofK b + word 0 0 1 * ofK c = E.ofLimbs a b c := by
  rw [word_y, word_y_sq, ofK_add_y_mul_ofK, ofK_eq_ofLimbs c, mul_comm (y * y), ← mul_assoc,
    ofLimbs_mul_y, ofLimbs_mul_y, add_limbs]
  simp

/-- A run of memory, read in two parts. -/
theorem readsAt_take_drop {p : E} {xs : List E} (h : ReadsAt rd p xs) (a : ℕ)
    (ha : a ≤ xs.length) : ReadsAt rd p (xs.take a) ∧ ReadsAt rd (p * gen ^ a) (xs.drop a) := by
  have := readsAt_append.mp (by rw [List.take_append_drop]; exact h :
    ReadsAt rd p (xs.take a ++ xs.drop a))
  rwa [List.length_take, Nat.min_eq_left ha] at this

/-- The words of a run of memory, read back. -/
theorem readN_of_readsAt {p : E} {xs : List E} (h : ReadsAt rd p xs) :
    readN rd p xs.length = xs := by
  refine List.ext_getElem (by simp [readN]) fun k h1 h2 ↦ ?_
  simp only [readN, List.getElem_map, List.getElem_range]
  exact memRead_of_load (h k h2)

/-- **A prefix chain against a point's `1 +`** is the seed times the eq weight. -/
theorem prefixProd_eqEval (seed : E) (as xs : List E) (h : as.length = xs.length) :
    prefixProd seed as (xs.map (1 + ·)) as.length = seed * eqEval as xs := by
  rw [prefixProd_eq_prod _ _ _ _ le_rfl (by rw [List.length_map, h]), VerifySub.eqEval_prod, h,
    min_self]
  refine congrArg (seed * ·) (Finset.prod_congr rfl fun t ht ↦ ?_)
  have ht' : t < xs.length := Finset.mem_range.mp ht
  rw [List.getD_eq_getElem (xs.map (1 + ·)) 0 (by rw [List.length_map]; exact ht'),
    List.getElem_map, List.getD_eq_getElem xs 0 ht']
  ring

/-- **A run of a whole opening reads `openScalars n` scalars.** -/
theorem OpenRun.length_xs {n : ℕ} {commitment : Commitment} {claim : PcsClaim n} {xs : List E}
    {os : List (List LeanPcs.Opening)} (h : OpenRun n commitment claim xs os) :
    xs.length = openScalars n := by
  obtain ⟨epsilon, opened, s', roots', hrun, -⟩ := h.runs
  obtain ⟨sp', -, hr⟩ := hrun
    ⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, [], none⟩ ⟨rfl, rfl, rfl⟩ [] []
  rw [List.append_nil, List.append_nil, openRoots_eq] at hr
  have := (whirOpen_reads (shake256_320With (M := Id) keccakF1600) keccakF1600 h.h16 h.h32 hr).1
  simpa using this

/-! ## The seed and level `0`'s start -/

/-- The seed's permutation, from the zero state: the seed's three cells, then zeros. -/
theorem permOf_seed (d : Digest320) :
    permOf (digestEven d ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) =
      keccakF1600 (Compile.seedInput #v[d[0], d[1], d[2], d[3]] #v[d[4], 0, 0, 0]) := by
  rw [permOf, ← VerifySub.stateOfCells_seed]
  exact congrArg keccakF1600 (congrArg (stateOfCells · false) (funext fun c ↦ by
    fin_cases c <;> rfl))

/-- **The opening's sponge**: for the seed `seed` at the claim's record, the batching challenge is
the first challenge of the sponge seeded by it, and the pointer names the sponge after it. -/
theorem openSeed_sound {σ : Val} {next : Prop} {kret : List E → Prop} {seed : Digest320}
    (hseed : ReadsAt rd (σ (.n 1) * gen ^ 7) (digestEven seed))
    (h : Stmt.HoldsList C rd σ openSeed next kret) :
    σ (.n 53) = (⟨keccakF1600 (Compile.seedInput #v[seed[0], seed[1], seed[2], seed[3]]
        #v[seed[4], 0, 0, 0]), []⟩ : Fs).squeeze.1 ∧
      PtrOf rd (σ (.n 54)) (⟨keccakF1600 (Compile.seedInput #v[seed[0], seed[1], seed[2], seed[3]]
        #v[seed[4], 0, 0, 0]), []⟩ : Fs).squeeze.2.state ∧ next := by
  rw [openSeed, holdsList_append, holdsList_append] at h
  simp only [holds_challengeT, permA, addrT, Stmt.HoldsList, Stmt.Holds] at h
  obtain ⟨l17, l18, l19, -, c21, c22, c23, c24, hk1, hk2, hch, haddr, hnext⟩ := h
  simp only [Atom.Holds] at l17 l18 l19 c21 c22 c23 c24
  have hlen : (digestEven seed).length = 3 := by simp [digestEven]
  have hd : ∀ k (hk : k < 3) (w : E), LoadHolds rd (σ (.n 1)) (7 + k) w →
      w = (digestEven seed)[k]'(by rw [hlen]; exact hk) := fun k hk w hw ↦ by
    have := hseed k (by rw [hlen]; exact hk)
    rw [loadHolds_mul_gen_pow] at this
    exact loadHolds_unique hw this
  have e17 := hd 0 (by omega) _ l17
  have e18 := hd 1 (by omega) _ l18
  have e19 := hd 2 (by omega) _ l19
  have hk1' : Stmt.HoldsList C rd σ [permA openSeedIns (vRun 25 13) 21] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk1
  have hp1 := (Tables.permHolds_of (by simp) hk1').1
  have hins : openSeedIns.map σ = digestEven seed ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
    simp only [openSeedIns, List.map_cons, List.map_nil, e17, e18, e19, c21, c22, c23, c24]
    simp [digestEven]
  have r1 : RunOf σ (vRun 25 13) (keccakF1600 (Compile.seedInput
      #v[seed[0], seed[1], seed[2], seed[3]] #v[seed[4], 0, 0, 0])) :=
    runOf_of_holds (by simp) fun c ↦ by rw [hp1 c, hins, permOf_seed]
  have hk2' : Stmt.HoldsList C rd σ
      [permA ([.n 21, .n 21, .n 21, .n 21, .n 21, .n 22, .n 23, .n 24] ++ vRun 33 5)
        (vRun 38 13) 21] True fun _ ↦ True := by
    simpa only [permA, Stmt.HoldsList, Stmt.Holds, and_true] using hk2
  have r2 := Tables.perm_next_of (pend := [])
    (rate := [.n 21, .n 21, .n 21, .n 21, .n 21, .n 22, .n 23, .n 24])
    (by simp [VerifySub.rateOf_nil, c21, c22, c23, c24]) r1 (Tables.permHolds_of (by simp) hk2').1
  exact ⟨Tables.runOf_challenge r2 hch, (addrT_stateAt (by simp) haddr r2).ptrOf, hnext⟩

/-- **Level `0`'s start lies at the chain**: the sponge's pointer, the stream, the claim
`value + ε · oodValue` and the commitment's root. -/
theorem openRecord_sound {σ : Val} {next : Prop} {kret : List E → Prop} {c : ClaimRec} {eps : E}
    (hrec : ClaimRecAt rd (σ (.n 1)) c) (heps : σ (.n 53) = eps)
    (h : Stmt.HoldsList C rd σ openRecord next kret) :
    LevelStartAt rd (σ (.n 9)) ⟨σ (.n 54), σ (.n 6), c.value + eps * c.oodValue, c.root⟩ ∧
      next := by
  simp only [openRecord, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨s54, s6, l55, l56, m57, a58, s58, l59, c60, l61, m62, a63, c64, l65, m66, a67, s67,
    l68, c69, l70, m71, a72, s72, hnext⟩ := h
  obtain ⟨hroot, hood, hval, -, -⟩ := hrec.parts
  have hr : ∀ k (hk : k < 5) (w : E), LoadHolds rd (σ (.n 1)) k w →
      w = ofK (K.ofLane c.root[k]) := fun k hk w hw ↦ by
    have := hroot k (by simpa [digestLanes] using hk)
    have h2 := loadHolds_unique hw this
    simpa [digestLanes] using h2
  refine ⟨⟨s54, s6, ?_, ?_, ?_⟩, hnext⟩
  · rw [a58, m57, heps, loadHolds_unique l55 hval, loadHolds_unique l56 hood] at s58
    exact s58
  · rw [a67, a63, m66, m62, c60, c64, hr 0 (by omega) _ l59, hr 1 (by omega) _ l61,
      hr 2 (by omega) _ l65, tower3] at s67
    exact s67
  · rw [a72, m71, c69, hr 3 (by omega) _ l68, hr 4 (by omega) _ l70, word_y,
      ofK_add_y_mul_ofK] at s72
    exact s72

/-! ## The two loops -/

/-- The loop over the levels calls `pcs_level` on each level's record, shape and place in the
point. -/
theorem openLoop0_calls (hU : UnfoldsV rd C V) {m : ℕ} (hm : m < 2 ^ 32)
    {chain levels pt tabs : E} :
    ∀ j, j < m → C fn_idx% «pcs_open_loop0» [gen ^ j, gen ^ m, chain, levels, pt, tabs] [] →
      ∀ k, j ≤ k → k < m → C fn_idx% «pcs_level__L0_L5»
        [chain * gen ^ (pcsLv * k), levels * gen ^ (pcsLs * k), pt * gen ^ (1 + pcsFold * k),
          tabs] [] := by
  intro j hj hc
  refine loop_calls (A := fun j ↦ [gen ^ j, gen ^ m, chain, levels, pt, tabs])
    (P := fun k ↦ C fn_idx% «pcs_level__L0_L5»
      [chain * gen ^ (pcsLv * k), levels * gen ^ (pcsLs * k), pt * gen ^ (1 + pcsFold * k),
        tabs] []) (fun j hj hc ↦ ?_) (m - j) j (by omega) (by omega) hc
  obtain ⟨hargs, hb⟩ := body_of hU openLoop0_body hc
  generalize V fn_idx% «pcs_open_loop0» [gen ^ j, gen ^ m, chain, levels, pt, tabs] [] = σ
    at hargs hb
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ : σ (.n 0) = gen ^ j ∧ σ (.n 1) = gen ^ m ∧
      σ (.n 2) = chain ∧ σ (.n 3) = levels ∧ σ (.n 4) = pt ∧ σ (.n 5) = tabs := by
    simpa [osParams, List.range_succ] using hargs
  simp only [openLoop0Body, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, c16, m17, m18, m19, m20, m21, hcall,
    c22, m23, a24, c25, m26, -, hnext, -⟩ := hb
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [m10, m9, m8, m7, m6, m15, m14, m13, m12, m11, m21, m20, m19, m18, m17, c16, e0, e2, e3,
      e4, e5, word_gen] at hcall
    rw [gen_pow_stride pcsLv j, pow_add, gen_pow_stride pcsFold j, pow_one,
      show pcsLv = 10 from rfl, show pcsFold = 5 from rfl]
    convert hcall using 3 <;> ring_nf
  · have hne : σ (.n 24) ≠ 0 := by
      rw [a24, m23, c22, e0, e1, word_gen, ← pow_succ]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have := hnext hne
    rw [m26, c25, e0, e1, e2, e3, e4, e5, word_gen, ← pow_succ] at this
    exact this

/-- The loop over the glued weights calls `pcs_glued` on each level's record and shape, the
closing point's coordinates after its folds and their `1 +`, and its cells of `acc`. -/
theorem openLoop1_calls (hU : UnfoldsV rd C V) {m : ℕ} (hm : m < 2 ^ 32)
    {chain levels pt pt1 acc : E} :
    ∀ j, j < m →
      C fn_idx% «pcs_open_loop1» [gen ^ j, gen ^ m, chain, levels, pt, pt1, acc] [] →
      ∀ k, j ≤ k → k < m → C fn_idx% «pcs_glued»
        [chain * gen ^ (pcsLv * k), levels * gen ^ (pcsLs * k),
          pt * gen ^ (pcsFold0 + pcsFold * k), pt1 * gen ^ (pcsFold0 + pcsFold * k),
          acc * gen ^ (2 * k)] [] := by
  intro j hj hc
  refine loop_calls (A := fun j ↦ [gen ^ j, gen ^ m, chain, levels, pt, pt1, acc])
    (P := fun k ↦ C fn_idx% «pcs_glued»
      [chain * gen ^ (pcsLv * k), levels * gen ^ (pcsLs * k),
        pt * gen ^ (pcsFold0 + pcsFold * k), pt1 * gen ^ (pcsFold0 + pcsFold * k),
        acc * gen ^ (2 * k)] []) (fun j hj hc ↦ ?_) (m - j) j (by omega) (by omega) hc
  obtain ⟨hargs, hb⟩ := body_of hU openLoop1_body hc
  generalize V fn_idx% «pcs_open_loop1» [gen ^ j, gen ^ m, chain, levels, pt, pt1, acc] [] = σ
    at hargs hb
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ : σ (.n 0) = gen ^ j ∧ σ (.n 1) = gen ^ m ∧
      σ (.n 2) = chain ∧ σ (.n 3) = levels ∧ σ (.n 4) = pt ∧ σ (.n 5) = pt1 ∧
      σ (.n 6) = acc := by
    simpa [osParams, List.range_succ] using hargs
  simp only [openLoop1Body, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨c7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18, m19, m20, m21, m22, m23, m24,
    m25, hcall, c26, m27, a28, c29, m30, -, hnext, -⟩ := hb
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [m16, m15, m14, m13, m12, m21, m20, m19, m18, m17, m22, m23, m11, m10, m9, m8, m25, m24,
      c7, e0, e2, e3, e4, e5, e6, word_two_pow (by decide)] at hcall
    rw [gen_pow_stride pcsLv j, pow_add, gen_pow_stride pcsFold j, gen_pow_stride 2 j,
      show pcsLv = 10 from rfl, show pcsFold = 5 from rfl]
    convert hcall using 3 <;> ring_nf
  · have hne : σ (.n 28) ≠ 0 := by
      rw [a28, m27, c26, e0, e1, word_gen, ← pow_succ]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have := hnext hne
    rw [m30, c29, e0, e1, e2, e3, e4, e5, e6, word_gen, ← pow_succ] at this
    exact this

/-! ## The claim's weights -/

/-- **A point's eq weight at the closing point rotated left by level `0`'s folds**, from its two
eq chains: the first over the point's first coordinates against the closing point past level `0`'s
folds, the second, seeded by the first's last cell, over its last coordinates against the closing
point's first. -/
theorem eq_pair {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {eqa eqb seed pnt pt1 v : E}
    {p P : List E} (hp : p.length = n) (hP : P.length = n) (hpr : ReadsAt rd pnt p)
    (hP1 : ReadsAt rd pt1 (P.map (1 + ·))) {r0 r1 : List E}
    (h0 : coreProgram.Rel rd fn_idx% «eq_prefix_chain»
      [eqa, seed, pnt, pt1 * gen ^ pcsFold0, gen ^ (n - pcsFold0)] r0)
    (hv : LoadHolds rd eqa (n - pcsFold0) v)
    (h1 : coreProgram.Rel rd fn_idx% «eq_prefix_chain»
      [eqb, v, pnt * gen ^ (n - pcsFold0), pt1, gen ^ pcsFold0] r1) :
    LoadHolds rd eqb pcsFold0 (seed * eqEval p (P.drop pcsFold0 ++ P.take pcsFold0)) := by
  have h6 : pcsFold0 = 6 := rfl
  obtain ⟨-, -, n0, hn0, hg0, as, bs, hal, hbl, hA, hB, hc0⟩ :=
    (eq_prefix_chain_holds rd _ _).mp h0
  obtain rfl : n - pcsFold0 = n0 := gen_pow_inj (by omega) (by omega) hg0
  obtain ⟨-, -, n1, hn1, hg1, as', bs', hal', hbl', hA', hB', hc1⟩ :=
    (eq_prefix_chain_holds rd _ _).mp h1
  obtain rfl : pcsFold0 = n1 := gen_pow_inj (by omega) (by omega) hg1
  obtain ⟨hp0, hp1⟩ := readsAt_take_drop hpr (n - pcsFold0) (by omega)
  obtain ⟨hq0, hq1⟩ := readsAt_take_drop hP1 pcsFold0 (by rw [List.length_map]; omega)
  obtain rfl := readsAt_unique hA hp0 (by rw [hal, List.length_take]; omega)
  obtain rfl := readsAt_unique hB hq1 (by rw [hbl, List.length_drop, List.length_map]; omega)
  obtain rfl := readsAt_unique hA' hp1 (by rw [hal', List.length_drop]; omega)
  obtain rfl := readsAt_unique hB' hq0 (by rw [hbl', List.length_take, List.length_map]; omega)
  have hv' := loadHolds_unique hv (hc0 _ le_rfl)
  have e0 : prefixProd seed (p.take (n - pcsFold0)) ((P.map (1 + ·)).drop pcsFold0)
      (n - pcsFold0) = seed * eqEval (p.take (n - pcsFold0)) (P.drop pcsFold0) := by
    have := prefixProd_eqEval seed (p.take (n - pcsFold0)) (P.drop pcsFold0)
      (by rw [List.length_take, List.length_drop]; omega)
    rwa [List.length_take, Nat.min_eq_left (by omega), List.map_drop] at this
  have e1 : prefixProd v (p.drop (n - pcsFold0)) ((P.map (1 + ·)).take pcsFold0) pcsFold0 =
      v * eqEval (p.drop (n - pcsFold0)) (P.take pcsFold0) := by
    have := prefixProd_eqEval v (p.drop (n - pcsFold0)) (P.take pcsFold0)
      (by rw [List.length_take, List.length_drop]; omega)
    rwa [List.length_drop, show p.length - (n - pcsFold0) = pcsFold0 by omega,
      List.map_take] at this
  have hres := hc1 _ le_rfl
  rw [e1, hv', e0, mul_assoc, ← VerifySub.eqEval_append
    (by rw [List.length_take, List.length_drop]; omega), List.take_append_drop] at hres
  exact hres

/-! ## The opening -/

/-- The phase the witness reads of a level before the final one is the level's call's. -/
theorem pcsLevelOf_level {n : ℕ} (σo : Val) (tabs : E) {k : ℕ} (hk : k + 1 < levelCount n) :
    pcsLevelOf rd V n σo tabs k = levelPhaseOf rd V n k
      (levelRecPtr (σo (.n (val% «pcs_open» "chain"))) k)
      (levelShapePtr (σo (.n (val% «pcs_open» "shape"))) k)
      (levelPt (σo (.n (val% «pcs_open» "pt"))) k) tabs := by
  unfold pcsLevelOf
  simp only [hk, ↓reduceIte]
  rfl

/-- The phase the witness reads of the final level is the final level's call's. -/
theorem pcsLevelOf_final {n : ℕ} (σo : Val) (tabs : E) :
    pcsLevelOf rd V n σo tabs (levelCount n - 1) = finalPhaseOf rd V n
      (levelRecPtr (σo (.n (val% «pcs_open» "chain"))) (levelCount n - 1))
      (levelShapePtr (σo (.n (val% «pcs_open» "shape"))) (levelCount n - 1))
      (levelPt (σo (.n (val% «pcs_open» "pt"))) (levelCount n - 1)) tabs
      (σo (.n (val% «pcs_open» "claim"))) (σo (.n (val% «pcs_open» "yr_at_tail"))) := by
  unfold pcsLevelOf
  have h : ¬ levelCount n - 1 + 1 < levelCount n := by omega
  simp only [h, ↓reduceIte]
  rfl

/-- **`pcs_open` is sound, on the frames**: under a call relation that unfolds at a frame map and
lies below the program's, on a memory image, from the callees' roles. -/
theorem pcs_open_soundW (hU : UnfoldsV rd C V) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hG : GrindImage rd) (hcal : Callees rd C V) : OpenSoundW rd C V := by
  intro i crec point oodp tabs rets hi hc hwt hsp commitment claim hco
  have h16 : 16 ≤ pcsMinVars + i := Nat.le_add_right _ _
  have h32 : pcsMinVars + i ≤ 32 := hi
  generalize hn : pcsMinVars + i = n at h16 h32 commitment claim hco ⊢
  obtain ⟨hL2, hL6⟩ := levelCount_bounds h16 h32
  obtain ⟨hargs, hb⟩ := body_of hU open_body hc
  set σ := V fn_idx% «pcs_open» [gen ^ i, crec, point, oodp, tabs] rets with hσ
  obtain ⟨e0, e1, e2, e3, e4⟩ : σ (.n 0) = gen ^ i ∧ σ (.n 1) = crec ∧ σ (.n 2) = point ∧
      σ (.n 3) = oodp ∧ σ (.n 4) = tabs := by
    simpa [osParams, List.range_succ] using hargs
  rw [openBody, holdsList_append, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append] at hb
  -- the head: the shape record
  rw [openHead, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    true_and] at hb
  obtain ⟨-, hshd, hb⟩ := rcT_sound hG.memOk (by decide) (by decide) hb
  have hi17 : i < 17 := by
    have : pcsMinVars = 16 := rfl
    omega
  obtain ⟨hlt, hshc⟩ := dispatch_arm hshd e0 (by omega) (by decide)
  obtain ⟨-, hshape⟩ := hcal.shape i hlt _ _ hshc
  rw [hn] at hshape
  obtain ⟨⟨hmid, hyr, hrest⟩, hrows⟩ := hshape
  -- the sponge and level `0`'s start
  have hrec : ClaimRecAt rd (σ (.n 1)) (claimRecOf n commitment claim) := e1 ▸ hco.record
  obtain ⟨heps, hptr, hb⟩ := openSeed_sound (hrec.parts.2.2.2.1) hb
  have hseedEq : claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim =
      keccakF1600 (Compile.seedInput
        #v[(claimRecOf n commitment claim).seed[0], (claimRecOf n commitment claim).seed[1],
          (claimRecOf n commitment claim).seed[2], (claimRecOf n commitment claim).seed[3]]
        #v[(claimRecOf n commitment claim).seed[4], 0, 0, 0]) :=
    claimSeedWith_keccakF1600 ⟨n, 1⟩ commitment claim
  rw [← hseedEq] at heps hptr
  set s0 : Fs := ⟨claimSeedWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment claim, []⟩ with hs0
  obtain ⟨hstart, hb⟩ := openRecord_sound hrec heps hb
  -- the levels
  rw [openLevels, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨l73, c74, m75, hb⟩ := hb
  obtain ⟨-, c80, m81, hlev0, c82, a83, c84, c85, m86, -, hloop0, m87, m88, m89, m90, m91, c92,
    m93, m94, m95, m96, m97, m98, c99, m100, m101, m102, m103, m104, l105, hfinal, hplus,
    hb⟩ := rcT_sound hG.memOk (by decide) (by decide) hb
  set m := levelCount n - 1 with hm
  have hmL : m + 1 = levelCount n := by omega
  have h75 : σ (.n 75) = gen ^ m := by
    rw [m75, c74, loadHolds_unique l73 hmid, word_gen, ← pow_succ]
    congr 1
    omega
  have hhead : word (2 ^ pcsHead) 0 = gen ^ pcsHead := word_two_pow (by decide)
  have h81 : σ (.n 81) = levelShapePtr (σ (.n 5)) 0 := by
    rw [m81, c80, hhead, levelShapePtr, Nat.mul_zero, Nat.add_zero]
  -- each level's call
  have hcalls : ∀ k, 1 ≤ k → k < m → C fn_idx% «pcs_level__L0_L5»
      [levelRecPtr (σ (.n 9)) k, levelShapePtr (σ (.n 5)) k, levelPt (σ (.n 7)) k, tabs] [] := by
    intro k hk1 hkm
    have hne : σ (.n 83) ≠ 0 := by
      rw [a83, c82, h75, word_gen, ← pow_one gen, ← pow_mul, Nat.one_mul]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have hl := hloop0 hne
    rw [c84, h75, m86, c85, hhead, e4, word_gen, ← pow_one gen, ← pow_mul, Nat.one_mul] at hl
    have := openLoop0_calls hU (m := m) (by omega) 1 (by omega) hl k hk1 hkm
    rw [levelRecPtr, levelShapePtr, levelPt, ite_eq_right (by omega), pow_add, ← mul_assoc]
    exact this
  have hlevs : ∀ k, k < m → ∀ (S : KeccakState) (st : LevelStart),
      LevelStartAt rd (levelRecPtr (σ (.n 9)) k) st → PtrOf rd st.fs S →
      ∃ (d : LevelData) (next : LevelStart) (g : LevelGlue),
        LevelRuns rd n k (levelRecPtr (σ (.n 9)) k) (levelPt (σ (.n 7)) k) S st d next g ∧
          d.phase = pcsLevelOf rd V n σ tabs k := by
    intro k hkm S st hst hS
    have hk1 : k + 1 < levelCount n := by omega
    have hcall : C (levelFn k)
        [levelRecPtr (σ (.n 9)) k, levelShapePtr (σ (.n 5)) k, levelPt (σ (.n 7)) k, tabs]
        [] := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [levelFn, ite_eq_left rfl, levelRecPtr, Nat.mul_zero, pow_zero, mul_one, ← h81, levelPt,
          ite_eq_left rfl, ← e4]
        exact hlev0
      · rw [levelFn, ite_eq_right (by omega)]
        exact hcalls k hk hkm
    obtain ⟨-, hrun⟩ := pcs_level_soundW h16 h32 hk1 hU hle (hcal.tree n k h16 h32 (by omega))
      hcall
    obtain ⟨d, next, g, hruns, hph⟩ := hrun S st hG hst hS (hrows k (by omega)) hwt hsp
    exact ⟨d, next, g, hruns, by rw [hph, pcsLevelOf_level σ tabs hk1]⟩
  obtain ⟨ds, S', st', hchain⟩ := levelsRun_of_levels hlevs m 0 (by omega) s0.squeeze.2.state _
    (by rw [levelRecPtr, Nat.mul_zero, pow_zero, mul_one]; exact hstart) hptr
  have hdsl : ds.length = m := by have := hchain.length; omega
  obtain ⟨hstm, hSm⟩ := hchain.endAt
    (by rw [levelRecPtr, Nat.mul_zero, pow_zero, mul_one]; exact hstart) hptr
  -- the final level
  have h91 : σ (.n 91) = levelRecPtr (σ (.n 9)) m := by
    rw [m91, m90, m89, m88, m87, h75, levelRecPtr, gen_pow_stride pcsLv m,
      show pcsLv = 10 from rfl]
    ring
  have h98 : σ (.n 98) = levelShapePtr (σ (.n 5)) m := by
    rw [m98, m97, m96, m95, m94, m93, c92, hhead, h75, levelShapePtr, pow_add,
      gen_pow_stride pcsLs m, show pcsLs = 10 from rfl]
    ring
  have h104 : σ (.n 104) = levelPt (σ (.n 7)) m := by
    rw [m104, m103, m102, m101, m100, c99, h75, word_gen, levelPt, ite_eq_right (by omega),
      pow_add, gen_pow_stride pcsFold m, show pcsFold = 5 from rfl]
    ring
  rw [h91, h98, h104, e4, loadHolds_unique l105 hyr] at hfinal
  obtain ⟨fd, cl, res, hrets, hfin, hphf⟩ := pcs_final_soundW h16 h32 hU hle
    (hcal.tree n m h16 h32 (by omega)) hfinal S' st' hG hstm hSm (hrows m (by omega)) rfl hwt
    hsp
  obtain ⟨hcl, hres⟩ : σ (.n 106) = cl ∧ σ (.n 107) = res := by
    simpa using hrets
  -- the closing point and its `1 +`
  have hPl : (tailPoint ds fd).length = n := by
    rw [hchain.tail_length hmL hfin, levelVars_zero]
    have : levelFold 0 ≤ 16 := by decide
    omega
  have hPr : ReadsAt rd (σ (.n 7)) (tailPoint ds fd) := by
    have := hchain.tail_reads hfin
    rwa [levelPt, ite_eq_left rfl] at this
  obtain ⟨hplt, hplc⟩ := dispatch_arm hplus e0 (by omega) (by decide)
  have hpl : plusOneArms[i] = plusOneRunNames.getD (pcsMinVars + i) 0 := by simp [plusOneArms]
  rw [hpl, hn] at hplc
  obtain ⟨⟨xs, hxl, hxr, hx1⟩, -⟩ := (plus_one_run_holds n (by omega) rd _ _).mp (hle _ _ _ hplc)
  obtain rfl := readsAt_unique hxr hPr (by rw [hxl, hPl])
  -- the glued weights
  simp only [openGlued, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨c109, s109, s106, c110, a111, c112, c113, m114, -, hloop1, m115, m116, hb⟩ := hb
  have hgl : ∀ k (hk : k < ds.length), GluedOut rd (σ (.n 10) * gen ^ (2 * (0 + k))) ds[k]
      (0 + k) (levelVars n (0 + k)) (tailPoint (ds.drop (k + 1)) fd) := by
    intro k hk
    rw [Nat.zero_add]
    have hkm : k < m := hdsl ▸ hk
    have hne : σ (.n 111) ≠ 0 := by
      rw [a111, c110, h75, word_one, ← pow_zero gen]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have hl := hloop1 hne
    rw [c112, h75, m114, c113, hhead, word_one, ← pow_zero gen] at hl
    have hcall0 := openLoop1_calls hU (m := m) (by omega) 0 (by omega) hl k (Nat.zero_le _) hkm
    have hcall : C fn_idx% «pcs_glued»
        [levelRecPtr (σ (.n 9)) k, levelShapePtr (σ (.n 5)) k,
          σ (.n 7) * gen ^ (pcsFold0 + pcsFold * k), σ (.n 8) * gen ^ (pcsFold0 + pcsFold * k),
          σ (.n 10) * gen ^ (2 * k)] [] := by
      rw [levelRecPtr, levelShapePtr, pow_add gen pcsHead (pcsLs * k),
        ← mul_assoc (σ (.n 5))]
      exact hcall0
    obtain ⟨-, hmean⟩ := pcs_glued_sound h16 h32 (by omega : k + 1 < levelCount n) rd _ _
      (hle _ _ _ hcall)
    obtain ⟨S1, st1, next, g, hlr⟩ := hchain.level k hk
    rw [Nat.zero_add] at hlr
    obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ := hlr.glue
    obtain ⟨-, hol, hql, -⟩ := hlr.shape
    -- the coordinates after the level's folds
    obtain ⟨S2, st2, hsub⟩ := hchain.drop (k + 1) (by omega)
    rw [Nat.zero_add] at hsub
    have hxl' : (tailPoint (ds.drop (k + 1)) fd).length = levelVars n k := by
      rw [hsub.tail_length hmL hfin, levelVars_succ]
      have h5 : levelFold (k + 1) = 5 := by
        rw [levelFold, ite_eq_right (Nat.succ_ne_zero k)]
        rfl
      rw [h5]
      simp only [levelVars]
      unfold levelCount at hmL
      omega
    have hptk : levelPt (σ (.n 7)) (k + 1) = σ (.n 7) * gen ^ (pcsFold0 + pcsFold * k) := by
      rw [levelPt, ite_eq_right (by omega)]
      congr 2
      have : pcsFold0 = 1 + pcsFold := by decide
      rw [this, Nat.mul_succ]
      omega
    have hxr' := hsub.tail_reads hfin
    rw [hptk] at hxr'
    have hkn : pcsFold0 + pcsFold * k ≤ n ∧ n - (pcsFold0 + pcsFold * k) = levelVars n k := by
      rw [show pcsFold0 = 6 from rfl, show pcsFold = 5 from rfl]
      simp only [levelVars]
      unfold levelCount at hmL
      omega
    obtain ⟨-, hdrop⟩ := readsAt_take_drop hPr (pcsFold0 + pcsFold * k) (by
      rw [hPl]
      exact hkn.1)
    have hxeq := readsAt_unique hxr' hdrop (by
      rw [hxl', List.length_drop, hPl, hkn.2])
    obtain ⟨-, hdrop1⟩ := readsAt_take_drop hx1 (pcsFold0 + pcsFold * k) (by
      rw [List.length_map, hPl]
      exact hkn.1)
    rw [← List.map_drop, ← hxeq] at hdrop1
    exact hmean ds[k] g _ hg1 hg2 hg3 hg4 hg5 hg6 hol hql (hrows k (by omega)) hxl' hxr' hdrop1
  have s106' : LoadHolds rd (σ (.n 10)) (2 * 0 + 1) cl := hcl ▸ s106
  have s109' : LoadHolds rd (σ (.n 10)) (2 * 0) 0 := by
    have := s109
    rwa [c109] at this
  obtain ⟨hacc0, hacc1⟩ := glued_chain ds 0 0 cl hgl s109' s106'
  rw [Nat.zero_add, hdsl, zero_add] at hacc0
  rw [Nat.zero_add, hdsl] at hacc1
  -- the terminal's check
  simp only [openClose, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨l117, c118, c119, m120, heq0, c121, m122, m123, l124, m125, c126, heq1, c127, m128,
    c129, m130, heq2, c131, m132, m133, l134, m135, c136, heq3, l137, l138, a139, l140, a141,
    m142, l143, hassert, hret⟩ := hb
  obtain rfl : rets = [] := hret.symm
  have h117 : σ (.n 117) = gen ^ (n - pcsFold0) := loadHolds_unique l117 hrest
  have hf0 : word (2 ^ pcsFold0) 0 = gen ^ pcsFold0 := word_two_pow (by decide)
  have hmv : word (2 ^ (pcsMaxVars + 1)) 0 = gen ^ (pcsMaxVars + 1) := word_two_pow (by decide)
  have hpnt : ReadsAt rd (σ (.n 2)) claim.point.toList := e2 ▸ hco.point
  have hood : ReadsAt rd (σ (.n 3))
      (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root) := e3 ▸ hco.oodPoint
  have hoodl : (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root).length = n := by
    rw [oodPointWith_keccakF1600, List.length_map, List.length_range]
  -- the claim's point
  rw [c118, m120, c119, hf0, h117, word_one] at heq0
  rw [m123, h117, loadHolds_mul_gen_pow, Nat.add_zero] at l124
  rw [m122, c121, hmv, m125, h117, c126, hf0] at heq1
  have hw1 := eq_pair h16 h32 (by simp) hPl hpnt hx1 (hle _ _ _ heq0) l124 (hle _ _ _ heq1)
  rw [loadHolds_mul_gen_pow, one_mul] at hw1
  -- the out-of-domain point
  rw [m128, m122, c127, c121, hmv, m130, c129, hf0, h117] at heq2
  rw [m133, h117, loadHolds_mul_gen_pow] at l134
  have l134' : LoadHolds rd (σ (.n 11) * gen ^ (pcsMaxVars + 1) * gen ^ (pcsMaxVars + 1))
      (n - pcsFold0) (σ (.n 134)) := by
    rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow,
      show pcsMaxVars + 1 + (pcsMaxVars + 1 + (n - pcsFold0)) =
        n - pcsFold0 + 2 * (pcsMaxVars + 1) by
          generalize pcsMaxVars + 1 = a
          generalize n - pcsFold0 = b
          omega]
    exact l134
  rw [m132, m128, m122, c131, c127, c121, hmv, m135, h117, c136, hf0] at heq3
  have hw3 := eq_pair h16 h32 hoodl hPl hood hx1 (hle _ _ _ heq2) l134' (hle _ _ _ heq3)
  rw [loadHolds_mul_gen_pow, loadHolds_mul_gen_pow, loadHolds_mul_gen_pow,
    show pcsMaxVars + 1 + (pcsMaxVars + 1 + (pcsMaxVars + 1 + pcsFold0)) =
      3 * (pcsMaxVars + 1) + pcsFold0 by
        generalize pcsMaxVars + 1 = a
        generalize pcsFold0 = b
        omega] at hw3
  -- the assertion
  rw [m116, m115, h75, ← pow_add, loadHolds_mul_gen_pow, Nat.add_zero] at l137
  rw [m116, m115, h75, ← pow_add, loadHolds_mul_gen_pow] at l143
  have e137 := loadHolds_unique l137 (by rw [← two_mul]; exact hacc0)
  have e143 := loadHolds_unique l143 (by rw [← two_mul]; exact hacc1)
  have e138 := loadHolds_unique l138 hw1
  have e140 := loadHolds_unique l140 hw3
  have hacc := e_add_eq_zero_iff.mp hassert
  rw [m142, a141, a139, e137, e138, e140, e143, hres] at hacc
  have hrun := openRun_of_levels h16 h32 (st0 := ⟨σ (.n 54), σ (.n 6), _, _⟩)
    (by show _ = claim.value + s0.squeeze.1 * commitment.oodValue; rfl) rfl hchain hfin
    (by
      show (gluedTerms n fd 0 ds + (eqEval _ _ + s0.squeeze.1 * eqEval _ _)) * res = _
      rw [show levelFold 0 = pcsFold0 by decide]
      rw [heps] at hacc
      linear_combination hacc)
  refine ⟨rfl, ?_⟩
  -- the scalars and the phases the witness reads
  have hxs : ReadsAt rd (σ (.n 6)) (ds.flatMap (·.xs) ++ fd.xs) := by
    obtain ⟨h1, h2⟩ := hchain.stream
    refine readsAt_append.mpr ⟨h1, ?_⟩
    have := hfin.stream
    rwa [h2] at this
  have hxsl := hrun.length_xs
  have hread : readN rd (σ (.n (val% «pcs_open» "stream"))) (openScalars n) =
      ds.flatMap (·.xs) ++ fd.xs := by
    rw [← hxsl]
    exact readN_of_readsAt hxs
  have hlast := pcsLevelOf_final (rd := rd) (V := V) (n := n) σ tabs
  rw [← hm, hcl, hres] at hlast
  have hphases : (List.range (levelCount n)).map (pcsLevelOf rd V n σ tabs) =
      ds.map (·.phase) ++ [fd.phase] := by
    rw [← hmL, List.range_succ, List.map_append, List.map_singleton, hchain.phases, hdsl,
      List.range_eq_range', hphf, hlast]
  rw [hread, hphases]
  exact hrun

/-- **`verify_lean_pcs_statement` is sound, its claims and openings read off the frames**
(`pcsWitOf`), from the roles of the functions it calls. -/
theorem pcsSoundW_of_callees
    (hcal : ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      CallRel.Le C (coreProgram.Rel rd) → GrindImage rd → Callees rd C V) :
    PcsSoundW pcsWitOf :=
  pcsSoundW_of hcal fun _ _ _ hU hle hG hC ↦ pcs_open_soundW hU hle hG hC

end
end LeanVM.Guest.B1.Pcs
