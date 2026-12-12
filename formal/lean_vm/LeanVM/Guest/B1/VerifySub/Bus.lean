/-
  LeanVM.Guest.B1.VerifySub.Bus

  `verify_sub`'s out-of-domain sample and bus challenges: the point, the value, the sixteen slot
  weights and `β`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The out-of-domain sample and the bus challenges

From the run (`315`) of the state the announced words left, the root's two halves waiting:

* `vsOodT_holds`: the permutation absorbing the halves draws the point's first coordinate, then
  `squeeze_point_from__L{m}` from the address of its run gives the rest of the point `z` of the
  stack's `m` variables; the value `v` read at stream offset `10` (`fs_next`) and absorbed by the
  permutation of the state the point's last permutation wrote: `readOod m` runs on `[v]`, and the
  permutation's run (`376`) and challenge (`391`) are those of the sponge it leaves.
* `vsDepthT_holds`: the bus depth `g^μ` is at least `g^20` (`g^(μ - 20)` range-checked below
  `g^SIZE_BITS`).
* `vsFpwT_holds`: that challenge is the first slot weight; fifteen squeezes give the others, one
  more `β`: `busChallenges` runs on `[]`, and the pointer `655` names the state it leaves.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## Squeezes and samples -/

theorem vs_squeezeN_length : ∀ (k : ℕ) (s : Fs), (s.squeezeN k).1.length = k
  | 0, _ => rfl
  | k + 1, s => by simp [Fs.squeezeN, vs_squeezeN_length k]

theorem vs_squeezeN_pend : ∀ (k : ℕ) (s : Fs), s.pend = [] → (s.squeezeN k).2.pend = []
  | 0, _, h => h
  | k + 1, s, _ => vs_squeezeN_pend k s.squeeze.2 rfl

/-- A sponge with nothing waiting is its state's. -/
theorem vs_fs_eta {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  obtain ⟨S, p⟩ := s
  dsimp only at h
  subst h
  rfl

/-- **`k + 1` samples from a ground challenge** `c` at the state `S`: `c`, then `k` squeezed. -/
theorem runsFromG_sampleN_succ (k : ℕ) (S : KeccakState) (c : E) :
    RunsFromG (VerifierProgram.sampleChallenges (k + 1)) S c []
      (c :: ((⟨S, []⟩ : Fs).squeezeN k).1) ((⟨S, []⟩ : Fs).squeezeN k).2 := by
  have h := (runsFromG_sample S c).bind
    (f := fun x ↦ do let xs ← VerifierProgram.sampleChallenges k; return x :: xs)
    ((runsTo_sampleN k ⟨S, []⟩).bind
      (f := fun xs ↦ (pure (c :: xs) : VerifierProgram (List E))) (runsTo_ret _ _))
  simpa [VerifierProgram.sampleChallenges] using h

/-- The rate of a squeeze, on the padding run's zeros: nothing waiting. -/
theorem vsZeroRate_map (hz : PadRunOk σ 7) : vsZeroRate.map σ = rateOf [] := by
  have e := rateIns_words (σ := σ) (ps := []) (rate := []) (z := 8) (by simp) (by simp) hz (by omega)
    (by simp [pendCells])
  simpa [vsZeroRate] using e

/-! ## The out-of-domain sample -/

/-- The sponge before the out-of-domain sample: the announced words' state, the root's two halves
waiting. -/
abbrev vsOodFs (S : KeccakState) (σ : Val) : Fs :=
  ⟨S, [(σ (.n 328), dsObserve), (σ (.n 331), dsObserve)]⟩

theorem spfName_eq {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) (h : m - 20 < vsSqpNames.length) :
    vsSqpNames[m - 20] = spfName m := by
  interval_cases m <;> rfl

theorem spf_mem {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : m ∈ spfDeployed :=
  List.mem_map.2 ⟨m - 6, List.mem_range.2 (by omega), by omega⟩

/-- The out-of-domain permutation's rate: the root's two halves, `KECCAK` cells. -/
theorem vs_rootRate (hz7 : PadRunOk σ 7) (h1 : HalfAt rd σ 8 328) (h2 : HalfAt rd σ 9 331)
    (hz : ∀ v ∈ rateIns 2 [.n 329, .n 330, .n 332, .n 333] 8, (σ v).limb 2 = 0) (S : KeccakState) :
    (rateIns 2 [.n 329, .n 330, .n 332, .n 333] 8).map σ = rateOf (vsOodFs S σ).pend := by
  have z1 : (σ (.n 328)).limb 2 = 0 := by rw [← h1.2.1]; exact hz _ (by simp [rateIns])
  have z2 : (σ (.n 331)).limb 2 = 0 := by rw [← h2.2.1]; exact hz _ (by simp [rateIns])
  have c1 := fsPackCellT_cells h1.2 z1
  have c2 := fsPackCellT_cells h2.2 z2
  refine rateIns_words (ps := (vsOodFs S σ).pend) (by simp) (by simp) hz7 (by omega) ?_
  simp only [pendCells, List.take, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, List.length_cons, List.length_nil]
  rw [show Keccak.scalarCells (σ (.n 328)) dsObserve = (σ (.n 329), σ (.n 330)) from c1.symm,
    show Keccak.scalarCells (σ (.n 331)) dsObserve = (σ (.n 332), σ (.n 333)) from c2.symm]

/-- **The out-of-domain sample**, from the run `315` of `S`. -/
theorem vsOodT_holds (hC : CallRel.Le C (coreProgram.Rel rd)) (hz7 : PadRunOk σ 7)
    {m : ℕ} (hm20 : 20 ≤ m) (hm30 : m ≤ 30) (h338 : σ (.n 338) = gen ^ (m - 20))
    (h1 : HalfAt rd σ 8 328) (h2 : HalfAt rd σ 9 331)
    {S : KeccakState} (ht : RunOf σ (vRun 315 13) S)
    (h : Stmt.HoldsList C rd σ vsOodT next kret) :
    ∃ (z : List E) (v : E) (T : KeccakState),
      RunsTo (readOod m) (vsOodFs S σ) [v] (fun x ↦ eqEval z x, v) ⟨T, [(v, dsObserve)]⟩ ∧
      z.length = m ∧ ReadsAt rd (σ (.n 359)) z ∧ LoadHolds rd (σ (.n 25)) 10 v ∧ σ (.n 362) = v ∧
      RunOf σ (vRun 376 13) (⟨T, [(v, dsObserve)]⟩ : Fs).perm ∧
      σ (.n 391) = challengeOf (⟨T, [(v, dsObserve)]⟩ : Fs).perm ∧
      (σ (.n 328)).limb 2 = 0 ∧ (σ (.n 331)).limb 2 = 0 ∧ next := by
  rw [vsOodT] at h
  simp only [holdsList_append] at h
  -- the root's halves' permutation and the point's first coordinate
  have z0 := Tables.permLimbs_of (by simp [rateIns]) h
  obtain ⟨p0, h⟩ := Tables.permHolds_of (by simp [rateIns]) h
  set s0 := vsOodFs S σ
  have hr0 : RunOf σ (vRun 343 13) s0.perm :=
    Tables.perm_next_of (b := 315) (vs_rootRate hz7 h1 h2 (fun v hv ↦ z0 v (List.mem_append_left _ hv)) S)
      ht p0
  have zr1 : (σ (.n 328)).limb 2 = 0 := by rw [← h1.2.1]; exact z0 _ (by simp [rateIns])
  have zr2 : (σ (.n 331)).limb 2 = 0 := by rw [← h2.2.1]; exact z0 _ (by simp [rateIns])
  obtain ⟨hc0, h⟩ := (holds_challengeT _ _ _ _ _).1 h
  have c358 : σ (.n 358) = challengeOf s0.perm := Tables.runOf_challenge hr0 hc0
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, addrT, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨-, ha, ⟨j, hj, hj338, hsp⟩, h⟩ := h
  have hN : StateAt rd (σ (.n 360)) s0.perm := addrT_stateAt (by simp) ha hr0
  -- the value, the loads, the value's permutation and the first slot weight
  obtain ⟨⟨l362, hpk⟩, h⟩ := (holds_fsNextT _ _ _ _ _).1 h
  obtain ⟨hsl, h⟩ := (holds_stLoadT _ _ _ _).1 h
  have z1 := Tables.permLimbs_of (by simp [rateIns]) h
  obtain ⟨p1, h⟩ := Tables.permHolds_of (by simp [rateIns]) h
  obtain ⟨hc1, hn⟩ := (holds_challengeT _ _ _ _ _).1 h
  -- the point
  have hjm : j = m - 20 := by
    rw [h338, gen_pow_eq_ofK] at hj338
    have hj11 : j < 11 := by simpa [vsSqpNames] using hj
    exact (gen_pow_inj (by omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj338)).symm
  subst hjm
  rw [spfName_eq hm20 hm30 hj] at hsp
  obtain ⟨hzr, p, hp', hret⟩ := ((squeeze_point_from_holds m (spf_mem hm20 hm30) rd _ _).1
    (hC _ _ _ hsp)).sound (by omega) hN.ptrOf
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hzr hp'
  set t := ((⟨s0.perm, []⟩ : Fs).squeezeN k).2 with ht'
  have htp : t.pend = [] := vs_squeezeN_pend k _ rfl
  -- the value's permutation
  have hc := fsPackT_cells hpk (z1 _ (by simp [rateIns]))
  have hrate : (rateIns 1 [.n 368, .n 370] 8).map σ = rateOf [(σ (.n 362), dsObserve)] := by
    refine rateIns_words (ps := [(σ (.n 362), dsObserve)]) (by simp) (by simp) hz7 (by omega) ?_
    simp only [pendCells, List.take, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    rw [show Keccak.scalarCells (σ (.n 362)) dsObserve = (σ (.n 368), σ (.n 370)) from hc.symm]
  have hr1 : RunOf σ (vRun 376 13) (⟨t.state, [(σ (.n 362), dsObserve)]⟩ : Fs).perm :=
    Tables.perm_ptr_of (p := .n 361) hrate (by rw [hret]; exact hp'.ptrOf) hsl p1
  have c391 := Tables.runOf_challenge hr1 hc1
  refine ⟨challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1, σ (.n 362), t.state, ?_,
    by simp [vs_squeezeN_length], by rw [c358] at hzr; exact hzr, l362, rfl, hr1, c391, zr1, zr2, hn⟩
  -- the run
  have ht2 : t.absorb (σ (.n 362)) dsObserve = ⟨t.state, [(σ (.n 362), dsObserve)]⟩ := by
    simp [Fs.absorb, htp, rateScalars]
  have h3 := (runsTo_readE t (σ (.n 362))).bind
    (f := fun value ↦ (pure (fun x ↦ eqEval (challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1)
      x, value) : VerifierProgram StackClaim)) (runsTo_ret _ _)
  have h2' := (runsTo_sampleN (k + 1) s0).bind
    (f := fun z ↦ do
      let value ← VerifierProgram.readScalar
      return ((fun x ↦ eqEval z x, value) : StackClaim)) (by
        rw [show (s0.squeezeN (k + 1)) = (challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1,
          t) by simp [Fs.squeezeN, Fs.squeeze, ht']]
        exact h3)
  unfold readOod
  exact h2'.of_eq rfl (by simp) rfl ht2

/-! ## The bus depth -/

theorem vsGinvBus_mul : vsGinvBus * gen ^ 20 = 1 := by
  rw [show vsGinvBus = ofK (K.ofBits 14347465658197868555) by rw [vsGinvBus, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem word_g33 : word 8589934592 0 = gen ^ 33 := by
  rw [show (8589934592 : ℕ) = 2 ^ 33 from rfl]; exact word_two_pow (by norm_num)

/-- **The bus depth** `g^μ` (`313`) is at least `g^20`. -/
theorem vsDepthT_holds {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    {μ : ℕ} (hμ : μ < 34) (h313 : σ (.n 313) = gen ^ μ)
    (h : Stmt.HoldsList C rd σ vsDepthT next kret) : 20 ≤ μ ∧ next := by
  rw [vsDepthT, vsPV_last] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsConst, vsMul, vsRange, Atom.Holds] at h
  obtain ⟨e392, e393, m394, r394, hn⟩ := h
  obtain ⟨e, he, h394⟩ := rc_pow hκ L hrd (a := 33) (by norm_num) (by rw [e392, word_g33]) r394
  have h1 : gen ^ (e + 20) = gen ^ μ := by
    rw [pow_add, ← h394, m394, h313, e393, mul_assoc, vsGinvBus_mul, mul_one]
  have := gen_pow_inj (by omega) (by omega) h1
  exact ⟨by omega, hn⟩

/-! ## The bus challenges -/

/-- One slot weight's squeeze, challenge and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (vsFpPrev i + 8) 5) (vRun (399 + 16 * i) 13) 8] ⧺
    challengeT (.n (399 + 16 * i)) (.n (400 + 16 * i)) (412 + 16 * i) ⧺ [vsLd (414 + 16 * i) 398 (i + 1)]

/-- `n + 1` squeezes: `n`, then one more. -/
theorem squeezeN_succ' : ∀ (n : ℕ) (s : Fs), s.squeezeN (n + 1) =
    ((s.squeezeN n).1 ++ [(s.squeezeN n).2.squeeze.1], (s.squeezeN n).2.squeeze.2)
  | 0, s => rfl
  | n + 1, s => by
    rw [Fs.squeezeN, squeezeN_succ' n s.squeeze.2]
    simp [Fs.squeezeN]

theorem vsFpPrev_succ (n : ℕ) : vsFpPrev (n + 1) + 8 = 399 + 16 * n + 8 := by
  simp only [vsFpPrev, Nat.add_one_ne_zero, ↓reduceIte]; omega

/-- **The slot weights' squeezes**: after `n` of them from the state `N` whose cells `8 .. 12` the
run `376` holds, the next squeeze reads the state of the `n`, squeeze `i` is stored at
`fp_w[i + 1]`. -/
theorem fpw_loop (hz : PadRunOk σ 7) {N : KeccakState}
    (hc : (vRun 384 5).map σ = capOf N) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsFpwBlk) nx kret →
      (vRun (vsFpPrev n + 8) 5).map σ = capOf ((⟨N, []⟩ : Fs).squeezeN n).2.state ∧
        (∀ i < n, LoadHolds rd (σ (.n 398)) (i + 1) (σ (.n (414 + 16 * i)))) ∧
        (∀ i < n, σ (.n (414 + 16 * i)) = ((⟨N, []⟩ : Fs).squeezeN n).1.getD i 0) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨hc, fun i hi ↦ absurd hi (by omega), fun i hi ↦ absurd hi (by omega), h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hcn, hl, hv, h'⟩ := ih h
    rw [List.flatMap_singleton, vsFpwBlk, holdsList_append, holdsList_append] at h'
    obtain ⟨hp, h''⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) h'
    obtain ⟨hch, h3⟩ := (holds_challengeT _ _ _ _ _).1 h''
    obtain ⟨hld, hn⟩ := holds_ld1.1 h3
    set T := ((⟨N, []⟩ : Fs).squeezeN n).2 with hT
    have hTp : T = ⟨T.state, []⟩ := by
      rw [← (vs_squeezeN_pend n ⟨N, []⟩ rfl : T.pend = [])]
    have hr : RunOf σ (vRun (399 + 16 * n) 13) (⟨T.state, []⟩ : Fs).perm :=
      permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hcn]) hp
    have hsq : (⟨N, []⟩ : Fs).squeezeN (n + 1) =
        (((⟨N, []⟩ : Fs).squeezeN n).1 ++ [challengeOf (⟨T.state, []⟩ : Fs).perm],
          ⟨(⟨T.state, []⟩ : Fs).perm, []⟩) := by
      rw [squeezeN_succ', ← hT, hTp]
      rfl
    have hlen : ((⟨N, []⟩ : Fs).squeezeN n).1.length = n := vs_squeezeN_length n _
    have hcv : σ (.n (414 + 16 * n)) = challengeOf (⟨T.state, []⟩ : Fs).perm := by
      rw [show 400 + 16 * n = 399 + 16 * n + 1 by ring] at hch
      have := Tables.runOf_challenge hr hch
      rwa [show 412 + 16 * n + 2 = 414 + 16 * n by ring] at this
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, hn⟩
    · rw [hsq, vsFpPrev_succ, ← Tables.vRun_drop8, hr.cap_eq (by simp)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hl i hi
      · exact hld
    · rw [hsq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hv i hi, List.getD_append _ _ _ _ (by omega)]
      · rw [hcv, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl

/-- **The bus challenges**: from the sponge `s1` whose permutation's run is `376` and challenge
`391`. -/
theorem vsFpwT_holds (hz : PadRunOk σ 7) {s1 : Fs}
    (hr376 : RunOf σ (vRun 376 13) s1.perm) (h391 : σ (.n 391) = challengeOf s1.perm)
    (h : Stmt.HoldsList C rd σ vsFpwT next kret) :
    ∃ (weights : List E) (S : KeccakState), weights.length = 16 ∧
      ReadsAt rd (σ (.n 398)) weights ∧
      RunsTo busChallenges s1 [] (weights, σ (.n 654)) ⟨S, []⟩ ∧
      StateAt rd (σ (.n 655)) S ∧ next := by
  rw [vsFpwT, holdsList_append, holdsList_append, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsLd, Atom.Holds, true_and] at h
  obtain ⟨l391, h⟩ := h
  set N := s1.perm
  have hc : (vRun 384 5).map σ = capOf N := by
    rw [show (384 : ℕ) = 376 + 8 from rfl, ← Tables.vRun_drop8, hr376.cap_eq (by simp)]
  have hL : Stmt.HoldsList C rd σ ((List.range 15).flatMap vsFpwBlk)
      (Stmt.HoldsList C rd σ ([permA (vsZeroRate ++ vRun 631 5) (vRun 639 13) 8] ++
        (challengeT (.n 639) (.n 640) 652 ++ [addrT 655 (vRun 639 13)])) next kret) kret := h
  obtain ⟨hc15, hld, hv, hL'⟩ := fpw_loop hz hc 15 hL
  rw [show vsFpPrev 15 + 8 = 631 from rfl] at hc15
  rw [holdsList_append] at hL'
  obtain ⟨hβ, hL''⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) hL'
  rw [holdsList_append] at hL''
  obtain ⟨hcβ, hL3⟩ := (holds_challengeT _ _ _ _ _).1 hL''
  simp only [addrT, Stmt.HoldsList, Stmt.Holds] at hL3
  obtain ⟨ha, hn⟩ := hL3
  set T := ((⟨N, []⟩ : Fs).squeezeN 15).2 with hT
  have hTp : T = ⟨T.state, []⟩ := by
    rw [← (vs_squeezeN_pend 15 ⟨N, []⟩ rfl : T.pend = [])]
  have hr : RunOf σ (vRun 639 13) T.squeeze.2.state := by
    rw [hTp]
    exact permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hc15]) hβ
  have hβ1 : σ (.n 654) = T.squeeze.1 := by
    rw [Tables.runOf_challenge hr hcβ, hTp]; rfl
  refine ⟨challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, T.squeeze.2.state,
    by simp [vs_squeezeN_length], ?_, ?_, addrT_stateAt (by simp) ha hr, hn⟩
  · intro k hk
    rcases k with _ | i
    · simp only [List.getElem_cons_zero]
      rw [← h391]
      exact l391
    · have hi : i < 15 := by
        have h16 := hk
        simp only [List.length_cons, vs_squeezeN_length] at h16
        omega
      have e : (((⟨N, []⟩ : Fs).squeezeN 15).1).getD i 0 = σ (.n (414 + 16 * i)) := (hv i hi).symm
      rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, e]
      exact hld i hi
  · have hR := ((runsTo_sampleE T).bind
      (f := fun beta ↦ (pure (challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, beta) :
        VerifierProgram (List E × E))) (runsTo_ret _ _))
    have h2 := (runsTo_sampleN 16 s1).bind
      (f := fun weights ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (weights, beta)) (by
          rw [show s1.squeezeN 16 = (challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, T) by
            simp [Fs.squeezeN, Fs.squeeze, hT, N]]
          exact hR)
    refine h2.of_eq rfl (by simp) (by rw [hβ1]) ?_
    show T.squeeze.2 = ⟨T.squeeze.2.state, []⟩
    rfl

end
end LeanVM.Guest.B1.VerifySub
