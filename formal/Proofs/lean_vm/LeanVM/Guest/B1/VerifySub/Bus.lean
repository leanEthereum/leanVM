/-
  LeanVM.Guest.B1.VerifySub.Bus

  `verify_sub`'s out-of-domain sample and bus challenges: the point, the value, the slot point, its
  slot weights and `β`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.StmtsAppend
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The out-of-domain sample and the bus challenges

From the run (`318`) of the state the announced words left, the root's two halves waiting:

* `vsOodT_holds`: the permutation absorbing the halves draws the point's first coordinate, then
  `squeeze_point_from__L{m}` from the address of its run gives the rest of the point `z` of the
  stack's `m` variables; the value `v` read at stream offset `10` (`fs_next`) and absorbed by the
  permutation of the state the point's last permutation wrote: `readOod m` runs on `[v]`, and the
  permutation's run (`379`) and challenge (`394`) are those of the sponge it leaves.
* `vsDepthT_holds`: the bus depth `g^μ` is at least `g^20` (`g^(μ - 20)` range-checked below
  `g^SIZE_BITS`).
* `vsFpwT_holds`: that challenge is the slot point's first coordinate; three squeezes give the
  others, stored at `bc_point`; `eqtree` writes their equality kernel, the slot weights, at
  `fp_tree`'s last level; one more squeeze gives `β`: `busChallenges` runs on `[]`, and the pointer
  `521` names the state it leaves.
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

/-- The rate of a squeeze, on the padding run's zeros: nothing waiting. -/
theorem vsZeroRate_map (hz : PadRunOk σ 7) : vsZeroRate.map σ = rateOf [] := by
  have e := rateIns_words (σ := σ) (ps := []) (rate := []) (z := 8) (by simp) (by simp) hz (by omega)
    (by simp [pendCells])
  simpa [vsZeroRate] using e

/-! ## The out-of-domain sample -/

/-- The sponge before the out-of-domain sample: the announced words' state, the root's two halves
waiting. -/
abbrev vsOodFs (S : KeccakState) (σ : Val) : Fs :=
  ⟨S, [(σ (.n (val% «verify_sub» "x@9")), dsObserve), (σ (.n (val% «verify_sub» "x@10")), dsObserve)]⟩

theorem spfName_eq {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) (h : m - 20 < vsSqpNames.length) :
    vsSqpNames[m - 20] = spfName m := by
  interval_cases m <;> rfl

theorem spf_mem {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : m ∈ spfDeployed :=
  List.mem_map.2 ⟨m - 6, List.mem_range.2 (by omega), by omega⟩

/-- The out-of-domain permutation's rate: the root's two halves, `KECCAK` cells. -/
theorem vs_rootRate (hz7 : PadRunOk σ 7) (h1 : HalfAt rd σ 8 331) (h2 : HalfAt rd σ 9 334)
    (hz : ∀ v ∈ rateIns 2 [.n (val% «verify_sub» "rate[0]@3"), .n (val% «verify_sub» "rate[1]@3"), .n (val% «verify_sub» "rate[2]@3"), .n (val% «verify_sub» "rate[3]@3")] 8, (σ v).limb 2 = 0) (S : KeccakState) :
    (rateIns 2 [.n (val% «verify_sub» "rate[0]@3"), .n (val% «verify_sub» "rate[1]@3"), .n (val% «verify_sub» "rate[2]@3"), .n (val% «verify_sub» "rate[3]@3")] 8).map σ = rateOf (vsOodFs S σ).pend := by
  have z1 : (σ (.n (val% «verify_sub» "x@9"))).limb 2 = 0 := by rw [← h1.2.1]; exact hz _ (by simp [rateIns])
  have z2 : (σ (.n (val% «verify_sub» "x@10"))).limb 2 = 0 := by rw [← h2.2.1]; exact hz _ (by simp [rateIns])
  have c1 := fsPackCellT_cells h1.2 z1
  have c2 := fsPackCellT_cells h2.2 z2
  refine rateIns_words (ps := (vsOodFs S σ).pend) (by simp) (by simp) hz7 (by omega) ?_
  simp only [pendCells, List.take, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, List.length_cons, List.length_nil]
  rw [show Keccak.scalarCells (σ (.n (val% «verify_sub» "x@9"))) dsObserve = (σ (.n (val% «verify_sub» "rate[0]@3")), σ (.n (val% «verify_sub» "rate[1]@3"))) from c1.symm,
    show Keccak.scalarCells (σ (.n (val% «verify_sub» "x@10"))) dsObserve = (σ (.n (val% «verify_sub» "rate[2]@3")), σ (.n (val% «verify_sub» "rate[3]@3"))) from c2.symm]

/-- **The out-of-domain sample**, from the run `318` of `S`. -/
theorem vsOodT_holds (hC : CallRel.Le C (coreProgram.Rel rd)) (hz7 : PadRunOk σ 7)
    {m : ℕ} (hm20 : 20 ≤ m) (hm30 : m ≤ 30) (h341 : σ (.n (val% «verify_sub» "size_sel")) = gen ^ (m - 20))
    (h1 : HalfAt rd σ 8 331) (h2 : HalfAt rd σ 9 334)
    {S : KeccakState} (ht : RunOf σ (vRun 318 13) S)
    (h : Stmt.HoldsList C rd σ vsOodT next kret) :
    ∃ (z : List E) (v : E) (T : KeccakState),
      RunsTo (readOod m) (vsOodFs S σ) [v] (fun x ↦ eqEval z x, v) ⟨T, [(v, dsObserve)]⟩ ∧
      z.length = m ∧ ReadsAt rd (σ (.n (val% «verify_sub» "ood_z"))) z ∧ LoadHolds rd (σ (.n (val% «verify_sub» "stream"))) 10 v ∧ σ (.n (val% «verify_sub» "x@11")) = v ∧
      RunOf σ (vRun 379 13) (⟨T, [(v, dsObserve)]⟩ : Fs).perm ∧
      σ (.n (val% «verify_sub» "challenge@2")) = challengeOf (⟨T, [(v, dsObserve)]⟩ : Fs).perm ∧
      (σ (.n (val% «verify_sub» "x@9"))).limb 2 = 0 ∧ (σ (.n (val% «verify_sub» "x@10"))).limb 2 = 0 ∧ next := by
  rw [vsOodT] at h
  simp only [holdsList_append] at h
  -- the root's halves' permutation and the point's first coordinate
  have z0 := Tables.permLimbs_of (by simp [rateIns]) h
  obtain ⟨p0, h⟩ := Tables.permHolds_of (by simp [rateIns]) h
  set s0 := vsOodFs S σ
  have hr0 : RunOf σ (vRun 346 13) s0.perm :=
    Tables.perm_next_of (b := 318) (vs_rootRate hz7 h1 h2 (fun v hv ↦ z0 v (List.mem_append_left _ hv)) S)
      ht p0
  have zr1 : (σ (.n (val% «verify_sub» "x@9"))).limb 2 = 0 := by rw [← h1.2.1]; exact z0 _ (by simp [rateIns])
  have zr2 : (σ (.n (val% «verify_sub» "x@10"))).limb 2 = 0 := by rw [← h2.2.1]; exact z0 _ (by simp [rateIns])
  obtain ⟨hc0, h⟩ := (holds_challengeT _ _ _ _ _).1 h
  have c361 : σ (.n (val% «verify_sub» "challenge@1")) = challengeOf s0.perm := Tables.runOf_challenge hr0 hc0
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, addrT, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨-, ha, ⟨j, hj, hj341, hsp⟩, h⟩ := h
  have hN : StateAt rd (σ (.n (val% «verify_sub» "fs0@1~1"))) s0.perm := addrT_stateAt (by simp) ha hr0
  -- the value, the loads, the value's permutation and the slot point's first challenge
  obtain ⟨⟨l365, hpk⟩, h⟩ := (holds_fsNextT _ _ _ _ _).1 h
  obtain ⟨hsl, h⟩ := (holds_stLoadT _ _ _ _).1 h
  have z1 := Tables.permLimbs_of (by simp [rateIns]) h
  obtain ⟨p1, h⟩ := Tables.permHolds_of (by simp [rateIns]) h
  obtain ⟨hc1, hn⟩ := (holds_challengeT _ _ _ _ _).1 h
  -- the point
  have hjm : j = m - 20 := by
    rw [h341, gen_pow_eq_ofK] at hj341
    have hj11 : j < 11 := by simpa [vsSqpNames] using hj
    exact (gen_pow_inj (by omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj341)).symm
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
  have hrate : (rateIns 1 [.n (val% «verify_sub» "rate[0]@4"), .n (val% «verify_sub» "rate[1]@4")] 8).map σ = rateOf [(σ (.n (val% «verify_sub» "x@11")), dsObserve)] := by
    refine rateIns_words (ps := [(σ (.n (val% «verify_sub» "x@11")), dsObserve)]) (by simp) (by simp) hz7 (by omega) ?_
    simp only [pendCells, List.take, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_cons, List.length_nil]
    rw [show Keccak.scalarCells (σ (.n (val% «verify_sub» "x@11"))) dsObserve = (σ (.n (val% «verify_sub» "rate[0]@4")), σ (.n (val% «verify_sub» "rate[1]@4"))) from hc.symm]
  have hr1 : RunOf σ (vRun 379 13) (⟨t.state, [(σ (.n (val% «verify_sub» "x@11")), dsObserve)]⟩ : Fs).perm :=
    Tables.perm_ptr_of (p := .n (val% «verify_sub» "fs0@1")) hrate (by rw [hret]; exact hp'.ptrOf) hsl p1
  have c394 := Tables.runOf_challenge hr1 hc1
  refine ⟨challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1, σ (.n (val% «verify_sub» "x@11")), t.state, ?_,
    by simp [vs_squeezeN_length], by rw [c361] at hzr; exact hzr, l365, rfl, hr1, c394, zr1, zr2, hn⟩
  -- the run
  have ht2 : t.absorb (σ (.n (val% «verify_sub» "x@11"))) dsObserve = ⟨t.state, [(σ (.n (val% «verify_sub» "x@11")), dsObserve)]⟩ := by
    simp [Fs.absorb, htp, rateScalars]
  have h3 := (runsTo_readE t (σ (.n (val% «verify_sub» "x@11")))).bind
    (f := fun value ↦ (pure (fun x ↦ eqEval (challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1)
      x, value) : VerifierProgram StackClaim)) (runsTo_ret _ _)
  obtain ⟨hs1, hs2⟩ := Fs.squeezeN_parts (show s0.squeezeN (k + 1) =
    (challengeOf s0.perm :: ((⟨s0.perm, []⟩ : Fs).squeezeN k).1, t) by
      simp [Fs.squeezeN, Fs.squeeze, ht'])
  have h2' := (runsTo_sampleN (k + 1) s0).bind
    (f := fun z ↦ do
      let value ← VerifierProgram.readScalar
      return ((fun x ↦ eqEval z x, value) : StackClaim)) (by
        rw [hs1, hs2]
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

/-- **The bus depth** `g^μ` (`316`) is at least `g^20`. -/
theorem vsDepthT_holds {κ : ℕ} (hκ : κ ≤ 32) (L : MemoryImage κ) (hrd : rd = L.read)
    {μ : ℕ} (hμ : μ < 34) (h316 : σ (.n (val% «verify_sub» "g_bus_mu")) = gen ^ μ)
    (h : Stmt.HoldsList C rd σ vsDepthT next kret) : 20 ≤ μ ∧ next := by
  rw [vsDepthT, vsPV_last] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsConst, vsMul, vsRange, Atom.Holds] at h
  obtain ⟨e395, e396, m397, r397, hn⟩ := h
  obtain ⟨e, he, h397⟩ := rc_pow hκ L hrd (a := 33) (by norm_num) (by rw [e395, word_g33]) r397
  have h1 : gen ^ (e + 20) = gen ^ μ := by
    rw [pow_add, ← h397, m397, h316, e396, mul_assoc, vsGinvBus_mul, mul_one]
  have := gen_pow_inj (by omega) (by omega) h1
  exact ⟨by omega, hn⟩

/-! ## The bus challenges -/

/-- One slot challenge's squeeze, challenge and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (vsFpPrev i + 8) 5) (vRun (402 + 16 * i) 13) 8] ⧺
    challengeT (.n (402 + 16 * i)) (.n (403 + 16 * i)) (415 + 16 * i) ⧺ [vsLd (417 + 16 * i) 401 (i + 1)]

/-- `n + 1` squeezes: `n`, then one more. -/
theorem squeezeN_succ' : ∀ (n : ℕ) (s : Fs), s.squeezeN (n + 1) =
    ((s.squeezeN n).1 ++ [(s.squeezeN n).2.squeeze.1], (s.squeezeN n).2.squeeze.2)
  | 0, s => rfl
  | n + 1, s => by
    rw [Fs.squeezeN, squeezeN_succ' n s.squeeze.2]
    simp [Fs.squeezeN]

theorem vsFpPrev_succ (n : ℕ) : vsFpPrev (n + 1) + 8 = 402 + 16 * n + 8 := by
  simp only [vsFpPrev, Nat.add_one_ne_zero, ↓reduceIte]; omega

/-- **The slot point's squeezes**: after `n` of them from the state `N` whose cells `8 .. 12` the
run `379` holds, the next squeeze reads the state of the `n`, squeeze `i` is stored at
`bc_point[i + 1]`. -/
theorem fpw_loop (hz : PadRunOk σ 7) {N : KeccakState}
    (hc : (vRun 387 5).map σ = capOf N) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsFpwBlk) nx kret →
      (vRun (vsFpPrev n + 8) 5).map σ = capOf ((⟨N, []⟩ : Fs).squeezeN n).2.state ∧
        (∀ i < n, LoadHolds rd (σ (.n (val% «verify_sub» "bc_point"))) (i + 1) (σ (.n (417 + 16 * i)))) ∧
        (∀ i < n, σ (.n (417 + 16 * i)) = ((⟨N, []⟩ : Fs).squeezeN n).1.getD i 0) ∧ nx := by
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
    have hr : RunOf σ (vRun (402 + 16 * n) 13) (⟨T.state, []⟩ : Fs).perm :=
      permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hcn]) hp
    have hsq : (⟨N, []⟩ : Fs).squeezeN (n + 1) =
        (((⟨N, []⟩ : Fs).squeezeN n).1 ++ [challengeOf (⟨T.state, []⟩ : Fs).perm],
          ⟨(⟨T.state, []⟩ : Fs).perm, []⟩) := by
      rw [squeezeN_succ', ← hT, hTp]
      rfl
    have hlen : ((⟨N, []⟩ : Fs).squeezeN n).1.length = n := vs_squeezeN_length n _
    have hcv : σ (.n (417 + 16 * n)) = challengeOf (⟨T.state, []⟩ : Fs).perm := by
      rw [show 403 + 16 * n = 402 + 16 * n + 1 by ring] at hch
      have := Tables.runOf_challenge hr hch
      rwa [show 415 + 16 * n + 2 = 417 + 16 * n by ring] at this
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

/-- **The bus challenges**: from the sponge `s1` whose permutation's run is `379` and challenge
`394`, the slot point `bc_point`, the slot weights `eq(bc_point, ·)` at `fp_tree`'s last level and
`β`. -/
theorem vsFpwT_holds (hz : PadRunOk σ 7) {s1 : Fs}
    (hr379 : RunOf σ (vRun 379 13) s1.perm) (h394 : σ (.n (val% «verify_sub» "challenge@2")) = challengeOf s1.perm)
    (h : Stmt.HoldsList C rd σ vsFpwT next kret) :
    ∃ (slots : List E) (S : KeccakState), slots.length = busBits ∧
      ReadsAt rd (σ (.n (val% «verify_sub» "bc_point"))) slots ∧
      ReadsAt rd (σ (.n (val% «verify_sub» "fp_tree")) * gen ^ (2 ^ busBits - 2)) (eqKernel slots) ∧
      RunsTo busChallenges s1 [] (slots, σ (.n (val% «verify_sub» "challenge@6"))) ⟨S, []⟩ ∧
      StateAt rd (σ (.n (val% «verify_sub» "fs0@2~4"))) S ∧ next := by
  simp only [vsFpwT, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsLd, Atom.Holds, true_and] at h
  obtain ⟨l394, h⟩ := h
  set N := s1.perm
  have hc : (vRun 387 5).map σ = capOf N := by
    rw [show (387 : ℕ) = 379 + 8 from rfl, ← Tables.vRun_drop8, hr379.cap_eq (by simp)]
  obtain ⟨hc3, hld, hv, h⟩ := fpw_loop hz hc (busBits - 1) h
  rw [show vsFpPrev (busBits - 1) + 8 = 442 from rfl] at hc3
  -- the slot point
  set slots := challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN (busBits - 1)).1 with hslots
  have hsl : slots.length = busBits := by simp [hslots, vs_squeezeN_length, busBits]
  have hpt : ReadsAt rd (σ (.n (val% «verify_sub» "bc_point"))) slots := by
    intro k hk
    rcases k with _ | i
    · simp only [hslots, List.getElem_cons_zero]
      rw [← h394]
      exact l394
    · have hi : i < busBits - 1 := by
        have h4 := hk
        simp only [hslots, List.length_cons, vs_squeezeN_length] at h4
        omega
      have e : (((⟨N, []⟩ : Fs).squeezeN (busBits - 1)).1).getD i 0 = σ (.n (417 + 16 * i)) :=
        (hv i hi).symm
      simp only [hslots]
      rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, e]
      exact hld i hi
  -- the slot weights, the last level of `fp_tree`
  obtain ⟨hW, h⟩ := eqtreeT_last (rs := slots) (by decide) hsl (fun t ht ↦ by
    rw [Nat.zero_add, List.getD_eq_getElem _ _ (by omega)]
    exact hpt t (by omega)) h
  -- `β`
  obtain ⟨hβ, h⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns])
    (show Stmt.HoldsList C rd σ [_] _ kret from h)
  obtain ⟨hcβ, h⟩ := (holds_challengeT _ _ _ _ _).1 h
  simp only [addrT, Stmt.Holds] at h
  obtain ⟨ha, hn⟩ := h
  set T := ((⟨N, []⟩ : Fs).squeezeN (busBits - 1)).2 with hT
  have hTp : T = ⟨T.state, []⟩ := by
    rw [← (vs_squeezeN_pend (busBits - 1) ⟨N, []⟩ rfl : T.pend = [])]
  have hr : RunOf σ (vRun 505 13) T.squeeze.2.state := by
    rw [hTp]
    exact permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hc3]) hβ
  have hβ1 : σ (.n (val% «verify_sub» "challenge@6")) = T.squeeze.1 := by
    rw [Tables.runOf_challenge hr hcβ, hTp]; rfl
  refine ⟨slots, T.squeeze.2.state, hsl, hpt, fun i hi ↦ ?_, ?_, addrT_stateAt (by simp) ha hr, hn⟩
  · rw [loadHolds_mul_gen_pow, ← List.getD_eq_getElem _ 0]
    rw [eqKernel_length, hsl] at hi
    exact hW i hi
  · have hR := ((runsTo_sampleE T).bind
      (f := fun beta ↦ (pure (slots, beta) : VerifierProgram (List E × E))) (runsTo_ret _ _))
    obtain ⟨hs1, hs2⟩ := Fs.squeezeN_parts (show s1.squeezeN busBits = (slots, T) by
      simp [Fs.squeezeN, Fs.squeeze, hT, N, hslots, busBits])
    have h2 := (runsTo_sampleN busBits s1).bind
      (f := fun slotPoint ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (slotPoint, beta)) (by
          rw [hs1, hs2]
          exact hR)
    refine h2.of_eq rfl (by simp) (by rw [hβ1]) ?_
    show T.squeeze.2 = ⟨T.squeeze.2.state, []⟩
    rfl

end
end LeanVM.Guest.B1.VerifySub
