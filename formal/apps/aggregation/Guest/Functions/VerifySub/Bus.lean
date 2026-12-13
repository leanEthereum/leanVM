/-
  Guest.Functions.VerifySub.Bus

  `verify_sub`'s out-of-domain sample and bus challenges: the grinds, the point, the value, the
  sixteen slot weights and `β`.
-/

module

public import Guest.Functions.VerifySub.Split
public import Guest.Functions.Bits.BusGrind
public import Guest.Functions.VerifySub.Front
public import Guest.Functions.VerifySub.Template
public import Guest.Functions.FiatShamir.SqueezePoint
import Guest.Functions.FiatShamir.MessageComplete
import Guest.Functions.KeccakGkr.Lib
import Guest.Functions.VerifySub.Mid
import Iop.RoundByRound.Prog
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The out-of-domain sample and the bus challenges

From the run (`267`) of the state the announced words left, the root's two words waiting:

* `vsOodT_holds`: the nonce at stream offset `10` absorbed and permuted (`Fs.nonceState`), its
  proof of work checked by the inlined `grind_check` (`gcInlineO_sound`), the point `z` of the
  stack's `m` variables (the ground challenge, then `squeeze_point_from__L{m}` from the address of
  the permutation's run), the value `v` and the bus grind's nonce `nn` read by
  `opening_message__L1_L1`: `readOod m` runs on `[nonce, v]`, and the message's returns are the
  cells of the permutation of `nn` and a pointer to a run of its state.
* `vsBusFpw_holds`: the bus depth `g^μ` is at least `g^20` (`g^(μ - 20)` range-checked below
  `g^13`), `bus_grind_check__L{μ - 20}` checks the proof of work of `nn`'s permutation, whose
  challenge is the first slot weight; fifteen squeezes from the state its pointer names give the
  others, one more `β`: `busChallenges μ` runs on `[nn]`, and the pointer `602` names the state it
  leaves.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open Pcs.Verifier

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
    (by simp)
  simpa [vsZeroRate] using e

/-! ## The out-of-domain sample -/

/-- The sponge before the out-of-domain grind: the announced words' state, the root's two words
waiting. -/
abbrev vsOodFs (S : KeccakState) (σ : Val) : Fs :=
  ⟨S, [(σ (.n 280), dsObserve), (σ (.n 283), dsObserve)]⟩

theorem spfName_eq {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) (h : m - 20 < vsSqpNames.length) :
    vsSqpNames[m - 20] = spfName m := by
  interval_cases m <;> rfl

theorem spf_mem {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : m ∈ spfDeployed :=
  List.mem_map.2 ⟨m - 6, List.mem_range.2 (by omega), by omega⟩

theorem word_g11 : word 2048 0 = gen ^ 11 := by
  rw [show (2048 : ℕ) = 2 ^ 11 from rfl]; exact word_two_pow (by norm_num)

/-- The out-of-domain permutation's rate: the sponge's waiting words, then the nonce. -/
theorem vs_oodRate (w268 : WordAt rd σ 8 280) (w271 : WordAt rd σ 9 283)
    (hn : FsPackOk σ (.n 295) 296 dsPowNonce) (ht : Tail3Ok σ (.n 296) (.n 297) 298)
    (S : KeccakState) :
    (rateIns 3 [.n 281, .n 282, .n 284, .n 285, .n 296, .n 297] 298).map σ =
      rateOf ((vsOodFs S σ).absorb (σ (.n 295)) dsPowNonce).pend := by
  have e : ((vsOodFs S σ).absorb (σ (.n 295)) dsPowNonce).pend =
      [(σ (.n 280), dsObserve), (σ (.n 283), dsObserve), (σ (.n 295), dsPowNonce)] := by
    simp [Fs.absorb, rateScalars]
  rw [e]
  refine rateIns_words_three (by simp) ht ?_
  obtain ⟨a1, b1⟩ := w268.2
  obtain ⟨a2, b2⟩ := w271.2
  obtain ⟨a3, b3⟩ := hn
  simp only [List.take, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil]
  rw [a1, b1, a2, b2, a3, b3]

/-- **The out-of-domain sample**, from the run `267` of `S`. -/
theorem vsOodT_holds {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (hrd : rd = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hwin : ExpWinTab rd (σ (.n 4)))
    {m : ℕ} (hm20 : 20 ≤ m) (hm30 : m ≤ 30) (h278 : σ (.n 290) = gen ^ (m - 20))
    (w268 : WordAt rd σ 8 280) (w271 : WordAt rd σ 9 283)
    {S : KeccakState} (ht : RunOf σ (vRun 267 13) S)
    (h : Stmt.HoldsList C rd σ vsOodT next kret) :
    ∃ (z : List E) (v nn : E) (s1 : Fs),
      RunsTo (readOod m) (vsOodFs S σ) [σ (.n 295), v] (fun x ↦ eqEval z x, v) s1 ∧
      s1.pend = [(v, dsObserve)] ∧
      z.length = m ∧ ReadsAt rd (σ (.n 369)) z ∧ ReadsAt rd (σ (.n 372)) [v] ∧
      LoadHolds rd (σ (.n 25)) 10 (σ (.n 295)) ∧ σ (.n 374) = σ (.n 25) * gen ^ 11 ∧
      LoadHolds rd (σ (.n 374)) 0 v ∧ LoadHolds rd (σ (.n 374)) 1 nn ∧
      σ (.n 375) = challengeOf (s1.nonceState nn) ∧ σ (.n 376) = powCell (s1.nonceState nn) ∧
      StateAt rd (σ (.n 377)) (s1.nonceState nn) ∧ σ (.n 378) = σ (.n 374) * gen ^ 2 ∧ next := by
  rw [vsOodT] at h
  simp only [holdsList_append] at h
  obtain ⟨⟨l283, hn⟩, h⟩ := (holds_fsNonceT _ _ _ _ _).1 h
  obtain ⟨ht3, h⟩ := (holds_tail3T _ _ _ _ _).1 h
  obtain ⟨hp, h⟩ := Tables.permHolds_of (by simp [rateIns]) h
  obtain ⟨hpow, h⟩ := gcInlineO_sound hκ hκw L hrd (by decide) (winTabs_of_expWinTab hwin) h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsConst, vsMul, vsCall, addrT,
    Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨-, ha, ⟨j, hj, hj278, hsp⟩, -, e357, m358, hom, hn'⟩ := h
  -- the nonce's permutation
  set s := vsOodFs S σ
  have hr := Tables.perm_next_of (b := 267) (o := 302) (vs_oodRate w268 w271 hn ht3 S) ht hp
  have hst : (s.absorb (σ (.n 295)) dsPowNonce).state = S := by simp [s, Fs.absorb, rateScalars]
  rw [show (⟨S, (s.absorb (σ (.n 295)) dsPowNonce).pend⟩ : Fs) = s.absorb (σ (.n 295)) dsPowNonce by
    rw [← hst]] at hr
  set N := s.nonceState (σ (.n 295))
  have c286 : σ (.n 302) = challengeOf N := Tables.runOf_cell0 hr
  have c287 : σ (.n 303) = powCell N := by
    have := hr 1 (by omega)
    rw [show (⟨1, by omega⟩ : Fin 13) = 1 from rfl, cellsOfState_one] at this
    have e : σ (.n 303) = powCell (s.absorb (σ (.n 295)) dsPowNonce).perm := by simpa [vRun] using this
    exact e
  have hN : StateAt rd (σ (.n 370)) N := addrT_stateAt (by simp) ha hr
  -- the grind
  have hok : powOk 15 (Keccak.lane N 2) = true :=
    ((grindOk_iff (s := s) (bits := 15) (by decide) (σ (.n 295))).2 (by rw [← c287]; exact hpow)).resolve_left
      (by decide)
  have hG := runsToG_grind (bits := Pcs.Parameters.Whir.oodGrindingBits) (by decide) s (σ (.n 295)) hok
  -- the point
  have hjm : j = m - 20 := by
    rw [h278, gen_pow_eq_ofK] at hj278
    have hj11 : j < 11 := by simpa [vsSqpNames] using hj
    exact (gen_pow_inj (by omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj278)).symm
  subst hjm
  rw [spfName_eq hm20 hm30 hj] at hsp
  obtain ⟨hzr, p, hp', hret⟩ := ((squeeze_point_from_holds m (spf_mem hm20 hm30) rd _ _).1
    (hC _ _ _ hsp)).sound (by omega) hN.ptrOf
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hzr hp'
  set T := ((⟨N, []⟩ : Fs).squeezeN k).2
  have hTp : T.pend = [] := vs_squeezeN_pend k _ rfl
  -- the value and the bus grind's nonce
  obtain ⟨xs, hxl, hxc, hxo, nn, hnn, t2, ht2, hrets⟩ :=
    ((opening_message_holds (1, 1) (by decide) rd _ _).1 (hC _ _ _ hom)).sound
      (by rw [hret]; exact hp'.ptrOf)
  obtain ⟨v, rfl⟩ : ∃ v, xs = [v] := by
    match xs, hxl with
    | [v], _ => exact ⟨v, rfl⟩
  have hs1 : T.absorb v dsObserve = ⟨T.state, [(v, dsObserve)]⟩ := by
    simp [Fs.absorb, hTp, rateScalars]
  have hom' : omState ⟨T.state, []⟩ [v] (if (1, 1).2 = 1 then some nn else none) =
      (T.absorb v dsObserve).nonceState nn := by
    show ((⟨T.state, []⟩ : Fs).absorb v dsObserve).nonceState nn = _
    rw [hs1]
    simp [Fs.absorb, rateScalars]
  rw [hom'] at ht2 hrets
  simp only [List.cons.injEq, and_true] at hrets
  obtain ⟨r359, r360, r361, r362⟩ := hrets
  have e358 : σ (.n 374) = σ (.n 25) * gen ^ 11 := by rw [m358, e357, word_g11]
  refine ⟨challengeOf N :: (((⟨N, []⟩ : Fs).squeezeN k).1), v, nn, T.absorb v dsObserve, ?_,
    by rw [hs1], by simp [vs_squeezeN_length], by rw [c286] at hzr; exact hzr, hxo, l283, e358,
    hxc 0 (by simp), hnn rfl, r359, r360, by rw [r361]; exact ht2, r362, hn'⟩
  -- the run
  have h3 := (runsTo_readE T v).bind
    (f := fun value ↦ (pure (fun x ↦ eqEval (challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN k).1)
      x, value) : VerifierProgram StackClaim)) (runsTo_ret _ _)
  have h2 := (runsFromG_sampleN_succ k N (challengeOf N)).bind
    (f := fun z ↦ do
      let value ← VerifierProgram.readScalar
      return ((fun x ↦ eqEval z x, value) : StackClaim)) h3
  have h1 := hG.bindFrom
    (f := fun _ ↦ do
      let z ← VerifierProgram.sampleChallenges (k + 1)
      let value ← VerifierProgram.readScalar
      return ((fun x ↦ eqEval z x, value) : StackClaim)) h2
  exact h1.of_eq rfl (by simp) rfl rfl

/-! ## The bus challenges -/

theorem vsGinvBus_mul : vsGinvBus * gen ^ 20 = 1 := by
  rw [show vsGinvBus = ofK (K.ofBits 14347465658197868555) by rw [vsGinvBus, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Common.Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem word_g13 : word 8192 0 = gen ^ 13 := by
  rw [show (8192 : ℕ) = 2 ^ 13 from rfl]; exact word_two_pow (by norm_num)

theorem vsBgName_eq {d : ℕ} (hd : d < 14) (h : d < vsBgNames.length) :
    vsBgNames[d] = busGrindName d := by
  interval_cases d <;> rfl

/-- One slot weight's squeeze and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (389 + 13 * i) 5) (vRun (394 + 13 * i) 13) 8, vsLd (394 + 13 * i) 388 (i + 1)]

/-- `n + 1` squeezes: `n`, then one more. -/
theorem squeezeN_succ' : ∀ (n : ℕ) (s : Fs), s.squeezeN (n + 1) =
    ((s.squeezeN n).1 ++ [(s.squeezeN n).2.squeeze.1], (s.squeezeN n).2.squeeze.2)
  | 0, s => rfl
  | n + 1, s => by
    rw [Fs.squeezeN, squeezeN_succ' n s.squeeze.2]
    simp [Fs.squeezeN]

/-- **The slot weights' squeezes**: after `n` of them from the state `N` whose cells `8 .. 12` the
loads read, the next squeeze reads the state of the `n`, squeeze `i` is stored at `fp_w[i + 1]`, its
challenge the first cell of its run. -/
theorem fpw_loop (hz : PadRunOk σ 7) {N : KeccakState}
    (hc : (vRun 389 5).map σ = capOf N) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsFpwBlk) nx kret →
      (vRun (389 + 13 * n) 5).map σ = capOf ((⟨N, []⟩ : Fs).squeezeN n).2.state ∧
        (∀ i < n, LoadHolds rd (σ (.n 388)) (i + 1) (σ (.n (394 + 13 * i)))) ∧
        (∀ i < n, σ (.n (394 + 13 * i)) = ((⟨N, []⟩ : Fs).squeezeN n).1.getD i 0) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨hc, fun i hi ↦ absurd hi (by omega), fun i hi ↦ absurd hi (by omega), h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hcn, hl, hv, h'⟩ := ih h
    rw [List.flatMap_singleton, vsFpwBlk, holds_cons1] at h'
    obtain ⟨hp, h''⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) h'
    obtain ⟨hld, hn⟩ := holds_ld1.1 h''
    set T := ((⟨N, []⟩ : Fs).squeezeN n).2 with hT
    have hTp : T = ⟨T.state, []⟩ := by
      rw [← (vs_squeezeN_pend n ⟨N, []⟩ rfl : T.pend = [])]
    have hr : RunOf σ (vRun (394 + 13 * n) 13) (⟨T.state, []⟩ : Fs).perm :=
      permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hcn]) hp
    have hsq : (⟨N, []⟩ : Fs).squeezeN (n + 1) =
        (((⟨N, []⟩ : Fs).squeezeN n).1 ++ [challengeOf (⟨T.state, []⟩ : Fs).perm],
          ⟨(⟨T.state, []⟩ : Fs).perm, []⟩) := by
      rw [squeezeN_succ', ← hT, hTp]
      rfl
    have hlen : ((⟨N, []⟩ : Fs).squeezeN n).1.length = n := vs_squeezeN_length n _
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, hn⟩
    · rw [hsq, show 389 + 13 * (n + 1) = 394 + 13 * n + 8 by ring, ← Tables.vRun_drop8,
        hr.cap_eq (by simp)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact hl i hi
      · exact hld
    · rw [hsq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hv i hi, List.getD_append _ _ _ _ (by omega)]
      · rw [Tables.runOf_cell0 hr, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl

/-- **The bus challenges**: from `opening_message`'s cells and the pointer to its run of the nonce
`nn`'s permutation of the sponge `s`. -/
theorem vsBusFpw_holds {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (hrd : rd = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hwin : ExpWinTab rd (σ (.n 4)))
    (hz : PadRunOk σ 7)
    {μ : ℕ} (hμ : μ < 34) (h253 : σ (.n 265) = gen ^ μ) {s : Fs} {nn : E}
    (h359 : σ (.n 375) = challengeOf (s.nonceState nn)) (h360 : σ (.n 376) = powCell (s.nonceState nn))
    (h361 : StateAt rd (σ (.n 377)) (s.nonceState nn))
    (h : Stmt.HoldsList C rd σ (vsBusGrindT ++ vsFpwT) next kret) :
    20 ≤ μ ∧ ∃ (weights : List E) (S : KeccakState), weights.length = 16 ∧
      ReadsAt rd (σ (.n 388)) weights ∧
      RunsTo (busChallenges μ) s [nn] (weights, σ (.n 589)) ⟨S, []⟩ ∧
      StateAt rd (σ (.n 602)) S ∧ next := by
  rw [holdsList_append, vsBusGrindT, vsPV_last, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsConst, vsMul, vsRange, Atom.Holds] at h
  obtain ⟨e363, m364, e365, r364, h⟩ := h
  obtain ⟨h370, h⟩ := vsTabsT_holds h
  simp only [List.map_cons, List.map_nil] at h
  obtain ⟨⟨j, hj, hj364, hbg⟩, h⟩ := h
  -- the depth
  obtain ⟨e, he, h364⟩ := rc_pow hκ L hrd (a := 13) (by norm_num) (by rw [e365, word_g13]) r364
  have hμe : μ = e + 20 := by
    have h1 : gen ^ (e + 20) = gen ^ μ := by
      rw [pow_add, ← h364, m364, h253, e363, mul_assoc, vsGinvBus_mul, mul_one]
    exact (gen_pow_inj (by omega) (by omega) h1).symm
  have hje : j = e := by
    rw [h364, gen_pow_eq_ofK] at hj364
    exact (gen_pow_inj (by simp [vsBgNames] at hj; omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj364.symm))
  subst hje
  -- the grind
  rw [vsBgName_eq (by omega) hj] at hbg
  have hwt : WinTabs L.read (σ (.n 386)) := by
    rw [h370, ← hrd]; exact winTabs_of_expWinTab hwin
  obtain ⟨-, hpow⟩ := (bus_grind_check_holds j (List.mem_range.2 (by omega)) hκ hκw L _ _ hwt rd hrd _).1
    (hC _ _ _ hbg)
  have hbits : busGrindBits j = busGrindingBits μ := by
    rw [busGrindBits, show busMinMu + j = μ by simp only [busMinMu]; omega]
  have hb0 : busGrindingBits μ ≠ 0 := by rw [← hbits, busGrindBits_eq]; omega
  have hok : powOk (busGrindingBits μ) (Keccak.lane (s.nonceState nn) 2) = true :=
    ((grindOk_iff (s := s) hb0 nn).2 (by rw [← h360, ← hbits]; exact hpow)).resolve_left hb0
  set N := s.nonceState nn
  have hG := runsToG_grind hb0 s nn hok
  -- the slot weights
  rw [vsFpwT, holdsList_append, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsLd, Atom.Holds, true_and] at h
  obtain ⟨l359, h⟩ := h
  obtain ⟨hl, h⟩ := (holds_stLoadT _ _ _ _).1 h
  have hc := stLoadT_capOf hl h361.ptrOf
  have hL : Stmt.HoldsList C rd σ ((List.range 15).flatMap vsFpwBlk)
      (Stmt.HoldsList C rd σ [permA (vsZeroRate ++ vRun 584 5) (vRun 589 13) 8, addrT 602 (vRun 589 13)]
        next kret) kret := h
  obtain ⟨hc15, hld, hv, hL'⟩ := fpw_loop hz hc 15 hL
  rw [holds_cons1] at hL'
  obtain ⟨hβ, hL''⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) hL'
  simp only [addrT, Stmt.HoldsList, Stmt.Holds] at hL''
  obtain ⟨ha, hn⟩ := hL''
  set T := ((⟨N, []⟩ : Fs).squeezeN 15).2 with hT
  have hTp : T = ⟨T.state, []⟩ := by
    rw [← (vs_squeezeN_pend 15 ⟨N, []⟩ rfl : T.pend = [])]
  have hr : RunOf σ (vRun 589 13) T.squeeze.2.state := by
    rw [hTp]
    exact permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hc15]) hβ
  have hβ1 : σ (.n 589) = T.squeeze.1 := by
    rw [Tables.runOf_cell0 hr, hTp]; rfl
  refine ⟨by omega, challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, T.squeeze.2.state,
    by simp [vs_squeezeN_length], ?_, ?_, addrT_stateAt (by simp) ha hr, hn⟩
  · intro k hk
    rcases k with _ | i
    · simp only [List.getElem_cons_zero]
      rw [← h359]
      exact l359
    · have hi : i < 15 := by
        have h16 := hk
        simp only [List.length_cons, vs_squeezeN_length] at h16
        omega
      have e : (((⟨N, []⟩ : Fs).squeezeN 15).1).getD i 0 = σ (.n (394 + 13 * i)) := (hv i hi).symm
      rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, e]
      exact hld i hi
  · have hR := ((runsTo_sampleE T).bind
      (f := fun beta ↦ (pure (challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, beta) :
        VerifierProgram (List E × E))) (runsTo_ret _ _))
    have h2 := (runsFromG_sampleN_succ 15 N (challengeOf N)).bind
      (f := fun weights ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (weights, beta)) hR
    have h1 := hG.bindFrom (f := fun _ ↦ (VerifierProgram.sampleChallenges (2 ^ busBits)).bind
      fun weights ↦ VerifierProgram.sampleChallenge.bind fun beta ↦
        VerifierProgram.ret (weights, beta)) h2
    refine h1.of_eq rfl (by simp) (by rw [hβ1]) ?_
    show T.squeeze.2 = ⟨T.squeeze.2.state, []⟩
    rfl


end
end LeanVM.Guest.Functions.VerifySub
