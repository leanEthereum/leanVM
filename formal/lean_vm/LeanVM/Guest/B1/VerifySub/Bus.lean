/-
  LeanVM.Guest.B1.VerifySub.Bus

  `verify_sub`'s out-of-domain sample and bus challenges: the grinds, the point, the value, the
  sixteen slot weights and `β`.
-/

module

public import LeanVM.Guest.B1.VerifySub.Split
public import LeanVM.Guest.B1.Bits.BusGrind
public import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
public import LeanVM.Guest.B1.Fs.SqueezePoint
import LeanVM.Guest.B1.Fs.MessageComplete
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Protocol.Compile.Prog
import Mathlib.Tactic.IntervalCases

/-!
# The out-of-domain sample and the bus challenges

On a table's reader, from the token (`196`) naming the state the announced words left, the
root's two words waiting:

* `vsOodT_holds`: the nonce at stream offset `10` absorbed and permuted (`Fs.nonceState`), its
  proof of work checked by the inlined `grind_check` (`gcInlineO_sound`), the point `z` of the
  stack's `m` variables (the ground challenge, then `squeeze_point_from__L{m}`), the value `v` and
  the bus grind's nonce `nn` read by `opening_message__L1_L1`: `readOod m` runs on `[nonce, v]`,
  and the message's returns are the cells and the token of the permutation of `nn`.
* `vsBusFpw_holds`: the bus depth `g^μ` is at least `g^20` (`g^(μ - 20)` range-checked below
  `g^13`), `bus_grind_check__L{μ - 20}` checks the proof of work of `nn`'s permutation, whose
  challenge is the first slot weight; fifteen squeezes give the others, one more `β`:
  `busChallenges μ` runs on `[nn]`, and the token `338` names the state it leaves.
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

/-- **`k + 1` samples from a ground challenge** `c` at the state `S`: `c`, then `k` squeezed. -/
theorem runsFromG_sampleN_succ (k : ℕ) (S : KeccakState) (c : E) :
    RunsFromG (VerifierProgram.sampleChallenges (k + 1)) S c []
      (c :: ((⟨S, []⟩ : Fs).squeezeN k).1) ((⟨S, []⟩ : Fs).squeezeN k).2 := by
  have h := (runsFromG_sample S c).bind
    (f := fun x ↦ do let xs ← VerifierProgram.sampleChallenges k; return x :: xs)
    ((runsTo_sampleN k ⟨S, []⟩).bind
      (f := fun xs ↦ (pure (c :: xs) : VerifierProgram (List E))) (runsTo_ret _ _))
  simpa [VerifierProgram.sampleChallenges] using h

/-- A squeeze appended to a run of squeezes. -/
theorem SqueezesR.snoc : ∀ {k : ℕ} {t : E} {rs : List E} {t' r d t'' : E},
    SqueezesR rd k t rs t' → PermR rd t' (obsMsgs [] 0) r d t'' → SqueezesR rd (k + 1) t (rs ++ [r]) t''
  | 0, _, _, _, _, _, _, ⟨h1, h2⟩, hp => by subst h1 h2; exact ⟨_, _, _, [], hp, rfl, rfl, rfl⟩
  | _ + 1, _, _, _, _, _, _, ⟨r0, d0, t1, rs', hp0, hrs, hrest⟩, hp => by
    subst hrs
    exact ⟨r0, d0, t1, rs' ++ [_], hp0, rfl, SqueezesR.snoc hrest hp⟩

/-- The zero message words of a squeeze, on the padding run's zeros. -/
theorem vsZeroMsgs_map (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0) : vsZeroMsgs.map σ = obsMsgs [] 0 := by
  simp [vsZeroMsgs, permIns, obsMsgs, h8, h9]

/-! ## The out-of-domain sample -/

/-- The sponge before the out-of-domain grind: the announced words' state, the root's two words
waiting. -/
abbrev vsOodFs (S : KeccakState) (σ : Val) : Fs :=
  ⟨S, [(σ (.n 197), dsObserve), (σ (.n 200), dsObserve)]⟩

theorem spfName_eq {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) (h : m - 20 < vsSqpNames.length) :
    vsSqpNames[m - 20] = spfName m := by
  interval_cases m <;> rfl

theorem spf_mem {m : ℕ} (h1 : 20 ≤ m) (h2 : m ≤ 30) : m ∈ spfDeployed :=
  List.mem_map.2 ⟨m - 6, List.mem_range.2 (by omega), by omega⟩

theorem word_g11 : word 2048 0 = gen ^ 11 := by
  rw [show (2048 : ℕ) = 2 ^ 11 from rfl]; exact word_two_pow (by norm_num)

/-- The out-of-domain permutation's message words: the sponge's waiting words, then the nonce. -/
theorem vs_oodMsgs (w197 : WordAt rd σ 8 197) (w200 : WordAt rd σ 9 200)
    (hn : FsPackOk σ (.n 212) 213 dsPowNonce) (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0)
    (S : KeccakState) :
    (permIns 3 [.n 198, .n 199, .n 201, .n 202, .n 213, .n 214] 8).map σ =
      permMsgs ((vsOodFs S σ).absorb (σ (.n 212)) dsPowNonce).pend := by
  have e : ((vsOodFs S σ).absorb (σ (.n 212)) dsPowNonce).pend =
      [(σ (.n 197), dsObserve), (σ (.n 200), dsObserve), (σ (.n 212), dsPowNonce)] := by
    simp [Fs.absorb, rateScalars]
  rw [e, ← tagMsgs_eq _ (by simp)]
  obtain ⟨a1, b1⟩ := w197.2
  obtain ⟨a2, b2⟩ := w200.2
  obtain ⟨a3, b3⟩ := hn
  simp only [permIns, List.take, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [a1, b1, a2, b2, a3, b3, h8, h9]
  rfl

/-- **The out-of-domain sample**, on a table's reader, from the token `196` naming `S`. -/
theorem vsOodT_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (hrd : rd.read = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hwin : ExpWinTab rd (σ (.n 4)))
    {m : ℕ} (hm20 : 20 ≤ m) (hm30 : m ≤ 30) (h207 : σ (.n 207) = gen ^ (m - 20))
    (w197 : WordAt rd σ 8 197) (w200 : WordAt rd σ 9 200)
    (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0) {S : KeccakState} (ht : rd.TokenOf (σ (.n 196)) S)
    (h : Stmt.HoldsList C rd σ vsOodT next kret) :
    ∃ (z : List E) (v nn : E) (s1 : Fs),
      RunsTo (readOod m) (vsOodFs S σ) [σ (.n 212), v] (fun x ↦ eqEval z x, v) s1 ∧
      s1.pend = [(v, dsObserve)] ∧
      z.length = m ∧ ReadsAt rd (σ (.n 272)) z ∧ ReadsAt rd (σ (.n 274)) [v] ∧
      LoadHolds rd (σ (.n 13)) 10 (σ (.n 212)) ∧ σ (.n 276) = σ (.n 13) * gen ^ 11 ∧
      LoadHolds rd (σ (.n 276)) 0 v ∧ LoadHolds rd (σ (.n 276)) 1 nn ∧
      σ (.n 277) = challengeOf (s1.nonceState nn) ∧ σ (.n 278) = powCell (s1.nonceState nn) ∧
      rd.TokenOf (σ (.n 279)) (s1.nonceState nn) ∧ σ (.n 280) = σ (.n 276) * gen ^ 2 ∧ next := by
  rw [vsOodT] at h
  simp only [holdsList_append] at h
  obtain ⟨⟨l212, hn⟩, h⟩ := (holds_fsNonceT _ _ _ _ _).1 h
  obtain ⟨hp, h⟩ := (holds_permA (by rfl) _ _).1 h
  obtain ⟨hpow, h⟩ := gcInlineO_sound hκ hκw L hrd (by decide) (winTabs_of_expWinTab hwin) h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsConst, vsMul, vsCall,
    Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨-, ⟨j, hj, hj207, hsp⟩, -, e275, m276, hom, hn'⟩ := h
  -- the nonce's permutation
  set s := vsOodFs S σ
  have hl : (s.absorb (σ (.n 212)) dsPowNonce).pend.length ≤ 4 := by simp [s, Fs.absorb, rateScalars]
  rw [vs_oodMsgs w197 w200 hn h8 h9 S] at hp
  have hst : (s.absorb (σ (.n 212)) dsPowNonce).state = S := by simp [s, Fs.absorb, rateScalars]
  obtain ⟨c215, c216, t217⟩ := hp.sound hf hrows hl (by rw [hst]; exact ht)
  replace c215 : σ (.n 215) = challengeOf (s.nonceState (σ (.n 212))) := c215
  replace c216 : σ (.n 216) = powCell (s.nonceState (σ (.n 212))) := c216
  replace t217 : rd.TokenOf (σ (.n 217)) (s.nonceState (σ (.n 212))) := t217
  set N := s.nonceState (σ (.n 212))
  -- the grind
  have hok : powOk 15 (Keccak.lane N 2) = true :=
    ((grindOk_iff (s := s) (bits := 15) (by decide) (σ (.n 212))).2 (by rw [← c216]; exact hpow)).resolve_left
      (by decide)
  have hG := runsToG_grind (bits := Whir.oodGrindingBits) (by decide) s (σ (.n 212)) hok
  -- the point
  have hjm : j = m - 20 := by
    rw [h207, gen_pow_eq_ofK] at hj207
    have hj11 : j < 11 := by simpa [vsSqpNames] using hj
    exact (gen_pow_inj (by omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj207)).symm
  subst hjm
  rw [spfName_eq hm20 hm30 hj] at hsp
  obtain ⟨hz, t', ht', hret⟩ := ((squeeze_point_from_holds m (spf_mem hm20 hm30) rd _ _).1
    (hC _ _ _ hsp)).sound hf hrows t217
  simp only [List.cons.injEq, and_true] at hret
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz ht'
  set T := ((⟨N, []⟩ : Fs).squeezeN k).2
  have hTp : T.pend = [] := vs_squeezeN_pend k _ rfl
  -- the value and the bus grind's nonce
  obtain ⟨xs, hxl, hxc, hxo, nn, hnn, t2, ht2, hrets⟩ :=
    ((opening_message_holds (1, 1) (by decide) rd _ _).1 (hC _ _ _ hom)).sound hf hrows
      (by rw [hret]; exact ht')
  obtain ⟨v, rfl⟩ : ∃ v, xs = [v] := by
    match xs, hxl with
    | [v], _ => exact ⟨v, rfl⟩
  have hs1 : T.absorb v dsObserve = ⟨T.state, [(v, dsObserve)]⟩ := by
    simp [Fs.absorb, hTp, rateScalars]
  have hom' : omState T.state [v] (if (1, 1).2 = 1 then some nn else none) =
      (T.absorb v dsObserve).nonceState nn := by
    show ((⟨T.state, []⟩ : Fs).absorb v dsObserve).nonceState nn = _
    rw [hs1]
    simp [Fs.absorb, rateScalars]
  rw [hom'] at ht2 hrets
  simp only [List.cons.injEq, and_true] at hrets
  obtain ⟨r277, r278, r279, r280⟩ := hrets
  have e276 : σ (.n 276) = σ (.n 13) * gen ^ 11 := by rw [m276, e275, word_g11]
  refine ⟨challengeOf N :: (((⟨N, []⟩ : Fs).squeezeN k).1), v, nn, T.absorb v dsObserve, ?_,
    by rw [hs1], by simp [vs_squeezeN_length], by rw [c215] at hz; exact hz, hxo, l212, e276,
    hxc 0 (by simp), hnn rfl, r277, r278, by rw [r279]; exact ht2, r280, hn'⟩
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
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem word_g13 : word 8192 0 = gen ^ 13 := by
  rw [show (8192 : ℕ) = 2 ^ 13 from rfl]; exact word_two_pow (by norm_num)

theorem vsBgName_eq {d : ℕ} (hd : d < 14) (h : d < vsBgNames.length) :
    vsBgNames[d] = busGrindName d := by
  interval_cases d <;> rfl

/-- One slot weight's squeeze and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [permA vsZeroMsgs (.n (vsFpwTok i)) (vsRun (291 + 3 * i) 3), vsLd (291 + 3 * i) 290 (i + 1)]

/-- **The slot weights' squeezes**: after `n` of them, a run of squeezes from the token `279` to
the token `vsFpwTok n`, squeeze `i` stored at `fp_w[i + 1]`. -/
theorem fpw_loop (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0) : ∀ (n : ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ ((List.range n).flatMap vsFpwBlk) nx kret →
      SqueezesR rd n (σ (.n 279)) ((List.range n).map fun i ↦ σ (.n (291 + 3 * i)))
        (σ (.n (vsFpwTok n))) ∧
        (∀ i < n, LoadHolds rd (σ (.n 290)) (i + 1) (σ (.n (291 + 3 * i)))) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨⟨rfl, rfl⟩, fun i hi ↦ absurd hi (by omega), h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hs, hi, h'⟩ := ih h
    rw [List.flatMap_singleton, vsFpwBlk, holds_cons1] at h'
    obtain ⟨hp, h''⟩ := (holds_permA (by rfl) _ _).1 h'
    obtain ⟨hl, hn⟩ := holds_ld1.1 h''
    rw [vsZeroMsgs_map h8 h9] at hp
    have hc : vsFpwTok (n + 1) = 291 + 3 * n + 2 := by
      simp only [vsFpwTok, Nat.add_one_ne_zero, ↓reduceIte]; omega
    refine ⟨?_, fun i hi' ↦ ?_, hn⟩
    · rw [List.range_succ, List.map_append, hc]
      exact SqueezesR.snoc hs hp
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · exact hi i hi'
      · exact hl

/-- **The bus challenges**, on a table's reader: from `opening_message`'s cells and token of the
nonce `nn`'s permutation of the sponge `s`. -/
theorem vsBusFpw_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {κ : ℕ} (hκ : κ ≤ 32)
    (hκw : winTabBits ≤ κ) (L : MemoryImage κ) (hrd : rd.read = L.read)
    (hC : CallRel.Le C (coreProgram.Rel rd)) (hwin : ExpWinTab rd (σ (.n 4)))
    (h8 : σ (.n 8) = 0) (h9 : σ (.n 9) = 0)
    {μ : ℕ} (hμ : μ < 34) (h192 : σ (.n 192) = gen ^ μ) {s : Fs} {nn : E}
    (h277 : σ (.n 277) = challengeOf (s.nonceState nn)) (h278 : σ (.n 278) = powCell (s.nonceState nn))
    (h279 : rd.TokenOf (σ (.n 279)) (s.nonceState nn))
    (h : Stmt.HoldsList C rd σ (vsBusGrindT ++ vsFpwT) next kret) :
    20 ≤ μ ∧ ∃ (weights : List E) (S : KeccakState), weights.length = 16 ∧
      ReadsAt rd (σ (.n 290)) weights ∧
      RunsTo (busChallenges μ) s [nn] (weights, σ (.n 336)) ⟨S, []⟩ ∧ rd.TokenOf (σ (.n 338)) S ∧
      next := by
  rw [holdsList_append, vsBusGrindT, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsConst, vsMul, vsRange, Atom.Holds] at h
  obtain ⟨e281, m282, e283, r282, h⟩ := h
  obtain ⟨h288, h⟩ := vsTabsT_holds h
  simp only [List.map_cons, List.map_nil] at h
  obtain ⟨⟨j, hj, hj282, hbg⟩, h⟩ := h
  -- the depth
  obtain ⟨e, he, h282⟩ := rc_pow hκ L hrd (a := 13) (by norm_num) (by rw [e283, word_g13]) r282
  have hμe : μ = e + 20 := by
    have h1 : gen ^ (e + 20) = gen ^ μ := by
      rw [pow_add, ← h282, m282, h192, e281, mul_assoc, vsGinvBus_mul, mul_one]
    exact (gen_pow_inj (by omega) (by omega) h1).symm
  have hje : j = e := by
    rw [h282, gen_pow_eq_ofK] at hj282
    exact (gen_pow_inj (by simp [vsBgNames] at hj; omega) (by omega)
      (by rw [gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hj282.symm))
  subst hje
  -- the grind
  rw [vsBgName_eq (by omega) hj] at hbg
  have hwt : WinTabs L.read (σ (.n 288)) := by
    rw [h288, ← hrd]; exact winTabs_of_expWinTab hwin
  obtain ⟨-, hpow⟩ := (bus_grind_check_holds j (List.mem_range.2 (by omega)) hκ hκw L _ _ hwt rd hrd _).1
    (hC _ _ _ hbg)
  have hbits : busGrindBits j = busGrindingBits μ := by
    rw [busGrindBits, show busMinMu + j = μ by simp only [busMinMu]; omega]
  have hb0 : busGrindingBits μ ≠ 0 := by rw [← hbits, busGrindBits_eq]; omega
  have hok : powOk (busGrindingBits μ) (Keccak.lane (s.nonceState nn) 2) = true :=
    ((grindOk_iff (s := s) hb0 nn).2 (by rw [← h278, ← hbits]; exact hpow)).resolve_left hb0
  set N := s.nonceState nn
  have hG := runsToG_grind hb0 s nn hok
  -- the slot weights
  rw [vsFpwT, holdsList_append, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, vsAlloc, vsLd, Atom.Holds, true_and] at h
  obtain ⟨l277, hL⟩ := h
  have hL' : Stmt.HoldsList C rd σ ((List.range 15).flatMap vsFpwBlk)
      (Stmt.HoldsList C rd σ [permA vsZeroMsgs (.n 335) (vsRun 336 3)] next kret) kret := hL
  obtain ⟨hsq, hld, hL''⟩ := fpw_loop h8 h9 15 hL'
  obtain ⟨hβ, hn⟩ := (holds_permA (by rfl) _ _).1 hL''
  rw [vsZeroMsgs_map h8 h9] at hβ
  obtain ⟨hrs, ht15, hp15⟩ := hsq.sound hf hrows h279
  obtain ⟨hβ1, hβ2, -⟩ := hβ.absorbSqueeze (xs := []) hf hrows (by simp) ht15
  set T := ((⟨N, []⟩ : Fs).squeezeN 15).2
  have hT : T = ⟨T.state, []⟩ := by rw [← hp15]
  have hTa : (⟨T.state, []⟩ : Fs).absorbAll [] 0 = T := hT.symm
  rw [hTa] at hβ1 hβ2
  refine ⟨by omega, challengeOf N :: ((⟨N, []⟩ : Fs).squeezeN 15).1, T.squeeze.2.state,
    by simp [vs_squeezeN_length], ?_, ?_, hβ2, hn⟩
  · rw [← hrs]
    intro k hk
    rcases k with _ | i
    · simp only [List.getElem_cons_zero]
      rw [← h277]
      exact l277
    · simp only [List.length_cons, List.length_map, List.length_range] at hk
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      exact hld i (by omega)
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
end LeanVM.Guest.B1.VerifySub
