/-
  LeanVM.Guest.B1.VerifySub.KeccakData

  `verify_sub`'s honest valuation writes its Fiat-Shamir sponge's challenge and second cells.
-/

module

public import LeanVM.Guest.B1.VerifySub.CSig
public import LeanVM.Guest.B1.VerifySub.SubKeccak
public import LeanVM.Guest.B1.Tables.KeccakT
import LeanVM.Guest.B1.VerifySub.C.Vals
import LeanVM.Guest.B1.VerifySub.C.ValsB
import LeanVM.Guest.B1.VerifySub.H.Runs
import LeanVM.Guest.B1.KeccakGkr.VkRun
import LeanVM.Guest.B1.Shift.RunShape
import LeanVM.Guest.B1.Gkr.SpecInv
import Mathlib.Tactic.IntervalCases

/-!
# The sponge's data words, honestly

On an honest child (`S : ChildSegs`), `verify_sub`'s three chains (`vsChains`) start from `S.vsS k`: the seed's
state, the bus grind's permutation, and the permutation of the sponge `verify_keccak` leaves (a full queue, the
last four slices, `ChildSegs.s6_full`). The permutations' outputs are the oracle's words (`ChildSegs.kw`, the Spec
sponge's cells), the cells they absorb the stream's words and the ring map's nonce, so the honest valuation writes
each permutation's challenge and second cells (`ChildSegs.vs_chainsData`).

`chainData_squeezes`: a run of permutations absorbing nothing writes the cells of the squeezes from its start.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-! ## Squeezes and absorbs -/

theorem squeeze_fst (s : Fs) : s.squeeze.1 = challengeOf s.perm := rfl

theorem squeeze_snd (s : Fs) : s.squeeze.2 = ⟨s.perm, []⟩ := rfl

theorem squeezeN_zero_snd (s : Fs) : (s.squeezeN 0).2 = s := rfl

theorem squeezeN_succ_fst (s : Fs) (n : ℕ) :
    (s.squeezeN (n + 1)).1 = s.squeeze.1 :: (s.squeeze.2.squeezeN n).1 := rfl

theorem squeezeN_succ_snd' (s : Fs) (n : ℕ) : (s.squeezeN (n + 1)).2 = (s.squeeze.2.squeezeN n).2 := rfl

theorem vsSq_zero (St : KeccakState) : ChildSegs.vsSq St 0 = (⟨St, []⟩ : Fs).perm := rfl

theorem vsSq_succ (St : KeccakState) (k : ℕ) :
    ChildSegs.vsSq (ChildSegs.vsSq St 0) k = ChildSegs.vsSq St (k + 1) := by
  rw [vsSq_zero, ChildSegs.vsSq, ChildSegs.vsSq, squeezeN_succ_snd' _ (k + 1), squeeze_snd]

theorem squeezeN_succ_snd (n : ℕ) : ∀ (s : Fs), (s.squeezeN (n + 1)).2 = (s.squeezeN n).2.squeeze.2 := by
  induction n with
  | zero => intro s; rw [squeezeN_succ_snd', squeezeN_zero_snd, squeezeN_zero_snd]
  | succ n ih => intro s; rw [squeezeN_succ_snd' s (n + 1), ih, squeezeN_succ_snd' s n]

/-- The `k`-th challenge of a run of squeezes is the challenge of the `k`-th squeeze's state. -/
theorem squeezeN_getD : ∀ (n : ℕ) (s : Fs) (k : ℕ), k < n →
    (s.squeezeN n).1.getD k 0 = challengeOf (s.squeezeN (k + 1)).2.state
  | n + 1, s, 0, _ => by
    rw [squeezeN_succ_fst, List.getD_cons_zero, squeezeN_succ_snd' s 0, squeezeN_zero_snd, squeeze_fst,
      squeeze_snd]
  | n + 1, s, k + 1, h => by
    rw [squeezeN_succ_fst, List.getD_cons_succ, squeezeN_getD n s.squeeze.2 k (by omega),
      squeezeN_succ_snd' s (k + 1)]

/-- **A run of permutations absorbing nothing**, from `St`, writes the cells of the squeezes from `St`. -/
theorem chainData_squeezes {σ : Val} : ∀ (ps : List PermSpec) (St : KeccakState), (∀ p ∈ ps, p.cells = []) →
    (∀ k (h : k < ps.length), σ ps[k].c = challengeOf (ChildSegs.vsSq St k) ∧
      σ ps[k].d = powCell (ChildSegs.vsSq St k)) → ChainData σ St ps
  | [], _, _, _ => trivial
  | p :: ps, St, hc, h => by
    have e : p.out σ St = ChildSegs.vsSq St 0 := by
      rw [PermSpec.out, PermSpec.pend, hc p List.mem_cons_self, List.map_nil, vsSq_zero]
    rw [ChainData, e]
    exact ⟨(h 0 (by simp)).1, (h 0 (by simp)).2, chainData_squeezes ps _
      (fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)) fun k hk ↦ by
        rw [vsSq_succ]; exact h (k + 1) (by simp; omega)⟩

theorem chainData_squeezesMap {σ : Val} (St : KeccakState) (f : ℕ → PermSpec) (hc : ∀ k, (f k).cells = [])
    (n : ℕ) (h : ∀ k < n, σ (f k).c = challengeOf (ChildSegs.vsSq St k) ∧
      σ (f k).d = powCell (ChildSegs.vsSq St k)) : ChainData σ St ((List.range n).map f) :=
  chainData_squeezes _ St (fun p hp ↦ by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp; exact hc k)
    fun k hk ↦ by
      simp only [List.length_map, List.length_range] at hk
      simpa only [List.getElem_map, List.getElem_range] using h k hk

/-- **The state a chain of permutations ends at**, from the state `S`. -/
def permChainEnd (σ : Val) : KeccakState → List PermSpec → KeccakState
  | S, [] => S
  | S, p :: ps => permChainEnd σ (p.out σ S) ps

/-- **A run of `n + 1` permutations absorbing nothing ends at the state of its last squeeze.** -/
theorem permChainEnd_squeezesMap {σ : Val} (f : ℕ → PermSpec) (hc : ∀ k, (f k).cells = []) :
    ∀ (n : ℕ) (St : KeccakState), permChainEnd σ St ((List.range (n + 1)).map f) = ChildSegs.vsSq St n := by
  have hf : ∀ (n : ℕ) (St : KeccakState) (g : ℕ → PermSpec), (∀ k, (g k).cells = []) →
      permChainEnd σ St ((List.range (n + 1)).map g) = ChildSegs.vsSq St n := by
    intro n
    induction n with
    | zero =>
      intro St g hg
      rw [List.range_one, List.map_singleton, permChainEnd, permChainEnd, PermSpec.out, PermSpec.pend, hg 0,
        List.map_nil, vsSq_zero]
    | succ n ih =>
      intro St g hg
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, permChainEnd, PermSpec.out, PermSpec.pend, hg 0,
        List.map_nil, ← vsSq_zero, ih _ (g ∘ Nat.succ) fun k => hg (k + 1), vsSq_succ]
  exact fun n St => hf n St f hc

/-- After absorbs, the waiting scalars number the absorbed ones' count past the last full queue. -/
theorem absorbAll_pend_length (t : ℕ) : ∀ (xs : List E) (s : Fs), s.pend.length ≤ 4 →
    0 < s.pend.length + xs.length →
    (s.absorbAll xs t).pend.length = (s.pend.length + xs.length - 1) % 4 + 1
  | [], s, h4, h0 => by
    show s.pend.length = _
    simp only [List.length_nil, Nat.add_zero] at h0 ⊢
    omega
  | x :: xs, s, h4, _ => by
    rw [Fs.absorbAll_cons]
    have hl : (s.absorb x t).pend.length = s.pend.length % 4 + 1 := by
      by_cases h : s.pend.length = 4
      · have h' : s.pend.length = rateScalars := by rw [h]; rfl
        simp only [Fs.absorb, h', ↓reduceIte, List.length_singleton]
        omega
      · have h' : ¬s.pend.length = rateScalars := by rw [show rateScalars = 4 from rfl]; exact h
        simp only [Fs.absorb, h', ↓reduceIte, List.length_append, List.length_singleton]
        omega
    rw [absorbAll_pend_length t xs _ (by omega) (by omega), hl]
    simp only [List.length_cons]
    omega

/-- `verify_keccak`'s last sponge: the plain rounds' end, then the `64` slices, four waiting. -/
theorem plainRun_absorb64 (ms : List (E × E)) (v : E) (s : Fs) (sl : List E) (h : sl.length = 64) :
    ((plainRun ms v s.squeeze.2).2.2.absorbAll sl dsObserve).pend.length = 4 := by
  have hp := plainRun_pend ms v s.squeeze.2 rfl
  rw [absorbAll_pend_length _ _ _ (by rw [hp]; simp) (by rw [hp, h]; simp), hp, h]
  rfl

/-- Eight scalars absorbed from nothing waiting: one permutation of the first four, the last four waiting. -/
theorem absorbAll_eight (St : KeccakState) (a0 a1 a2 a3 a4 a5 a6 a7 : E) (t : ℕ) :
    (⟨St, []⟩ : Fs).absorbAll [a0, a1, a2, a3, a4, a5, a6, a7] t =
      ⟨(⟨St, [(a0, t), (a1, t), (a2, t), (a3, t)]⟩ : Fs).perm, [(a4, t), (a5, t), (a6, t), (a7, t)]⟩ := by
  simp [Fs.absorbAll, Fs.absorb, rateScalars]

/-! ## The chains -/

/-- The nine zero cells of a permutation absorbing nothing. -/
def vsZ9 : List V := [.n 8, .n 8, .n 8, .n 8, .n 8, .n 8, .n 8, .n 9, .n 8]

/-- The first chain: the announced words' two permutations and the out-of-domain grind's. -/
def vsChain0 : List PermSpec :=
  [⟨[(.n 16, .n 17, 1), (.n 19, .n 20, 1), (.n 22, .n 23, 1), (.n 25, .n 26, 1)], [.n 8], .n 12, .n 27, .n 28,
      .n 29⟩,
    ⟨[(.n 31, .n 32, 1), (.n 34, .n 35, 1), (.n 37, .n 38, 1), (.n 40, .n 41, 1)], [.n 8], .n 29, .n 194, .n 195,
      .n 196⟩,
    ⟨[(.n 198, .n 199, 1), (.n 201, .n 202, 1), (.n 213, .n 214, 4)], [.n 8, .n 9, .n 8], .n 196, .n 215, .n 216,
      .n 217⟩]

/-- The `k`-th of `fp_w`'s squeezes, `β`'s the last. -/
def vsSq1 (k : ℕ) : PermSpec :=
  ⟨[], vsZ9, .n (if k = 0 then 279 else 290 + 3 * k), .n (291 + 3 * k), .n (292 + 3 * k), .n (293 + 3 * k)⟩

/-- The ring map grind's permutation. -/
def vsRing0 : PermSpec :=
  ⟨[(.n 407, .n 408, 4)], [.n 8, .n 8, .n 8, .n 8, .n 8, .n 9, .n 8], .n 404, .n 409, .n 410, .n 411⟩

/-- The `k`-th of the ring map's squeezes, `λ`'s the last. -/
def vsSq2 (k : ℕ) : PermSpec :=
  ⟨[], vsZ9, .n (if k = 0 then 411 else 465 + 4 * k), .n (if k = 15 then 1042 else 467 + 4 * k),
    .n (if k = 15 then 1043 else 468 + 4 * k), .n (if k = 15 then 1044 else 469 + 4 * k)⟩

theorem vs_chains : vsChains = [vsChain0, (List.range 16).map vsSq1, vsRing0 :: (List.range 16).map vsSq2] := by
  decide +kernel

/-- The challenge and second cells of the chains' permutations. -/
noncomputable def vsOutCells : List ℕ := vsChains.flatten.flatMap fun p ↦ [p.c.idx, p.d.idx]

theorem vs_outCells_n : vsChains.flatten.all (fun p ↦ p.c == .n p.c.idx && p.d == .n p.d.idx) = true := by
  decide +kernel

theorem vs_chainAtoms : vsChains.flatten.all (fun p ↦ vsCPre.any (stmtEqb (.atom p.atom))) = true := by
  decide +kernel

theorem vs_outCells_mem : (∀ n ∈ [27, 28, 194, 195, 215, 216, 409, 410], n ∈ vsOutCells) ∧
    (∀ k < 16, 291 + 3 * k ∈ vsOutCells ∧ 292 + 3 * k ∈ vsOutCells) ∧
    (∀ k < 16, vsChW k ∈ vsOutCells) ∧ (∀ k < 15, 468 + 4 * k ∈ vsOutCells) ∧
    1042 ∈ vsOutCells ∧ 1043 ∈ vsOutCells := by
  decide +kernel

/-- The cells of the Spec sponge's states, as `ChildSegs.kw` reads them past its pinned ones. -/
theorem vs_kw5Cells : ∀ n ∈ [27, 28, 194, 195, 337, 1043], vsKeyB n = true ∧ n ≠ 215 ∧ n ≠ 216 ∧
    n ≠ 336 ∧ n ≠ 410 ∧ n ≠ 1042 ∧ n ∉ vsFpwL ∧ n ∉ vsChL := by
  decide +kernel

theorem vs_sqD1 : ∀ k < 15, vsKeyB (292 + 3 * k) = true ∧ 292 + 3 * k ≠ 215 ∧ 292 + 3 * k ≠ 216 ∧
    292 + 3 * k ≠ 336 ∧ 292 + 3 * k ≠ 410 ∧ 292 + 3 * k ≠ 1042 ∧ 292 + 3 * k ∉ vsFpwL ∧ 292 + 3 * k ∉ vsChL := by
  decide +kernel

theorem vs_sqD1' : ∀ k < 15, 292 + 3 * k ≠ 27 ∧ 292 + 3 * k ≠ 28 ∧ 292 + 3 * k ≠ 194 ∧ 292 + 3 * k ≠ 195 ∧
    292 + 3 * k ≠ 337 ∧ 292 + 3 * k ≠ 1043 ∧ 292 + 3 * k ∈ vsFpwDL ∧ vsFpwDL.idxOf (292 + 3 * k) = k := by
  decide +kernel

theorem vs_sqD2 : ∀ k < 15, vsKeyB (468 + 4 * k) = true ∧ 468 + 4 * k ≠ 215 ∧ 468 + 4 * k ≠ 216 ∧
    468 + 4 * k ≠ 336 ∧ 468 + 4 * k ≠ 410 ∧ 468 + 4 * k ≠ 1042 ∧ 468 + 4 * k ∉ vsFpwL ∧ 468 + 4 * k ∉ vsChL := by
  decide +kernel

theorem vs_sqD2' : ∀ k < 15, 468 + 4 * k ≠ 27 ∧ 468 + 4 * k ≠ 28 ∧ 468 + 4 * k ≠ 194 ∧ 468 + 4 * k ≠ 195 ∧
    468 + 4 * k ≠ 337 ∧ 468 + 4 * k ≠ 1043 ∧ 468 + 4 * k ∉ vsFpwDL ∧ 468 + 4 * k ∈ vsChDL ∧
    vsChDL.idxOf (468 + 4 * k) = k := by
  decide +kernel

theorem vs_keys2 : vsKeyB 336 = true ∧ vsKeyB 1042 = true := by decide +kernel

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The states `verify_sub`'s three chains start from** on an honest child: the seed's, the bus grind's
permutation (the token `opening_message` returns names it), the permutation of the sponge `verify_keccak` leaves
(the token it returns names it). -/
noncomputable def vsS : ℕ → KeccakState
  | 0 => (seedFs iv (Node.statementDigest iv c.statement)).state
  | 1 => S.busSt
  | _ + 2 => S.s6.perm

/-- **`verify_keccak` leaves a full queue**: the last four slices. -/
theorem s6_full : S.s6.pend.length = 4 := by
  have e := Tables.RunsTo.toT S.runKk (sp := ⟨S.sSh.state, S.sSh.pend, none⟩) ⟨rfl, rfl, rfl⟩ []
  rw [List.append_nil] at e
  obtain ⟨_, _, _, h⟩ := vi_vk e
  rw [h.2.2.2.2.1]
  exact plainRun_absorb64 _ _ _ _ h.2.2.1

theorem kw_five {n : ℕ} (h : n ≠ 215 ∧ n ≠ 216 ∧ n ≠ 336 ∧ n ≠ 410 ∧ n ≠ 1042 ∧ n ∉ vsFpwL ∧ n ∉ vsChL) :
    S.kw n = S.kw5 n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [kw, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

/-- **The honest valuation writes the sponge's data words**: its seed is the seed state, and each chain's
permutations write their outputs' challenge and second cells; the first chain ends at the out-of-domain grind's
permutation, the third starts with the ring map grind's. -/
theorem vs_chainsDataE (hbl : bytecode.length = 2 ^ 23) (b sqE outE : ℕ) {outs : List (List E × Main.Layout)}
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length) :
    vsSeed (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) = S.vsS 0 ∧
      ChainsData (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) S.vsS vsChains ∧
      permChainEnd (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) (S.vsS 0) vsChain0 = S.oodSt ∧
      vsRing0.out (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) (S.vsS 2) = S.ringSt := by
  set bs := bases b (vsSizes) with hbs
  set w := vsW S.kw bs outs with hw
  set args := vsArgs iv c sqE outE with hargs
  set σ := vsσ rd w args with hσ
  have hl : args.length = 6 := rfl
  have own : ∀ i < 18, ReadsAt rd (ptr (bs.getD i 0)) (S.ownW.getD i []) :=
    fun i hi ↦ hB (_, _) (vs_own_mem S b hi)
  have wa : ∀ {i a : ℕ}, i < 18 → vsAllocVars.getD i 0 = a → w a = ptr (bs.getD i 0) := by
    intro i a hi ha; rw [← ha]; exact vsW_alloc _ _ _ hi
  have wr : ∀ {j k a : ℕ}, j < 15 → k < (vsRetVars.getD j []).length →
      (vsRetVars.getD j []).getD k 0 = a → w a = (outs.getD j ([], [])).1.getD k 0 := by
    intro j k a hj hk ha; rw [← ha]; exact vsW_ret _ _ _ hj hk
  have wk : ∀ {n : ℕ}, vsKeyB n = true → w n = S.kw n := fun h ↦ vsW_key _ _ _ h
  -- the permutations' outputs are the oracle's
  have hO : ∀ j ∈ vsOutCells, σ (.n j) = w j := by
    intro j hj
    obtain ⟨p, hp, hj⟩ := List.mem_flatMap.1 hj
    obtain ⟨s, hs, he⟩ := List.any_eq_true.1 (List.all_eq_true.1 vs_chainAtoms p hp)
    have hg := vs_goodS (rd := rd) (w := w) hl hs
    rw [← stmtEqb_sound he] at hg
    have hn := List.all_eq_true.1 vs_outCells_n p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · rw [← hn.1]; exact vsg_keccakOut hg (by simp)
    · rw [← hn.2]; exact vsg_keccakOut hg (by simp)
  have hK : ∀ {j : ℕ}, j ∈ vsOutCells → vsKeyB j = true → σ (.n j) = S.kw j := fun hj hk ↦ (hO _ hj).trans (wk hk)
  obtain ⟨M0, M1, M2, M3, M1042, M1043⟩ := vs_outCells_mem
  have k5 : ∀ n ∈ [27, 28, 194, 195, 337, 1043], σ (.n n) = S.kw5 n := fun n hn ↦ by
    obtain ⟨hk, h⟩ := vs_kw5Cells n hn
    have hm : n ∈ vsOutCells := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [M0 _ (by simp), M0 _ (by simp), M0 _ (by simp), M0 _ (by simp), (M1 15 (by norm_num)).2, M1043]
    rw [hK hm hk, S.kw_five h]
  -- the stream's words
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, hsw⟩ : ∃ a0 a1 a2 a3 a4 a5 a6 a7 : E,
      sizeWords S.logMem S.rowsN S.rate = [a0, a1, a2, a3, a4, a5, a6, a7] := by
    match sizeWords S.logMem S.rowsN S.rate, S.sizeWords_length with
    | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩
  have hS : ReadsAt rd (w 13) (vsStreamW (Coverage.childStream bytecode iv c)) := by
    rw [wa (i := 1) (a := 13) (by norm_num) rfl]; exact own 1 (by norm_num)
  have hSl := vs_streamW_length (Coverage.childStream bytecode iv c)
  have hv : ∀ k < 11, LoadHolds rd (w 13) k ([a0, a1, a2, a3, a4, a5, a6, a7, S.x0, S.x1, S.oodN].getD k 0) := by
    intro k hk
    have h := vs_rdg (k := k) hS (by simp only [Coverage.childStreamCap] at hSl; omega)
    rw [S.stream_eq hbl, hsw] at h
    interval_cases k <;> exact h
  have P : ∀ k < 10, σ (.n (vsWv k + 1)) = [a0, a1, a2, a3, a4, a5, a6, a7, S.x0, S.x1, S.oodN].getD k 0 :=
    fun k hk ↦ have W := vs_word (rd := rd) (w := w) hl hk (hv k (by omega)); W.2.2.1.trans W.1
  have p16 : σ (.n 16) = a0 := P 0 (by norm_num)
  have p19 : σ (.n 19) = a1 := P 1 (by norm_num)
  have p22 : σ (.n 22) = a2 := P 2 (by norm_num)
  have p25 : σ (.n 25) = a3 := P 3 (by norm_num)
  have p31 : σ (.n 31) = a4 := P 4 (by norm_num)
  have p34 : σ (.n 34) = a5 := P 5 (by norm_num)
  have p37 : σ (.n 37) = a6 := P 6 (by norm_num)
  have p40 : σ (.n 40) = a7 := P 7 (by norm_num)
  have p198 : σ (.n 198) = S.x0 := P 8 (by norm_num)
  have p201 : σ (.n 201) = S.x1 := P 9 (by norm_num)
  have p213 : σ (.n 213) = S.oodN := by
    have c213 := vsg_copy (vsOodT_good (rd := rd) (w := w) hl (.atom (.copy (.n 213) (.n 212)))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
    exact c213.trans (vs_ood (rd := rd) (w := w) hl (hv 10 (by norm_num))).1
  -- the ring map's nonce
  have hnonce : LoadHolds rd (w 405) 0 S.ringN := by
    rw [wr (j := 11) (k := 1) (a := 405) (by norm_num) (by decide) rfl, h11]
    have h := S.sub_seg b hbl (sizeWords S.logMem S.rowsN S.rate ++ [S.x0, S.x1] ++ [S.oodN, S.oodV] ++
      [S.busN] ++ S.xsG ++ S.xsT ++ S.xsSh ++ S.xsKk) [S.ringN]
      (S.xsW ++ streamPad (Coverage.childStream bytecode iv c)) (by simp)
    have hr := subOf_memL hB h 0 (by simp)
    simp only [List.length_append, S.sizeWords_length, List.length_cons, List.length_nil] at hr
    rw [show vb bs 1 + (8 + 2 + 2 + 1 + S.xsG.length + S.xsT.length + S.xsSh.length + S.xsKk.length) =
      S.cK bs + S.xsKk.length by simp only [ChildSegs.cK, ChildSegs.cSh, ChildSegs.cT, ChildSegs.cG]; omega,
      show ofK (addressOfIndex (S.cK bs + S.xsKk.length)) = ptr (S.cK bs) * gen ^ S.xsKk.length
        from vs_ptr_add _ _] at hr
    exact hr
  have p407 : σ (.n 407) = S.ringN := by
    have c407 := vsg_copy (vsMapsT_good (rd := rd) (w := w) hl (.atom (.copy (.n 407) (.n 406)))
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    exact c407.trans (vs_maps (rd := rd) (w := w) hl hnonce).1
  -- the chains' first and third states
  have hs1 : S.s1 = ⟨(⟨(seedFs iv (Node.statementDigest iv c.statement)).state,
      [(a0, dsObserve), (a1, dsObserve), (a2, dsObserve), (a3, dsObserve)]⟩ : Fs).perm,
      [(a4, dsObserve), (a5, dsObserve), (a6, dsObserve), (a7, dsObserve)]⟩ := by
    rw [S.s1_eq, hsw, seedFs, absorbAll_eight]
  have hsR : S.sR = ⟨S.s1.perm, [(S.x0, dsObserve), (S.x1, dsObserve)]⟩ := by
    rw [ChildSegs.sR, hs1]
    simp [Fs.absorb, rateScalars]
  have e1 : (⟨S.vsS 0, [(a0, 1), (a1, 1), (a2, 1), (a3, 1)]⟩ : Fs).perm = S.s1.state := by
    rw [hs1]; simp only [vsS, dsObserve]
  have e2 : (⟨S.s1.state, [(a4, 1), (a5, 1), (a6, 1), (a7, 1)]⟩ : Fs).perm = S.sR.state := by
    rw [hsR, hs1]; simp only [dsObserve]
  have e3 : (⟨S.sR.state, [(S.x0, 1), (S.x1, 1), (S.oodN, 4)]⟩ : Fs).perm = S.oodSt := by
    rw [ChildSegs.oodSt, Fs.nonceState, hsR]
    simp [Fs.absorb, rateScalars, dsObserve, dsPowNonce]
  have eR : vsRing0.out σ (S.vsS 2) = S.ringSt := by
    have hab : S.s6.absorb S.ringN dsPowNonce = ⟨S.s6.perm, [(S.ringN, dsPowNonce)]⟩ := by
      have h' : S.s6.pend.length = rateScalars := by rw [S.s6_full]; rfl
      simp only [Fs.absorb, h', ↓reduceIte]
    rw [PermSpec.out, ringSt, Fs.nonceState, hab]
    simp only [vsS, vsRing0, PermSpec.pend, List.map_cons, List.map_nil, p407, dsPowNonce]
  have end0 : permChainEnd σ (S.vsS 0) vsChain0 = S.oodSt := by
    simp only [vsChain0, permChainEnd, PermSpec.out, PermSpec.pend, List.map_cons, List.map_nil]
    rw [p16, p19, p22, p25, e1, p31, p34, p37, p40, e2, p198, p201, p213, e3]
  refine ⟨?_, ?_, end0, eR⟩
  · -- the seed
    have h0 : σ (.n 0) = (digestHalves (statementDigest iv c.statement)).1 := vsC_param hl (by norm_num)
    have h1 : σ (.n 1) = (digestHalves (statementDigest iv c.statement)).2 := vsC_param hl (by norm_num)
    have h2 : σ (.n 2) = (digestHalves iv).1 := vsC_param hl (by norm_num)
    have h3 : σ (.n 3) = (digestHalves iv).2 := vsC_param hl (by norm_num)
    rw [vsSeed, h0, h1, h2, h3, Prod.mk.eta, Prod.mk.eta, digestOfScalars_digestScalars,
      digestOfScalars_digestScalars]
    simp only [vsS, seedFs]
  rw [vs_chains]
  intro k hk
  match k, hk with
  | 0, _ =>
    -- the announced words, the root, the out-of-domain grind
    have o215 : σ (.n 215) = challengeOf S.oodSt := by
      rw [hK (M0 _ (by simp)) vsKeys_ok.1, kw]; simp
    have o216 : σ (.n 216) = powCell S.oodSt := by
      rw [hK (M0 _ (by simp)) vsKeys_ok.2.1, kw]; simp
    simp only [List.getElem_cons_zero, vsChain0, ChainData, PermSpec.out, PermSpec.pend, List.map_cons,
      List.map_nil]
    rw [p16, p19, p22, p25, e1, p31, p34, p37, p40, e2, p198, p201, p213, e3, o215, o216,
      k5 27 (by simp), k5 28 (by simp), k5 194 (by simp), k5 195 (by simp)]
    simp [kw5]
  | 1, _ =>
    -- `fp_w`'s squeezes and `β`
    have hwb := (S.bus_inv hbl).2.2.1
    refine chainData_squeezesMap S.busSt vsSq1 (fun _ ↦ rfl) 16 fun k hk ↦ ?_
    show σ (.n (291 + 3 * k)) = _ ∧ σ (.n (292 + 3 * k)) = _
    obtain ⟨mc, md⟩ := M1 k hk
    by_cases h15 : k = 15
    · subst h15
      refine ⟨?_, by rw [k5 337 (by simp)]; simp [kw5]⟩
      rw [hK mc vs_keys2.1, show S.kw (291 + 3 * 15) = S.wb.2 by simp [kw]]
      rw [hwb, vsSq, squeezeN_succ_snd 15, squeeze_fst, squeeze_snd]
    · have hk' : k < 15 := by omega
      refine ⟨?_, ?_⟩
      · rw [hO _ mc, show 291 + 3 * k = vsFpwV (k + 1) by simp [vsFpwV],
          show w (vsFpwV (k + 1)) = _ from vsW_fpw S bs outs (i := k + 1) (by omega) (by omega), hwb,
          List.getD_cons_succ, squeezeN_getD 15 _ k hk', vsSq]
      · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vs_sqD1 k hk'
        obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15⟩ := vs_sqD1' k hk'
        rw [hK md g0, S.kw_five ⟨g1, g2, g3, g4, g5, g6, g7⟩]
        simp only [kw5, g8, g9, g10, g11, g12, g13, g14, g15, ↓reduceIte]
  | 2, _ =>
    -- the ring map's grind and its squeezes, `λ`'s the last
    have hs7 := S.ring_inv.2.2.2.1
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [ChainData, eR]
    refine ⟨?_, ?_, chainData_squeezesMap S.ringSt vsSq2 (fun _ ↦ rfl) 16 fun k hk ↦ ?_⟩
    · show σ (.n (vsChW 0)) = _
      rw [hO _ (M2 0 (by norm_num)), show w (vsChW 0) = _ from vsW_ch S bs outs (i := 0) (by norm_num)]
      rfl
    · show σ (.n 410) = _
      rw [hO _ (M0 _ (by simp)), show w 410 = _ from vsW_410 S bs outs]
    · by_cases h15 : k = 15
      · subst h15
        show σ (.n 1042) = _ ∧ σ (.n 1043) = _
        refine ⟨?_, by rw [k5 1043 (by simp)]; simp [kw5]⟩
        rw [hK M1042 vs_keys2.2, show S.kw 1042 = S.lam by simp [kw]]
        rw [lam, hs7, vsSq, squeezeN_succ_snd 15, squeeze_fst, squeeze_snd]
      · have hk' : k < 15 := by omega
        show σ (.n (if k = 15 then 1042 else 467 + 4 * k)) = _ ∧ σ (.n (if k = 15 then 1043 else 468 + 4 * k)) = _
        simp only [h15, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [show 467 + 4 * k = vsChW (k + 1) by simp [vsChW], hO _ (M2 (k + 1) (by omega)),
            show w (vsChW (k + 1)) = _ from vsW_ch S bs outs (i := k + 1) (by omega), rchs,
            List.getD_cons_succ, squeezeN_getD 15 _ k hk', vsSq]
        · obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := vs_sqD2 k hk'
          obtain ⟨g8, g9, g10, g11, g12, g13, g14, g15, g16⟩ := vs_sqD2' k hk'
          rw [hK (M3 k hk') g0, S.kw_five ⟨g1, g2, g3, g4, g5, g6, g7⟩]
          simp only [kw5, g8, g9, g10, g11, g12, g13, g14, g15, g16, ↓reduceIte]
  | k + 3, hk => exact absurd hk (by simp)

/-- **The honest valuation writes the sponge's data words**: its seed is the seed state, and each chain's
permutations write their outputs' challenge and second cells. -/
theorem vs_chainsData (hbl : bytecode.length = 2 ^ 23) (b sqE outE : ℕ) {outs : List (List E × Main.Layout)}
    {rd : Reader} (hB : Main.MemL rd (bufL b (vsSizes) S.ownW))
    (h11 : (outs.getD 11 ([], [])).1.getD 1 0 = ptr (S.cK (bases b (vsSizes))) * gen ^ S.xsKk.length) :
    vsSeed (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) = S.vsS 0 ∧
      ChainsData (vsσ rd (vsW S.kw (bases b (vsSizes)) outs) (vsArgs iv c sqE outE)) S.vsS vsChains :=
  let h := S.vs_chainsDataE hbl b sqE outE hB h11
  ⟨h.1, h.2.1⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
