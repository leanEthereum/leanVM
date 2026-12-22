/-
  LeanVM.Guest.B1.Pcs.FoldRoundsAtPlain

  The fold rounds' loop helper at zero bits, placed: an iteration calls `plain_round` and stores
  the pointer to its run in the chain's next pair.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRoundsAtFn
public import LeanVM.Guest.B1.Tables.Kids.PlainRoundAt
public import LeanVM.Guest.B1.Gkr.GlsWords
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# The loop helper at zero bits, placed

Iteration `k` of `pcs_fold_rounds__L0_loop0` reads the chain's pair `k`, calls `plain_round` on the
sponge's run and the round's two words, and stores the pointer `plain_round` returns and the folded
claim in the pair `k + 1`, the challenge at `alphas·g^k`. The returned run lies in `plain_round`'s
frame, among the iteration's subtree, so the pair's pointer is known with the tree: the iteration
names the pair as its demand, before the pairs of the iterations after it.

* `plainKid`: the call of `plain_round`, its run at `fp + cert plain_round (.n 31)`.
* `plainLoop_stepAt`: iteration `k` on the rest of the loop (`loop_stepDemO`).
* `plainLoop_at`: the helper placed at every round (`FoldLoopAt`), by induction on the rounds
  left.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (dsObserve)
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add ptr_limb ptr_mul_gen_limb cellsList_length)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **What the placement reads of the iteration's block**: flat statements without a dispatch or
a load in a branch, no `HeapBuf`, no frame run, the call of `plain_round`, and the loads of the
chain's two pairs and of the challenge's cell. -/
theorem plainLoopA_chk :
    plainLoopA.all LeanVM.Guest.Core.Stmt.flat = true ∧ plainLoopA.all noLoadIte = true ∧
      plainLoopA.all Tables.gwNoDisp = true ∧ plainLoopA.filterMap Main.Stmt.allocSz = [] ∧
      plainLoopA.filterMap Main.Stmt.addrS = [] ∧
      plainLoopA.filterMap Stmt.loadS =
        [(.n 7, 0), (.n 7, 1), (.n 7, 2), (.n 7, 3), (.n 16, 0)] ∧
      plainLoopA.filterMap Main.Stmt.callS =
        [(none, fn_idx% «plain_round», [.n 8, .n 10, .n 11], [.n 12, .n 13, .n 14, .n 15])] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An iteration's call of `plain_round`: on the sponge's run at `a` and the round's two words at
`cur`, returning its run at `fp + cert plain_round (.n 31)`, with no demand. -/
noncomputable def plainKid (cert : FnId → V → ℕ) (a cur : ℕ) (S : KeccakState) (claim : E)
    (r : E × E × E) : KidO :=
  ⟨fn_idx% «plain_round», true, fun _ ↦ [ptr a, ptr cur, claim],
    fun _ _ _ ↦ [(a, cellsList S), (cur, [r.1, r.2.1])],
    fun ps rets Lout Ldem ↦ Tables.PlainRoundOutAt cert
      ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze (ptr cur) claim r.1 r.2.1
      (ps.getLastD 0) rets Lout ∧ Ldem = []⟩

/-- An entry within an entry of a layout lies in the layout's region. -/
theorem regionL_within {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {b' len i : ℕ}
    (h1 : b ≤ b') (h2 : b' + len ≤ b + xs.length) (hi1 : b' ≤ i) (hi2 : i < b' + len) :
    RegionL L i :=
  ⟨(b, xs), hq, by dsimp only; omega, by dsimp only; omega⟩

/-- **Iteration `k` at zero bits on the rest of the loop**: on the round `r` and the rounds
`rest` after it, the rest complete when entered. -/
theorem plainLoop_stepAt (hfit : Lift.RunsFit fs cert) (κ : ℕ) {loop : FnId} {fn : Fn}
    (hf : coreProgram.find? loop = some fn) (hps : fn.params = osParams 6)
    (hbody : fn.body = plainLoopBody loop) (hl : coreProgram.loop loop = true) {n : ℕ}
    (hn : n < 2 ^ 32) (chE curE alE sqE : ℕ) (r : E × E × E) (rest : List (E × E × E))
    (k a : ℕ) (S : KeccakState) (claim : E) (out : List E × E × KeccakState)
    (hk : k + (rest.length + 1) = n) (hrun : foldRun 0 (r :: rest) S claim = some out)
    (htail : rest ≠ [] → ∀ (a' : ℕ) (S' : KeccakState) (claim' : E)
      (out' : List E × E × KeccakState), foldRun 0 rest S' claim' = some out' →
      CompleteAtLRDem fs cert κ loop
        (fun _ ↦ foldLoopLin 0 chE curE alE sqE (k + 1) a' rest S' claim' out'.1)
        [gen ^ (k + 1), gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
        (fun _ ↦ FoldLoopOut chE (k + 1) rest.length out') (fun _ _ ↦ True)
        (rest.length * fs loop + fs (tailKey loop))
        (· ≤ rest.length * (fs loop + fs fn_idx% «plain_round») + fs (tailKey loop))) :
    CompleteAtLRDem fs cert κ loop
      (fun _ ↦ foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim out.1)
      [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
      (fun _ ↦ FoldLoopOut chE k (rest.length + 1) out) (fun _ _ ↦ True)
      ((rest.length + 1) * fs loop + fs (tailKey loop))
      (· ≤ (rest.length + 1) * (fs loop + fs fn_idx% «plain_round») + fs (tailKey loop)) := by
  obtain ⟨c, S', t, hstep, ht, rfl⟩ := foldRun_cons_eq_some hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((foldStep_zero S r).symm.trans hstep))
  set sq := ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze with hsq
  set claim' := r.1 + sq.1 * (claim + (1 + sq.1) * r.2.1) with hclaim'
  set W := foldWords 0 rest with hW
  have hWl : W.length = 2 * rest.length := length_foldWords 0 rest
  obtain ⟨hF, hNL, hD, hA, hAd, hLd, hC⟩ := plainLoopA_chk
  set tk := decide (rest ≠ []) with htk
  set c31 := cert fn_idx% «plain_round» (.n 31) with hc31
  have hBeq : (fs loop + if tk then rest.length * fs loop + fs (tailKey loop)
      else fs (tailKey loop)) = (rest.length + 1) * fs loop + fs (tailKey loop) := by
    rcases rest with _ | ⟨r', rest'⟩
    · simp [htk]
    · simp only [htk, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, ↓reduceIte]
      rw [Nat.succ_mul (List.length (r' :: rest'))]
      omega
  have hL := loop_stepDemO (fs := fs) (cert := cert) hf hl κ
    (fun _ ↦ foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1))
    [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
    (pre := plainLoopA) (c0 := .n 19) (args' := [.n 21, .n 1, .n 2, .n 3, .n 4, .n 5]) (vs := [])
    (by rw [hbody]; rfl) hF hNL (fun _ _ ↦ []) (fun _ _ ↦ [])
    (fun _ _ q hq ↦ absurd hq List.not_mem_nil) (fun _ _ ↦ disj_nil)
    (fun _ ↦ [plainKid cert a (curE + 2 * k) S claim r]) [fs fn_idx% «plain_round»]
    (fs fn_idx% «plain_round») (fun _ _ ↦ True)
    ?_
    (fun _ ↦ by simp [kidsOBound, plainKid]) tk
    (fun _ _ _ _ ↦ [gen ^ (k + 1), gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE])
    (fun _ fps _ _ _ ↦
      foldLoopLin 0 chE curE alE sqE (k + 1) (fps.getD 0 0 + c31) rest sq.2.state claim' t.1)
    (fun _ ↦ FoldLoopOut chE (k + 1) rest.length t) (fun _ _ _ _ h ↦ h.1)
    (rest.length * fs loop + fs (tailKey loop))
    (· ≤ rest.length * (fs loop + fs fn_idx% «plain_round») + fs (tailKey loop))
    (fun h _ fps _ _ ↦ htail (by simpa [htk] using h) (fps.getD 0 0 + c31) _ _ _ ht)
    (· ≤ (rest.length + 1) * (fs loop + fs fn_idx% «plain_round») + fs (tailKey loop))
    (fun x h1 h2 y hy ↦ by
      show _ ≤ (rest.length + 1) * (fs loop + fs fn_idx% «plain_round») + fs (tailKey loop)
      rw [Nat.succ_mul]
      rcases rest with _ | ⟨r', rest'⟩
      · have := h2 (by simp [htk])
        simp only [List.length_nil, Nat.zero_mul]
        omega
      · have := h1 (by simp [htk])
        omega)
    (fun _ _ _ _ _ ↦ [])
    (fun _ fps _ _ rest' ↦ [(chE + 2 * (k + 1),
      ptr (fps.getD 0 0 + c31) :: claim' :: if tk then demWords rest'.2 else [])])
    (fun _ ↦ FoldLoopOut chE k (rest.length + 1) (sq.1 :: t.1, t.2)) (fun _ _ _ _ ↦ True) ?_
  · rw [hBeq] at hL
    exact hL.mono (fun _ _ _ ↦ trivial) fun _ h ↦ h
  · -- `plain_round`, its run at its exact position
    intro _
    refine And.intro (fun _ ps _ _ ↦ ?_) trivial
    exact (Tables.plain_round_completeAtDem hfit κ S r.1 r.2.1 claim a (curE + 2 * k)
      (fun _ ↦ rfl) (fun fp rets L h ↦ ⟨by
        rw [show (ps ++ [fp]).getLastD 0 = fp by simp [List.getLastD_eq_getLast?]]
        exact h, rfl⟩)).mono (fun _ _ _ ↦ trivial) le_rfl
  -- the honest valuation
  intro fp fps outs dems ⟨R1, R2⟩ hl1 hl2 hl3 ho _ hrest
  obtain ⟨pP, rfl⟩ : ∃ p, fps = [p] := by
    rcases fps with _ | ⟨p, _ | ⟨_, _⟩⟩ <;> simp at hl1
    exact ⟨p, rfl⟩
  obtain ⟨⟨rk, Lk⟩, rfl⟩ : ∃ o, outs = [o] := by
    rcases outs with _ | ⟨o, _ | ⟨_, _⟩⟩ <;> simp at hl2
    exact ⟨o, rfl⟩
  obtain ⟨dk, rfl⟩ : ∃ d, dems = [d] := by
    rcases dems with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> simp at hl3
    exact ⟨d, rfl⟩
  obtain ⟨⟨hrk, hLk⟩, hdk⟩ : Tables.PlainRoundOutAt cert sq (ptr (curE + 2 * k)) claim r.1 r.2.1
      pP rk Lk ∧ dk = [] := ho.1 rfl
  subst hrk hLk hdk
  set q0 := pP + c31 with hq0
  have hTO : takenOuts (atAllO [] [] [] [plainKid cert a (curE + 2 * k) S claim r] [pP]
      [([ptr q0, ptr (curE + 2 * k) * gen ^ 2, claim', sq.1], [(q0, cellsList sq.2.state)])]
      [[]]) [([ptr q0, ptr (curE + 2 * k) * gen ^ 2, claim', sq.1],
        [(q0, cellsList sq.2.state)])] = [(q0, cellsList sq.2.state)] := by
    simp [atAllO, takenOuts, KidO.at, plainKid]
  dsimp only [List.getD_cons_zero] at hrest ⊢
  rw [hTO]
  -- the words of the caller
  have mPairL : (chE + 2 * k, [ptr a, claim]) ∈
      foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1) := by
    simp [foldLoopLin]
  have mSL : (a, cellsList S) ∈
      foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1) := by
    simp [foldLoopLin]
  have mWL : (curE + 2 * k, r.1 :: r.2.1 :: W) ∈
      foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1) := by
    have : (curE + roundLen 0 * k, foldWords 0 (r :: rest)) ∈
        foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1) := by
      simp [foldLoopLin]
    exact this
  have mAL : (alE + k, sq.1 :: t.1) ∈
      foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1) := by
    simp [foldLoopLin]
  -- the next iteration's words: the pair it reads, its run, its words and challenges
  have hLT : ∀ q ∈ foldLoopLin 0 chE curE alE sqE (k + 1) q0 rest sq.2.state claim' t.1,
      q = (chE + 2 * (k + 1), [ptr q0, claim']) ∨ q = (q0, cellsList sq.2.state) ∨
        q = (curE + 2 * k + 2, W) ∨ q = (alE + k + 1, t.1) := by
    intro q hq
    have e : curE + roundLen 0 * (k + 1) = curE + 2 * k + 2 := by
      rw [show roundLen 0 = 2 from rfl]
      ring
    simpa [foldLoopLin, e, Nat.add_assoc] using hq
  refine ⟨?_, fun rd _ _ hLin hDem hto hR1 ↦ ?_⟩
  · -- what it returns and demands
    by_cases hr0 : rest = []
    · subst hr0
      obtain rfl : t = ([], claim', sq.2.state) := (Option.some.inj ht).symm
      refine ⟨rfl, [ptr q0, claim'], q0, [], ?_, rfl, ?_, rfl, rfl⟩
      · simp [htk, hq0]
      · simp [htk]
    · obtain ⟨_, -, ws', q', Lmid', hd', hwl', hLo', hq', hcl'⟩ := hrest (by simp [htk, hr0])
      subst hd' hLo'
      have hm : 0 < rest.length := List.length_pos_iff.mpr hr0
      refine ⟨rfl, ptr q0 :: claim' :: ws', q', (q0, cellsList sq.2.state) :: Lmid', ?_, ?_, ?_,
        ?_, ?_⟩
      · simp [htk, hr0, demWords, hq0]
      · rw [List.length_cons, List.length_cons, hwl']
        ring
      · simp [htk, hr0]
      · rw [show 2 * (rest.length + 1) - 2 = (2 * rest.length - 2) + 1 + 1 by omega,
          List.getD_cons_succ, List.getD_cons_succ]
        exact hq'
      · rw [show 2 * (rest.length + 1) - 1 = (2 * rest.length - 1) + 1 + 1 by omega,
          List.getD_cons_succ, List.getD_cons_succ]
        exact hcl'
  -- the memory
  have mPair : ReadsAt rd (ptr (chE + 2 * k)) [ptr a, claim] := hLin _ mPairL
  have mS : ReadsAt rd (ptr a) (cellsList S) := hLin _ mSL
  have mW : ReadsAt rd (ptr (curE + 2 * k)) (r.1 :: r.2.1 :: W) := hLin _ mWL
  have mA : ReadsAt rd (ptr (alE + k)) (sq.1 :: t.1) := hLin _ mAL
  have mD : ReadsAt rd (ptr (chE + 2 * (k + 1)))
      (ptr q0 :: claim' :: if tk then demWords R2 else []) := hDem _ (List.mem_singleton_self _)
  have mQ : ReadsAt rd (ptr q0) (cellsList sq.2.state) := hto _ (List.mem_singleton_self _)
  have mD2 := (readsAt_append (xs := [ptr q0, claim'])
    (ys := if tk then demWords R2 else [])).mp mD
  have mW2 := (readsAt_append (xs := [r.1, r.2.1]) (ys := W)).mp mW
  have mA2 := (readsAt_append (xs := [sq.1]) (ys := t.1)).mp mA
  -- the chain's four cells and the challenge's
  have c0 : LoadHolds rd (ptr chE) (2 * k + 0) (ptr a) := by
    have := mPair 0 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow] at this
  have c1 : LoadHolds rd (ptr chE) (2 * k + 1) claim := by
    have := mPair 1 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow] at this
  have c2 : LoadHolds rd (ptr chE) (2 * k + 2) (ptr q0) := by
    have := mD 0 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow, show 2 * (k + 1) + 0 = 2 * k + 2 by ring] at this
  have c3 : LoadHolds rd (ptr chE) (2 * k + 3) claim' := by
    have := mD 1 (by simp)
    rwa [ptr_add, loadHolds_mul_gen_pow, show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at this
  have la : LoadHolds rd (ptr alE * gen ^ k) 0 sq.1 := by
    have := mA 0 (by simp)
    rwa [ptr_add] at this
  have e7 : ptr chE * (gen ^ k * gen ^ k) = ptr chE * gen ^ (2 * k) := by ring
  have hkn : k + 1 < n ↔ rest ≠ [] := by
    rw [← List.length_pos_iff]
    omega
  have hRegT : tk = true → ∀ i,
      RegionL (foldLoopLin 0 chE curE alE sqE (k + 1) q0 rest sq.2.state claim' t.1 ++ R2) i →
      RegionL (foldLoopLin 0 chE curE alE sqE k a (r :: rest) S claim (sq.1 :: t.1)) i ∨
        RegionL [(chE + 2 * (k + 1), ptr q0 :: claim' :: if tk then demWords R2 else [])] i ∨
        RegionL ([] ++ [] : Main.Layout) i ∨ RegionL [(q0, cellsList sq.2.state)] i := by
    intro htk' i hi
    obtain ⟨_, -, ws', q', Lmid', hd', hwl', -, -, -⟩ := hrest htk'
    subst hd'
    obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · rcases hLT q hq with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
      · exact Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) le_rfl
          (by simp only [List.length_cons, List.length_nil]; omega) h1 h2))
      · exact Or.inr (Or.inr (Or.inr ⟨_, List.mem_singleton_self _, h1, h2⟩))
      · exact Or.inl (regionL_within mWL (by omega)
          (by simp only [List.length_cons]; omega) h1 h2)
      · exact Or.inl (regionL_within mAL (by omega)
          (by simp only [List.length_cons]; omega) h1 h2)
    · dsimp only at h1 h2
      refine Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) (by omega) ?_ h1 h2))
      simp only [htk', ↓reduceIte, demWords, List.headD_cons, List.length_cons]
      omega
  refine ⟨?_, fun htk' ↦ ?_, ⟨fun _ i hi ↦ Or.inl ?_, trivial⟩, ?_,
    Val.ofArgs [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE,
      gen ^ k * gen ^ k, ptr chE * (gen ^ k * gen ^ k), ptr a, gen ^ k * gen ^ k,
      ptr curE * (gen ^ k * gen ^ k), claim, ptr q0, ptr (curE + 2 * k) * gen ^ 2, claim', sq.1,
      ptr alE * gen ^ k, gen, gen ^ k * gen, gen ^ k * gen + gen ^ n, gen, gen ^ k * gen],
    by rw [hps]; rfl, Tables.gw_dispOk hD, ?_, hA,
    fun q hq ↦ by rw [hAd] at hq; exact absurd hq List.not_mem_nil,
    fun i hi ↦ by obtain ⟨_, hq, _⟩ := hi; exact absurd hq List.not_mem_nil, ?_, ?_, ?_, ?_,
    trivial⟩
  · -- `plain_round`'s words
    intro q hq
    have hq' : q ∈ [(a, cellsList S), (curE + 2 * k, [r.1, r.2.1])] ++ ([] : Main.Layout) ++ [] :=
      hq
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact mS
    · exact mW2.1
  · -- the next iteration's words and the rest's demand
    obtain ⟨_, -, ws', q', Lmid', hd', -⟩ := hrest htk'
    subst hd'
    intro q hq
    rw [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · rcases hLT q hq with rfl | rfl | rfl | rfl
      · exact mD2.1
      · exact mQ
      · have := mW2.2
        rwa [← ptr_add] at this
      · have := mA2.2
        rwa [← ptr_add] at this
    · have := mD2.2
      rw [← ptr_add] at this
      simpa [htk', demWords, Nat.add_assoc, Nat.mul_add] using this
  · -- `plain_round`'s words' regions
    have hi' : RegionL
        ([(a, cellsList S), (curE + 2 * k, [r.1, r.2.1])] ++ ([] : Main.Layout)) i := hi
    obtain ⟨q, hq, h1, h2⟩ := hi'
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl ⟨_, mSL, h1, h2⟩
    · dsimp only [List.length_cons, List.length_nil] at h1 h2
      exact Or.inl (regionL_within mWL le_rfl (by simp only [List.length_cons]; omega) h1 h2)
  · -- the next iteration's words' regions
    intro htk' i hi
    rcases hRegT htk' i hi with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))
  · -- the body holds
    rw [hbody, plainLoopBody, holdsList_append]
    simp only [plainLoopA, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_nil]
    refine ⟨rfl, rfl, (chain_load (k := 0)).mpr c0, rfl, rfl, (chain_load (k := 1)).mpr c1,
      trivial, (chain_load (k := 2)).mpr c2, (chain_load (k := 3)).mpr c3, rfl, la,
      word_gen.symm, rfl, rfl, word_gen.symm, rfl, ?_, fun _ ↦ trivial, trivial⟩
    exact isInK_add (isInK_mul (gen_pow_isInK _) (by simpa using gen_pow_isInK 1))
      (gen_pow_isInK _)
  · -- the call of `plain_round`
    unfold flatCalls
    rw [Tables.gw_callSF hD, hC]
    refine ⟨rfl, rfl, fun _ ↦ ⟨?_, rfl⟩, trivial⟩
    show [ptr a, ptr curE * (gen ^ k * gen ^ k), claim] = [ptr a, ptr (curE + 2 * k), claim]
    rw [ptr_add, two_mul, pow_add]
  · -- the guard of the next iteration
    show gen ^ k * gen + gen ^ n ≠ 0 ↔ tk = true
    rw [htk, decide_eq_true_iff, ← hkn]
    constructor
    · intro h
      by_contra hc
      rw [← pow_succ, show k + 1 = n by omega] at h
      exact h (e_add_self _)
    · exact fun h ↦ VerifySub.gen_succ_add_ne h (by omega)
  · show [gen ^ k * gen, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE] = _
    rw [pow_succ gen k]
  · -- the loads: the chain's two pairs and the challenge's cell
    intro q hq
    rw [hLd] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have hlimb : ∀ j, (ptr chE * (gen ^ k * gen ^ k)).limb 0 * addressOfIndex j =
        addressOfIndex (chE + 2 * k + j) := fun j ↦ by
      rw [e7]
      exact ptr_mul_gen_limb _ _ j
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hlimb 0, Or.inl (regionL_within mPairL le_rfl le_rfl (by omega)
        (show chE + 2 * k + 0 < chE + 2 * k + 2 by omega))⟩
    · exact ⟨_, hlimb 1, Or.inl (regionL_within mPairL le_rfl le_rfl (by omega)
        (show chE + 2 * k + 1 < chE + 2 * k + 2 by omega))⟩
    · exact ⟨_, hlimb 2, Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) le_rfl
        (Nat.add_le_add_left (show 2 ≤ _ by simp only [List.length_cons]; omega) _)
        (show chE + 2 * (k + 1) ≤ chE + 2 * k + 2 by omega)
        (show chE + 2 * k + 2 < chE + 2 * (k + 1) + 2 by omega)))⟩
    · exact ⟨_, hlimb 3, Or.inr (Or.inl (regionL_within (List.mem_singleton_self _) le_rfl
        (Nat.add_le_add_left (show 2 ≤ _ by simp only [List.length_cons]; omega) _)
        (show chE + 2 * (k + 1) ≤ chE + 2 * k + 3 by omega)
        (show chE + 2 * k + 3 < chE + 2 * (k + 1) + 2 by omega)))⟩
    · exact ⟨_, ptr_mul_gen_limb alE k 0, Or.inl (regionL_within mAL le_rfl
        (Nat.add_le_add_left (show 1 ≤ _ by simp only [List.length_cons]; omega) _)
        (show alE + k ≤ alE + k + 0 by omega) (show alE + k + 0 < alE + k + 1 by omega))⟩

/-- **The loop helper at zero bits is placed**, at every round, by induction on the rounds
left. -/
theorem plainLoop_at (hfit : Lift.RunsFit fs cert) (κ : ℕ) {e : ℕ × FnId × FnId}
    (he : FoldRoundsIs e) (hb0 : e.1 = 0) (hl : coreProgram.loop e.2.2 = true) :
    FoldLoopAt fs cert κ e (fun _ _ ↦ True) := by
  obtain ⟨bits, name, loop⟩ := e
  obtain rfl : bits = 0 := hb0
  obtain ⟨-, fn, hf, hps, hbody⟩ := he
  intro n hn chE curE alE sqE rounds
  induction rounds with
  | nil => exact fun _ _ _ _ _ h ↦ absurd rfl h
  | cons r rest ih =>
    intro k a S claim out _ hk hrun
    exact plainLoop_stepAt hfit κ hf hps hbody hl hn chE curE alE sqE r rest k a S claim out hk
      hrun fun hne a' S' claim' out' h ↦ ih (k + 1) a' S' claim' out' hne (by
        rw [List.length_cons] at hk
        omega) h

end
end LeanVM.Guest.B1.Pcs
