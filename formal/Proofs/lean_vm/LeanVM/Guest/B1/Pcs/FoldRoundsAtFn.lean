/-
  LeanVM.Guest.B1.Pcs.FoldRoundsAtFn

  `pcs_fold_rounds` complete, placed, from its loop helper placed: the chain's `HeapBuf`, the
  guarded loop, the last pair read back.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.B1.Common.DemandsO
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Bits.Tables
public import LeanVM.Guest.B1.KeccakGkr.WinTab
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.B1.Gkr.GlsWords
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `pcs_fold_rounds`, placed, from its loop

`pcs_fold_rounds__L{bits}(fs0, cursor, claim, alphas, tabs, g^n)` allocates the chain, a `HeapBuf`
of `PAIR_SLOTS · (n + 1)` cells at the end of its frame, stores `fs0` and `claim` in its first
pair, runs its loop helper behind its guard and returns the last pair with the cursor past the
rounds. The loop helper writes the other pairs. Each holds a pointer to a run of a sponge state in
the frames of its iteration's subtree, so the helper names the pairs' words with its tree, as a
demand, and the function lays the chain out after it.

* `foldLoopLin`, `FoldLoopOut`, `FoldLoopAt`: what the iterations from round `k` on read, what
  they return and demand, and the helper placed (`CompleteAtLRDem`) at every round.
* `completeAtDem_keep`: a function complete with a demand returns less, the rest among its own
  words. `regionL_within`: an entry within an entry of a layout lies in its region.
* `foldRoundsFn_completeAt`: from the helper placed, the function is complete on its caller's
  words, returning a pointer to its own run of the last state, within `foldRoundsWords`, by the
  node of its valuation over the helper's tree.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add ptr_limb ptr_mul_gen_limb)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The words -/

/-- The words of the loop helper at `n` rounds: a loop frame a round, with `plain_round`'s at zero
bits, and the tail of the last call. -/
def foldLoopWords (fs : FnId → ℕ) (e : ℕ × FnId × FnId) (n : ℕ) : ℕ :=
  n * (fs e.2.2 + if e.1 = 0 then fs fn_idx% «plain_round» else 0) + fs (tailKey e.2.2)

/-- The exact words of the fold rounds at `n` rounds: the frame, the chain's `HeapBuf`, a loop frame
a round with `plain_round`'s at zero bits, the tail of the last call. -/
def foldRoundsWords (fs : FnId → ℕ) (e : ℕ × FnId × FnId) (n : ℕ) : ℕ :=
  fs e.2.1 + guest_const% PAIR_SLOTS * (n + 1) +
    n * (fs e.2.2 + if e.1 = 0 then fs fn_idx% «plain_round» else 0) + fs (tailKey e.2.2)

/-! ## The loop helper's interface -/

/-- **What the iterations from round `k` on read**: the chain's pair `k` at `chE + 2k`, a pointer
to the run at `a` of the sponge state `S` and the claim; that run; the rounds' words left at the
cursor; their challenges at `alphas`; the exponent table when the level grinds. -/
noncomputable def foldLoopLin (bits chE curE alE sqE k a : ℕ) (rounds : List (E × E × E))
    (S : KeccakState) (claim : E) (as : List E) : Main.Layout :=
  [(chE + 2 * k, [ptr a, claim]), (a, cellsList S),
    (curE + roundLen bits * k, foldWords bits rounds), (alE + k, as)] ++
    if bits = 0 then [] else [(sqE, expTabAllWords)]

/-- **What the iterations from round `k` on return and demand**, `m` rounds left, `out` their run:
no word returned; the demand the chain's pairs after pair `k`, the last a pointer to a run of the
last state and the last claim; that run the last entry of the returned layout. -/
def FoldLoopOut (chE k m : ℕ) (out : List E × E × KeccakState) :
    List E → Main.Layout → Main.Layout → Prop := fun rets Lout Ldem ↦
  rets = [] ∧ ∃ (ws : List E) (q : ℕ) (Lmid : Main.Layout), Ldem = [(chE + 2 * (k + 1), ws)] ∧
    ws.length = 2 * m ∧ Lout = Lmid ++ [(q, cellsList out.2.2)] ∧
    ws.getD (2 * m - 2) 0 = ptr q ∧ ws.getD (2 * m - 1) 0 = out.2.1

/-- **The loop helper placed**: at every round `k` of `n`, on rounds left that run (`foldRun`),
the iterations from `k` on are complete with their demand, by trees of `T`, within one loop frame a
round and the tail of the last call, their subtrees within `foldLoopWords`. -/
def FoldLoopAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (e : ℕ × FnId × FnId)
    (T : Reader → Tree → Prop) : Prop :=
  ∀ {n : ℕ}, n < 2 ^ 32 → ∀ (chE curE alE sqE : ℕ) (rounds : List (E × E × E)) (k a : ℕ)
    (S : KeccakState) (claim : E) (out : List E × E × KeccakState), rounds ≠ [] →
    k + rounds.length = n → foldRun e.1 rounds S claim = some out →
    CompleteAtLRDem fs cert κ e.2.2
      (fun _ ↦ foldLoopLin e.1 chE curE alE sqE k a rounds S claim out.1)
      [gen ^ k, gen ^ n, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE]
      (fun _ ↦ FoldLoopOut chE k rounds.length out) T
      (rounds.length * fs e.2.2 + fs (tailKey e.2.2)) (· ≤ foldLoopWords fs e rounds.length)

/-! ## Returning less -/

/-- **A function complete with a demand returns less**: a part `Lx` of its returned layout joins
its own words. -/
theorem completeAtDem_keep {κ : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out Out' : ℕ → List E → Main.Layout → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B)
    (hO : ∀ fp rets Lout Ldem, Out fp rets Lout Ldem →
      ∃ Lk Lx, Lout = Lx ++ Lk ∧ Out' fp rets Lk Ldem) :
    CompleteAtDem fs cert κ f Lin args Out' T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  obtain ⟨Lk, Lx, rfl, ho'⟩ := hO fp rets _ Ldem ho
  refine ⟨n, Lx ++ Lown, rets, Lk, Ldem, hn, ho', ?_, ?_, fun rd hl hm ↦ ?_⟩
  · exact Within.of_mem hw fun q hq ↦ by simp only [List.mem_append] at hq ⊢; tauto
  · refine hd.perm ?_
    classical
    exact List.perm_iff_count.mpr fun a ↦ by simp only [List.count_append]; omega
  · obtain ⟨t, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hT⟩ := hr rd hl
      (memL_sub hm fun q hq ↦ by simp only [List.mem_append] at hq ⊢; tauto)
    exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ h7 i (by
      rw [regionL_append_eq]
      exact Or.inr hi)⟩, hT⟩

/-- An entry within an entry of a layout lies in the layout's region. -/
theorem regionL_within {L : Main.Layout} {b : ℕ} {xs : List E} (hq : (b, xs) ∈ L) {b' len i : ℕ}
    (h1 : b ≤ b') (h2 : b' + len ≤ b + xs.length) (hi1 : b' ≤ i) (hi2 : i < b' + len) :
    RegionL L i :=
  ⟨(b, xs), hq, by dsimp only; omega, by dsimp only; omega⟩

/-! ## The function's body -/

/-- `pcs_fold_rounds`'s statements before its return. -/
def foldRoundsPre (bits : ℕ) (loop : FnId) : List Stmt :=
  [.atom (.const (.n 6) (word 2 0)), .atom (.mul (.n 7) (.n 5) (.n 6)),
    .atom (.mul (.n 8) (.n 7) (.n 7)), .atom (.hint (.allocDyn (.n 9) (.n 8))),
    .atom (.load (.n 0) (.n 9) 0), .atom (.load (.n 2) (.n 9) 1),
    .atom (.const (.n 10) (word 1 0)), .atom (.add (.n 11) (.n 10) (.n 5)),
    .atom (.const (.n 12) (word 1 0)),
    .callIf (.n 11) loop [.n 12, .n 5, .n 9, .n 1, .n 4, .n 3],
    .atom (.mul (.n 13) (.n 5) (.n 5)), .atom (.mul (.n 14) (.n 9) (.n 13))] ⧺
  (if bits = 0 then
    [.atom (.mul (.n 15) (.n 5) (.n 5)), .atom (.mul (.n 16) (.n 1) (.n 15)),
      .atom (.load (.n 17) (.n 14) 0), .atom (.copy (.n 18) (.n 16)),
      .atom (.load (.n 19) (.n 14) 1)]
  else
    [.atom (.mul (.n 15) (.n 5) (.n 5)), .atom (.mul (.n 16) (.n 15) (.n 5)),
      .atom (.mul (.n 17) (.n 1) (.n 16)), .atom (.load (.n 18) (.n 14) 0),
      .atom (.copy (.n 19) (.n 17)), .atom (.load (.n 20) (.n 14) 1)])

/-- The values `pcs_fold_rounds` returns. -/
def foldRoundsRet (bits : ℕ) : List V :=
  if bits = 0 then [.n 17, .n 18, .n 19] else [.n 18, .n 19, .n 20]

theorem foldRoundsBody_eq (bits : ℕ) (loop : FnId) :
    foldRoundsBody bits loop = foldRoundsPre bits loop ⧺ [.ret (foldRoundsRet bits)] := by
  unfold foldRoundsBody foldRoundsPre foldRoundsRet
  split <;> rfl

/-- **What the placement reads of the body**: flat statements without a dispatch or a load in a
branch, the chain's `HeapBuf` of the size at the value `8`, no frame run, the guarded call of the
loop, and the loads of the chain's first and last pairs. -/
theorem foldRoundsPre_chk (bits : ℕ) (loop : FnId) :
    (foldRoundsPre bits loop).all LeanVM.Guest.Core.Stmt.flat = true ∧
      (foldRoundsPre bits loop).all noLoadIte = true ∧
      (foldRoundsPre bits loop).all Tables.gwNoDisp = true ∧
      (foldRoundsPre bits loop).filterMap Main.Stmt.allocSz = [(.n 9, .inr (.n 8))] ∧
      (foldRoundsPre bits loop).filterMap Main.Stmt.addrS = [] ∧
      (foldRoundsPre bits loop).filterMap Stmt.loadS =
        [(.n 9, 0), (.n 9, 1), (.n 14, 0), (.n 14, 1)] ∧
      (foldRoundsPre bits loop).filterMap Main.Stmt.callS =
        [(some (.n 11), loop, [.n 12, .n 5, .n 9, .n 1, .n 4, .n 3], [])] := by
  unfold foldRoundsPre
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {rd : Reader} {C : CallRel}

/-- **The function's honest valuation**, on a chain holding its first pair and its last: the body
holds of it where the loop's relation holds behind the guard, the chain's size at the value `8`,
its pointer at `9`, the guard at `11`, the loop's arguments and the last pair's pointer at `14`. -/
theorem foldRoundsFn_val (bits : ℕ) (loop : FnId) {fs0 cur claim alphas tabs chain p cl : E}
    {n : ℕ} (l0 : LoadHolds rd chain 0 fs0) (l1 : LoadHolds rd chain 1 claim)
    (hp : LoadHolds rd chain (2 * n) p) (hc : LoadHolds rd chain (2 * n + 1) cl)
    (hC : (1 : E) + gen ^ n ≠ 0 → C loop (1 :: gen ^ n :: [chain, cur, tabs, alphas]) []) :
    ∃ σ : Val, (osParams 6).map σ = [fs0, cur, claim, alphas, tabs, gen ^ n] ∧
      Stmt.HoldsList C rd σ (foldRoundsBody bits loop) False
        (fun r ↦ r = [p, cur * gen ^ (roundLen bits * n), cl]) ∧
      σ (.n 8) = gen ^ (2 * (n + 1)) ∧ σ (.n 9) = chain ∧ σ (.n 11) = 1 + gen ^ n ∧
      [σ (.n 12), σ (.n 5), σ (.n 9), σ (.n 1), σ (.n 4), σ (.n 3)] =
        [1, gen ^ n, chain, cur, tabs, alphas] ∧ σ (.n 14) = chain * gen ^ (2 * n) := by
  have hK : IsInK ((1 : E) + gen ^ n) := by
    have := isInK_add (gen_pow_isInK 0) (gen_pow_isInK n)
    rwa [pow_zero] at this
  have h8 : gen ^ n * gen * (gen ^ n * gen) = gen ^ (2 * (n + 1)) := by ring
  have h14 : chain * (gen ^ n * gen ^ n) = chain * gen ^ (2 * n) := by ring
  unfold foldRoundsBody
  by_cases hb0 : bits = 0
  · have hcur : cur * (gen ^ n * gen ^ n) = cur * gen ^ (roundLen bits * n) := by
      rw [show roundLen bits = 2 from ite_eq_left hb0]
      ring
    rw [ite_eq_left hb0]
    refine ⟨Val.ofArgs [fs0, cur, claim, alphas, tabs, gen ^ n, gen, gen ^ n * gen,
      gen ^ n * gen * (gen ^ n * gen), chain, 1, 1 + gen ^ n, 1, gen ^ n * gen ^ n,
      chain * (gen ^ n * gen ^ n), gen ^ n * gen ^ n, cur * (gen ^ n * gen ^ n), p,
      cur * (gen ^ n * gen ^ n), cl], rfl, ?_, h8, rfl, rfl, rfl, h14⟩
    simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil, true_and]
    exact ⟨word_gen.symm, rfl, rfl, l0, l1, word_one.symm, rfl, word_one.symm, hK, hC, rfl, rfl,
      rfl, rfl, (chain_load (k := 0)).mpr hp, rfl, (chain_load (k := 1)).mpr hc,
      congrArg (fun x ↦ [p, x, cl]) hcur⟩
  · have hcur : cur * (gen ^ n * gen ^ n * gen ^ n) = cur * gen ^ (roundLen bits * n) := by
      rw [show roundLen bits = 3 from ite_eq_right hb0]
      ring
    rw [ite_eq_right hb0]
    refine ⟨Val.ofArgs [fs0, cur, claim, alphas, tabs, gen ^ n, gen, gen ^ n * gen,
      gen ^ n * gen * (gen ^ n * gen), chain, 1, 1 + gen ^ n, 1, gen ^ n * gen ^ n,
      chain * (gen ^ n * gen ^ n), gen ^ n * gen ^ n, gen ^ n * gen ^ n * gen ^ n,
      cur * (gen ^ n * gen ^ n * gen ^ n), p, cur * (gen ^ n * gen ^ n * gen ^ n), cl], rfl, ?_,
      h8, rfl, rfl, rfl, h14⟩
    simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil, true_and]
    exact ⟨word_gen.symm, rfl, rfl, l0, l1, word_one.symm, rfl, word_one.symm, hK, hC, rfl, rfl,
      rfl, rfl, rfl, (chain_load (k := 0)).mpr hp, rfl, (chain_load (k := 1)).mpr hc,
      congrArg (fun x ↦ [p, x, cl]) hcur⟩

/-! ## The function -/

/-- The words of a demand's first entry. -/
def demWords (L : Main.Layout) : List E := (L.headD (0, [])).2

/-- The function's call of its loop helper, the chain at `chE`: entered, from round `0`, on the
sponge's run at `fsE`. -/
noncomputable def foldKid (e : ℕ × FnId × FnId) (rounds : List (E × E × E)) (S : KeccakState)
    (claim : E) (out : List E × E × KeccakState) (fsE curE alE sqE chE : ℕ) : KidO :=
  ⟨e.2.2, true,
    fun _ ↦ [1, gen ^ rounds.length, ptr chE, ptr curE, ptr sqE * gen ^ winTabAt, ptr alE],
    fun _ _ _ ↦ foldLoopLin e.1 chE curE alE sqE 0 fsE rounds S claim out.1,
    fun _ ↦ FoldLoopOut chE 0 rounds.length out⟩

theorem one_add_gen_pow_ne {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 32) : (1 : E) + gen ^ n ≠ 0 := by
  intro h
  have := gen_pow_inj (a := 0) (b := n) (by norm_num) (by omega)
    (by rw [pow_zero]; exact e_add_eq_zero_iff.mp h)
  omega

/-- **`pcs_fold_rounds` is complete, placed, from its loop helper placed**: on rounds that run,
the caller's words holding the sponge's run, the rounds' words, their challenges and, when the
level grinds, the exponent table, it returns a pointer to its own run of the last state, the
cursor past the rounds and the last claim, within `foldRoundsWords`, by the node of its valuation
over the helper's tree. -/
theorem foldRoundsFn_completeAt (κ : ℕ) {e : ℕ × FnId × FnId} (he : FoldRoundsIs e)
    (hnl : coreProgram.loop e.2.1 = false) {T : Reader → Tree → Prop}
    (hloop : FoldLoopAt fs cert κ e T) {rounds : List (E × E × E)} {S : KeccakState} {claim : E}
    {out : List E × E × KeccakState} {fsE curE alE sqE : ℕ} {Lin : Main.Layout} (hne : rounds ≠ [])
    (hlen : rounds.length < 2 ^ 32) (hrun : foldRun e.1 rounds S claim = some out)
    (hS : (fsE, cellsList S) ∈ Lin) (hcur : (curE, foldWords e.1 rounds) ∈ Lin)
    (hal : (alE, out.1) ∈ Lin) (hsq : e.1 ≠ 0 → (sqE, expTabAllWords) ∈ Lin) :
    CompleteAtDTBR fs cert κ e.2.1 Lin
      [ptr fsE, ptr curE, claim, ptr alE, ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
      (RunOut out.2.2 [] [ptr (curE + roundLen e.1 * rounds.length), out.2.1])
      (fun rd t ↦ ∃ σ ks, t = .node e.2.1 σ [2 * (rounds.length + 1)] ks ∧
        KidsT (flatCalls (foldRoundsPre e.1 e.2.2) σ) [T rd] ks)
      (foldRoundsWords fs e rounds.length) := by
  obtain ⟨bits, name, loop⟩ := e
  obtain ⟨⟨fn, hfind, hps, hbody⟩, -⟩ := he
  dsimp only at hbody hnl hrun hcur hsq ⊢
  have hn0 : 0 < rounds.length := List.length_pos_iff.mpr hne
  obtain ⟨hF, hL, hD, hA, hAd, hLd, hC⟩ := foldRoundsPre_chk bits loop
  have hB := completeAt_flatDemO (fs := fs) (cert := cert) hfind hnl κ (fun _ ↦ Lin)
    [ptr fsE, ptr curE, claim, ptr alE, ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
    (pre := foldRoundsPre bits loop) (vs := foldRoundsRet bits)
    (by rw [hbody, foldRoundsBody_eq]) hF hL [2 * (rounds.length + 1)] (fun _ _ ↦ [])
    (fun _ _ ↦ []) (fun _ _ q hq ↦ by simp at hq) (fun _ _ ↦ disj_nil)
    (fun fp ↦ [foldKid (bits, name, loop) rounds S claim out fsE curE alE sqE (fp + fs name)])
    [foldLoopWords fs (bits, name, loop) rounds.length]
    (foldLoopWords fs (bits, name, loop) rounds.length) T
    ?_ ?_
    (fun _ _ _ dems ↦
      [(ptr fsE :: claim :: demWords (dems.headD [])).take (2 * (rounds.length + 1))])
    (fun _ _ _ _ ↦ .cons (List.length_take_le _ _) .nil)
    (fun _ _ _ dems ↦ [(demWords (dems.headD [])).getD (2 * rounds.length - 2) 0,
      ptr (curE + roundLen bits * rounds.length), out.2.1])
    (fun _ _ _ _ ↦ [])
    (fun _ rets Lout Ldem ↦ ∃ q Lmid,
      rets = [ptr q, ptr (curE + roundLen bits * rounds.length), out.2.1] ∧
        Lout = Lmid ++ [(q, cellsList out.2.2)] ∧ Ldem = [])
    (fun _ _ _ _ ↦ True) ?_
  · -- one run returned, the demand empty, the tree's node
    have hK := completeAtDem_keep hB (Out' := fun _ rets Lout Ldem ↦
      RunOut out.2.2 [] [ptr (curE + roundLen bits * rounds.length), out.2.1] rets Lout ∧
        Ldem = []) fun _ _ _ _ ⟨q, Lmid, hr, hLo, hLd⟩ ↦
      ⟨[(q, cellsList out.2.2)], Lmid, hLo, ⟨q, hr, rfl⟩, hLd⟩
    intro fp
    obtain ⟨m, Lown, rets, Lout, hm, ho, hw, hd, hr⟩ := CompleteAtDem.toFBT hK fp
    refine ⟨m, Lown, rets, Lout, hm.trans (le_of_eq ?_), ho, hw, hd, fun rd hl hmem ↦ ?_⟩
    · simp only [foldRoundsWords, foldLoopWords, List.sum_cons, List.sum_nil]
      omega
    · obtain ⟨t, ht, _, _, σ, ks, rfl, -, hk⟩ := hr rd hl hmem
      exact ⟨_, ht, σ, ks, rfl, hk⟩
  · -- the loop helper, entered at round `0`
    intro fp
    refine And.intro (fun _ _ _ _ ↦ ?_) trivial
    have h := completeAt_ofLRDem (hloop hlen (fp + fs name) curE alE sqE rounds 0 fsE S claim out
      hne (Nat.zero_add _) hrun) (fun x hx ↦ hx)
    rw [pow_zero] at h
    exact h
  · intro fp
    simp [kidsOBound, foldKid]
  -- the honest valuation
  intro fp fps outs dems hl1 hl2 hl3 _ ho _
  obtain ⟨pL, rfl⟩ : ∃ a, fps = [a] := by
    rcases fps with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl1
    exact ⟨a, rfl⟩
  obtain ⟨⟨r0, L0⟩, rfl⟩ : ∃ a, outs = [a] := by
    rcases outs with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl2
    exact ⟨a, rfl⟩
  obtain ⟨dL, rfl⟩ : ∃ a, dems = [a] := by
    rcases dems with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hl3
    exact ⟨a, rfl⟩
  obtain ⟨hr, ws, q, Lmid, hdL, hwl, hLo, hq, hcl⟩ :
      FoldLoopOut (fp + fs name) 0 rounds.length out r0 L0 dL := ho.1 rfl
  subst hr hdL hLo
  have htake : (ptr fsE :: claim :: ws).take (2 * (rounds.length + 1)) = ptr fsE :: claim :: ws :=
    List.take_of_length_le (by
      rw [List.length_cons, List.length_cons, hwl]
      omega)
  refine ⟨⟨q, Lmid, by rw [← hq]; rfl, by simp [atAllO, takenOuts, KidO.at, foldKid], rfl⟩,
    fun rd _ _ hBuf hLin _ _ ↦ ?_⟩
  -- the memory: the chain, then the caller's words
  have hch : ReadsAt rd (ptr (fp + fs name)) (ptr fsE :: claim :: ws) := by
    have := hBuf (fp + fs name, (ptr fsE :: claim :: ws).take (2 * (rounds.length + 1)))
      (by simp [bufL, bases, demWords])
    rwa [htake] at this
  have hws : ReadsAt rd (ptr (fp + fs name + 2 * (0 + 1))) ws := by
    have := (readsAt_append (xs := [ptr fsE, claim]) (ys := ws)).mp hch
    rw [ptr_add]
    exact this.2
  have l0 : LoadHolds rd (ptr (fp + fs name)) 0 (ptr fsE) := hch 0 (by simp)
  have l1 : LoadHolds rd (ptr (fp + fs name)) 1 claim := hch 1 (by simp)
  have hi2 : 2 * rounds.length - 2 < ws.length := by omega
  have hi1 : 2 * rounds.length - 1 < ws.length := by omega
  have lp : LoadHolds rd (ptr (fp + fs name)) (2 * rounds.length) (ptr q) := by
    have := hws _ hi2
    rw [← List.getD_eq_getElem ws 0 hi2, hq, ptr_add, loadHolds_mul_gen_pow] at this
    rwa [show 2 * (0 + 1) + (2 * rounds.length - 2) = 2 * rounds.length by omega] at this
  have lc : LoadHolds rd (ptr (fp + fs name)) (2 * rounds.length + 1) out.2.1 := by
    have := hws _ hi1
    rw [← List.getD_eq_getElem ws 0 hi1, hcl, ptr_add, loadHolds_mul_gen_pow] at this
    rwa [show 2 * (0 + 1) + (2 * rounds.length - 1) = 2 * rounds.length + 1 by omega] at this
  obtain ⟨σ, hpar, hH, s8, s9, s11, sargs, s14⟩ :=
    foldRoundsFn_val bits loop (cur := ptr curE) (alphas := ptr alE)
      (tabs := ptr sqE * gen ^ winTabAt) (C := fun _ _ _ ↦ True) l0 l1 lp lc fun _ ↦ trivial
  have hlin : ∀ q' ∈ foldLoopLin bits (fp + fs name) curE alE sqE 0 fsE rounds S claim out.1,
      q' ∈ Lin ∨ q' = (fp + fs name + 2 * 0, [ptr fsE, claim]) := by
    intro q' hq'
    simp only [foldLoopLin, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with (rfl | rfl | rfl | rfl) | hq'
    · exact Or.inr rfl
    · exact Or.inl hS
    · rw [Nat.mul_zero, Nat.add_zero]
      exact Or.inl hcur
    · exact Or.inl hal
    · by_cases hb0 : bits = 0
      · rw [ite_eq_left hb0] at hq'
        exact absurd hq' List.not_mem_nil
      · rw [ite_eq_right hb0, List.mem_singleton] at hq'
        exact Or.inl (hq' ▸ hsq hb0)
  have hpair : ReadsAt rd (ptr (fp + fs name + 2 * 0)) [ptr fsE, claim] := by
    rw [Nat.mul_zero, Nat.add_zero]
    exact ((readsAt_append (xs := [ptr fsE, claim]) (ys := ws)).mp hch).1
  have hbufR : ∀ i, fp + fs name ≤ i → i < fp + fs name + 2 * (rounds.length + 1) →
      RegionL (bufL (fp + fs name) [2 * (rounds.length + 1)]
        [(ptr fsE :: claim :: demWords ([[(fp + fs name + 2 * (0 + 1), ws)]].headD [])).take
          (2 * (rounds.length + 1))]) i := fun i h1 h2 ↦
    ⟨(fp + fs name, (ptr fsE :: claim :: ws).take (2 * (rounds.length + 1))),
      by simp [bufL, bases, demWords], h1, by
      show i < fp + fs name + ((ptr fsE :: claim :: ws).take (2 * (rounds.length + 1))).length
      rw [htake, List.length_cons, List.length_cons, hwl]
      omega⟩
  refine ⟨?_, ⟨fun _ i hi ↦ Or.inl ?_, trivial⟩, σ, by rw [hps]; exact hpar,
    Tables.gw_dispOk hD, ?_, ?_, ?_,
    fun q' hq' ↦ by rw [hAd] at hq'; exact absurd hq' List.not_mem_nil,
    fun i hi ↦ by obtain ⟨_, hq', _⟩ := hi; exact absurd hq' List.not_mem_nil, ?_, ?_, trivial⟩
  · -- the loop's words and its demand in memory
    intro q' hq'
    have hq'' : q' ∈ foldLoopLin bits (fp + fs name) curE alE sqE 0 fsE rounds S claim out.1 ++
        [(fp + fs name + 2 * (0 + 1), ws)] ++ [] := hq'
    rw [List.append_nil, List.mem_append, List.mem_singleton] at hq''
    rcases hq'' with h | rfl
    · rcases hlin q' h with h | rfl
      · exact hLin q' h
      · exact hpair
    · exact hws
  · -- their regions
    have hi' : RegionL (foldLoopLin bits (fp + fs name) curE alE sqE 0 fsE rounds S claim out.1 ++
        [(fp + fs name + 2 * (0 + 1), ws)]) i := hi
    obtain ⟨q', hq', h1, h2⟩ := hi'
    rw [List.mem_append, List.mem_singleton] at hq'
    rcases hq' with h | rfl
    · rcases hlin q' h with h | rfl
      · exact Or.inl ⟨q', h, h1, h2⟩
      · dsimp only [List.length_cons, List.length_nil] at h1 h2
        exact Or.inr (Or.inr (Or.inr (hbufR i (by omega) (by omega))))
    · dsimp only at h1 h2
      exact Or.inr (Or.inr (Or.inr (hbufR i (by omega) (by omega))))
  · -- the body holds, returning the last pair
    rw [hbody]
    refine holdsList_mono (fun _ _ _ h ↦ h) _ id (fun r hr ↦ ?_) hH
    rw [hr, ptr_add]
    exact congrArg (fun x ↦ [x, _, out.2.1]) hq.symm
  · -- the chain's size
    rw [hA]
    show [logG (σ (.n 8))] = _
    rw [s8, logG_gen_pow (by omega)]
  · rw [hA]
    show [σ (.n 9)] = _
    rw [s9]
    rfl
  · -- the call
    unfold flatCalls
    rw [Tables.gw_callSF hD, hC]
    refine ⟨rfl, ?_, fun _ ↦ ⟨sargs, rfl⟩, trivial⟩
    show decide (σ (.n 11) ≠ 0) = true
    rw [s11]
    exact decide_eq_true (one_add_gen_pow_ne hn0 hlen)
  · -- the loads: the chain's first and last pairs
    intro q' hq'
    rw [hLd] at hq'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl | rfl
    · exact ⟨fp + fs name + 0, by
        show (σ (.n 9)).limb 0 * addressOfIndex 0 = _
        rw [s9]
        exact ptr_limb _ 0, Or.inr (Or.inr (Or.inr (Or.inl (hbufR _ (by omega) (by omega)))))⟩
    · exact ⟨fp + fs name + 1, by
        show (σ (.n 9)).limb 0 * addressOfIndex 1 = _
        rw [s9]
        exact ptr_limb _ 1, Or.inr (Or.inr (Or.inr (Or.inl (hbufR _ (by omega) (by omega)))))⟩
    · exact ⟨fp + fs name + 2 * rounds.length + 0, by
        show (σ (.n 14)).limb 0 * addressOfIndex 0 = _
        rw [s14]
        exact ptr_mul_gen_limb _ _ 0,
        Or.inr (Or.inr (Or.inr (Or.inl (hbufR _ (by omega) (by omega)))))⟩
    · exact ⟨fp + fs name + 2 * rounds.length + 1, by
        show (σ (.n 14)).limb 0 * addressOfIndex 1 = _
        rw [s14]
        exact ptr_mul_gen_limb _ _ 1,
        Or.inr (Or.inr (Or.inr (Or.inl (hbufR _ (by omega) (by omega)))))⟩

end
end LeanVM.Guest.B1.Pcs
