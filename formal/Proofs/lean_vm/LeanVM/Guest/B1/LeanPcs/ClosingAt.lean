/-
  LeanVM.Guest.B1.LeanPcs.ClosingAt

  `lean_pcs_closing` complete, placed: its rounds' `plain_round` calls, each on the run the call before
  returned, then `fold_final_msg`, by a tree that pops nothing and is exact at every node.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PowerAt
public import LeanVM.Guest.B1.LeanPcs.PlainRoundAt
public import LeanVM.Guest.B1.Common.DemandsO
public import LeanVM.Guest.B1.Fs.LeafPlaced

/-!
# `lean_pcs_closing`, placed

`lean_pcs_closing__L{yr}` is flat: `yr` calls of `plain_round`, each followed by the load of its
challenge's cell, then `fold_final_msg` on the final polynomial and the challenges, and two copies.
A round reads the sponge's run through the pointer the call before returned, and that run lies in
the frame of the call before. So a call's words depend on the frame pointers before it (`KidO`,
`completeAt_flatDemO`).

* `mem_closingPre`, `closingPre_calls`: the statements of the body before its return, and its
  frames.
* `clKids`: the rounds as callees, the first on the caller's run, each later one on the run at
  `fp + cert plain_round (.n 31)` of the frame before (`clNext`), then the evaluation
  (`clMsgKid`).
* `clKids_run`: what the callees' results are at any frame pointers, the words they read and the
  frames that match them.
* `clσ`: the honest valuation, read off the callees' results.
* `closing_completeAt_of`: a function whose body is the template is complete, from the
  evaluation's completeness.
* **`lean_pcs_closing_completeAt`**: every specialization is complete on its caller's words, the first
  sponge's run, the rounds' words, the challenges and the polynomial. It returns the last claim and
  the polynomial at the challenges.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve)
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add ptr_limb)
open LeanVM.Guest.B1.Whir (FnIs osParams)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The body, statically -/

/-- A statement before the return is a round's call, a round's load, the evaluation's call or a
copy. -/
theorem mem_closingPre {yr : ℕ} {s : Stmt} (h : s ∈ closingPre yr) :
    (∃ j < yr, s = .call fn_idx% «plain_round»
          [.n (closingIn j), .n (closingIn j + 1), .n (closingIn j + 2)]
          [.n (4 * j + 5), .n (4 * j + 6), .n (4 * j + 7), .n (4 * j + 8)] ∨
        s = .atom (.load (.n (4 * j + 8)) (.n 3) j)) ∨
      s = .call (closingMsgFn yr) [.n 4, .n 3] [.n (4 * yr + 5)] ∨
      ∃ d x, s = .atom (.copy d x) := by
  rw [closingPre, List.mem_append, List.mem_flatten] at h
  rcases h with ⟨l, hl, hs⟩ | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [closingRound, List.mem_cons, List.mem_singleton] at hs
    exact Or.inl ⟨j, List.mem_range.mp hj, hs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, _, rfl⟩)

theorem closingPre_flat (yr : ℕ) : (closingPre yr).all Stmt.flat = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases mem_closingPre hs with ⟨j, -, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩ <;> rfl

theorem closingPre_noLoadIte (yr : ℕ) : (closingPre yr).all noLoadIte = true :=
  List.all_eq_true.mpr fun s hs ↦ by
    rcases mem_closingPre hs with ⟨j, -, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩ <;> rfl

/-- `lean_pcs_closing` allocates no buffer. -/
theorem closingPre_alloc (yr : ℕ) : (closingPre yr).filterMap Main.Stmt.allocSz = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    rcases mem_closingPre hs with ⟨j, -, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩ <;> rfl

/-- `lean_pcs_closing` keeps no frame run. -/
theorem closingPre_addr (yr : ℕ) : (closingPre yr).filterMap Main.Stmt.addrS = [] :=
  List.filterMap_eq_nil_iff.mpr fun s hs ↦ by
    rcases mem_closingPre hs with ⟨j, -, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩ <;> rfl

/-- `lean_pcs_closing`'s loads read the challenges' cells, `tail·g^j`. -/
theorem mem_closingPre_loads {yr : ℕ} {q : V × ℕ}
    (h : q ∈ (closingPre yr).filterMap Stmt.loadS) : ∃ j < yr, q = (.n 3, j) := by
  obtain ⟨s, hs, hq⟩ := List.mem_filterMap.mp h
  rcases mem_closingPre hs with ⟨j, hj, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)
  · exact ⟨j, hj, (Option.some.inj hq).symm⟩
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)
  · exact absurd (hq : (none : Option (V × ℕ)) = some q).symm (Option.some_ne_none q)

/-- Round `j`'s frame. -/
def clCall (j : ℕ) : Call :=
  ⟨fn_idx% «plain_round», [.n (closingIn j), .n (closingIn j + 1), .n (closingIn j + 2)],
    [.n (4 * j + 5), .n (4 * j + 6), .n (4 * j + 7), .n (4 * j + 8)], true⟩

/-- The evaluation's frame. -/
def clMsgCall (yr : ℕ) : Call := ⟨closingMsgFn yr, [.n 4, .n 3], [.n (4 * yr + 5)], true⟩

theorem closingRounds_calls (σ : Val) : ∀ n : ℕ,
    ((((List.range n).map closingRound).flatten).filterMap (Stmt.callSF σ)).map (Main.mkCall σ) =
      (List.range n).map clCall
  | 0 => rfl
  | n + 1 => by
    simp only [List.range_succ, List.map_append, List.flatten_append, List.filterMap_append]
    exact congrArg₂ (· ++ ·) (closingRounds_calls σ n) rfl

/-- **The frames `lean_pcs_closing` sets up**: one a round, then the evaluation's. -/
theorem closingPre_calls (yr : ℕ) (σ : Val) :
    flatCalls (closingPre yr) σ = (List.range yr).map clCall ++ [clMsgCall yr] := by
  rw [flatCalls, closingPre, List.filterMap_append, List.map_append, closingRounds_calls]
  rfl

/-- **No specialization is a loop.** -/
theorem closing_notLoop : ∀ e ∈ closingTable, coreProgram.loop e.2 = false := by
  have h : (closingTable.all fun e ↦ !coreProgram.loop e.2) = true := by decide +kernel
  exact fun e he ↦ by simpa using List.all_eq_true.mp h e he

/-! ## The callees -/

/-- A closing round's squeeze from the state `S`, on the round's words `r`. -/
def clSq (S : KeccakState) (r : E × E × E) : E × Fs :=
  ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze

/-- The claim after a closing round. -/
def clClaim (S : KeccakState) (r : E × E × E) (claim : E) : E :=
  r.1 + (clSq S r).1 * (claim + (1 + (clSq S r).1) * r.2.1)

/-- A run of a round and the rounds after it at zero bits, taken apart. -/
theorem foldRun_zero_cons {r : E × E × E} {rest : List (E × E × E)} {S : KeccakState} {claim : E}
    {out : List E × E × KeccakState} (h : foldRun 0 (r :: rest) S claim = some out) :
    ∃ t, foldRun 0 rest (clSq S r).2.state (clClaim S r claim) = some t ∧
      out = ((clSq S r).1 :: t.1, t.2) := by
  obtain ⟨c, S', t, hs, ht, rfl⟩ := foldRun_cons_eq_some h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((foldStep_zero S r).symm.trans hs))
  exact ⟨t, ht, rfl⟩

/-- Where the run a `plain_round` call returns lies, from the frame pointers up to its own. -/
def clNext (cert : FnId → V → ℕ) (ps : List ℕ) : ℕ :=
  ps.getLastD 0 + cert fn_idx% «plain_round» (.n 31)

theorem clNext_concat (cert : FnId → V → ℕ) (ps : List ℕ) (p : ℕ) :
    clNext cert (ps ++ [p]) = p + cert fn_idx% «plain_round» (.n 31) := by
  rw [clNext, List.getLastD_concat]

/-- **A closing round as a callee**: `plain_round` on the sponge's run at `sp ps`, a function of the
frame pointers before it, on the round's words at `curE` and on the claim. -/
noncomputable def clKid (cert : FnId → V → ℕ) (sp : List ℕ → ℕ) (S : KeccakState)
    (r : E × E × E) (claim : E) (curE : ℕ) : KidO where
  f := fn_idx% «plain_round»
  taken := true
  args := fun ps ↦ [ptr (sp ps), ptr curE, claim]
  Lin := fun ps _ _ ↦ [(sp ps.dropLast, cellsList S), (curE, [r.1, r.2.1])]
  Out := fun ps rets Lout Ldem ↦
    PlainRoundOutAt cert (clSq S r) (ptr curE) claim r.1 r.2.1 (ps.getLastD 0) rets Lout ∧
      Ldem = []

/-- **The evaluation as a callee**: the function `fm` on the polynomial's words `fold` at `msgE`
and the challenges `tail` at `tlE`. -/
noncomputable def clMsgKid (fm : FnId) (fold tail : List E) (msgE tlE : ℕ) : KidO where
  f := fm
  taken := true
  args := fun _ ↦ [ptr msgE, ptr tlE]
  Lin := fun _ _ _ ↦ [(msgE, fold), (tlE, tail)]
  Out := fun _ rets Lout Ldem ↦ Returns [multilinearEval fold tail] rets Lout ∧ Ldem = []

/-- **`lean_pcs_closing`'s callees**: the rounds, the first on the run at `sp`, each later one on the run
the call before returned, then the callee `M`. -/
noncomputable def clKids (cert : FnId → V → ℕ) (M : KidO) :
    (List ℕ → ℕ) → List (E × E × E) → KeccakState → E → ℕ → List KidO
  | _, [], _, _, _ => [M]
  | sp, r :: rest, S, claim, curE =>
    clKid cert sp S r claim curE ::
      clKids cert M (clNext cert) rest (clSq S r).2.state (clClaim S r claim) (curE + 2)

/-- The callees placed at `fps`, with the results `outs` and the demands `dems`. -/
noncomputable abbrev clAt (cert : FnId → V → ℕ) (M : KidO) (sp : List ℕ → ℕ)
    (rounds : List (E × E × E)) (S : KeccakState) (claim : E) (curE : ℕ) (pre : List ℕ)
    (po : List (List E × Main.Layout)) (pd : List Main.Layout) (fps : List ℕ)
    (outs : List (List E × Main.Layout)) (dems : List Main.Layout) : List Kid :=
  atAllO pre po pd (clKids cert M sp rounds S claim curE) fps outs dems

theorem length_clKids (cert : FnId → V → ℕ) (M : KidO) : ∀ (rounds : List (E × E × E))
    (sp : List ℕ → ℕ) (S : KeccakState) (claim : E) (curE : ℕ),
    (clKids cert M sp rounds S claim curE).length = rounds.length + 1
  | [], _, _, _, _ => rfl
  | _ :: rest, _, _, _, _ => by
    simp only [clKids, List.length_cons, length_clKids cert M rest]

/-- The callees' words: one frame of `plain_round` a round, then the last callee's `Bm`. -/
theorem kidsOBound_clKids {M : KidO} (hM : M.taken = true) (Bm : ℕ) :
    ∀ (rounds : List (E × E × E)) (sp : List ℕ → ℕ) (S : KeccakState) (claim : E) (curE : ℕ),
    kidsOBound fs (clKids cert M sp rounds S claim curE)
        (List.replicate rounds.length (fs fn_idx% «plain_round») ++ [Bm]) =
      rounds.length * fs fn_idx% «plain_round» + Bm
  | [], _, _, _, _ => by
    show (if M.taken then Bm else _) + 0 = 0 * fs fn_idx% «plain_round» + Bm
    rw [hM, Nat.zero_mul, Nat.zero_add]
    rfl
  | r :: rest, sp, S, claim, curE => by
    rw [clKids, List.length_cons, List.replicate_succ, List.cons_append, kidsOBound,
      List.tail_cons, kidsOBound_clKids hM Bm rest, Nat.add_one_mul]
    show fs fn_idx% «plain_round» + (rest.length * fs fn_idx% «plain_round» + Bm) = _
    omega

/-- **Every callee is complete, placed**, a round's run at `fp + cert plain_round (.n 31)`, by a
tree exact at every node, where the last callee is so within `Bm` words. -/
theorem clKids_dem (hfit : Lift.RunsFit fs cert) (κ : ℕ) {M : KidO} {Bm : ℕ}
    (hM : M.taken = true → ∀ ps os ds, CompleteAtDem fs cert κ M.f
      (fun p ↦ M.Lin (ps ++ [p]) os ds) (M.args ps) (fun p ↦ M.Out (ps ++ [p])) exT Bm) :
    ∀ (rounds : List (E × E × E)) (sp : List ℕ → ℕ) (S : KeccakState) (claim : E) (curE : ℕ),
      KidsDemO fs cert κ exT (clKids cert M sp rounds S claim curE)
        (List.replicate rounds.length (fs fn_idx% «plain_round») ++ [Bm])
  | [], _, _, _, _ => ⟨hM, trivial⟩
  | r :: rest, sp, S, claim, curE =>
    ⟨fun _ ps _ _ ↦ plain_round_completeAtDem hfit κ S r.1 r.2.1 claim (sp ps) curE
        (fun p ↦ by simp only [clKid, List.dropLast_concat])
        (fun fp rets L h ↦ ⟨by rw [List.getLastD_concat]; exact h, rfl⟩),
      clKids_dem hfit κ hM rest _ _ _ _⟩

/-- **The callees, at any frame pointers.** A round's results are four words, the third the claim
after it and the last its challenge. The evaluation returns the polynomial at the challenges. A
memory holding the first sponge's run, the rounds' words, the polynomial, the challenges and the
returned runs holds what the callees read, in those regions. The frames `g i` and `gm` match the
callees once the first's arguments are the sponge, the cursor and the claim, each later round's
the three words the call before returned first, and `gm`'s the polynomial and the challenges. -/
theorem clKids_run {fm : FnId} {fold tail : List E} {msgE tlE : ℕ} :
    ∀ (rounds : List (E × E × E)) (sp : List ℕ → ℕ) (S : KeccakState)
    (claim : E) (curE : ℕ) (pre : List ℕ) (po : List (List E × Main.Layout)) (pd : List Main.Layout)
    (fps : List ℕ) (outs : List (List E × Main.Layout)) (dems : List Main.Layout)
    (out : List E × E × KeccakState),
    fps.length = rounds.length + 1 → outs.length = rounds.length + 1 →
    dems.length = rounds.length + 1 → foldRun 0 rounds S claim = some out →
    OutsOk (clAt cert (clMsgKid fm fold tail msgE tlE) sp rounds S claim curE pre po pd fps outs
      dems) outs →
    (∀ i < rounds.length, ∃ a b c d, (outs.getD i ([], [])).1 = [a, b, c, d]) ∧
      (∀ i (hi : i < out.1.length), (outs.getD i ([], [])).1.getD 3 0 = out.1[i]) ∧
      (rounds ≠ [] → (outs.getD (rounds.length - 1) ([], [])).1.getD 2 0 = out.2.1) ∧
      (outs.getD rounds.length ([], [])).1 = [multilinearEval fold tail] ∧
      (∀ rd : Reader, ReadsAt rd (ptr (sp pre)) (cellsList S) →
        ReadsAt rd (ptr curE) (foldWords 0 rounds) → ReadsAt rd (ptr msgE) fold →
        ReadsAt rd (ptr tlE) tail →
        MemL rd (takenOuts (clAt cert (clMsgKid fm fold tail msgE tlE) sp rounds S claim curE pre
          po pd fps outs dems) outs) →
        MemL rd (Kid.lins (clAt cert (clMsgKid fm fold tail msgE tlE) sp rounds S claim curE pre po
          pd fps outs dems))) ∧
      (∀ R Dacc : ℕ → Prop, (∀ i, sp pre ≤ i → i < sp pre + 13 → R i ∨ Dacc i) →
        (∀ i, curE ≤ i → i < curE + 2 * rounds.length → R i ∨ Dacc i) →
        (∀ i, RegionL [(msgE, fold), (tlE, tail)] i → R i) →
        RegionsOk R Dacc (clAt cert (clMsgKid fm fold tail msgE tlE) sp rounds S claim curE pre po
          pd fps outs dems) outs) ∧
      ∀ (σ : Val) (g : ℕ → Call) (gm : Call),
        (∀ i < rounds.length, (g i).f = fn_idx% «plain_round» ∧ (g i).taken = true ∧
          (g i).rets.map σ = (outs.getD i ([], [])).1) →
        (rounds ≠ [] → (g 0).args.map σ = [ptr (sp pre), ptr curE, claim]) →
        (∀ i, i + 1 < rounds.length →
          (g (i + 1)).args.map σ = (outs.getD i ([], [])).1.take 3) →
        gm.f = fm → gm.taken = true → gm.args.map σ = [ptr msgE, ptr tlE] →
        gm.rets.map σ = (outs.getD rounds.length ([], [])).1 →
        CallsMatch σ ((List.range rounds.length).map g ++ [gm])
          (clAt cert (clMsgKid fm fold tail msgE tlE) sp rounds S claim curE pre po pd fps outs
            dems) outs
  | [], sp, S, claim, curE, pre, po, pd, fps, outs, dems, out, h1, h2, h3, hrun, hok => by
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp h2
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp h3
    obtain rfl := Option.some.inj hrun
    obtain ⟨hk, -⟩ := hok
    obtain ⟨⟨hr, -⟩, rfl⟩ := hk rfl
    refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      fun h ↦ absurd rfl h, hr, fun rd _ _ hM hT _ q hq ↦ ?_, fun R Dacc _ _ hMT ↦ ?_,
      fun σ g gm _ _ _ hgf hgt hga hgr ↦ ⟨hgf, hgt, fun _ ↦ ⟨hga, hgr⟩, trivial⟩⟩
    · have hq' : q ∈ ([(msgE, fold), (tlE, tail)] ++ [] ++ [] : Main.Layout) := hq
      rw [List.append_nil, List.append_nil, List.mem_cons, List.mem_singleton] at hq'
      rcases hq' with rfl | rfl
      · exact hM
      · exact hT
    · refine ⟨fun _ i hi ↦ Or.inl (hMT i ?_), trivial⟩
      have hi' : RegionL ([(msgE, fold), (tlE, tail)] ++ [] : Main.Layout) i := hi
      rwa [List.append_nil] at hi'
  | r :: rest, sp, S, claim, curE, pre, po, pd, p :: fps, o1 :: outs, d :: dems, out, h1, h2, h3,
      hrun, hok => by
    obtain ⟨t, ht, rfl⟩ := foldRun_zero_cons hrun
    obtain ⟨hk, hok⟩ := hok
    obtain ⟨⟨hr1, hL1⟩, rfl⟩ := hk rfl
    simp only [List.getLastD_concat] at hr1 hL1
    obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := clKids_run rest (clNext cert) (clSq S r).2.state
      (clClaim S r claim) (curE + 2) (pre ++ [p]) (po ++ [o1]) (pd ++ [[]]) fps outs dems t
      (by simpa using h1) (by simpa using h2) (by simpa using h3) ht hok
    rw [clNext_concat] at i5 i6 i7
    have hto : takenOuts (clAt cert (clMsgKid fm fold tail msgE tlE) sp (r :: rest) S claim curE
          pre po pd (p :: fps) (o1 :: outs) ([] :: dems)) (o1 :: outs) =
        o1.2 ++ takenOuts (clAt cert (clMsgKid fm fold tail msgE tlE) (clNext cert) rest
          (clSq S r).2.state (clClaim S r claim) (curE + 2) (pre ++ [p]) (po ++ [o1]) (pd ++ [[]])
          fps outs dems) outs := rfl
    have hrun1 : (p + cert fn_idx% «plain_round» (.n 31), cellsList (clSq S r).2.state) ∈ o1.2 := by
      rw [hL1]
      exact List.mem_singleton_self _
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun _ ↦ ?_, i4, fun rd hS hW hM hT hTO ↦ ?_,
      fun R Dacc hS hC hMT ↦ ?_, fun σ g gm hg hg0 hgs hgf hgt hga hgr ↦ ?_⟩
    · match i, hi with
      | 0, _ => exact ⟨_, _, _, _, hr1⟩
      | i + 1, hi => exact i1 i (Nat.lt_of_succ_lt_succ hi)
    · match i, hi with
      | 0, _ => exact congrArg (fun l : List E ↦ l.getD 3 0) hr1
      | i + 1, hi => exact i2 i (Nat.lt_of_succ_lt_succ hi)
    · by_cases hrest : rest = []
      · subst hrest
        obtain rfl := Option.some.inj ht
        exact congrArg (fun l : List E ↦ l.getD 2 0) hr1
      · obtain ⟨n, hn⟩ : ∃ n, rest.length = n + 1 :=
          Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.mp hrest)
        have e := i3 hrest
        rw [hn, Nat.add_sub_cancel] at e
        rw [List.length_cons, hn, Nat.add_sub_cancel, List.getD_cons_succ]
        exact e
    · rw [foldWords_cons] at hW
      obtain ⟨hW1, hW2⟩ := readsAt_append.mp hW
      rw [hto] at hTO
      show MemL rd (([(sp (pre ++ [p]).dropLast, cellsList S), (curE, [r.1, r.2.1])] ++ []) ++
        Kid.lins (clAt cert (clMsgKid fm fold tail msgE tlE) (clNext cert) rest (clSq S r).2.state
          (clClaim S r claim) (curE + 2) (pre ++ [p]) (po ++ [o1]) (pd ++ [[]]) fps outs dems))
      refine Main.memL_append.mpr ⟨fun q hq ↦ ?_, i5 rd ?_ ?_ hM hT ?_⟩
      · rw [List.append_nil, List.dropLast_concat, List.mem_cons, List.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hS
        · exact hW1
      · exact hTO _ (List.mem_append_left _ hrun1)
      · rw [ptr_add curE 2]
        exact hW2
      · exact fun q hq ↦ hTO q (List.mem_append_right _ hq)
    · refine ⟨fun _ i hi ↦ ?_, i6 R _ (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_) hMT⟩
      · obtain ⟨q, hq, h1, h2⟩ := hi
        have hq' : q ∈ ([(sp (pre ++ [p]).dropLast, cellsList S), (curE, [r.1, r.2.1])] ++ [] :
            Main.Layout) := hq
        rw [List.append_nil, List.dropLast_concat, List.mem_cons, List.mem_singleton] at hq'
        rcases hq' with rfl | rfl
        · exact hS i h1 h2
        · have h2' : i < curE + 2 := h2
          exact hC i h1 (by rw [List.length_cons]; omega)
      · exact Or.inr (Or.inr ⟨rfl, _, hrun1, h1, h2⟩)
      · exact (hC i (by omega) (by rw [List.length_cons]; omega)).imp_right Or.inl
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
      obtain ⟨gf, gt, gr⟩ := hg 0 (Nat.zero_lt_succ _)
      refine ⟨gf, gt, fun _ ↦ ⟨hg0 (List.cons_ne_nil _ _), gr⟩,
        i7 σ (g ∘ Nat.succ) gm (fun i hi ↦ hg (i + 1) (Nat.succ_lt_succ hi)) (fun hne ↦ ?_)
          (fun i hi ↦ hgs (i + 1) (Nat.succ_lt_succ hi)) hgf hgt hga hgr⟩
      rw [ptr_add curE 2]
      exact (hgs 0 (Nat.succ_lt_succ (List.length_pos_iff.mpr hne))).trans
        (congrArg (List.take 3) hr1)
  | _ :: _, _, _, _, _, _, _, _, [], _, _, _, h1, _, _, _, _ => by simp at h1
  | _ :: _, _, _, _, _, _, _, _, _ :: _, [], _, _, _, h2, _, _, _ => by simp at h2
  | _ :: _, _, _, _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, h3, _, _ => by simp at h3

/-! ## The honest valuation -/

/-- **`lean_pcs_closing`'s honest valuation**, from its callees' results `outs`: its arguments, each
round's four results, the evaluation's value, the copy of the last claim, and the copy of the
value. -/
def clσ (args : List E) (yr : ℕ) (outs : List (List E × Main.Layout)) : Val := fun v ↦
  if v.idx < 5 then args.getD v.idx 0
  else if v.idx < 4 * yr + 5 then
    (outs.getD ((v.idx - 5) / 4) ([], [])).1.getD ((v.idx - 5) % 4) 0
  else if v.idx = 4 * yr + 6 then (outs.getD (yr - 1) ([], [])).1.getD 2 0
  else (outs.getD yr ([], [])).1.getD 0 0

/-- Result `m` of round `i`. -/
theorem clσ_round (args : List E) {yr i m : ℕ} {outs : List (List E × Main.Layout)} (hi : i < yr)
    (hm : m < 4) {l : List E} (h : (outs.getD i ([], [])).1 = l) :
    clσ args yr outs (.n (4 * i + 5 + m)) = l.getD m 0 := by
  have e1 : (4 * i + 5 + m - 5) / 4 = i := by omega
  have e2 : (4 * i + 5 + m - 5) % 4 = m := by omega
  show (if 4 * i + 5 + m < 5 then _ else if 4 * i + 5 + m < 4 * yr + 5 then
    (outs.getD ((4 * i + 5 + m - 5) / 4) ([], [])).1.getD ((4 * i + 5 + m - 5) % 4) 0
    else _) = _
  rw [ite_eq_right (by omega), ite_eq_left (by omega), e1, e2, h]

/-- The copy of the last claim: the last round's third result. -/
theorem clσ_claim (args : List E) (yr : ℕ) (outs : List (List E × Main.Layout)) :
    clσ args yr outs (.n (4 * yr + 6)) = (outs.getD (yr - 1) ([], [])).1.getD 2 0 := by
  show (if 4 * yr + 6 < 5 then _ else if 4 * yr + 6 < 4 * yr + 5 then _ else
    if 4 * yr + 6 = 4 * yr + 6 then (outs.getD (yr - 1) ([], [])).1.getD 2 0 else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/-- The evaluation's value, at its call's return (`m = 0`) and at its copy (`m = 2`). -/
theorem clσ_msg (args : List E) {yr : ℕ} {outs : List (List E × Main.Layout)} {m : ℕ}
    (hm : m = 0 ∨ m = 2) {v : E} (h : (outs.getD yr ([], [])).1 = [v]) :
    clσ args yr outs (.n (4 * yr + 5 + m)) = v := by
  show (if 4 * yr + 5 + m < 5 then _ else if 4 * yr + 5 + m < 4 * yr + 5 then _ else
    if 4 * yr + 5 + m = 4 * yr + 6 then _ else (outs.getD yr ([], [])).1.getD 0 0) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h]
  rfl

/-- Round `i`'s returned values are its results. -/
theorem clσ_rets (args : List E) {yr i : ℕ} {outs : List (List E × Main.Layout)} (hi : i < yr)
    {a b c d : E} (h : (outs.getD i ([], [])).1 = [a, b, c, d]) :
    (clCall i).rets.map (clσ args yr outs) = [a, b, c, d] := by
  have h0 : clσ args yr outs (.n (4 * i + 5)) = a := clσ_round args hi (show 0 < 4 by omega) h
  have h1 : clσ args yr outs (.n (4 * i + 6)) = b := clσ_round args hi (show 1 < 4 by omega) h
  have h2 : clσ args yr outs (.n (4 * i + 7)) = c := clσ_round args hi (show 2 < 4 by omega) h
  have h3 : clσ args yr outs (.n (4 * i + 8)) = d := clσ_round args hi (show 3 < 4 by omega) h
  show [clσ args yr outs (.n (4 * i + 5)), clσ args yr outs (.n (4 * i + 6)),
    clσ args yr outs (.n (4 * i + 7)), clσ args yr outs (.n (4 * i + 8))] = [a, b, c, d]
  rw [h0, h1, h2, h3]

/-- Round `i + 1`'s arguments are the three words round `i` returned first. -/
theorem clσ_args (args : List E) {yr i : ℕ} {outs : List (List E × Main.Layout)} (hi : i < yr)
    {a b c d : E} (h : (outs.getD i ([], [])).1 = [a, b, c, d]) :
    (clCall (i + 1)).args.map (clσ args yr outs) = [a, b, c] := by
  have h0 : clσ args yr outs (.n (4 * i + 5)) = a := clσ_round args hi (show 0 < 4 by omega) h
  have h1 : clσ args yr outs (.n (4 * i + 5 + 1)) = b :=
    clσ_round args hi (show 1 < 4 by omega) h
  have h2 : clσ args yr outs (.n (4 * i + 5 + 2)) = c :=
    clσ_round args hi (show 2 < 4 by omega) h
  show [clσ args yr outs (.n (closingIn (i + 1))), clσ args yr outs (.n (closingIn (i + 1) + 1)),
    clσ args yr outs (.n (closingIn (i + 1) + 2))] = [a, b, c]
  rw [closingIn_succ, h0, h1, h2]

/-! ## Completeness -/

/-- **A function whose body is the template is complete, placed**: on a memory holding the first
sponge's run at `g^fsE`, the rounds' words at `g^curE`, their challenges at `g^tlE` and the
polynomial's words at `g^msgE`, where the evaluation is complete within `Bm` words, it returns the
final claim and the polynomial at the challenges, within its frame, a frame of `plain_round` a
round and `Bm`. -/
theorem closing_completeAt_of (hfit : Lift.RunsFit fs cert) {name : FnId} {yr : ℕ}
    (hf : FnIs name (osParams 5) (closingBody yr)) (hl : coreProgram.loop name = false) (κ : ℕ)
    {rounds : List (E × E × E)} {S : KeccakState} {claim : E} {out : List E × E × KeccakState}
    {fold : List E} {fsE curE tlE msgE : ℕ} {Lin : Main.Layout} {Bm : ℕ}
    (hlen : rounds.length = yr) (hne : rounds ≠ [])
    (hrun : foldRun 0 rounds S claim = some out) (hS : (fsE, cellsList S) ∈ Lin)
    (hC : (curE, foldWords 0 rounds) ∈ Lin) (hT : (tlE, out.1) ∈ Lin) (hM : (msgE, fold) ∈ Lin)
    (hmsg : CompleteAtDem fs cert κ (closingMsgFn yr) (fun _ ↦ [(msgE, fold), (tlE, out.1)])
      [ptr msgE, ptr tlE]
      (fun _ rets Lout Ldem ↦ Returns [multilinearEval fold out.1] rets Lout ∧ Ldem = []) exT
      Bm) :
    CompleteAtDem fs cert κ name (fun _ ↦ Lin) [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE]
      (fun _ rets _ Ldem ↦ rets = [out.2.1, multilinearEval fold out.1] ∧ Ldem = [])
      (fun _ _ ↦ True) (fs name + (yr * fs fn_idx% «plain_round» + Bm)) := by
  subst hlen
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  refine (completeAt_flatDemO (fs := fs) (cert := cert) hfind hl κ (fun _ ↦ Lin)
    [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] (pre := closingPre rounds.length)
    (vs := [.n (4 * rounds.length + 6), .n (4 * rounds.length + 7)])
    hbody (closingPre_flat _) (closingPre_noLoadIte _) []
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ ↦ by simp [Within]) (fun _ _ ↦ disj_nil)
    (fun _ ↦ clKids cert (clMsgKid (closingMsgFn rounds.length) fold out.1 msgE tlE)
      (fun _ ↦ fsE) rounds S claim curE)
    (List.replicate rounds.length (fs fn_idx% «plain_round») ++ [Bm])
    (rounds.length * fs fn_idx% «plain_round» + Bm) exT
    (fun _ ↦ clKids_dem hfit κ (fun _ _ _ _ ↦ hmsg) rounds _ S claim curE)
    (fun _ ↦ le_of_eq (kidsOBound_clKids rfl Bm rounds _ S claim curE))
    (fun _ _ _ _ ↦ []) (fun _ _ _ _ ↦ .nil)
    (fun _ _ outs _ ↦ [(outs.getD (rounds.length - 1) ([], [])).1.getD 2 0,
      (outs.getD rounds.length ([], [])).1.getD 0 0])
    (fun _ _ _ _ ↦ [])
    (fun _ rets _ Ldem ↦ rets = [out.2.1, multilinearEval fold out.1] ∧ Ldem = [])
    (fun _ _ _ _ ↦ True) ?_).mono (fun _ _ _ ↦ trivial) (by simp)
  intro fp fps outs dems hl1 hl2 hl3 _ hok _
  rw [length_clKids] at hl1 hl2 hl3
  obtain ⟨h4, hch, hcl, hmv, hmem, hreg, hcalls⟩ := clKids_run (cert := cert) rounds
    (fun _ ↦ fsE) S claim curE [] [] [] fps outs dems out hl1 hl2 hl3 hrun hok
  have hpos : 0 < rounds.length := List.length_pos_iff.mpr hne
  have hfw : (foldWords 0 rounds).length = 2 * rounds.length := length_foldWords 0 rounds
  have hol : out.1.length = rounds.length := length_foldRun hrun
  refine ⟨⟨congrArg₂ (fun x y : E ↦ [x, y]) (hcl hne)
      (congrArg (fun l : List E ↦ l.getD 0 0) hmv), rfl⟩,
    fun rd _ _ _ hLin _ hTOm ↦ ⟨hmem rd (hLin _ hS) (hLin _ hC) (hLin _ hM) (hLin _ hT) hTOm,
      hreg _ _ (fun i h1 h2 ↦ ?_) (fun i h1 h2 ↦ ?_) (fun i hi ↦ ?_),
      clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs,
      (congrArg (List.map (clσ _ rounds.length outs)) hps).trans rfl, fun s hs ↦ ?_, ?_,
      by rw [closingPre_alloc]; exact rfl, by rw [closingPre_alloc]; exact rfl,
      fun q hq ↦ by rw [closingPre_addr] at hq; exact absurd hq List.not_mem_nil,
      fun i hi ↦ by obtain ⟨_, hq, _⟩ := hi; exact absurd hq List.not_mem_nil, ?_,
      fun q hq ↦ ?_, trivial⟩⟩
  · exact Or.inl (Or.inl ⟨_, hS, h1, h2⟩)
  · exact Or.inl (Or.inl ⟨_, hC, h1, h2.trans_eq (congrArg (curE + ·) hfw.symm)⟩)
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Or.inl ⟨_, hM, h1, h2⟩
    · exact Or.inl ⟨_, hT, h1, h2⟩
  · rcases mem_closingPre hs with ⟨j, -, rfl | rfl⟩ | rfl | ⟨d, x, rfl⟩ <;> trivial
  · -- the body holds: each round's challenge at its cell, then the last claim and the value
    obtain ⟨a, b, c, d, hx⟩ := h4 (rounds.length - 1) (by omega)
    have eC : clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs
        (.n (closingIn rounds.length + 2)) = c := by
      rw [closingIn_pos hpos,
        show 4 * rounds.length + 1 + 2 = 4 * (rounds.length - 1) + 5 + 2 by omega]
      exact clσ_round _ (by omega) (by omega) hx
    have e5 : clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs
        (.n (4 * rounds.length + 5)) = multilinearEval fold out.1 :=
      clσ_msg _ (m := 0) (Or.inl rfl) hmv
    have e6 : clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs
        (.n (4 * rounds.length + 6)) = c :=
      (clσ_claim _ _ _).trans (congrArg (fun l : List E ↦ l.getD 2 0) hx)
    have e7 : clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs
        (.n (4 * rounds.length + 7)) = multilinearEval fold out.1 :=
      clσ_msg _ (m := 2) (Or.inr rfl) hmv
    have hrets : [(outs.getD (rounds.length - 1) ([], [])).1.getD 2 0,
        (outs.getD rounds.length ([], [])).1.getD 0 0] = [c, multilinearEval fold out.1] :=
      congrArg₂ (fun x y : E ↦ [x, y]) (congrArg (fun l : List E ↦ l.getD 2 0) hx)
        (congrArg (fun l : List E ↦ l.getD 0 0) hmv)
    rw [hbody, closingBody, closingPre, List.append_assoc, holdsList_append,
      holdsList_range_flatten _ _ (fun i ↦ rfl)]
    refine ⟨fun i hi ↦ (holds_closingRound i True _).mpr ⟨⟨trivial, ?_⟩, trivial⟩, ?_⟩
    · have hi' : i < out.1.length := lt_of_lt_of_eq hi hol.symm
      have e8 : clσ [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE] rounds.length outs
          (.n (4 * i + 8)) = out.1[i] :=
        (clσ_round _ hi (show 3 < 4 by omega) rfl).trans (hch i hi')
      rw [e8]
      exact hLin _ hT i hi'
    · simp only [List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
        List.map_cons, List.map_nil, true_and]
      exact ⟨e6.trans eC.symm, e7.trans e5.symm,
        (congrArg₂ (fun x y : E ↦ [x, y]) e6 e7).trans hrets.symm⟩
  · rw [closingPre_calls]
    refine hcalls _ clCall (clMsgCall rounds.length) (fun i hi ↦ ⟨rfl, rfl, ?_⟩) (fun _ ↦ rfl)
      (fun i hi ↦ ?_) rfl rfl rfl ?_
    · obtain ⟨a, b, c, d, hx⟩ := h4 i hi
      exact (clσ_rets _ hi hx).trans hx.symm
    · obtain ⟨a, b, c, d, hx⟩ := h4 i (by omega)
      exact (clσ_args _ (by omega) hx).trans (congrArg (List.take 3) hx).symm
    · exact (congrArg (fun x : E ↦ [x]) (clσ_msg _ (m := 0) (Or.inl rfl) hmv)).trans hmv.symm
  · obtain ⟨j, hj, rfl⟩ := mem_closingPre_loads hq
    exact ⟨tlE + j, ptr_limb tlE j,
      Or.inl ⟨(tlE, out.1), hT, Nat.le_add_right _ _,
        Nat.add_lt_add_left (lt_of_lt_of_eq hj hol.symm) _⟩⟩

/-- **`lean_pcs_closing` is complete, placed**, at every specialization: on its caller's words `Lin`
holding the first sponge's run at `g^fsE`, the rounds' words at `g^curE`, their challenges at
`g^tlE` and the polynomial's words at `g^msgE`, where the evaluation is complete within `Bm` words,
it returns the final claim and the polynomial at the challenges, within its frame, a frame of
`plain_round` a round and `Bm`, by a tree that pops nothing and is exact at every node. -/
theorem lean_pcs_closing_completeAt (hfit : Lift.RunsFit fs cert) : ∀ e ∈ closingTable, ∀ (κ : ℕ)
    {rounds : List (E × E × E)} {S : KeccakState} {claim : E} {out : List E × E × KeccakState}
    {fold : List E} {fsE curE tlE msgE : ℕ} {Lin : Main.Layout} {Bm : ℕ},
    rounds.length = e.1 → foldRun 0 rounds S claim = some out →
    (fsE, cellsList S) ∈ Lin → (curE, foldWords 0 rounds) ∈ Lin → (tlE, out.1) ∈ Lin →
    (msgE, fold) ∈ Lin →
    CompleteAtDem fs cert κ (closingMsgFn e.1) (fun _ ↦ [(msgE, fold), (tlE, out.1)])
      [ptr msgE, ptr tlE]
      (fun _ rets Lout Ldem ↦ Returns [multilinearEval fold out.1] rets Lout ∧ Ldem = []) exT
      Bm →
    CompleteAtDTBR fs cert κ e.2 Lin [ptr fsE, ptr curE, claim, ptr tlE, ptr msgE]
      (Returns [out.2.1, multilinearEval fold out.1])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (fs e.2 + (e.1 * fs fn_idx% «plain_round» + Bm)) := by
  intro e he κ rounds S claim out fold fsE curE tlE msgE Lin Bm hlen hrun hS hC hT hM hmsg
  have hne : rounds ≠ [] :=
    List.length_pos_iff.mp (by rw [hlen]; exact (closingTable_msg e he).1)
  refine CompleteAtDTBR.static (closing_noWit e he) (closing_exactOk e he)
    (T := fun _ _ ↦ True) fun fp ↦ ?_
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ⟨rfl, rfl⟩, hw, hd, hr⟩ :=
    closing_completeAt_of hfit (closingTable_ok e he) (closing_notLoop e he) κ hlen hne hrun hS
      hC hT hM hmsg fp
  -- the rounds' runs join the function's own words
  refine ⟨n, Lout ++ Lown, _, [], hn, ⟨rfl, rfl⟩, hw, hd, fun rd hlow hm ↦ ?_⟩
  obtain ⟨t, ⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩ := hr rd hlow (memL_sub hm fun x hx ↦ by
    simp only [List.mem_append, List.not_mem_nil, or_false, false_or] at hx ⊢
    exact hx)
  rw [region_or_nil] at h6
  exact ⟨t, ⟨h1, h2, h3, h4, h5, h6, fun i hi ↦ by
    obtain ⟨q, hq, -⟩ := hi
    exact absurd hq List.not_mem_nil⟩, trivial⟩

end
end LeanVM.Guest.B1.LeanPcs
