/-
  LeanVM.Guest.B1.Pcs.OpenSigma

  `pcs_open`'s body at its honest valuation on an accepted opening: what its composition asks of
  the callees' words, the callees' frames and the loads.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenHeld
public import LeanVM.Guest.B1.Pcs.OpenVal
public import LeanVM.Guest.B1.Pcs.OpenAt
import LeanVM.Core.Memory.Straight

/-!
# `pcs_open` at its honest valuation

`completeAt_flatDemO` composes `pcs_open` from its ten callees. Its hypothesis on the body is
`OpenDat.sigma`: at every frame pointer, on the callees' frame pointers, results and demands,
the memory holds the callees' words, each callee reads within the caller's region and the earlier
callees' returned layouts, and the body holds at the honest valuation `openVal (D.inp …)`, whose
calls are the callees' and whose loads lie in the function's words.

* `OpenDat.own`, `OpenDat.inp`, `OpenDat.Rec`: the buffers' words (`chain` laid out from the
  demands), the valuation's free words, and what the claim's record gives.
* `OpenDat.kids_forms`: the callees' results and demands, explicitly, from their `Out`s.
* `callsMatch_of_map`: the frames match the callees, from their words.
* **`OpenDat.sigma`**: `completeAt_flatDemO`'s hypothesis on the body, for `pcs_open`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add eqPrefixW)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## Lists of ten -/

theorem cons_len {α : Type} {l : List α} {k : ℕ} (h : l.length = k + 1) :
    ∃ a l', l = a :: l' ∧ l'.length = k := by
  cases l with
  | nil => exact absurd h (Nat.succ_ne_zero k).symm
  | cons a l' => exact ⟨a, l', rfl, Nat.succ.inj h⟩

theorem list_ten {α : Type} {l : List α} (h : l.length = 10) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] := by
  obtain ⟨a0, l0, rfl, h0⟩ := cons_len (k := 9) h
  obtain ⟨a1, l1, rfl, h1⟩ := cons_len (k := 8) h0
  obtain ⟨a2, l2, rfl, h2⟩ := cons_len (k := 7) h1
  obtain ⟨a3, l3, rfl, h3⟩ := cons_len (k := 6) h2
  obtain ⟨a4, l4, rfl, h4⟩ := cons_len (k := 5) h3
  obtain ⟨a5, l5, rfl, h5⟩ := cons_len (k := 4) h4
  obtain ⟨a6, l6, rfl, h6⟩ := cons_len (k := 3) h5
  obtain ⟨a7, l7, rfl, h7⟩ := cons_len (k := 2) h6
  obtain ⟨a8, l8, rfl, h8⟩ := cons_len (k := 1) h7
  obtain ⟨a9, l9, rfl, h9⟩ := cons_len (k := 0) h8
  obtain rfl := List.eq_nil_of_length_eq_zero h9
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩

/-- **The frames match the callees**, from each frame's function, argument words, result words and
whether it is entered. -/
theorem callsMatch_of_map {σ : Val} : ∀ {cs : List Call} {ks : List Kid}
    {outs : List (List E × Layout)},
    cs.map (fun c ↦ (c.f, c.args.map σ, c.rets.map σ, c.taken)) =
      (ks.zip outs).map (fun ko ↦ (ko.1.f, ko.1.args, ko.2.1, ko.1.taken)) →
    ks.length = outs.length → CallsMatch σ cs ks outs
  | [], [], [], _, _ => trivial
  | c :: cs, k :: ks, o :: os, h, hl => by
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hf, ha, hr, ht⟩, hrest⟩ := h
    exact ⟨hf, ht, fun _ ↦ ⟨ha, hr⟩, callsMatch_of_map hrest (Nat.succ.inj hl)⟩
  | [], _ :: _, _ :: _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, hl => by simp at hl
  | [], [], _ :: _, _, hl => by simp at hl
  | [], _ :: _, [], _, hl => by simp at hl

/-- The words a hint writes over a run the memory holds are the run's. -/
theorem words_of_readsAt {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) :
    (List.range xs.length).map
      (fun k ↦ (rd (p.limb 0 * addressOfIndex (0 + k))).getD 0) = xs := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [(h k h2).2]
  rfl

namespace OpenDat

variable {D : OpenDat} {A : OpenAdr} {n : ℕ}

/-! ## The buffers' words and the valuation -/

/-- **The words of `pcs_open`'s seven buffers**, the callees' demands being `dems`: `chain` holds
level `0`'s start, then the demands' words. -/
def own (D : OpenDat) (A : OpenAdr) (dems : List Layout) : List (List E) :=
  [D.shape, D.stream, D.pt, D.pt1,
    (D.chainOf A dems.flatten).take (pcsLv * (pcsMaxLevels + 1)), D.acc, D.eqc]

/-- **The free words of `pcs_open`'s honest valuation**: the call's words, the buffers' pointers,
the range checks' witnesses, the callees' results, and the words loaded from the claim's record
`crec` and the buffers. -/
def inp (D : OpenDat) (A : OpenAdr) (n : ℕ) (crec : List E) (y13 t14 t15 y77 t78 t79 : E) :
    OpenIn where
  nsel := gen ^ (n - pcsMinVars)
  crec := ptr A.crecE
  point := ptr A.pointE
  oodp := ptr A.oodpE
  tabs := ptr A.sqE * gen ^ winTabAt
  shape := ptr A.b
  stream := ptr A.streamE
  pt := ptr A.ptE
  pt1 := ptr A.pt1E
  chain := ptr A.chainE
  acc := ptr A.accE
  eqc := ptr A.eqcE
  y13 := y13
  t14 := t14
  t15 := t15
  r16 := 0
  w17 := crec.getD 7 0
  w18 := crec.getD 8 0
  w19 := crec.getD 9 0
  fs := ptr A.fsE
  w55 := crec.getD 6 0
  w56 := crec.getD 5 0
  w59 := crec.getD 0 0
  w61 := crec.getD 1 0
  w65 := crec.getD 2 0
  w68 := crec.getD 3 0
  w70 := crec.getD 4 0
  w73 := gen ^ (levelCount n - 2)
  y77 := y77
  t78 := t78
  t79 := t79
  w105 := gen ^ (residualVars n - 1)
  r106 := D.F.claimF
  r107 := multilinearEval D.F.fold D.F.tail
  r108 := 0
  w117 := gen ^ (n - pcsFold0)
  w124 := D.r0
  w134 := D.r2
  w137 := D.acc.getD (2 * D.levels.length) 0
  w138 := D.eqc.getD (pcsMaxVars + 1 + pcsFold0) 0
  w140 := D.eqc.getD (3 * (pcsMaxVars + 1) + pcsFold0) 0
  w143 := D.acc.getD (2 * D.levels.length + 1) 0

/-- **What the claim's record gives**: its seed's three cells are `KECCAK` cells whose sponge
squeezes the batching challenge and leaves level `0`'s sponge, and level `0`'s claim and root are
the record's. -/
structure Rec (D : OpenDat) (crec : List E) : Prop where
  len : 10 ≤ crec.length
  t17 : (crec.getD 7 0).limb 2 = 0
  t18 : (crec.getD 8 0).limb 2 = 0
  t19 : (crec.getD 9 0).limb 2 = 0
  sponge : (⟨permOf [crec.getD 7 0, crec.getD 8 0, crec.getD 9 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    []⟩ : Fs).squeeze = (D.eps, ⟨D.H0.S, []⟩)
  claim : D.H0.claim = crec.getD 6 0 + D.eps * crec.getD 5 0
  rootLo : (rootScalars D.H0.root).1 =
    crec.getD 0 0 + word 0 1 * crec.getD 1 0 + word 0 0 1 * crec.getD 2 0
  rootHi : (rootScalars D.H0.root).2 = crec.getD 3 0 + word 0 1 * crec.getD 4 0

/-! ## The callees' results and demands -/

/-- **The callees' frame pointers, results and demands, explicitly**: from their `Out`s, the
levels' returned layouts and demands are those of level `0` and of the first loop's levels, and no
other callee returns a layout or asks anything. -/
theorem kids_forms {fps : List ℕ} {outs : List (List E × Layout)} {dems : List Layout}
    (hl1 : fps.length = (D.kidsO A n cert).length) (hl2 : outs.length = (D.kidsO A n cert).length)
    (hl3 : dems.length = (D.kidsO A n cert).length)
    (ho : OutsOk (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs)
    (hs : SkipNil (D.kidsO A n cert) outs dems) :
    ∃ (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : ℕ) (wins0 : List E) (fps' : List ℕ)
      (winss : List (List E)),
      fps = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9] ∧ fps'.length = D.Hs.length ∧
      winss.length = D.Hs.length ∧
      (∀ k < D.levels.length,
        ((wins0 :: winss).getD k []).length = levelSqueezes n k * (192 / levelDepth n k)) ∧
      outs = [([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0),
        ([], levelsOutL cert n 1 D.Hs fps' winss),
        ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], []), ([], []), ([], []),
        ([], []), ([], []), ([], [])] ∧
      dems = [[], levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
        levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
        []] := by
  have e10 : (D.kidsO A n cert).length = 10 := rfl
  rw [e10] at hl1 hl2 hl3
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, rfl⟩ := list_ten hl1
  obtain ⟨⟨r0, L0⟩, ⟨r1, L1⟩, ⟨r2, L2⟩, ⟨r3, L3⟩, ⟨r4, L4⟩, ⟨r5, L5⟩, ⟨r6, L6⟩, ⟨r7, L7⟩,
    ⟨r8, L8⟩, ⟨r9, L9⟩, rfl⟩ := list_ten hl2
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rfl⟩ := list_ten hl3
  rw [kidsO] at ho hs
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := ho
  obtain ⟨-, -, s2, -⟩ := hs
  have a0 : (r0 = [0] ∧ L0 = []) ∧ d0 = [] := q0 rfl
  have a1 : LevelOut cert D.H0 n 0 p1 r1 L1 ∧
      d1 = levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1 := q1 rfl
  have a3 : (r3 = [D.F.claimF, multilinearEval D.F.fold D.F.tail] ∧ L3 = []) ∧ d3 = [] := q3 rfl
  have a4 : (r4 = [0] ∧ L4 = []) ∧ d4 = [] := q4 rfl
  have a5 : (r5 = [] ∧ L5 = []) ∧ d5 = [] := q5 rfl
  have a6 : (r6 = [] ∧ L6 = []) ∧ d6 = [] := q6 rfl
  have a7 : (r7 = [] ∧ L7 = []) ∧ d7 = [] := q7 rfl
  have a8 : (r8 = [] ∧ L8 = []) ∧ d8 = [] := q8 rfl
  have a9 : (r9 = [] ∧ L9 = []) ∧ d9 = [] := q9 rfl
  have a2 : r2 = [] ∧ ∃ (fps' : List ℕ) (winss : List (List E)), fps'.length = D.Hs.length ∧
      winss.length = D.Hs.length ∧
      (∀ j < D.Hs.length,
        (winss.getD j []).length = levelSqueezes n (1 + j) * (192 / levelDepth n (1 + j))) ∧
      L2 = levelsOutL cert n 1 D.Hs fps' winss ∧
      d2 = levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps' := by
    by_cases ht : (!D.Hs.isEmpty) = true
    · exact q2 ht
    · have hnil : D.Hs = [] := by
        cases h : D.Hs with
        | nil => rfl
        | cons a l =>
          rw [h] at ht
          exact absurd rfl ht
      obtain ⟨ho2, hd2⟩ := s2 (Bool.eq_false_iff.mpr ht)
      have e1 : r2 = [] := congrArg Prod.fst ho2
      have e2 : L2 = [] := congrArg Prod.snd ho2
      rw [hnil]
      exact ⟨e1, [], [], rfl, rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _), e2, hd2⟩
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a0
  obtain ⟨⟨rfl, wins0, hw0, rfl⟩, rfl⟩ := a1
  obtain ⟨rfl, fps', winss, hf, hw, hwl, rfl, rfl⟩ := a2
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a3
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a5
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a7
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a8
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := a9
  refine ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, wins0, fps', winss, rfl, hf, hw, ?_, rfl, rfl⟩
  intro k hk
  cases k with
  | zero => exact hw0
  | succ j =>
    have := hwl j (by simpa using hk)
    rwa [Nat.add_comm 1 j] at this

/-! ## The body at the honest valuation -/

/-- A layout's entry, by its place. -/
local macro "lmem" : tactic =>
  `(tactic| repeat (first | with_reducible exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-- **What `pcs_open`'s tree keeps of its valuation**: its dispatches are in range at the size's
selector, the hinted stream is the honest one, and the first loop is entered unless the opening
has two levels. -/
def Keep (D : OpenDat) (n : ℕ) (rd : Reader) (σ : Val) : Prop :=
  (∀ s ∈ openPre, DispOk σ s) ∧ logG (σ (.n 0)) = n - pcsMinVars ∧
    Dest.words rd σ (.heap (.n 6) 0 pcsStreamCap) = D.stream ∧
    (σ (.n 83) = 0 → D.ops.length = 2)

/-- **`pcs_open`'s body at its honest valuation** (`completeAt_flatDemO`'s `hσ`): at a frame
pointer `fp`, on the callees' frame pointers, results and demands, a memory that holds the
function's frame run, buffers, caller's words and the layouts the callees returned holds every
callee's words; each callee reads within the caller's region and the earlier callees' returned
layouts; and the body holds at the valuation `openVal (D.inp …)`, whose frames are the callees' and
whose loads lie in those words. -/
theorem sigma (h16 : 16 ≤ n) (h32 : n ≤ 32) (hF : D.Facts n) {crec : List E} (hR : D.Rec crec)
    {Lin : Layout} (hsq : (A.sqE, expTabAllWords) ∈ Lin) (hcrec : (A.crecE, crec) ∈ Lin)
    (hpoint : (A.pointE, D.point) ∈ Lin) (hoodp : (A.oodpE, D.oodp) ∈ Lin) {fn : Fn}
    (hps : fn.params = osParams 5) (hbody : fn.body = openBody) {fp : ℕ}
    (hfs : A.fsE = fp + cert fn_idx% «pcs_open» (.n 38))
    {fps : List ℕ} {outs : List (List E × Layout)} {dems : List Layout}
    (hl1 : fps.length = (D.kidsO A n cert).length) (hl2 : outs.length = (D.kidsO A n cert).length)
    (hl3 : dems.length = (D.kidsO A n cert).length)
    (ho : OutsOk (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs)
    (hs : SkipNil (D.kidsO A n cert) outs dems) :
    ∀ rd, LowDef 16 rd → MemL rd ([] ++ [(A.fsE, cellsList D.H0.S)]) →
      MemL rd (bufL A.b openSizes (D.own A dems)) → MemL rd Lin → MemL rd ([] : Layout) →
      MemL rd (takenOuts (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs) →
      MemL rd (Kid.lins (atAllO [] [] [] (D.kidsO A n cert) fps outs dems)) ∧
      RegionsOk (fun i ↦ RegionL Lin i ∨ RegionL ([] : Layout) i ∨
          RegionL ([] ++ [(A.fsE, cellsList D.H0.S)]) i ∨
          RegionL (bufL A.b openSizes (D.own A dems)) i)
        (fun _ ↦ False) (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs ∧
      ∃ σ : Val, fn.params.map σ = pcsOpenArgs n A.crecE A.pointE A.oodpE A.sqE ∧
        (∀ s ∈ openPre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False (fun r ↦ r = []) ∧
        (openPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) =
          openSizes ∧
        ((openPre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases A.b openSizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
        (∀ q ∈ openPre.filterMap Main.Stmt.addrS,
          σ q.1 = ofK (addressOfIndex (fp + cert fn_idx% «pcs_open» q.2))) ∧
        (∀ i, RegionL ([] ++ [(A.fsE, cellsList D.H0.S)]) i →
          ∃ q ∈ runs (openPre.flatMap (flEvs σ)), fp + cert fn_idx% «pcs_open» q.1 ≤ i ∧
            i < fp + cert fn_idx% «pcs_open» q.1 + q.2) ∧
        CallsMatch σ (flatCalls openPre σ) (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs ∧
        (∀ q ∈ openPre.filterMap Stmt.loadS, ∃ i,
          (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL ([] : Layout) i ∨
            RegionL ([] ++ [(A.fsE, cellsList D.H0.S)]) i ∨
            RegionL (bufL A.b openSizes (D.own A dems)) i ∨
            outRegion (atAllO [] [] [] (D.kidsO A n cert) fps outs dems) outs i)) ∧
        D.Keep n rd σ := by
  intro rd hlow hFr hOwn hLin _ hTO
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, wins0, fps', winss, rfl, hf', hw', hwl, rfl,
    rfl⟩ := kids_forms hl1 hl2 hl3 ho hs
  have hL := hF.count
  have hLb := levelCount_bounds h16 h32
  have hmv : pcsMaxVars = 32 := rfl
  have h6 : pcsFold0 = 6 := rfl
  have hlv : D.levels.length = D.Hs.length + 1 := rfl
  have hc : levelCount n - 1 = D.levels.length := by omega
  have hfl : (p1 :: fps').length = D.levels.length := by
    rw [List.length_cons, List.length_cons, hf']
  have hwl' : (wins0 :: winss).length = D.levels.length := by
    rw [List.length_cons, List.length_cons, hw']
  have hw0 : wins0.length = levelSqueezes n 0 * (192 / levelDepth n 0) :=
    hwl 0 (Nat.zero_lt_succ _)
  have hisE : ¬(!D.Hs.isEmpty) = true → D.Hs = [] := fun h ↦ by
    cases hH : D.Hs with
    | nil => rfl
    | cons a l =>
      rw [hH] at h
      exact absurd rfl h
  have hnilLo : D.Hs = [] → levelsOutL cert n 1 D.Hs fps' winss = [] := fun h ↦ by
    have a := hf'
    have b := hw'
    rw [h] at a b ⊢
    rw [List.eq_nil_of_length_eq_zero a, List.eq_nil_of_length_eq_zero b]
    rfl
  -- the buffer `chain`
  have hdems : ([[], levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
      levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
      []] : List Layout).flatten = levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps') := by
    simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_nil]
    rfl
  have hcl : (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))).length =
      5 + 10 * D.levels.length := by
    rw [chainOf, List.length_append, length_levelsDem_words n A.chainE D.levels 0 A.streamE _ hfl]
    rfl
  have hbuf : bufL A.b openSizes (D.own A [[],
      levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
      levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
      []]) = [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt), (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] := by
    rw [own, hdems, List.take_of_length_le (by rw [hcl]; show _ ≤ 70; omega)]
    rfl
  rw [hbuf] at hOwn
  -- everything the memory holds
  obtain ⟨Lo, hLo⟩ : ∃ Lo, Lo = levelsOutL cert n 0 D.levels (p1 :: fps') (wins0 :: winss) := ⟨_, rfl⟩
  obtain ⟨Base, hBase⟩ : ∃ B : Layout, B = Lin ++ ([(A.fsE, cellsList D.H0.S)] ++
      [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt), (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)]) := ⟨_, rfl⟩
  have hI : D.In A (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps')))
      Base := by
    rw [hBase]
    exact ⟨List.mem_append_left _ hsq, List.mem_append_left _ hpoint,
      List.mem_append_left _ hoodp,
      List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem)),
      List.mem_append_right _ (List.mem_append_right _ (by lmem))⟩
  have hBaseM : MemL rd Base := by
    rw [hBase]
    exact Main.memL_append.mpr ⟨hLin, Main.memL_append.mpr ⟨hFr, hOwn⟩⟩
  have hBaseR : ∀ i, RegionL Base i → RegionL Lin i ∨ RegionL ([] : Layout) i ∨
      RegionL ([] ++ [(A.fsE, cellsList D.H0.S)]) i ∨ RegionL (bufL A.b openSizes (D.own A [[],
        levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
        levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
        []])) i := by
    intro i hi
    rw [hBase, regionL_append_eq] at hi
    rcases hi with h | h
    · exact Or.inl h
    · rw [regionL_append_eq] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · rw [hbuf]
        exact Or.inr (Or.inr (Or.inr h))
  have hTOeq : takenOuts (atAllO [] [] [] (D.kidsO A n cert) [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
      [([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0), ([], levelsOutL cert n 1 D.Hs fps' winss),
        ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], []), ([], []), ([], []),
        ([], []), ([], []), ([], [])]
      [[], levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
        levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
        []])
      [([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0), ([], levelsOutL cert n 1 D.Hs fps' winss),
        ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], []), ([], []), ([], []),
        ([], []), ([], []), ([], [])] = Lo := by
    have e2 : (if (!D.Hs.isEmpty) = true then levelsOutL cert n 1 D.Hs fps' winss
        else ([] : Layout)) = levelsOutL cert n 1 D.Hs fps' winss := by
      by_cases h : (!D.Hs.isEmpty) = true
      · exact ite_eq_left h
      · rw [ite_eq_right h, hnilLo (hisE h)]
    rw [hLo]
    show ([] : Layout) ++ (levelOutL cert D.H0 n 0 p1 wins0 ++
      ((if (!D.Hs.isEmpty) = true then levelsOutL cert n 1 D.Hs fps' winss else []) ++ [])) = _
    rw [e2, List.append_nil]
    rfl
  have hLoM : MemL rd Lo := by
    rw [← hTOeq]
    exact hTO
  have hBig : MemL rd (Base ++ Lo) := Main.memL_append.mpr ⟨hBaseM, hLoM⟩
  have hsubL : ∀ x ∈ Base ++ levelOutL cert D.H0 n 0 p1 wins0, x ∈ Base ++ Lo := fun x hx ↦ by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_append_left _ h
    · rw [hLo]
      exact List.mem_append_right _ (List.mem_append_left _ h)
  have eO3 : ([([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0),
      ([], levelsOutL cert n 1 D.Hs fps' winss)] : List (List E × Layout)).flatMap (·.2) = Lo := by
    rw [hLo]
    simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    rfl
  have eO5 : ([([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0),
      ([], levelsOutL cert n 1 D.Hs fps' winss),
      ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], [])] :
      List (List E × Layout)).flatMap (·.2) = Lo := by
    rw [hLo]
    simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    rfl
  -- each callee's words
  have K0 : ∀ q ∈ D.linShape A ++ [], Held Base q := fun q hq ↦
    held_shape hI q (by rwa [List.append_nil] at hq)
  have K1 := held_level0 (p1 := p1) (fps := fps') hF hI
  have K2 := held_loop0 (p1 := p1) (fps := fps') hF hI hw0
  have K3 : ∀ q ∈ D.linFinal A n (([([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0),
      ([], levelsOutL cert n 1 D.Hs fps' winss)] : List (List E × Layout)).flatMap (·.2)) ++ [],
      Held (Base ++ Lo) q := by
    rw [eO3, List.append_nil]
    exact held_final hF hI hfl hwl' hLo
  have K4 : ∀ q ∈ D.linPlus A ++ [], Held Base q := fun q hq ↦
    held_plus hI q (by rwa [List.append_nil] at hq)
  have K5 : ∀ q ∈ D.linLoop1 A n (([([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0),
      ([], levelsOutL cert n 1 D.Hs fps' winss),
      ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], [])] :
      List (List E × Layout)).flatMap (·.2)) ++ [], Held (Base ++ Lo) q := by
    rw [eO5, List.append_nil]
    exact held_loop1 hF hI hfl hwl' hwl hLo
  obtain ⟨E0, E1, E2, E3⟩ := held_eqs (p1 := p1) (fps := fps') hF hI
  have K6 : ∀ q ∈ D.linEq0 A n ++ [], Held Base q := fun q hq ↦
    E0 q (by rwa [List.append_nil] at hq)
  have K7 : ∀ q ∈ D.linEq1 A n ++ [], Held Base q := fun q hq ↦
    E1 q (by rwa [List.append_nil] at hq)
  have K8 : ∀ q ∈ D.linEq2 A n ++ [], Held Base q := fun q hq ↦
    E2 q (by rwa [List.append_nil] at hq)
  have K9 : ∀ q ∈ D.linEq3 A n ++ [], Held Base q := fun q hq ↦
    E3 q (by rwa [List.append_nil] at hq)
  have up : ∀ {L' : Layout}, (∀ q ∈ L', Held Base q) → ∀ q ∈ L', Held (Base ++ Lo) q :=
    fun h q hq ↦ (h q hq).mono fun x hx ↦ List.mem_append_left _ hx
  have HK : ∀ k ∈ atAllO [] [] [] (D.kidsO A n cert) [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9]
      [([0], []), ([], levelOutL cert D.H0 n 0 p1 wins0), ([], levelsOutL cert n 1 D.Hs fps' winss),
        ([D.F.claimF, multilinearEval D.F.fold D.F.tail], []), ([0], []), ([], []), ([], []),
        ([], []), ([], []), ([], [])]
      [[], levelDem cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p1,
        levelsDem cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs fps', [], [], [], [], [], [],
        []], ∀ q ∈ k.Lin, Held (Base ++ Lo) q := by
    intro k hk
    rw [kidsO] at hk
    simp only [atAllO, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact up K0
    · exact up K1
    · exact fun q hq ↦ (K2 q hq).mono hsubL
    · exact K3
    · exact up K4
    · exact K5
    · exact up K6
    · exact up K7
    · exact up K8
    · exact up K9
  refine ⟨memL_lins fun k hk ↦ memL_of_held hBig (HK k hk), ?_, ?_⟩
  · -- each callee reads within the caller's region and the earlier callees' layouts
    rw [kidsO]
    refine ⟨fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ i hi ↦ ?_, regionsOk_of fun k hk _ i hi ↦ ?_⟩
    · exact Or.inl (hBaseR i (regionL_of_held K0 hi))
    · exact Or.inl (hBaseR i (regionL_of_held K1 hi))
    · have h := regionL_of_held K2 hi
      rw [regionL_append_eq] at h
      rcases h with h | h
      · exact Or.inl (hBaseR i h)
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
    · have h := regionL_of_held (HK k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hk)))) hi
      rw [regionL_append_eq] at h
      rcases h with h | h
      · exact Or.inl (hBaseR i h)
      · rw [hLo] at h
        have h' : RegionL (levelOutL cert D.H0 n 0 p1 wins0 ++ levelsOutL cert n 1 D.Hs fps' winss) i := h
        rw [regionL_append_eq] at h'
        rcases h' with h1 | h2
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, h1⟩))
        · refine Or.inr (Or.inr ⟨?_, h2⟩)
          by_contra hn
          rw [hnilLo (hisE hn)] at h2
          obtain ⟨q, hq, -⟩ := h2
          exact absurd hq List.not_mem_nil
  -- the valuation
  obtain ⟨y13, t14, t15, hr0a, hr0b, hr0c⟩ := low_rangeChecked hlow (e := n - pcsMinVars)
    (K := pcsNSizes - 1) (by show n - 16 ≤ 16; omega) (by show 16 < 2 ^ 16; norm_num)
  obtain ⟨y77, t78, t79, hr1a, hr1b, hr1c⟩ := low_rangeChecked hlow (e := levelCount n - 1)
    (K := pcsMaxLevels - 1) (by show levelCount n - 1 ≤ 5; omega) (by show 5 < 2 ^ 16; norm_num)
  let I : OpenIn := D.inp A n crec y13 t14 t15 y77 t78 t79
  have hP : I.Ptrs A.b A.ptE A.pt1E A.chainE A.accE A.eqcE A.pointE A.oodpE (levelCount n)
      (n - pcsFold0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hLb.1, hLb.2⟩
  have hsq2 := OpenIn.squeeze I
  rw [show I.S1 = permOf [crec.getD 7 0, crec.getD 8 0, crec.getD 9 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0] from rfl, hR.sponge] at hsq2
  have heps : I.eps = D.eps := (congrArg Prod.fst hsq2).symm
  have hS2 : I.S2 = D.H0.S := (congrArg (fun x : E × Fs ↦ x.2.state) hsq2).symm
  -- the runs the memory holds
  have rCrec : ReadsAt rd (ptr A.crecE) crec := hLin _ hcrec
  have rFs : ReadsAt rd (ptr A.fsE) (cellsList D.H0.S) := hBaseM _ hI.fs
  have rSh : ReadsAt rd (ptr A.b) D.shape := hBaseM _ hI.shape
  have rSt : ReadsAt rd (ptr A.streamE) D.stream := hBaseM _ hI.stream
  have rCh : ReadsAt rd (ptr A.chainE)
      (D.start0 A ++ (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps')).flatMap (·.2)) :=
    hBaseM _ hI.chain
  have rStart : ReadsAt rd (ptr A.chainE) (D.start0 A) := (readsAt_append.mp rCh).1
  have rAcc : ReadsAt rd (ptr A.accE) D.acc := hBaseM _ hI.acc
  have rEqc : ReadsAt rd (ptr A.eqcE) D.eqc := hBaseM _ hI.eqc
  have hcr : ∀ k, k < 10 → k < crec.length := fun k hk ↦ lt_of_lt_of_le hk hR.len
  have h5s : ∀ k, k < 5 → k < (D.start0 A).length := fun _ hk ↦ hk
  have hside : OpenSide rd I :=
    { sel := ⟨n - pcsMinVars, by show n - 16 < 17; omega, rfl⟩
      rc0 := ⟨hr0a, by rw [rcBound_eq_gen_pow (by decide)]; exact hr0b, hr0c⟩
      l17 := openLoad rCrec (hcr 7 (by omega))
      l18 := openLoad rCrec (hcr 8 (by omega))
      l19 := openLoad rCrec (hcr 9 (by omega))
      t17 := hR.t17
      t18 := hR.t18
      t19 := hR.t19
      a54 := by
        rw [hS2]
        exact stateAt_of_readsAt rFs
      s54 := rStart lvFs (h5s _ (by decide))
      s6 := rStart lvCursor (h5s _ (by decide))
      l55 := openLoad rCrec (hcr 6 (by omega))
      l56 := openLoad rCrec (hcr 5 (by omega))
      s58 := by
        show LoadHolds rd (ptr A.chainE) lvClaim (crec.getD 6 0 + I.eps * crec.getD 5 0)
        rw [heps, ← hR.claim]
        exact rStart lvClaim (h5s _ (by decide))
      l59 := openLoad rCrec (hcr 0 (by omega))
      l61 := openLoad rCrec (hcr 1 (by omega))
      l65 := openLoad rCrec (hcr 2 (by omega))
      s67 := by
        show LoadHolds rd (ptr A.chainE) lvRootLo
          (crec.getD 0 0 + word 0 1 * crec.getD 1 0 + word 0 0 1 * crec.getD 2 0)
        rw [← hR.rootLo]
        exact rStart lvRootLo (h5s _ (by decide))
      l68 := openLoad rCrec (hcr 3 (by omega))
      l70 := openLoad rCrec (hcr 4 (by omega))
      s72 := by
        show LoadHolds rd (ptr A.chainE) lvRootHi (crec.getD 3 0 + word 0 1 * crec.getD 4 0)
        rw [← hR.rootHi]
        exact rStart lvRootHi (h5s _ (by decide))
      l73 := by
        have h := openLoad rSh (k := shMid) (by rw [hF.shape_len]; decide)
        rwa [hF.sh_mid] at h
      l105 := by
        have h := openLoad rSh (k := shYr) (by rw [hF.shape_len]; decide)
        rwa [hF.sh_yr] at h
      l117 := by
        have h := openLoad rSh (k := shRest) (by rw [hF.shape_len]; decide)
        rwa [hF.sh_rest] at h
      k73 := gen_pow_isInK _
      rc75 := by
        rw [hP.last, rcBound_eq_gen_pow (by decide)]
        exact ⟨hr1a, hr1b, hr1c⟩
      s109 := by
        have h := openLoad rAcc (k := 0) (by rw [hF.acc_len]; omega)
        rwa [hF.acc0] at h
      s106 := by
        have h := openLoad rAcc (k := 1) (by rw [hF.acc_len]; omega)
        rwa [hF.acc1] at h
      l124 := by
        rw [hP.eqcRest]
        have h := openLoad rEqc (k := n - pcsFold0) (by rw [hF.eqc_len]; omega)
        rw [hF.eq_r0] at h
        exact VerifySub.loadHolds_ptr_add.mpr h
      l134 := by
        rw [hP.eqcRest]
        have h := openLoad rEqc (k := 2 * (pcsMaxVars + 1) + (n - pcsFold0))
          (by rw [hF.eqc_len]; omega)
        rw [hF.eq_r2, Nat.add_comm] at h
        exact VerifySub.loadHolds_ptr_add.mpr h
      l137 := by
        rw [hP.accEnd, hc]
        exact VerifySub.loadHolds_ptr_add.mpr
          (openLoad rAcc (k := 2 * D.levels.length) (by rw [hF.acc_len]; omega))
      l143 := by
        rw [hP.accEnd, hc]
        exact VerifySub.loadHolds_ptr_add.mpr
          (openLoad rAcc (k := 2 * D.levels.length + 1) (by rw [hF.acc_len]; omega))
      l138 := openLoad rEqc (by rw [hF.eqc_len]; omega)
      l140 := openLoad rEqc (by rw [hF.eqc_len]; omega)
      fin := hF.terminal }
  have hdo : ∀ s ∈ openPre, DispOk (openVal I) s :=
    openPre_dispOk (i := n - pcsMinVars) (by show n - 16 < 17; omega) (openVal_sel I)
  have h0 : logG (openVal I (.n 0)) = n - pcsMinVars := by
    rw [openVal_sel]
    exact logG_gen_pow (by omega)
  have hc5 : 5 ≤ (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))).length := by
    rw [hcl]
    omega
  -- a load in the caller's words or in a buffer
  have hloads : ∀ (Reg : ℕ → Prop), (∀ i, RegionL Lin i → Reg i) →
      (∀ i, RegionL [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt), (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] i → Reg i) →
      ∀ (P : E) (j : ℕ), (P, j) ∈ [(I.crec, 7), (I.crec, 8), (I.crec, 9), (I.chain, lvFs),
        (I.chain, lvCursor), (I.crec, 6), (I.crec, 5), (I.chain, lvClaim), (I.crec, 0),
        (I.crec, 1), (I.crec, 2), (I.chain, lvRootLo), (I.crec, 3), (I.crec, 4),
        (I.chain, lvRootHi), (I.shape, shMid), (I.shape, shYr), (I.acc, 0), (I.acc, 1),
        (I.shape, shRest), (I.eqc * I.w117, 0), (I.eqc * I.w117, 2 * (pcsMaxVars + 1)),
        (I.acc * (I.last * I.last), 0), (I.eqc, pcsMaxVars + 1 + pcsFold0),
        (I.eqc, 3 * (pcsMaxVars + 1) + pcsFold0), (I.acc * (I.last * I.last), 1)] →
      ∃ i, P.limb 0 * addressOfIndex j = addressOfIndex i ∧ Reg i := by
    intro Reg hRL hRB
    have inLin : ∀ (a : ℕ) (W : List E), (a, W) ∈ Lin → ∀ k, k < W.length →
        ∃ i, (ptr a).limb 0 * addressOfIndex k = addressOfIndex i ∧ Reg i :=
      fun a W h k hk ↦ ⟨a + k, VerifySub.ptr_limb a k,
        hRL _ ⟨_, h, Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩⟩
    have inBuf : ∀ (a : ℕ) (W : List E), (a, W) ∈ [(A.b, D.shape), (A.streamE, D.stream),
        (A.ptE, D.pt), (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] → ∀ (P : E) (k j : ℕ), P = ptr (a + k) →
        k + j < W.length → ∃ i, P.limb 0 * addressOfIndex j = addressOfIndex i ∧ Reg i := by
      intro a W h P k j hP hk
      refine ⟨a + k + j, by rw [hP]; exact VerifySub.ptr_limb _ _, hRB _ ?_⟩
      exact ⟨_, h, by show a ≤ a + k + j; omega, by show a + k + j < a + W.length; omega⟩
    have bSh : (A.b, D.shape) ∈ [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt),
        (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] := by lmem
    have bCh : (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))) ∈
        [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt), (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] := by lmem
    have bAcc : (A.accE, D.acc) ∈ [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt),
        (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] := by lmem
    have bEqc : (A.eqcE, D.eqc) ∈ [(A.b, D.shape), (A.streamE, D.stream), (A.ptE, D.pt),
        (A.pt1E, D.pt1),
        (A.chainE, D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))),
        (A.accE, D.acc), (A.eqcE, D.eqc)] := by lmem
    have ch : ∀ j, j < 5 → 0 + j <
        (D.chainOf A (levelsDem cert n A.chainE 0 A.streamE D.levels (p1 :: fps'))).length :=
      fun j hj ↦ by omega
    intro P j hx
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact inLin _ _ hcrec 7 (hcr 7 (by omega))
    · exact inLin _ _ hcrec 8 (hcr 8 (by omega))
    · exact inLin _ _ hcrec 9 (hcr 9 (by omega))
    · exact inBuf _ _ bCh _ 0 lvFs rfl (ch lvFs (by decide))
    · exact inBuf _ _ bCh _ 0 lvCursor rfl (ch lvCursor (by decide))
    · exact inLin _ _ hcrec 6 (hcr 6 (by omega))
    · exact inLin _ _ hcrec 5 (hcr 5 (by omega))
    · exact inBuf _ _ bCh _ 0 lvClaim rfl (ch lvClaim (by decide))
    · exact inLin _ _ hcrec 0 (hcr 0 (by omega))
    · exact inLin _ _ hcrec 1 (hcr 1 (by omega))
    · exact inLin _ _ hcrec 2 (hcr 2 (by omega))
    · exact inBuf _ _ bCh _ 0 lvRootLo rfl (ch lvRootLo (by decide))
    · exact inLin _ _ hcrec 3 (hcr 3 (by omega))
    · exact inLin _ _ hcrec 4 (hcr 4 (by omega))
    · exact inBuf _ _ bCh _ 0 lvRootHi rfl (ch lvRootHi (by decide))
    · exact inBuf _ _ bSh _ 0 shMid rfl (by rw [hF.shape_len]; decide)
    · exact inBuf _ _ bSh _ 0 shYr rfl (by rw [hF.shape_len]; decide)
    · exact inBuf _ _ bAcc _ 0 0 rfl (by rw [hF.acc_len]; omega)
    · exact inBuf _ _ bAcc _ 0 1 rfl (by rw [hF.acc_len]; omega)
    · exact inBuf _ _ bSh _ 0 shRest rfl (by rw [hF.shape_len]; decide)
    · exact inBuf _ _ bEqc _ (n - pcsFold0) 0 hP.eqcRest (by rw [hF.eqc_len]; omega)
    · exact inBuf _ _ bEqc _ (n - pcsFold0) (2 * (pcsMaxVars + 1)) hP.eqcRest
        (by rw [hF.eqc_len]; omega)
    · exact inBuf _ _ bAcc _ (2 * (levelCount n - 1)) 0 hP.accEnd (by rw [hF.acc_len]; omega)
    · exact inBuf _ _ bEqc _ 0 (pcsMaxVars + 1 + pcsFold0) rfl (by rw [hF.eqc_len]; omega)
    · exact inBuf _ _ bEqc _ 0 (3 * (pcsMaxVars + 1) + pcsFold0) rfl (by rw [hF.eqc_len]; omega)
    · exact inBuf _ _ bAcc _ (2 * (levelCount n - 1)) 1 hP.accEnd (by rw [hF.acc_len]; omega)
  have ht : decide (levelCount n ≠ 2) = !D.Hs.isEmpty := by
    rw [← hL]
    cases D.Hs with
    | nil => rfl
    | cons a l => simp
  refine ⟨openVal I, ?_, hdo, ?_, openPre_sizes _, ?_, ?_, ?_, ?_, ?_, hdo, h0, ?_, ?_⟩
  · rw [hps]
    exact openVal_params I
  · rw [hbody]
    exact open_holds rd I hside
  · rw [bases_openSizes]
    exact openVal_allocs I
  · intro q hq
    rw [openPre_addrs, List.mem_singleton] at hq
    subst hq
    show ptr A.fsE = ofK (addressOfIndex (fp + cert fn_idx% «pcs_open» (.n 38)))
    rw [hfs]
  · intro i hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.nil_append, List.mem_singleton] at hq
    subst hq
    rw [openPre_runs]
    exact ⟨(.n 38, 13), List.mem_singleton.mpr rfl, by rw [← hfs]; exact h1,
      by rw [← hfs]; exact h2⟩
  · rw [openPre_calls, h0]
    refine callsMatch_of_map ?_ rfl
    rw [hP.calls, ht, heps]
    rfl
  · intro q hq
    have hmem : (openVal I q.1, q.2) ∈
        (openPre.filterMap Stmt.loadS).map (fun q ↦ (openVal I q.1, q.2)) :=
      List.mem_map_of_mem hq
    rw [openVal_loadPtrs] at hmem
    refine hloads _ (fun i h ↦ Or.inl h) (fun i h ↦ Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      (openVal I q.1) q.2 hmem
    rw [hbuf]
    exact h
  · -- the hinted stream is the buffer's words
    have h := words_of_readsAt rSt
    rw [hF.stream_len] at h
    exact h
  · intro h83
    rw [openVal_83] at h83
    have h2 : levelCount n = 2 := by
      by_contra hne
      exact hP.cond83.mpr hne h83
    have h0' : D.Hs.length = 0 := by omega
    show (D.levels.map (·.openings) ++ [D.F.openings]).length = 2
    rw [List.length_append, List.length_map, hlv, h0']
    rfl

end OpenDat

end
end LeanVM.Guest.B1.Pcs
