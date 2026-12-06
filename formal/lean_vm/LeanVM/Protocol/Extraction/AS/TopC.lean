module

public import LeanVM.Protocol.Extraction.Fast.Lookup
public import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Rpm.Paths
import LeanVM.Facts.Lanes
public import LeanVM.Protocol.Extraction.Fast.Replay
import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.Extraction.Fast.Transcript
import LeanVM.Protocol.Extraction.Fast.RunVec
import LeanVM.Protocol.Extraction.Fast.AfterRoot
public import LeanVM.Protocol.EndToEnd.Sound.ExtractorC
public import LeanVM.Protocol.Whir.Sound.StackA
public import LeanVM.Protocol.Whir.Sound.DescentT
import LeanVM.Prover.Ntt
import LeanVM.ToMathlib.Array
public import LeanVM.Protocol.Whir.Sound.DescentC
public import LeanVM.Protocol.EndToEnd.Sound.SkelPairs

/-!
# The committed words, computed

The agreement-set extractor reads every root's committed word off the adversary's answers. This
module brings that reading to the form the compiled extractor runs, in steps:

* the first forward answers as a sorted map (`fwdIndex`, `fwdF_fwdIndex`);
* Keccak-256 over the first forward answers is the transcript's evaluations wherever those answer
  (`keccak256_of_lookupEvaluation`);
* the committed words through the transcript's preimage index (`wordM`, `leavesOf_eq`);
* the same words over arrays, each root's leaves inverted once (`wordsA`, `laneO_wordsA`);
* the levels' shapes as numbers (`wordsC`, `wordsC_eq`).
-/

namespace LeanVM.Extraction.AS

@[expose] public section

/-!
## The first forward answers, indexed

`fwdIndex qs`: a sorted map from each forward query's input to the answer of the first forward
query at it, so `fwdF (fwdIndex qs) = Rpm.firstForward qs` (`fwdF_fwdIndex`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Extraction.Fast Common

attribute [local instance] lexOrd

/-- One query: a forward query's answer kept unless its input has one. -/
def fwdStep (m : SortedMap (List UInt64) KeccakState) :
    PermutationQuery KeccakState × KeccakState → SortedMap (List UInt64) KeccakState
  | (.forward x, y) => insertIfNew m x.toList y
  | (.inverse _, _) => m

/-- **The transcript's first forward answers, indexed.** -/
def fwdIndex (qs : List (PermutationQuery KeccakState × KeccakState)) :
    SortedMap (List UInt64) KeccakState :=
  qs.foldl fwdStep .empty

/-- The permutation the index answers. -/
def fwdF (M : SortedMap (List UInt64) KeccakState) (x : KeccakState) : Option KeccakState :=
  M.get? x.toList

theorem foldl_fwdStep (qs : List (PermutationQuery KeccakState × KeccakState))
    (m : SortedMap (List UInt64) KeccakState) (x : KeccakState) :
    (qs.foldl fwdStep m).get? x.toList = (m.get? x.toList).or (Rpm.firstForward qs x) := by
  induction qs generalizing m with
  | nil => simp [Rpm.firstForward]
  | cons q qs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨q, y⟩ := q
    cases q with
    | inverse z =>
      simp only [fwdStep, Rpm.firstForward, List.find?_cons]
      simp
    | forward z =>
      simp only [fwdStep, insertIfNew, Rpm.firstForward, List.find?_cons]
      by_cases hm : m.contains z.toList = true
      · simp only [hm, ↓reduceIte]
        by_cases hx : z = x
        · subst hx
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
          simp [hv]
        · simp [hx]
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, SortedMap.get?_insert]
        by_cases hx : z = x
        · subst hx
          have hn : m.get? z.toList = none := by simpa [SortedMap.contains] using hm
          simp [hn]
        · have hx' : z.toList ≠ x.toList := fun h ↦ hx (Vector.toList_inj.mp h)
          simp [hx, hx']

/-- **The index answers as the transcript's first forward queries.** -/
theorem fwdF_fwdIndex (qs : List (PermutationQuery KeccakState × KeccakState)) :
    fwdF (fwdIndex qs) = Rpm.firstForward qs := by
  funext x
  rw [fwdF, fwdIndex, foldl_fwdStep, SortedMap.get?_empty, Option.none_or]

end

/-!
## Keccak-256 over the first forward answers

A path the transcript's replay holds is a chain of forward queries from the zero state, each the
query that first fixed its edge, so the first forward query at each of its inputs: the sponge over
the transcript's first forward answers absorbs the path's bytes to the path's state
(`replay_inv`). Hence wherever the transcript's evaluations answer a message, Keccak-256 over the
first forward answers gives the same digest (`keccak256_of_lookupEvaluation`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash Common

/-- Absorb `k` whole blocks of `bs` with `F`. -/
def absorbBlocksF (F : KeccakState → Option KeccakState) :
    ℕ → KeccakState → Bytes → Option KeccakState
  | 0, s, _ => some s
  | k + 1, s, bs => (absorbBlockWith F s (bs.take rate)).bind fun s' ↦
      absorbBlocksF F k s' (bs.drop rate)

theorem absorbBlocksF_mono {F F' : KeccakState → Option KeccakState}
    (hF : ∀ x y, F x = some y → F' x = some y) :
    ∀ (k : ℕ) (s : KeccakState) (bs : Bytes) {t : KeccakState},
      absorbBlocksF F k s bs = some t → absorbBlocksF F' k s bs = some t
  | 0, s, bs, t, h => h
  | k + 1, s, bs, t, h => by
    obtain ⟨s', hs', h⟩ := Option.bind_eq_some_iff.mp h
    rw [absorbBlocksF, absorbBlockWith, hF _ _ hs', Option.bind_some]
    exact absorbBlocksF_mono hF k s' _ h

theorem absorbBlocksF_append (F : KeccakState → Option KeccakState) :
    ∀ (k : ℕ) (s : KeccakState) (bs blk : Bytes), bs.length = rate * k →
      absorbBlocksF F (k + 1) s (bs ++ blk) =
        (absorbBlocksF F k s bs).bind fun t ↦ absorbBlockWith F t (blk.take rate)
  | 0, s, bs, blk, h => by
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this
    simp only [absorbBlocksF, List.nil_append, Option.bind_some]
    rcases absorbBlockWith F s (blk.take rate) <;> rfl
  | k + 1, s, bs, blk, h => by
    have hl : rate ≤ bs.length := by rw [h]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [absorbBlocksF, List.take_append_of_le_length hl, List.drop_append_of_le_length hl,
      absorbBlocksF]
    rw [Option.bind_assoc]
    refine congrArg _ (funext fun s' ↦ ?_)
    exact absorbBlocksF_append F k s' (bs.drop rate) blk (by simp [h, rate]; ring_nf; omega)

/-- The lanes of a block's bytes are the rates' XOR. -/
theorem littleEndianLane_blockBytes (s x : KeccakState) {i : ℕ} (hi : i < 17) :
    littleEndianLane (Fast.blockBytes s x) i = Keccak.lane s i ^^^ Keccak.lane x i := by
  rw [littleEndianLane_eq_drop]
  have hd : (Fast.blockBytes s x).drop (8 * i) =
      wordBytes (Keccak.lane s i ^^^ Keccak.lane x i) ++
        (List.range' (i + 1) (16 - i)).flatMap fun j ↦
          wordBytes (Keccak.lane s j ^^^ Keccak.lane x j) := by
    have hr : List.range 17 = List.range i ++ i :: List.range' (i + 1) (16 - i) := by
      rw [List.range_eq_range', show 17 = i + (1 + (16 - i)) by omega, ← List.range'_append,
        ← List.range'_append]
      simp [List.range_eq_range']
    have hlen : ((List.range i).flatMap fun j ↦
        wordBytes (Keccak.lane s j ^^^ Keccak.lane x j)).length = 8 * i := by
      simp [List.length_flatMap, wordBytes, List.sum_replicate, Nat.mul_comm]
    rw [Fast.blockBytes, hr, List.flatMap_append, List.drop_left' hlen, List.flatMap_cons]
  rw [hd, littleEndianLane_wordBytes_append]

theorem length_blockBytes (s x : KeccakState) : (Fast.blockBytes s x).length = rate := by
  rw [Fast.blockBytes, List.length_flatMap]
  simp [wordBytes_length, rate]

/-- Absorbing the block from `s` to `x` into `s` gives `x`, when their capacities agree. -/
theorem absorb_blockBytes {s x : KeccakState} (hcap : s.toList.drop 17 = x.toList.drop 17) :
    (Vector.ofFn fun i : Fin 25 ↦ if i.val < 17 then
      Keccak.lane s i ^^^ littleEndianLane ((Fast.blockBytes s x).take rate) i
      else Keccak.lane s i) = x := by
  rw [List.take_of_length_le (length_blockBytes s x).le]
  ext i hi
  simp only [Vector.getElem_ofFn]
  split_ifs with h
  · rw [littleEndianLane_blockBytes s x h, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
    simp [Keccak.lane, hi]
  · have := congrArg (·[i - 17]?) hcap
    simp only [List.getElem?_drop, Vector.getElem?_toList] at this
    rw [show 17 + (i - 17) = i by omega] at this
    simp only [Keccak.lane, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray] at this ⊢
    rw [this, Vector.getElem?_eq_getElem hi]
    rfl

theorem forwardLookup_cons_isSome {E : PermutationEdges KeccakState} {x : KeccakState}
    (h : (forwardLookup E x).isSome) (e : KeccakState × KeccakState) :
    (forwardLookup (e :: E) x).isSome := by
  obtain ⟨a, b⟩ := e
  simp only [forwardLookup]
  split <;> simp_all

/-- **The replay's invariant**: every forward query's input has an edge, and every path is the
sponge over the first forward answers. -/
def ReplayInv (L : List (PermutationQuery KeccakState × KeccakState)) (σ : TranscriptReplay) :
    Prop :=
  (∀ x y, (.forward x, y) ∈ L → (forwardLookup σ.edges x).isSome) ∧
    ∀ p ∈ σ.spongePaths, p.2.length = rate * (p.2.length / rate) ∧
      absorbBlocksF (Rpm.firstForward L) (p.2.length / rate) (Vector.replicate 25 0) p.2 = some p.1

theorem firstForward_append_of_some {L : List (PermutationQuery KeccakState × KeccakState)}
    {x y : KeccakState} (h : Rpm.firstForward L x = some y) (L' : List _) :
    Rpm.firstForward (L ++ L') x = some y := by
  unfold Rpm.firstForward at h ⊢
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [List.find?_append, he]
  rfl

theorem replayInv_step {L : List (PermutationQuery KeccakState × KeccakState)}
    {σ : TranscriptReplay} (h : ReplayInv L σ) (e : PermutationQuery KeccakState × KeccakState) :
    ReplayInv (L ++ [e]) (σ.step e) := by
  obtain ⟨hE, hP⟩ := h
  have hmono : ∀ p ∈ σ.spongePaths, absorbBlocksF (Rpm.firstForward (L ++ [e]))
      (p.2.length / rate) (Vector.replicate 25 0) p.2 = some p.1 := fun p hp ↦
    absorbBlocksF_mono (fun x y hx ↦ firstForward_append_of_some hx _) _ _ _ (hP p hp).2
  obtain ⟨q, a⟩ := e
  cases q with
  | forward x =>
    simp only [TranscriptReplay.step]
    split
    · next b hb =>
      refine ⟨fun x' y' hx' ↦ ?_, fun p hp ↦ ⟨(hP p hp).1, hmono p hp⟩⟩
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact hE x' y' hx'
      · simp only [List.mem_singleton, Prod.mk.injEq, PermutationQuery.forward.injEq] at hx'
        obtain ⟨rfl, -⟩ := hx'
        simp [hb]
    · next hnone =>
      have hEx : ∀ x' y', (PermutationQuery.forward x', y') ∈ L ++ [(.forward x, a)] →
          (forwardLookup ((x, a) :: σ.edges) x').isSome := fun x' y' hx' ↦ by
        rcases List.mem_append.mp hx' with hx' | hx'
        · exact forwardLookup_cons_isSome (hE x' y' hx') _
        · simp only [List.mem_singleton, Prod.mk.injEq, PermutationQuery.forward.injEq] at hx'
          obtain ⟨rfl, -⟩ := hx'
          simp [forwardLookup]
      split
      · next s bs hfind =>
        refine ⟨hEx, fun p hp ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · have hmem := List.mem_of_find?_eq_some hfind
          have hcap : s.toList.drop 17 = x.toList.drop 17 := by
            simpa using List.find?_some hfind
          obtain ⟨hl, hs⟩ := hP _ hmem
          have hblk := length_blockBytes s x
          have hlen : (bs ++ Fast.blockBytes s x).length / rate = bs.length / rate + 1 := by
            rw [List.length_append, hblk]
            simp only [rate] at hl ⊢
            omega
          refine ⟨?_, ?_⟩
          · show (bs ++ Fast.blockBytes s x).length =
              rate * ((bs ++ Fast.blockBytes s x).length / rate)
            rw [hlen, List.length_append, hblk]
            simp only [rate] at hl ⊢
            omega
          · show absorbBlocksF (Rpm.firstForward (L ++ [(.forward x, a)]))
              ((bs ++ Fast.blockBytes s x).length / rate) (Vector.replicate 25 0)
              (bs ++ Fast.blockBytes s x) = some a
            rw [hlen, absorbBlocksF_append _ _ _ _ _ hl, hmono _ hmem, Option.bind_some,
              absorbBlockWith, absorb_blockBytes hcap]
            have hnf : Rpm.firstForward L x = none := by
              unfold Rpm.firstForward
              rw [Option.map_eq_none_iff, List.find?_eq_none]
              intro e he
              simp only [decide_eq_true_eq]
              intro hq
              obtain ⟨q, y⟩ := e
              simp only at hq
              subst hq
              have := hE x y he
              rw [hnone] at this
              exact absurd this (by simp)
            unfold Rpm.firstForward at hnf ⊢
            rw [List.find?_append, Option.map_eq_none_iff.mp hnf]
            simp
        · exact ⟨(hP p hp).1, hmono p hp⟩
      · exact ⟨hEx, fun p hp ↦ ⟨(hP p hp).1, hmono p hp⟩⟩
  | inverse y =>
    simp only [TranscriptReplay.step]
    have hEx : ∀ (E : PermutationEdges KeccakState), (∀ x', (forwardLookup σ.edges x').isSome →
        (forwardLookup E x').isSome) → ∀ x' y', (PermutationQuery.forward x', y') ∈
          L ++ [(.inverse y, a)] → (forwardLookup E x').isSome := fun E hE' x' y' hx' ↦ by
      rcases List.mem_append.mp hx' with hx' | hx'
      · exact hE' x' (hE x' y' hx')
      · simp at hx'
    split
    · exact ⟨hEx _ fun _ h ↦ h, fun p hp ↦ ⟨(hP p hp).1, hmono p hp⟩⟩
    · exact ⟨hEx _ fun _ h ↦ forwardLookup_cons_isSome h _, fun p hp ↦ ⟨(hP p hp).1, hmono p hp⟩⟩

theorem replay_inv (T : List (PermutationQuery KeccakState × KeccakState)) :
    ReplayInv T (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩) := by
  induction T using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ _ h ↦ by simp at h, fun p hp ↦ ?_⟩
    simp only [List.foldl_nil, List.mem_singleton] at hp
    subst hp
    exact ⟨rfl, rfl⟩
  | append_singleton L e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact replayInv_step ih e

/-- Keccak-256's absorption is the absorption of its padded bytes' blocks. -/
theorem absorbWith_eq_blocks (F : KeccakState → Option KeccakState) :
    ∀ (q : ℕ) (s : KeccakState) (data : Bytes), data.length / rate = q →
      absorbWith F q s data = absorbBlocksF F (q + 1) s (keccakPadded data)
  | 0, s, data, h => by
    have hl : data.length < 136 := by simp only [rate] at h; omega
    have hp : keccakPadded data = padBlock data := by
      simp [keccakPadded, rate, show data.length / 136 = 0 by omega]
    have hpl : (padBlock data).length = rate := by
      rw [Rpm.length_padBlock _ hl]; rfl
    rw [hp, absorbWith, absorbBlocksF, List.take_of_length_le hpl.le]
    rcases absorbBlockWith F s (padBlock data) <;> rfl
  | q + 1, s, data, h => by
    have hl : 136 ≤ data.length := by simp only [rate] at h; omega
    have hd : (data.drop rate).length / rate = q := by
      simp only [List.length_drop, rate] at h ⊢; omega
    have hp : keccakPadded data = data.take rate ++ keccakPadded (data.drop rate) := by
      simp only [keccakPadded, rate] at hd ⊢
      rw [show data.length / 136 = q + 1 by simp only [rate] at h; omega, hd,
        show 136 * (q + 1) = 136 + 136 * q by ring, List.take_add, List.drop_drop,
        List.append_assoc]
    have htl : (data.take rate).length = rate := by simp [rate]; omega
    rw [absorbWith, absorbBlocksF, hp, List.take_left' htl, List.drop_left' htl]
    simp only [bind, Option.bind]
    rcases absorbBlockWith F s (data.take rate) with _ | s'
    · rfl
    · exact absorbWith_eq_blocks F q s' _ hd

/-- **Where the transcript's evaluations answer a message, Keccak-256 over its first forward
answers gives the same digest.** -/
theorem keccak256_of_lookupEvaluation {T : List (PermutationQuery KeccakState × KeccakState)}
    {m : Bytes} {dg : Digest256} (h : lookupEvaluation (keccakEvaluationsOfTranscript T) m = some dg) :
    KeccakHash.keccak256With (Rpm.firstForward T) m = some dg := by
  unfold lookupEvaluation at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm : e.1 = m := by simpa using List.find?_some he
  have hmem := List.mem_of_find?_eq_some he
  unfold keccakEvaluationsOfTranscript at hmem
  obtain ⟨p, hp, hpe⟩ := List.mem_filterMap.mp hmem
  obtain ⟨m', hm', hpe⟩ := Option.map_eq_some_iff.mp hpe
  subst hpe
  simp only at hm
  subst hm
  have hpad := (Rpm.unpad_eq_some_iff _ _).mp hm'
  obtain ⟨-, hs⟩ := (replay_inv T).2 p hp
  rw [← hpad, Rpm.length_padded] at hs
  rw [show 136 * (m'.length / 136 + 1) / rate = m'.length / rate + 1 by
    simp only [rate]; omega] at hs
  unfold KeccakHash.keccak256With
  simp only [bind, Option.bind]
  rw [absorbWith_eq_blocks _ _ _ _ rfl, hs]
  simp only [pure, Keccak.lane]
  congr 1
  ext i hi
  simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray]
  interval_cases i <;> simp

end

/-!
## The committed words on the transcript's indices

Every root's committed word read through the transcript's preimage index (`wordM`): its leaves
are the statement's (`leavesOf`, `leavesOf_eq`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

attribute [local instance] lexOrd

/-- **The committed leaves through the preimage index** are the statement's. -/
theorem leavesOf_eq (qs : List (PermutationQuery KeccakState × KeccakState)) (w h : ℕ)
    (root : Digest256) :
    Fast.leavesOf qs w h root =
      let P := keccakEvaluationsOfTranscript qs
      committedLeaves (lookupEvaluation P) (P.map (·.1)) root h w := by
  unfold Fast.leavesOf committedLeaves
  rw [← subtreeLeavesWith_preimage]
  have key : ∀ d, ∀ len ∈ [64, 8 * w],
      preimageIn (transcriptIndex qs (max 64 (8 * w))) d len =
        preimage (answerPairs (lookupEvaluation (keccakEvaluationsOfTranscript qs))
          ((keccakEvaluationsOfTranscript qs).map (·.1))) d len := fun d len hlen ↦ by
    have hL : len ≤ max 64 (8 * w) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlen
      omega
    rw [transcriptIndex, preimageIn_preimageIndex, answerPairs_firstAnswers,
      keccakEvaluationsFast_eq, ← filter_answerPairs, preimage_filter]
    intro p _ hp
    simp [hp, hL]
  exact subtreeLeavesWith_congr (fun d ↦ key d 64 (by simp)) (fun d ↦ key d (8 * w) (by simp)) h root

/-- The committed word of a root, through the preimage index. -/
def wordM (qs : List (PermutationQuery KeccakState × KeccakState)) (root : Digest256) (h w : ℕ) :
    ℕ → List K :=
  leafAt (Fast.leavesOf qs w h root) h w

end

/-!
## The committed words over arrays

Every root's leaves inverted once (`Fast.leavesOf`), its word held column by column (`wordsA`),
lane by lane the word `wordM` gives (`laneO_wordsA`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

/-- Every root's word, column by column: its leaves inverted once. -/
def wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2.1 x.2.1 x.1
    Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt lv x.2.1 x.2.2.1 v)).toArray

theorem lanesOf_nil (i : ℕ) : lanesOf i [] = [] := by
  unfold lanesOf; split <;> rfl

theorem laneO_wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (i j : ℕ) (v : Fin (codesOf μ R i).n) :
    laneO i (roots.map fun x ↦ (x.2.1, x.2.2.1, wordM qs x.1 x.2.1 x.2.2.1)) (codesOf μ R i).n j v =
      (((wordsA μ R qs roots).getD i #[]).getD v #[]).getD j 0 := by
  unfold laneO wordOf wordsA
  by_cases hi : i < roots.length
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (Fast.leavesOf qs x.2.2.1 x.2.1 x.1) x.2.1 x.2.2.1 v)).toArray).getD i #[] =
        Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt (Fast.leavesOf qs
          roots[i].2.2.1 roots[i].2.1 roots[i].1) roots[i].2.1 roots[i].2.2.1 v)).toArray := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
      rfl
    simp only at h1 ⊢
    rw [h1, Array.getD_ofFn _ v.isLt, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [wordM, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (Fast.leavesOf qs x.2.2.1 x.2.1 x.1) x.2.1 x.2.2.1 v)).toArray).getD i #[] =
        #[] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_none (by omega)]
      rfl
    simp only at h1 ⊢
    rw [h1, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [lanesOf_nil, Array.getD_eq_getD_getElem?]

end

/-!
## The committed words, compiled form

`wordsA` with the levels' shapes as numbers (`lvC`): `wordsC`, `wordsC_eq`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

/-- Every root's word, column by column, the levels' shapes as numbers. -/
def wordsC (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2.1 x.2.1 x.1
    Array.ofFn fun v : Fin (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) ↦
      (lanesOf i (leafAt lv x.2.1 x.2.2.1 v)).toArray

theorem wordsC_eq (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) : wordsC μ R qs roots = wordsA μ R qs roots := by
  unfold wordsC wordsA
  refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ ↦ ?_
  rw [lvC_eq]

end

end

end LeanVM.Extraction.AS
