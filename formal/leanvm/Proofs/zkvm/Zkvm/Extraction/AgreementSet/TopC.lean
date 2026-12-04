module

public import Zkvm.Extraction.Fast.Lookup
public import Snark.Rpm.ExtractF
import Snark.Rpm.Paths
import Zkvm.Wire.ReadWrite
public import Zkvm.Extraction.Fast.Replay
import Snark.Sponge.KeccakHash
public import Zkvm.Extraction.Fast.Transcript
import Zkvm.Extraction.Fast.RunVec
import Zkvm.Extraction.Fast.AfterRoot
public import Zkvm.EndToEnd.LeanVMRpmASC
public import Pcs.Whir.Sound.StackA
public import Pcs.Whir.Sound.DescentT
import Pcs.Prover.Ntt
import Pcs.ToMathlib.Array
public import Pcs.Whir.Sound.DescentC
public import Zkvm.EndToEnd.Sound.SkelPairs
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

-- LeanVM/Protocol/Extraction/AgreementSet/Forward.lean
open Snark Snark.Extraction

section

/-!
# The first forward answers, indexed

`fwdIndex qs`: a sorted map from each forward query's input to the answer of the first forward
query at it, so `fwdF (fwdIndex qs) = Rpm.firstForward qs` (`fwdF_fwdIndex`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common
open LeanVM.Extraction.Fast

@[expose] public section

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
end LeanVM.Extraction.AgreementSet

end

-- LeanVM/Protocol/Extraction/AgreementSet/Hash.lean
section

/-!
# Keccak-256 over the first forward answers

A path the transcript's replay holds is a chain of forward queries from the zero state, each the
query that first fixed its edge, so the first forward query at each of its inputs: the sponge over
the transcript's first forward answers absorbs the path's bytes to the path's state
(`replay_inv`). Hence wherever the transcript's evaluations answer a message, Keccak-256 over the
first forward answers gives the same digest (`keccak256_of_lookupEvaluation`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Common
  Common.Transcript
open Common.KeccakHash Snark.KeccakHash Common

@[expose] public section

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
  rw [Wire.littleEndianLane_eq_drop]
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
  rw [hd, Wire.littleEndianLane_wordBytes_append]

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
      rw [Common.Rpm.length_padBlock _ hl]; rfl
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
    Common.KeccakHash.keccak256With (Rpm.firstForward T) m = some dg := by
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
  unfold Common.KeccakHash.keccak256With
  simp only [bind, Option.bind]
  rw [absorbWith_eq_blocks _ _ _ _ rfl, hs]
  simp only [pure, Keccak.lane]
  congr 1
  ext i hi
  simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray]
  interval_cases i <;> simp

end
end LeanVM.Extraction.AgreementSet

end

-- LeanVM/Protocol/Extraction/AgreementSet/Top.lean
section

/-!
# The extractor on the transcript's indices

`extractM prog input qs π`: `extractASF` on the transcript's permutation queries `qs`, the
permutation answered by the index of first forward answers (`fwdIndex`), the bytecode's digest
computed through it (`keccak256_of_lookupEvaluation`), and every root's committed word read
through the transcript's preimage index (`leavesOf`, `leavesOf_eq`).
Wherever the skeleton's extractor returns an execution, it returns it (`extractM_of_ASF`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
  Common.Parameters Common.Transcript
open LeanVM.Protocol.Verifier Common.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params Pcs.Whir.Params
open _root_.Pcs (laneBits)
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

attribute [local instance] lexOrd

variable {D : NearDecoder} (W : ValsDecoder D)

/-- The extractor's finish with the committed words given by `word root height width`. -/
def finishW (prog : LeanIsaProgram) (input : PublicInput) (word : Digest256 → ℕ → ℕ → ℕ → List K)
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if hμ : laneBits ≤ r.1.2.1.1.stackLog then
    if hn : 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
      (descendTraceV W (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
        (r.2.roots.map fun x ↦ (x.2.1, x.2.2, word x.1 x.2.1 x.2.2))
        r.1.2.2 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input r.1.2.1.1 (stackV hμ hn (hm ▸ T.2)).values
      else none
    else none
  else none

theorem finishAS_eq (prog : LeanIsaProgram) (input : PublicInput) (H : Bytes → Option Digest256)
    (keys : List Bytes) (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishAS W prog input H keys r =
      finishW W prog input (fun root h w ↦ Extraction.committedWordC H keys root h w) r :=
  rfl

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

/-- **The agreement-set extractor on the transcript's indices.** -/
def extractM (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  let F := fwdF (fwdIndex qs)
  (seedWithHash (Common.KeccakHash.keccak256With F) F (bytecodeWords prog)
    (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishW W prog input (wordM qs) ((true, (a, tr)), r₂.2)

/-- **Wherever the skeleton's extractor returns an execution, the indexed one returns it.** -/
theorem extractM_of_ASF {prog : LeanIsaProgram} {input : PublicInput} {T : OracleQueryLog}
    {π : Proof} {t : Execution prog} (h : transcriptExtractorASF W (prog, input) T π = some t) :
    extractM W prog input (permutationQueries T) π = some t := by
  unfold transcriptExtractorASF extractASF at h
  simp only at h
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  rw [seedRun_leanVmSeed] at hseed
  unfold seedWithHash fiatShamirIvWithHash at hseed
  obtain ⟨iv, hiv, hseed⟩ := Option.bind_eq_some_iff.mp hseed
  unfold extractM
  rw [fwdF_fwdIndex]
  have hiv' := keccak256_of_lookupEvaluation hiv
  simp only [seedWithHash, fiatShamirIvWithHash, bind, Option.bind, hiv'] at hseed ⊢
  simp only [hseed]
  have hfin : ∀ r, finishAS W prog input (lookupEvaluation (keccakEvaluationsOfTranscript
      (permutationQueries T))) ((keccakEvaluationsOfTranscript (permutationQueries T)).map (·.1)) r =
        finishW W prog input (wordM (permutationQueries T)) r := fun r ↦ by
    rw [finishAS_eq]
    unfold wordM Extraction.committedWordC
    simp only [leavesOf_eq]
  simp only [hfin] at h
  exact h
end
end LeanVM.Extraction.AgreementSet

end

-- LeanVM/Protocol/Extraction/AgreementSet/TopA.lean
section

/-!
# The extractor over arrays

`extractA prog input qs π`: `extractM` over one-error decoding, its finish over arrays
(`finishA`): every root's leaves inverted once (`Fast.leavesOf`), its word held column by column
(`wordsA`), the descent over arrays (`descendTraceA`), level 0's stack from its array (`stackA`).
It is `extractM newtonValsDecoder` (`extractA_eq`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
open LeanVM.Protocol.Verifier Common.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params Pcs.Whir.Params
open _root_.Pcs (laneBits)
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- Every root's word, column by column: its leaves inverted once. -/
def wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt lv x.2.1 x.2.2 v)).toArray

/-- **The extractor's finish over arrays.** -/
def finishA (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState))
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if laneBits ≤ r.1.2.1.1.stackLog ∧
      2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n then
    (descendTraceA (codesOf r.1.2.1.1.stackLog r.1.2.1.2)
      (wordsA r.1.2.1.1.stackLog r.1.2.1.2 qs r.2.roots) r.1.2.2 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input r.1.2.1.1 (stackA r.1.2.1.1.stackLog T.2)
    else none
  else none

theorem lanesOf_nil (i : ℕ) : lanesOf i [] = [] := by
  unfold lanesOf; split <;> rfl

theorem laneO_wordsA (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) (i j : ℕ) (v : Fin (codesOf μ R i).n) :
    laneO i (roots.map fun x ↦ (x.2.1, x.2.2, wordM qs x.1 x.2.1 x.2.2)) (codesOf μ R i).n j v =
      (((wordsA μ R qs roots).getD i #[]).getD v #[]).getD j 0 := by
  unfold laneO wordOf wordsA
  by_cases hi : i < roots.length
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (Fast.leavesOf qs x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        Array.ofFn fun v : Fin (codesOf μ R i).n ↦ (lanesOf i (leafAt (Fast.leavesOf qs
          roots[i].2.2 roots[i].2.1 roots[i].1) roots[i].2.1 roots[i].2.2 v)).toArray := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
      rfl
    simp only at h1 ⊢
    rw [h1, Array.getD_ofFn _ v.isLt, List.getElem?_map, List.getElem?_eq_getElem hi]
    simp [wordM, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  · have h1 : (roots.mapIdx fun i x ↦ Array.ofFn fun v : Fin (codesOf μ R i).n ↦
        (lanesOf i (leafAt (Fast.leavesOf qs x.2.2 x.2.1 x.1) x.2.1 x.2.2 v)).toArray).getD i #[] =
        #[] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_none (by omega)]
      rfl
    simp only at h1 ⊢
    rw [h1, List.getElem?_map, List.getElem?_eq_none (by omega)]
    simp [lanesOf_nil, Array.getD_eq_getD_getElem?]

/-- **The finish over arrays is the finish over values**, with one-error decoding. -/
theorem finishA_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState))
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishA prog input qs r = finishW newtonValsDecoder prog input (wordM qs) r := by
  unfold finishA finishW
  by_cases hμ : laneBits ≤ r.1.2.1.1.stackLog
  · rw [dite_eq_left hμ]
    by_cases hn : 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤ (codesOf r.1.2.1.1.stackLog r.1.2.1.2 0).n
    · rw [ite_eq_left ⟨hμ, hn⟩, dite_eq_left hn, descendTraceA_eq _ _
        (laneO_wordsA r.1.2.1.1.stackLog r.1.2.1.2 qs r.2.roots), Option.bind_map]
      refine congrArg _ (funext fun T ↦ ?_)
      obtain ⟨k, V⟩ := T
      simp only [Function.comp, toAVS]
      by_cases hm : k = laneBits
      · subst hm
        rw [dite_eq_left rfl, stackA_eq hμ hn]
        exact ite_eq_left rfl
      · rw [dite_eq_right hm]
        exact ite_eq_right hm
    · rw [ite_eq_right fun h ↦ hn h.2, dite_eq_right hn]
  · rw [ite_eq_right fun h ↦ hμ h.1, dite_eq_right hμ]

/-- **The agreement-set extractor on the transcript's indices, over arrays.** -/
def extractA (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  let F := fwdF (fwdIndex qs)
  (seedWithHash (Common.KeccakHash.keccak256With F) F (bytecodeWords prog)
    (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishA prog input qs ((true, (a, tr)), r₂.2)

theorem extractA_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractA prog input qs π = extractM newtonValsDecoder prog input qs π := by
  unfold extractA extractM
  simp only [finishA_eq]

end
end LeanVM.Extraction.AgreementSet

end

-- Zkvm/Extraction/AgreementSet/TopC.lean
section

/-!
# The extractor, compiled form

`extractC`: `extractA` with the descent in its compiled form (`descendTraceC`) and the levels'
shapes as numbers (`lvC`). It is `extractA` (`extractC_eq`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
open LeanVM.Protocol.Verifier Common.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open _root_.Pcs (laneBits)
open LeanVM.Extraction.Fast Common
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- Every root's word, column by column, the levels' shapes as numbers. -/
def wordsC (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : List AV :=
  roots.mapIdx fun i x ↦
    let lv := Fast.leavesOf qs x.2.2 x.2.1 x.1
    Array.ofFn fun v : Fin (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) ↦
      (lanesOf i (leafAt lv x.2.1 x.2.2 v)).toArray

theorem wordsC_eq (μ R : ℕ) (qs : List (PermutationQuery KeccakState × KeccakState))
    (roots : List (Digest256 × ℕ × ℕ)) : wordsC μ R qs roots = wordsA μ R qs roots := by
  unfold wordsC wordsA
  refine List.mapIdx_eq_mapIdx_iff.mpr fun i _ ↦ ?_
  rw [lvC_eq]

/-- **The extractor's finish, compiled form.** -/
def finishC (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState))
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    Option (Execution prog) :=
  if laneBits ≤ r.1.2.1.1.stackLog ∧ 2 ^ (r.1.2.1.1.stackLog - laneBits) ≤
      2 ^ ((lvC r.1.2.1.1.stackLog r.1.2.1.2 0).1 + (lvC r.1.2.1.1.stackLog r.1.2.1.2 0).2.1) then
    (descendTraceC r.1.2.1.1.stackLog r.1.2.1.2
      (wordsC r.1.2.1.1.stackLog r.1.2.1.2 qs r.2.roots) r.1.2.2 0).bind fun T ↦
    if T.1 = laneBits then
      Extraction.candidateExecution prog input r.1.2.1.1 (stackA r.1.2.1.1.stackLog T.2)
    else none
  else none

theorem finishC_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState))
    (r : (Bool × ((Verifier.Layout × ℕ) × WhirTrace)) × VerifierProgramState) :
    finishC prog input qs r = finishA prog input qs r := by
  unfold finishC finishA
  rw [descendTraceC_eq, wordsC_eq, lvC_eq]

/-- **The agreement-set extractor, compiled form.** -/
def extractC (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  let F := fwdF (fwdIndex qs)
  (seedWithHash (Common.KeccakHash.keccak256With F) F (bytecodeWords prog)
    (publicInputDigest input)).bind fun seed ↦
  (skelReplay F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizes (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplay F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBody a.1 a.2 r₂.1).bind fun tr ↦
  finishC prog input qs ((true, (a, tr)), r₂.2)

theorem extractC_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractC prog input qs π = extractA prog input qs π := by
  unfold extractC extractA
  simp only [finishC_eq]

/-- **The agreement-set extractor, compiled form**: the replay records each event's values
only (`skelReplayP`), the decoders read them (`decSizesP`, `decBodyP`). -/
def extractP (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  let F := fwdF (fwdIndex qs)
  (seedWithHash (Common.KeccakHash.keccak256With F) F (bytecodeWords prog)
    (publicInputDigest input)).bind fun seed ↦
  (skelReplayP F skSizes (startState π seed)).bind fun r₁ ↦
  (decSizesP (bytecodeWords prog) r₁.1).bind fun a ↦
  (skelReplayP F (skBody a.1 a.2) r₁.2).bind fun r₂ ↦
  (decBodyP a.1 a.2 r₂.1).bind fun tr ↦
  finishC prog input qs ((true, (a, tr)), r₂.2)

theorem extractP_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractP prog input qs π = extractC prog input qs π := by
  unfold extractP extractC
  simp only [skelReplayP_eq, Option.bind_map, Function.comp_def, ← decSizes_eq, ← decBody_eq]

end
end LeanVM.Extraction.AgreementSet

end
