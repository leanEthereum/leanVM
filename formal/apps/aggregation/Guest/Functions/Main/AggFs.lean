/-
  Guest.Functions.Main.AggFs

  The batching (`Batch.batch`) on the guest's carried sponge, a chain of permutations absorbing
  whole blocks, and a row of a sponge in memory.
-/

module

public import Guest.Functions.FiatShamir.Templates
public import Guest.Batch.Run
public import Guest.Functions.Sumcheck.MeaningP
public import Guest.Functions.Digest.Steps

/-!
# The batching's sponge

* `batch_fs`: `Batch.batch` on the carried sponge (`Fs`): from the seed's state, the batching's
  words absorbed (`aggAbs`), the hinted nonce's permutation (`aggN`, `Fs.nonceState`) passes the
  proof of work and draws `λ`, whose powers are the lambdas (`aggLam`), and `bsRun` runs the
  sumcheck (`aggRun`); from G4's `Batch.batch_eq` and the carried sponge's operations
  (`carries_absorb`, `carries_squeeze`, `powStep_carried`, `bsRun_run`).
* `blkChain t bs S`: a chain of permutations from `S`, each taking a block of four scalars;
  `absorb_blocks`: from a sponge with four waiting scalars, absorbing whole blocks of four words
  permutes the waiting scalars, then each block, and leaves the last block waiting; `perm_block`:
  a block's permutation as `vc` writes it.
* `RowR rd p s`: the nine words at `p` carry the sponge `s` with four waiting scalars: a pointer
  naming its state, then the scalars' rate cells (`fs_store`, `fs_pack`), as `aggregate_claims`
  keeps it between children.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Guest.Value.Keccak LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Compile Snark
  LeanVM.Protocol.Verifier Common.Transcript
open LeanVM.Guest.Functions.Digest LeanVM.Node

@[expose] public section

/-! ## The batching on the carried sponge -/

/-- **`bsRun` is `Batch.batchRounds`** on a sponge the guest carries. -/
theorem bsRun_run : ∀ (rounds : List (E × E)) (claim : E) (s : Fs) (sp : Sponge),
    s.Carries sp → ∃ sp', (bsRun rounds claim s).2.Carries sp' ∧
      (Batch.batchRounds (m := Id) keccakF1600 claim rounds).run sp = ((bsRun rounds claim s).1, sp')
  | [], claim, s, sp, h => ⟨sp, h, rfl⟩
  | (g1, gInf) :: rest, claim, s, sp, h => by
    have ha := carries_absorb (carries_absorb h g1 dsObserve) gInf dsObserve
    obtain ⟨e1, e2⟩ := carries_squeeze ha
    obtain ⟨sp', h', hrun⟩ := bsRun_run rest
      ((gInf * ((s.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
        (claim + g1 + g1 + gInf)) * ((s.absorb g1 dsObserve).absorb gInf dsObserve).squeeze.1 +
        (claim + g1)) _ _ e2
    refine ⟨sp', h', ?_⟩
    set X := Id.run (Common.Transcript.absorb (m := Id) keccakF1600
      (Id.run (Common.Transcript.absorb (m := Id) keccakF1600 sp g1 dsObserve)) gInf dsObserve) with hX
    set c := (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 X)).1 with hc
    have key : (Batch.batchRounds (m := Id) keccakF1600 claim ((g1, gInf) :: rest)).run sp =
        ((c :: ((Batch.batchRounds (m := Id) keccakF1600 ((gInf * c + (claim + g1 + g1 + gInf)) * c + (claim + g1))
          rest).run (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 X)).2).1.1,
          ((Batch.batchRounds (m := Id) keccakF1600 ((gInf * c + (claim + g1 + g1 + gInf)) * c + (claim + g1))
          rest).run (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 X)).2).1.2),
          ((Batch.batchRounds (m := Id) keccakF1600 ((gInf * c + (claim + g1 + g1 + gInf)) * c + (claim + g1))
          rest).run (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 X)).2).2) := rfl
    rw [key, e1, hrun]
    rfl

theorem bsRun_len : ∀ (rounds : List (E × E)) (claim : E) (s : Fs),
    (bsRun rounds claim s).1.1.length = rounds.length
  | [], _, _ => rfl
  | (_, _) :: rest, _, _ => by simp [bsRun, bsRun_len rest]

/-- The batching's initial sponge, carried: the seed's state, nothing waiting. -/
def aggS0 : Fs := ⟨Batch.batchSeed, []⟩

theorem carries_aggS0 : aggS0.Carries ⟨Batch.batchSeed, [], none⟩ := ⟨rfl, rfl, rfl⟩

theorem carries_obsAll : ∀ (xs : List E) {s : Fs} {sp : Sponge}, s.Carries sp →
    (s.absorbAll xs dsObserve).Carries (Batch.obsAll sp xs)
  | [], _, _, h => h
  | x :: xs, _, _, h => carries_obsAll xs (carries_absorb h x dsObserve)

/-- The sponge after the batching's words. -/
def aggAbs (cs : List ChildClaims) : Fs := aggS0.absorbAll (Batch.cellsBeforeChallenge cs) dsObserve

/-- The permutation that absorbs the batching's grinding nonce `n`. -/
def aggN (cs : List ChildClaims) (n : E) : KeccakState := (aggAbs cs).nonceState n

/-- The lambdas (the powers of the challenge the nonce's permutation draws) and the sponge after
them. -/
def aggLam (cs : List ChildClaims) (n : E) : List (E × E) × Fs :=
  (Batch.lambdaPowers (challengeOf (aggN cs n)) cs.length, ⟨aggN cs n, []⟩)

/-- The sumcheck's run: its challenges and final claim, and the sponge after it. -/
def aggRun (cs : List ChildClaims) (h : BatchingHints) : (List E × E) × Fs :=
  bsRun h.sumcheckMessages (Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1)
    (aggLam cs h.lambdaGrindNonce).2

/-- The proof of work at any permutation `F` (a variable, so that `rfl` cannot unfold
Keccak-f): the nonce absorbed, the permutation, its lane `2`, its challenge ground. -/
theorem powStep_eq (F : KeccakState → KeccakState) (sp : Sponge) (n : E) :
    powStep F sp n = (Keccak.lane (F (duplexInput (Id.run (Common.Transcript.absorb (m := Id) F sp n dsPowNonce)))) 2,
      ⟨F (duplexInput (Id.run (Common.Transcript.absorb (m := Id) F sp n dsPowNonce))), [],
        some (challengeOf (F (duplexInput (Id.run (Common.Transcript.absorb (m := Id) F sp n dsPowNonce)))))⟩) :=
  rfl

/-- The proof of work at a carried sponge: the nonce's permutation's lane `2`, and the sponge it
leaves, its challenge ground. -/
theorem powStep_carried {s : Fs} {sp : Sponge} (hs : s.Carries sp) (n : E) :
    powStep keccakF1600 sp n = (Keccak.lane (s.nonceState n) 2,
      ⟨s.nonceState n, [], some (challengeOf (s.nonceState n))⟩) := by
  rw [powStep_eq, perm_eq (carries_absorb hs n dsPowNonce)]
  rfl

/-- **`Batch.batch` on the carried sponge.** -/
theorem batch_fs (cs : List ChildClaims) (h : BatchingHints) :
    Batch.batchCore cs h =
      if powOk Batch.batchLambdaGrindBits (Keccak.lane (aggN cs h.lambdaGrindNonce) 2) then
        if (aggRun cs h).1.2 = h.finalBytecodeValue *
            Batch.batchedBytecodeWeight cs (aggLam cs h.lambdaGrindNonce).1 (aggRun cs h).1.1
        then some ⟨(aggRun cs h).1.1, h.finalBytecodeValue⟩ else none
      else none := by
  rw [Batch.batch_eq]
  have hc := carries_obsAll (Batch.cellsBeforeChallenge cs) carries_aggS0
  have hpow : Batch.powB cs h = (Keccak.lane (aggN cs h.lambdaGrindNonce) 2,
      ⟨aggN cs h.lambdaGrindNonce, [], some (challengeOf (aggN cs h.lambdaGrindNonce))⟩) :=
    powStep_carried hc h.lambdaGrindNonce
  have hsq : Batch.sqL cs.length ⟨aggN cs h.lambdaGrindNonce, [],
      some (challengeOf (aggN cs h.lambdaGrindNonce))⟩ = ((aggLam cs h.lambdaGrindNonce).1,
      ⟨aggN cs h.lambdaGrindNonce, [], none⟩) := rfl
  have h1 : (aggLam cs h.lambdaGrindNonce).2.Carries ⟨aggN cs h.lambdaGrindNonce, [], none⟩ :=
    ⟨rfl, rfl, rfl⟩
  obtain ⟨sp', -, hr⟩ := bsRun_run h.sumcheckMessages
    (Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1) (aggLam cs h.lambdaGrindNonce).2 _ h1
  rw [Batch.batchRounds_run _ _ rfl] at hr
  have hr' : (Batch.rsRun h.sumcheckMessages (Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1)
      ⟨aggN cs h.lambdaGrindNonce, [], none⟩).1 = (aggRun cs h).1 := congrArg Prod.fst hr
  rw [hpow]
  simp only [hsq, hr']

/-! ## Absorbing whole blocks -/

/-- Absorbing four scalars on a full queue: one permutation, the four waiting. -/
theorem absorb4_full (s : Fs) (h : s.pend.length = 4) (a b c d : E) (t : ℕ) :
    s.absorbAll [a, b, c, d] t = ⟨s.perm, [(a, t), (b, t), (c, t), (d, t)]⟩ := by
  have h1 : s.absorb a t = ⟨s.perm, [(a, t)]⟩ := by
    simp [Fs.absorb, h, rateScalars]
  show (s.absorb a t).absorbAll [b, c, d] t = _
  rw [h1, absorbAll_short ⟨s.perm, [(a, t)]⟩ [b, c, d] t (by simp)]
  rfl

theorem absorbAll_append (s : Fs) (xs ys : List E) (t : ℕ) :
    s.absorbAll (xs ++ ys) t = (s.absorbAll xs t).absorbAll ys t := List.foldl_append ..

/-- The rate cells of four scalars of one tag: each scalar's two cells. -/
theorem rateOf_four (xs : List E) (t : ℕ) (h : xs.length = 4) :
    rateOf (xs.map (·, t)) = xs.flatMap fun x ↦ [x, word 0 t] := by
  rw [← tagRate_eq _ (by simp [h]), tagRate, List.flatMap_map, List.length_map, h]
  simp

/-- The states a chain of permutations writes from `S`, each taking a block of four scalars of
the tag `t` over the rate and the state before it: the last. -/
def blkChain (t : ℕ) (bs : List (List E)) (S : KeccakState) : KeccakState :=
  bs.foldl (fun S b ↦ (⟨S, b.map (·, t)⟩ : Fs).perm) S

/-- **Whole blocks absorbed**: from a sponge with four waiting scalars, absorbing the blocks `bs`
of four words and a last block of four permutes the waiting scalars, then each block
(`blkChain`), and leaves the last block waiting. -/
theorem absorb_blocks {last : List E} (hl : last.length = 4) (t : ℕ) :
    ∀ {bs : List (List E)} {st : Fs}, st.pend.length = 4 → (∀ b ∈ bs, b.length = 4) →
      st.absorbAll (bs.flatten ++ last) t = ⟨blkChain t bs st.perm, last.map (·, t)⟩
  | [], st, hp, _ => by
    obtain ⟨a, b, e, g, rfl⟩ : ∃ a b e g, last = [a, b, e, g] := by
      match last, hl with
      | [a, b, e, g], _ => exact ⟨a, b, e, g, rfl⟩
    rw [List.flatten_nil, List.nil_append, absorb4_full _ hp]
    simp only [blkChain, List.foldl_nil, List.map_cons, List.map_nil]
  | b :: bs, st, hp, hb => by
    obtain ⟨a0, a1, a2, a3, rfl⟩ : ∃ a0 a1 a2 a3, b = [a0, a1, a2, a3] := by
      match b, hb b List.mem_cons_self with
      | [a0, a1, a2, a3], _ => exact ⟨a0, a1, a2, a3, rfl⟩
    rw [List.flatten_cons, List.append_assoc, absorbAll_append, absorb4_full _ hp,
      absorb_blocks hl t (st := ⟨st.perm, [(a0, t), (a1, t), (a2, t), (a3, t)]⟩) rfl
        (fun b hb' ↦ hb b (List.mem_cons_of_mem _ hb'))]
    simp only [blkChain, List.foldl_cons, List.map_cons, List.map_nil]

/-- **A block's permutation as `vc` writes it**: the four scalars' rate cells, then the cells
`8..12` of the state before it. -/
theorem perm_block (S : KeccakState) (a b c e : E) (t : ℕ) :
    keccakF1600 (stateOfCells (cells13 (tagRate [(a, t), (b, t), (c, t), (e, t)] ++ capOf S)) false) =
      (⟨S, [a, b, c, e].map (·, t)⟩ : Fs).perm := by
  rw [tagRate_eq _ (by simp), ← permOf_carried]
  rfl

/-! ## A row of the sponge -/

/-- **The row at `p` carries the sponge `s`** with four waiting scalars: word `0` a pointer
naming its state (`fs_store`), words `1 .. 8` the scalars' rate cells (`fs_pack`). -/
def RowR (rd : Reader) (p : E) (s : Fs) : Prop :=
  s.pend.length = 4 ∧ (∃ q, LoadHolds rd p 0 q ∧ PtrOf rd q s.state) ∧
    ReadsAt rd (p * gen) (rateOf s.pend)

end
end LeanVM.Guest.Functions.Main
