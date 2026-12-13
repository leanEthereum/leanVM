/-
  Guest.Functions.KeccakGkr.LayerW

  What a `keccak_layer` specialization's relation establishes (`LayerW`), and that it is the
  layer's meaning: the specification's layer runs, and the next claim's record is written.
-/

module

import Guest.Functions.KeccakGkr.PackChain
public import Guest.Functions.KeccakGkr.Algebra
import Guest.Functions.KeccakGkr.LocalRounds
public import Guest.Functions.KeccakGkr.PackLoop
import Zkvm.Piop.Keccak.Rmfe

/-!
# A layer, from its facts

`LayerW` collects, for one reading of `keccak_layer`'s arguments (the claim `c`, the state `S`
its pointer names, the waiting word `w`), the facts its body gives: the product read, the
projection check, the squeeze after the product, the instance weights written, the pack rounds
(`packRunF`, `pack_chain`), the eleven position rounds, `t`, the final check, the squeeze `β`, the
address of a run of the state after it and the next claim's record. `layer_of_w` turns them into the
meaning: `layer_runsTo`, and the record of `layerClaim` (`batch_factor`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr
open Common

@[expose] public section

/-- The facts of a `keccak_layer` specialization's body, for one reading of its arguments. -/
structure LayerW (first : ℕ) (rd : Reader) (S : KeccakState) (cur out iota : E)
    (rets : List E) (c : KeccakClaim) (w : E) : Type where
  prod : List E
  hprodL : prod.length = productBits
  hprod : ReadsAt rd cur prod
  hproj : projectedOf c prod + iota * sumE c.mu = c.value
  nonce : E
  hnonce : LoadHolds rd cur productBits nonce
  hgrind : ((plainStart first S w).absorbAll prod dsObserve).GrindOk sGrindBits nonce
  hmuOut : ∀ i < 16, LoadHolds rd out (6 + i)
    ((keccakInstanceWeights (layerSq (plainStart first S w) prod nonce).1).getD i 0)
  hkapOut : LoadHolds rd out 1
    (sumE (keccakInstanceWeights (layerSq (plainStart first S w) prod nonce).1))
  pt : E
  msgsP : List (E × E)
  chs : List E
  hmPL : msgsP.length = c.point.length
  hmP : ReadsAt rd (cur * gen ^ (productBits + 1)) (msgsP.flatMap fun m ↦ [m.1, m.2])
  hchR : ReadsAt rd pt chs
  hchL : chs.length = c.point.length
  vL : E
  SL : KeccakState
  hpack : packRunF c.point msgsP (polyEval prod (layerSq (plainStart first S w) prod nonce).1)
    (layerSq (plainStart first S w) prod nonce).2 = ((vL, chs), ⟨SL, []⟩)
  msgs : List (E × E × E)
  hmsgsL : msgs.length = keccakLocalBits
  hmsgs : ReadsAt rd (cur * gen ^ (productBits + 1 + 2 * c.point.length))
    (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2])
  loc : E
  locPt : List E
  vR : E
  SR : KeccakState
  hlocal : localRunF msgs vL ⟨SL, []⟩ = ((locPt, vR), ⟨SR, []⟩)
  hloc : ReadsAt rd loc locPt
  t0 : E
  t1 : E
  t2 : E
  ht : ReadsAt rd (cur * gen ^ (productBits + 1 + 2 * c.point.length + 33)) [t0, t1, t2]
  hfin : dot ((eqKernel locPt).take keccakBits) c.weights *
    (sumE (keccakInstanceWeights (layerSq (plainStart first S w) prod nonce).1) * t0 +
      (sumE (keccakInstanceWeights (layerSq (plainStart first S w) prod nonce).1) + t1) * t2) = vR
  beta : E
  SB : KeccakState
  hbeta : ((⟨SR, []⟩ : Fs).absorbAll [t0, t1, t2] dsObserve).squeeze = (beta, ⟨SB, []⟩)
  tB : E
  htB : StateAt rd tB SB
  hout0 : LoadHolds rd out 0 (t0 + beta * (t1 + beta * t2))
  hout2 : LoadHolds rd out 2 pt
  hout4 : LoadHolds rd out 4 loc
  lo : E
  fl : E
  hout3 : LoadHolds rd out 3 lo
  hlanes : ReadsAt rd lo (lanesOut locPt beta)
  hout5 : LoadHolds rd out 5 fl
  hflips : ReadsAt rd fl (flipsOf (laterWeights (lanesOut locPt beta) (eqKernel (locPt.take 6))))
  hrets : rets = [tB, cur * gen ^ (productBits + 1 + 2 * c.point.length + 36)]

theorem lanesOut_length (loc : List E) (beta : E) : (lanesOut loc beta).length = 25 := by
  simp [lanesOut]

/-- **A layer, from its facts**. -/
theorem layer_of_w {first : ℕ} {rd : Reader} {S : KeccakState} {cur claim out iota : E}
    {rets : List E} {y step : ℕ} {c : KeccakClaim} {w : E}
    (hcr : ClaimRec rd (first = 1) claim c y) (hiota : iota = keccakIota (y + 3) step c)
    (W : LayerW first rd S cur out iota rets c w) :
    ∃ (xs : List E) (c' : KeccakClaim) (S' : KeccakState) (t' : E), ReadsAt rd cur xs ∧
      RunsTo (verifyKeccakLayer (y + 3) step c) (plainStart first S w) xs c' ⟨S', []⟩ ∧
      PtrOf rd t' S' ∧ ClaimRec rd false out c' y ∧ rets = [t', cur * gen ^ xs.length] := by
  obtain ⟨-, hptL, -, -, -, -, -⟩ := hcr
  have hP : layerPack c (plainStart first S w) W.prod W.nonce W.msgsP =
      ((W.vL, W.chs), ⟨W.SL, []⟩) := by
    rw [layerPack]; exact W.hpack
  have hL : layerLocal c (plainStart first S w) W.prod W.nonce W.msgsP W.msgs =
      ((W.locPt, W.vR), ⟨W.SR, []⟩) := by
    rw [layerLocal, hP]; exact W.hlocal
  have hB : layerBeta c (plainStart first S w) W.prod W.nonce W.msgsP W.msgs
      (W.t0, W.t1, W.t2) = (W.beta, ⟨W.SB, []⟩) := by
    rw [layerBeta, hL]; exact W.hbeta
  have hfin : LayerFinal c (plainStart first S w) W.prod W.nonce W.msgsP W.msgs
      (W.t0, W.t1, W.t2) := by
    unfold LayerFinal
    rw [hL]
    exact W.hfin
  have hrun := layer_runsTo (y + 3) step c (plainStart first S w) W.prod
    W.hprodL W.nonce W.hgrind W.msgsP W.hmPL W.msgs W.hmsgsL (W.t0, W.t1, W.t2)
    (by rw [← hiota]; exact W.hproj) hfin
  rw [hB] at hrun
  have hlocL : W.locPt.length = 11 := by
    have := localRunF_length W.msgs W.vL ⟨W.SL, []⟩
    rw [W.hlocal, W.hmsgsL] at this
    exact this
  refine ⟨_, _, W.SB, W.tB, ?_, hrun, W.htB.ptrOf, ?_, ?_⟩
  · simp only [List.append_assoc]
    rw [readsAt_append, readsAt_append, readsAt_append, readsAt_append, W.hprodL,
      List.length_singleton, flatMap_pairs_length, W.hmPL, flatMap_triples_length, W.hmsgsL]
    refine ⟨W.hprod, fun k hk => ?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      rw [loadHolds_mul_gen_pow]
      exact W.hnonce
    · rw [mul_assoc, ← pow_add]
      exact W.hmP
    · rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add, ← Nat.add_assoc]
      exact W.hmsgs
    · rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add, mul_assoc, ← pow_add,
        show productBits + (1 + (2 * c.point.length + 3 * keccakLocalBits)) =
          productBits + 1 + 2 * c.point.length + 33 by
          show 47 + (1 + (2 * c.point.length + 3 * 11)) = 47 + 1 + 2 * c.point.length + 33; ring]
      exact W.ht
  · simp only [ClaimRec, layerClaim, hP, hL, hB, Bool.false_eq_true, ↓reduceIte]
    refine ⟨keccakInstanceWeights_length _, by rw [W.hchL, hptL], W.hout0, W.hkapOut, W.hmuOut,
      ⟨W.pt, W.hout2, W.hchR⟩, W.lo, lanesOut W.locPt W.beta, W.hout3, W.hlanes,
      lanesOut_length _ _, W.loc, W.fl, W.locPt, W.hout4, hlocL, W.hloc, W.hout5, ?_, ?_⟩
    · have := W.hflips
      rwa [laterWeights, ← batch_factor W.locPt hlocL W.beta] at this
    · rw [laterWeights, ← batch_factor W.locPt hlocL W.beta]
  · have e : ∀ l : ℕ, l = productBits + 1 + 2 * c.point.length + 36 →
        rets = [W.tB, cur * gen ^ l] := fun l hl ↦ hl ▸ W.hrets
    refine e _ ?_
    simp only [List.length_append, List.length_cons, List.length_nil, W.hprodL,
      flatMap_pairs_length, W.hmPL, flatMap_triples_length, W.hmsgsL,
      show keccakLocalBits = 11 from rfl]

end
end LeanVM.Guest.Functions.VerifySub
