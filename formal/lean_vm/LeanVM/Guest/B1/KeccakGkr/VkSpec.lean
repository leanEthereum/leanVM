/-
  LeanVM.Guest.B1.KeccakGkr.VkSpec

  `verifyKeccak` as a run on the carried sponge, from its parts.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerSpec
public import LeanVM.Protocol.Keccak.SlotWeights
import LeanVM.Protocol.Keccak.Rounds

/-!
# `verify_keccak`'s specification on the carried sponge

* `runsTo_sumcheck3`: `sumcheck v 3 (replicate n none)` is `plainRun` (`keccak_plain_rounds`),
  each round's grind passing;
* `runsTo_grindSample1`: the grind before the segment, then its one challenge;
* `runsTo_keccakLayers`: the layers, one after the other;
* `vk_runsTo`: `verifyKeccak` runs, reading the segment's nonce, the committed outputs' value, the
  layers' words, the three openings' rounds, the word and the slices, once its two checks and
  its grinds hold.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr


@[expose] public section

/-- A plain round as reads, a grind then a challenge (`grindSample`), and the rest. -/
theorem sumcheck3_cons_eq (v : E) (n : ℕ) : sumcheck v 3 (List.replicate (n + 1) none) =
    VerifierProgram.readScalar.bind fun c ↦ (VerifierProgram.readScalars 1).bind fun t ↦
      (grindSample grindBits2).bind fun y ↦
        (sumcheck (polyEval (c :: (v + sumE t) :: t) y) 3
          (List.replicate n none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2) := by
  simp only [List.replicate_succ, sumcheck, sumcheckRoundPoly, grindSample,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **Plain rounds of degree two** are `plainRun`, once their grinds pass. -/
theorem runsTo_sumcheck3 :
    ∀ (ms : List (E × E × E)) (v : E) (s : Fs), GrindsOk grindBits2 (grinds2 ms) s →
      RunsTo (sumcheck v 3 (List.replicate ms.length none)) s
        (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2])
        ((plainRun ms v s).1, (plainRun ms v s).2.1) (plainRun ms v s).2.2
  | [], v, s, _ => runsTo_ret _ _
  | (c0, c2, n) :: ms, v, s, hg => by
    obtain ⟨hok, hg'⟩ := hg
    set s1 := s.absorbAll [c0, c2] dsObserve with hs1
    have hgs := runsTo_grindSample grindBits2 s1 n hok
    rw [grindWords_pos (by rw [grindBits2_eq]; decide)] at hgs
    have hev : ∀ y : E, polyEval [c0, v + sumE [c2], c2] y = c0 + y * ((v + c2) + y * c2) := by
      intro y; simp [polyEval, sumE]; ring
    have hrest := runsTo_sumcheck3 ms (c0 + (s1.grindSqueeze grindBits2 n).1 *
      ((v + c2) + (s1.grindSqueeze grindBits2 n).1 * c2)) (s1.grindSqueeze grindBits2 n).2 hg'
    have e := sumcheck3_cons_eq v ms.length
    rw [show ((c0, c2, n) :: ms).length = ms.length + 1 from rfl]
    rw [e]
    rw [← hev] at hrest
    have h3 := hrest.bind (f := fun p ↦ (VerifierProgram.ret ((s1.grindSqueeze grindBits2 n).1 ::
      p.1, p.2) : VerifierProgram (List E × E))) (runsTo_ret _ _)
    have h4 := hgs.bind (f := fun y ↦ (sumcheck (polyEval (c0 :: (v + sumE [c2]) :: [c2]) y)
      3 (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h3
    have h5 := (runsTo_readN (s.absorb c0 dsObserve) [c2]).bind (f := fun t ↦
      (grindSample grindBits2).bind fun y ↦ (sumcheck (polyEval (c0 :: (v + sumE t) :: t) y) 3
        (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h4
    have h6 := (runsTo_readE s c0).bind (f := fun c ↦ (VerifierProgram.readScalars 1).bind fun t ↦
      (grindSample grindBits2).bind fun y ↦ (sumcheck (polyEval (c :: (v + sumE t) :: t) y) 3
        (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h5
    refine h6.of_eq rfl (by simp) ?_ ?_
    · simp only [plainRun, ← hs1, hev]
    · simp only [plainRun, ← hs1, hev]

/-- **A grind, then one challenge** (`sampleChallenges 1`), then the rest. -/
theorem runsTo_grindSample1 {α : Type} (b : ℕ) (K : List E → VerifierProgram α) {s : Fs} {n : E}
    (hok : s.GrindOk b n) {ys : List E} {a : α} {s2 : Fs}
    (hK : RunsTo (K [(s.grindSqueeze b n).1]) (s.grindSqueeze b n).2 ys a s2) :
    RunsTo (VerifierProgram.grindProofOfWork b >>= fun _ ↦ VerifierProgram.sampleChallenges 1 >>= K)
      s (grindWords b n ++ ys) a s2 := by
  have e : (VerifierProgram.grindProofOfWork b >>= fun _ ↦ VerifierProgram.sampleChallenges 1 >>= K) =
      grindSample b >>= fun x ↦ K [x] := by
    simp only [grindSample, VerifierProgram.sampleChallenges, VerifierProgram.bind_eq,
      VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  rw [e]
  exact (runsTo_grindSample b s n hok).bind hK

/-- **The layers**, one after the other. -/
theorem runsTo_keccakLayers_cons {L a : ℕ} {rest : List ℕ} {c c' c'' : KeccakClaim}
    {s s' s'' : Fs} {xs ys : List E} (h1 : RunsTo (verifyKeccakLayer L a c) s xs c' s')
    (h2 : RunsTo (keccakLayers L rest c') s' ys c'' s'') :
    RunsTo (keccakLayers L (a :: rest) c) s (xs ++ ys) c'' s'' :=
  h1.bind (f := fun c ↦ keccakLayers L rest c) h2

theorem runsTo_keccakLayers_nil (L : ℕ) (c : KeccakClaim) (s : Fs) :
    RunsTo (keccakLayers L [] c) s [] c s := runsTo_ret _ _

/-- The first claim (`keccakFirstClaim`): the committed outputs' part and the last
segment's, the instance weights at the low coordinates, the point, a word's position weights. -/
def vkFirst (inst outs : List E) (committed : E) (seg rl : List E) : KeccakClaim :=
  ⟨committed + (eqKernel seg).getD (keccakSegments - 1) 0 * dot ((eqKernel rl).take 25) outs,
    eqKernel (inst.take 4), inst.drop 4 ++ seg,
    (List.range keccakBits).map fun j ↦ (eqKernel rl).getD (j / 64) 0 * eOfNat (2 ^ (j % 64))⟩

theorem keccakSegments_eq : keccakSegments = 2 := rfl
theorem keccakSegmentBits_eq : keccakSegmentBits = 1 := by decide
theorem qkeccakSlotBits_eq' : qkeccakSlotBits = 6 := by decide

/-- `verifyKeccak` with its shape check passed and its two segments' branches taken. -/
theorem verifyKeccak_body (τ : ℕ) (inst outs : List E)
    (hs : inst.length = τ ∧ outs.length = keccakStateLanes ∧ 4 ≤ τ) :
    verifyKeccak τ inst outs =
      (VerifierProgram.grindProofOfWork segGrindBits >>= fun _ ↦
        VerifierProgram.sampleChallenges 1 >>= fun seg ↦ VerifierProgram.sampleChallenges keccakLaneBits >>= fun rl ↦
        VerifierProgram.readScalar >>= fun committed ↦
        keccakLayers τ (List.range keccakDepth) (vkFirst inst outs committed seg rl) >>= fun claim ↦
        keccakOpen τ (vkFirst inst outs committed seg rl) 1 1 committed >>= fun o ↦
        VerifierProgram.readScalar >>= fun word ↦ VerifierProgram.require (o.2.1.headD 0 * word =
            o.2.2) >>= fun _ ↦
        sumcheck claim.value 3 (List.replicate 4 none) >>= fun x ↦
        keccakOpen τ claim 0 2 x.2 >>= fun y ↦ VerifierProgram.readScalars kBits >>= fun slices ↦
        VerifierProgram.require (multilinearEval claim.mu x.1 * dot y.2.1 slices = y.2.2) >>=
            fun _ ↦
        (pure ([⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ o.1, word⟩], x.1 ++ claim.point.take (τ - 4) ++ y.1,
          slices) : VerifierProgram (List ColumnClaim × List E × List E))) := by
  unfold verifyKeccak
  rw [show VerifierProgram.require (inst.length = τ ∧ outs.length = keccakStateLanes ∧ 4 ≤ τ) =
    VerifierProgram.ret () from ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  rfl

/-- **`verifyKeccak` on the carried sponge**: it ends with the 64 slices absorbed,
a full queue. -/
theorem vk_runsTo (τ : ℕ) (inst outs : List E)
    (hshape : inst.length = τ ∧ outs.length = keccakStateLanes ∧ 4 ≤ τ) {s0 s1 s2 s3 s4 s5 s6 : Fs}
    {rl : List E} {sg0 n committed word valO valL valI : E} {claim : KeccakClaim}
    {xsL slotO low slotI slices : List E} {mO mI mS : List (E × E × E)}
    (hg : s0.GrindOk segGrindBits n) (h1 : s0.grindSqueeze segGrindBits n = (sg0, s1))
    (h2 : s1.squeezeN keccakLaneBits = (rl, s2))
    (hL : RunsTo (keccakLayers τ (List.range keccakDepth) (vkFirst inst outs committed [sg0] rl))
      (s2.absorb committed dsObserve) xsL claim s3)
    (hmO : mO.length = 6) (hgO : GrindsOk grindBits2 (grinds2 mO) s3)
    (hO : plainRun mO committed s3 = (slotO, valO, s4))
    (hw : ((foldAll slotO (keccakSlotWeights τ (vkFirst inst outs committed [sg0] rl) 1 1)).headD
      []).headD 0 * word = valO)
    (hmI : mI.length = 4) (hgI : GrindsOk grindBits2 (grinds2 mI) (s4.absorb word dsObserve))
    (hI : plainRun mI claim.value (s4.absorb word dsObserve) = (low, valL, s5))
    (hmS : mS.length = 6) (hgS : GrindsOk grindBits2 (grinds2 mS) s5)
    (hS : plainRun mS valL s5 = (slotI, valI, s6))
    (hsl : slices.length = 64)
    (hfin : multilinearEval claim.mu low *
      dot ((foldAll slotI (keccakSlotWeights τ claim 0 2)).headD []) slices = valI) :
    RunsTo (verifyKeccak τ inst outs) s0
      ([n] ++ [committed] ++ xsL ++ mO.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [word] ++
        mI.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ mS.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
        slices)
      ([⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ slotO, word⟩], low ++ claim.point.take (τ - 4) ++
        slotI, slices) (s6.absorbAll slices dsObserve) := by
  have r2 := runsTo_sampleN keccakLaneBits s1
  rw [h2] at r2
  have r3 := runsTo_readE s2 committed
  have rO := runsTo_sumcheck3 mO committed s3 hgO
  rw [hmO, hO] at rO
  have rw' := runsTo_readE s4 word
  have rI := runsTo_sumcheck3 mI claim.value (s4.absorb word dsObserve) hgI
  rw [hmI, hI] at rI
  have rS := runsTo_sumcheck3 mS valL s5 hgS
  rw [hmS, hS] at rS
  have rsl := runsTo_readN s6 slices
  rw [hsl] at rsl
  have rO' : RunsTo (keccakOpen τ (vkFirst inst outs committed [sg0] rl) 1 1 committed) s3
      (mO.flatMap fun m ↦ [m.1, m.2.1, m.2.2])
      (slotO, (foldAll slotO (keccakSlotWeights τ (vkFirst inst outs committed [sg0] rl) 1 1)).headD [],
        valO) s4 := by
    rw [keccakOpen_eq, qkeccakSlotBits_eq']
    refine (rO.bind (f := fun x ↦ VerifierProgram.ret (x.1, (foldAll x.1
      (keccakSlotWeights τ (vkFirst inst outs committed [sg0] rl) 1 1)).headD [], x.2))
      (runsTo_ret _ _)).of_eq rfl ?_ rfl rfl
    simp
  have rS' : RunsTo (keccakOpen τ claim 0 2 valL) s5 (mS.flatMap fun m ↦ [m.1, m.2.1, m.2.2])
      (slotI, (foldAll slotI (keccakSlotWeights τ claim 0 2)).headD [], valI) s6 := by
    rw [keccakOpen_eq, qkeccakSlotBits_eq']
    refine (rS.bind (f := fun x ↦ VerifierProgram.ret (x.1, (foldAll x.1
      (keccakSlotWeights τ claim 0 2)).headD [], x.2)) (runsTo_ret _ _)).of_eq rfl ?_ rfl rfl
    simp
  rw [verifyKeccak_body τ inst outs hshape]
  have hn : grindWords segGrindBits n = [n] := grindWords_pos (by rw [segGrindBits_eq]; decide) n
  refine RunsTo.of_eq (xs := grindWords segGrindBits n ++ ([committed] ++ (xsL ++
    (mO.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ ([word] ++ (mI.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
    (mS.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ (slices ++ []))))))))
    ?main rfl ?hx rfl rfl
  case main =>
    refine runsTo_grindSample1 segGrindBits _ hg ?_
    rw [h1]
    refine RunsTo.bind_nil r2 ?_
    refine RunsTo.bind r3 ?_
    refine RunsTo.bind hL ?_
    refine RunsTo.bind rO' ?_
    refine RunsTo.bind rw' ?_
    refine RunsTo.bind_nil (runsTo_require hw _) ?_
    refine RunsTo.bind rI ?_
    refine RunsTo.bind rS' ?_
    refine RunsTo.bind rsl ?_
    refine RunsTo.bind_nil (runsTo_require hfin _) ?_
    exact runsTo_ret _ _
  case hx => simp [hn]

end
end LeanVM.Guest.B1.VerifySub
