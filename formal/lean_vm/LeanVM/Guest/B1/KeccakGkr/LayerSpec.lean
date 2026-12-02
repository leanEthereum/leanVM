/-
  LeanVM.Guest.B1.KeccakGkr.LayerSpec

  `verifyKeccakLayer` as a run on the carried sponge: its rounds as pure functions of the
  sponge and the stream words, and the layer's run once its two checks hold.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.Lib
public import LeanVM.Guest.B1.Common.Run
public import LeanVM.Protocol.Verifier.KeccakPack

/-!
# A layer on the carried sponge

The specification's layer (`verifyKeccakLayer`) reads the product polynomial, checks the
projection, grinds `grindingBits (productBits - 1) = 6` bits (`sGrindBits`) and samples `s`, runs
the pack rounds (`keccakPackRounds`, each grinding `grindBits3 = 2` bits) and the eleven rounds
over the bit position (`sumcheck _ 4`, each grinding `grindBits3`), reads `t`, checks the final
claim, grinds `grindBits2 = 1` bit and samples `β`. Each grind's nonce is the stream word after
what it follows. On the sponge the guest carries (`Fs`, `RunsTo`, B1-a's `Common/Run`):

* `packRunF`: `keccakPackRounds` as a function of the round messages `(g₁, g₂, n)`;
* `localRunF`: `sumcheck _ 4 (replicate n none)` as a function of the messages `(c₀, c₂, c₃, n)`;
* `projectedOf`: the layer's projection of the product;
* `layer_runsTo`: the layer runs, reading the product, the nonces, the messages and `t`, once its
  two checks and its grinds hold, to the claim `layerClaim`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The bits of the grind before `s`: the product polynomial has degree `productBits - 1`. -/
abbrev sGrindBits : ℕ := grindingBits (productBits - 1)

theorem sGrindBits_eq : sGrindBits = 6 := by decide

/-- The grind before the segment and the lanes: `grindingBits (keccakSegmentBits +
keccakLaneBits)`, `KECCAK_SEG_GRIND_BITS`. -/
abbrev segGrindBits : ℕ := grindingBits (keccakSegmentBits + keccakLaneBits)

theorem segGrindBits_eq : segGrindBits = 3 := by decide

/-! ## Checks -/

theorem runsTo_require {c : Prop} [Decidable c] (h : c) (s : Fs) :
    RunsTo (VerifierProgram.require c) s [] () s := by
  simp only [VerifierProgram.require, h, ↓reduceIte]
  exact runsTo_ret () s

theorem grindWords_pos {bits : ℕ} (hb : bits ≠ 0) (n : E) : grindWords bits n = [n] := by
  simp [grindWords, hb]

/-! ## The pack rounds -/

/-- `keccakPackRounds` on the carried sponge, round `i` reading `(g₁, g₂, n)`: the normalized
value, challenges and sponge after them. -/
def packRunF : List E → List (E × E × E) → E → Fs → (E × List E) × Fs
  | r :: rs, (g1, g2, n) :: ms, v, s =>
    let q := (s.absorbAll [g1, g2] dsObserve).grindSqueeze grindBits3 n
    let res := packRunF rs ms (polyEval [v + r * sumE [g1, g2], g1, g2] q.1) q.2
    ((res.1.1, q.1 :: res.1.2), res.2)
  | _, _, v, s => ((v, []), s)

/-- A pack round as reads, a grind then a challenge (`grindSample`), and the rest. -/
theorem keccakPackRounds_cons_eq (r : E) (rs : List E) (v : E) : keccakPackRounds (r :: rs) v =
    (VerifierProgram.readScalars 2).bind fun t ↦ (grindSample grindBits3).bind fun y ↦
      (keccakPackRounds rs (polyEval ((v + r * sumE t) :: t) y)).bind fun x ↦
        VerifierProgram.ret (x.1, y :: x.2) := by
  rw [show keccakPackRounds (r :: rs) v = (sumcheckRoundPoly 3 v (some r) >>= fun message ↦
      VerifierProgram.sampleChallenge >>= fun challenge ↦
        keccakPackRounds rs (polyEval message challenge) >>= fun x ↦
          (pure (x.1, challenge :: x.2) : VerifierProgram (E × List E))) from rfl]
  simp only [sumcheckRoundPoly, grindSample, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

theorem runsTo_packRounds :
    ∀ (rs : List E) (ms : List (E × E × E)) (v : E) (s : Fs), ms.length = rs.length →
      GrindsOk grindBits3 (grinds2 ms) s →
      RunsTo (keccakPackRounds rs v) s (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2])
        (packRunF rs ms v s).1 (packRunF rs ms v s).2
  | [], [], v, s, _, _ => runsTo_ret _ _
  | r :: rs, (g1, g2, n) :: ms, v, s, h, hg => by
    obtain ⟨hok, hg'⟩ := hg
    set s1 := s.absorbAll [g1, g2] dsObserve with hs1
    have hgs := runsTo_grindSample grindBits3 s1 n hok
    rw [grindWords_pos (by rw [grindBits3_eq]; decide)] at hgs
    have hrest := runsTo_packRounds rs ms
      (polyEval [v + r * sumE [g1, g2], g1, g2] (s1.grindSqueeze grindBits3 n).1)
      (s1.grindSqueeze grindBits3 n).2 (by simpa using h) hg'
    have e := keccakPackRounds_cons_eq r rs v
    rw [e]
    have h3 := hrest.bind (f := fun x ↦ (VerifierProgram.ret (x.1, (s1.grindSqueeze grindBits3 n).1 :: x.2) :
      VerifierProgram (E × List E))) (runsTo_ret _ _)
    have h4 := hgs.bind (f := fun y ↦ (keccakPackRounds rs (polyEval ((v + r * sumE [g1, g2]) ::
      [g1, g2]) y)).bind fun x ↦ VerifierProgram.ret (x.1, y :: x.2)) h3
    have h5 := (runsTo_readN s [g1, g2]).bind (f := fun t ↦ (grindSample grindBits3).bind fun y ↦
      (keccakPackRounds rs (polyEval ((v + r * sumE t) :: t) y)).bind fun x ↦
        VerifierProgram.ret (x.1, y :: x.2)) h4
    refine h5.of_eq rfl (by simp) ?_ rfl
    simp only [packRunF, ← hs1]
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h

/-! ## Plain rounds of degree three -/

/-- `sumcheck v 4 (replicate n none)` on the carried sponge, round `i` reading
`(c₀, c₂, c₃, n)`: the challenges and final value, and the sponge after them. -/
def localRunF : List (E × E × E × E) → E → Fs → (List E × E) × Fs
  | [], v, s => (([], v), s)
  | (c0, c2, c3, n) :: ms, v, s =>
    let q := (s.absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n
    let res := localRunF ms (polyEval [c0, v + sumE [c2, c3], c2, c3] q.1) q.2
    ((q.1 :: res.1.1, res.1.2), res.2)

/-- A position round as reads, a grind then a challenge (`grindSample`), and the rest. -/
theorem sumcheck4_cons_eq (v : E) (n : ℕ) : sumcheck v 4 (List.replicate (n + 1) none) =
    VerifierProgram.readScalar.bind fun c ↦ (VerifierProgram.readScalars 2).bind fun t ↦
      (grindSample grindBits3).bind fun y ↦
        (sumcheck (polyEval (c :: (v + sumE t) :: t) y) 4
          (List.replicate n none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2) := by
  simp only [List.replicate_succ, sumcheck, sumcheckRoundPoly, grindSample,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

theorem runsTo_sumcheck4 :
    ∀ (ms : List (E × E × E × E)) (v : E) (s : Fs), GrindsOk grindBits3 (grinds3 ms) s →
      RunsTo (sumcheck v 4 (List.replicate ms.length none)) s
        (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) (localRunF ms v s).1
          (localRunF ms v s).2
  | [], v, s, _ => runsTo_ret _ _
  | (c0, c2, c3, n) :: ms, v, s, hg => by
    obtain ⟨hok, hg'⟩ := hg
    set s1 := s.absorbAll [c0, c2, c3] dsObserve with hs1
    have hgs := runsTo_grindSample grindBits3 s1 n hok
    rw [grindWords_pos (by rw [grindBits3_eq]; decide)] at hgs
    have hrest := runsTo_sumcheck4 ms
      (polyEval [c0, v + sumE [c2, c3], c2, c3] (s1.grindSqueeze grindBits3 n).1)
      (s1.grindSqueeze grindBits3 n).2 hg'
    have e := sumcheck4_cons_eq v ms.length
    rw [show ((c0, c2, c3, n) :: ms).length = ms.length + 1 from rfl]
    rw [e]
    have h3 := hrest.bind (f := fun p ↦ (VerifierProgram.ret ((s1.grindSqueeze grindBits3 n).1 ::
      p.1, p.2) : VerifierProgram (List E × E))) (runsTo_ret _ _)
    have h4 := hgs.bind (f := fun y ↦ (sumcheck (polyEval (c0 :: (v + sumE [c2, c3]) :: [c2, c3]) y)
      4 (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h3
    have h5 := (runsTo_readN (s.absorb c0 dsObserve) [c2, c3]).bind (f := fun t ↦
      (grindSample grindBits3).bind fun y ↦ (sumcheck (polyEval (c0 :: (v + sumE t) :: t) y) 4
        (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h4
    have h6 := (runsTo_readE s c0).bind (f := fun c ↦ (VerifierProgram.readScalars 2).bind fun t ↦
      (grindSample grindBits3).bind fun y ↦ (sumcheck (polyEval (c :: (v + sumE t) :: t) y) 4
        (List.replicate ms.length none)).bind fun p ↦ VerifierProgram.ret (y :: p.1, p.2)) h5
    refine h6.of_eq rfl (by simp) ?_ rfl
    simp only [localRunF, ← hs1]

/-! ## The layer -/

theorem RunsTo.bind_nil {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {s s1 s2 :
    Fs} {ys : List E}
    {a : α} {b : β} (h1 : RunsTo p s [] a s1) (h2 : RunsTo (f a) s1 ys b s2) :
    RunsTo (p >>= f) s ys b s2 := by
  simpa using h1.bind h2

/-- Runs of `m >>= g`, then of `f`, are a run of `m >>= fun x ↦ g x >>= f`. -/
theorem RunsTo.bind_assoc' {α β γ : Type} {m : VerifierProgram α} {g : α → VerifierProgram β}
    {f : β → VerifierProgram γ} {s s1 s2 : Fs} {xs ys : List E} {a : β} {b : γ}
    (h1 : RunsTo (m >>= g) s xs a s1) (h2 : RunsTo (f a) s1 ys b s2) :
    RunsTo (m >>= fun x ↦ g x >>= f) s (xs ++ ys) b s2 := by
  have := h1.bind h2
  rwa [bind_assoc] at this

/-- The projection of the product onto the claim's instance weights. -/
def projectedOf (c : KeccakClaim) (product : List E) : E :=
  sumE ((List.range productBits).map fun b ↦
    sumE ((List.zip c.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit b then some m else none) * product.getD b 0)

/-- The grind and the squeeze after the product, on the nonce `n`: `s`, and the sponge. -/
def layerSq (s0 : Fs) (product : List E) (n : E) : E × Fs :=
  (s0.absorbAll product dsObserve).grindSqueeze sGrindBits n

/-- The pack rounds from the product's value at `s`. -/
def layerPack (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E)
    (packMsgs : List (E × E × E)) : (E × List E) × Fs :=
  packRunF c.point packMsgs (polyEval product (layerSq s0 product n).1) (layerSq s0 product n).2

/-- The rounds over the bit position. -/
def layerLocal (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E)
    (packMsgs : List (E × E × E)) (localMsgs : List (E × E × E × E)) : (List E × E) × Fs :=
  localRunF localMsgs (layerPack c s0 product n packMsgs).1.1 (layerPack c s0 product n packMsgs).2

/-- The sponge after `t`, before `β`'s grind. -/
def layerTs (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E) (packMsgs : List (E × E × E))
    (localMsgs : List (E × E × E × E)) (t : E × E × E) : Fs :=
  (layerLocal c s0 product n packMsgs localMsgs).2.absorbAll [t.1, t.2.1, t.2.2] dsObserve

/-- The grind after `t` on the nonce `nb`, and the squeeze: `β`, and the sponge. -/
def layerBeta (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E) (packMsgs : List (E × E × E))
    (localMsgs : List (E × E × E × E)) (t : E × E × E) (nb : E) : E × Fs :=
  (layerTs c s0 product n packMsgs localMsgs t).grindSqueeze grindBits2 nb

/-- The final check of a layer. -/
def LayerFinal (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E)
    (packMsgs : List (E × E × E)) (localMsgs : List (E × E × E × E)) (t : E × E × E) : Prop :=
  let kappa := sumE (keccakInstanceWeights (layerSq s0 product n).1)
  dot ((eqKernel (layerLocal c s0 product n packMsgs localMsgs).1.1).take keccakBits)
        c.weights * (kappa * t.1 + (kappa + t.2.1) * t.2.2) =
    (layerLocal c s0 product n packMsgs localMsgs).1.2

/-- A layer's grinds pass: before `s`, in the pack and position rounds, and before `β`. -/
def LayerGrinds (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E)
    (packMsgs : List (E × E × E)) (localMsgs : List (E × E × E × E)) (t : E × E × E) (nb : E) :
    Prop :=
  (s0.absorbAll product dsObserve).GrindOk sGrindBits n ∧
    GrindsOk grindBits3 (grinds2 packMsgs) (layerSq s0 product n).2 ∧
    GrindsOk grindBits3 (grinds3 localMsgs) (layerPack c s0 product n packMsgs).2 ∧
    (layerTs c s0 product n packMsgs localMsgs t).GrindOk grindBits2 nb

/-- The claim a layer returns. -/
def layerClaim (c : KeccakClaim) (s0 : Fs) (product : List E) (n : E)
    (packMsgs : List (E × E × E)) (localMsgs : List (E × E × E × E)) (t : E × E × E) (nb : E) :
    KeccakClaim :=
  let beta := (layerBeta c s0 product n packMsgs localMsgs t nb).1
  let eq := eqKernel (layerLocal c s0 product n packMsgs localMsgs).1.1
  ⟨t.1 + beta * (t.2.1 + beta * t.2.2), keccakInstanceWeights (layerSq s0 product n).1,
    (layerPack c s0 product n packMsgs).1.2,
    keccakLinearTranspose ((List.range keccakBits).map fun j ↦
      eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0))⟩

/-- **A layer on the carried sponge**: once the projection check, the final check and the grinds
hold, the layer reads the product, the nonce, the pack and position rounds' messages, `t` and
`β`'s nonce, and returns `layerClaim`. -/
theorem layer_runsTo (logSteps step : ℕ) (c : KeccakClaim) (s0 : Fs) (product : List E)
    (hp : product.length = productBits) (n : E) (packMsgs : List (E × E × E))
    (hpm : packMsgs.length = c.point.length) (localMsgs : List (E × E × E × E))
    (hlm : localMsgs.length = keccakLocalBits) (t : E × E × E) (nb : E)
    (hg : LayerGrinds c s0 product n packMsgs localMsgs t nb)
    (hproj : projectedOf c product + keccakIota logSteps step c * sumE c.mu = c.value)
    (hfin : LayerFinal c s0 product n packMsgs localMsgs t) :
    RunsTo (verifyKeccakLayer logSteps step c) s0
      (product ++ [n] ++ packMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++
        localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ++ [t.1, t.2.1, t.2.2] ++ [nb])
      (layerClaim c s0 product n packMsgs localMsgs t nb)
      (layerBeta c s0 product n packMsgs localMsgs t nb).2 := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  have r1 : RunsTo (VerifierProgram.readScalars productBits) s0 product product (s0.absorbAll product dsObserve) :=
    hp ▸ runsTo_readN s0 product
  have r2 := runsTo_grindSample sGrindBits (s0.absorbAll product dsObserve) n g1
  rw [grindWords_pos (by rw [sGrindBits_eq]; decide)] at r2
  have r3 := runsTo_packRounds c.point packMsgs (polyEval product (layerSq s0 product n).1)
    (layerSq s0 product n).2 hpm g2
  have r4 := runsTo_sumcheck4 localMsgs (layerPack c s0 product n packMsgs).1.1
    (layerPack c s0 product n packMsgs).2 g3
  rw [hlm] at r4
  have r5 := runsTo_readN (layerLocal c s0 product n packMsgs localMsgs).2 [t.1, t.2.1, t.2.2]
  have r6 := runsTo_grindSample grindBits2 (layerTs c s0 product n packMsgs localMsgs t) nb g4
  rw [grindWords_pos (by rw [grindBits2_eq]; decide)] at r6
  simp only [List.append_assoc]
  rw [verifyKeccakLayer_packed]
  unfold verifyKeccakLayerPacked
  refine RunsTo.bind r1 ?_
  refine RunsTo.bind_nil (runsTo_require hproj _) ?_
  refine RunsTo.bind_assoc' (m := VerifierProgram.grindProofOfWork (grindingBits (productBits - 1)))
    (g := fun _ ↦ VerifierProgram.sampleChallenge) r2 ?_
  refine RunsTo.bind r3 ?_
  refine RunsTo.bind r4 ?_
  refine RunsTo.bind r5 ?_
  refine RunsTo.bind_nil (runsTo_require ?_ _) ?_
  · exact hfin
  rw [show [nb] = [nb] ++ [] from rfl]
  refine RunsTo.bind_assoc' (m := VerifierProgram.grindProofOfWork (grindingBits 2))
    (g := fun _ ↦ VerifierProgram.sampleChallenge) r6 ?_
  exact runsTo_ret _ _

end
end LeanVM.Guest.B1.VerifySub
