module

public import LeanVM.Pcs.Sound.Seedings
public import LeanVM.Pcs.Sound.VerifierReal
public import LeanVM.Pcs.Sound.VerifierCost
public import LeanVM.Protocol.Compile.Rom.RunBind

/-!
# What an accepted opening says of the log

The verifier of an opening (`pcsV`), every query answered by a log `ℓ`
(`Compile.Rom.lookImpl`), is the verifier with the log's SHAKE256-320, Keccak-256 and permutation
answers (`pcsV_look`). If it accepts (`accepts_of_verifyWithHash`):

* the shape has levels;
* the log answers the out-of-domain point of the commitment's root, the `n` Keccak-256 calls of
  `oodPointWithHash`: it is the point `partialPoint` reads off the log, complete
  (`partialPoint_of_oodPoint`), and it is the point of any table that the log's entries of 55
  bytes follow (`eq_oodAt_of_pointAt`);
* the log answers the claim's hash and the seed's permutation;
* the run of `verifyWhir` from the seed and the commitment's root accepts, and so does, with its
  extracted history from any history, the opening that returns its trace and then `true`
  (`xrunC_of_verifyWhir`): the program the certificate is about.

`pcsV_queries`: the verifier makes at most `verifierCallBound` queries, each costing at least one
permutation call (`pcsV_cost`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-! ## The verifier under a log -/

/-- **The verifier with every query answered by a log** is the verifier with the log's
SHAKE256-320 answers on messages, its Keccak-256 answers and its permutation answers. -/
theorem pcsV_look (ℓ : Rom.Log 5) (a : ExtractionInput) :
    simulateQ (lookImpl ℓ) (pcsV a) =
      verifyWithHash (m := Option) (kit.hashAt ℓ) (keccakOf (Rom.lookL ℓ)) (lookF ℓ) a.shape
        a.commitment a.claim a.proof := by
  have hS : (fun x ↦ simulateQ (lookImpl ℓ) (callShake x)) = kit.hashAt ℓ := by
    funext x
    simp only [callShake, callHash, simulateQ_spec_query]
    rfl
  have hK : (fun x ↦ simulateQ (lookImpl ℓ) (callKeccak x)) = keccakOf (Rom.lookL ℓ) := by
    funext x
    simp only [callKeccak, callHash, simulateQ_map, simulateQ_spec_query]
    rfl
  have hF : (fun s ↦ simulateQ (lookImpl ℓ) (callPermutation s)) = lookF ℓ := by
    funext s
    simp only [callPermutation, simulateQ_spec_query]
    rfl
  rw [pcsV, verifyWithHash_natural (fun {_} ↦ simulateQ (lookImpl ℓ))
    (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), hS, hK, hF]

/-- The tree of the first level of a shape has `rootHeight` levels. -/
theorem levelHeight_first {shape : Shape} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    levelHeight shape.n first.whir = rootHeight shape := by
  obtain ⟨levels, hl', hf⟩ := ladder_facts (shape := shape) (valid_of_ladder hl)
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨h1, h2⟩ := hf.first first rfl
  rw [levelHeight, rootHeight, h1, h2]
  rfl

/-- **An accepted opening, under answers in `Option`**: the shape has levels, the answers hold
the out-of-domain point of the root and the seed, and the run of `verifyWhir` on the claim and the
out-of-domain claim from the seed, the root of level `0` as commitment `0`, a tree of `rootHeight`
levels with leaves and rows of `2^6` words, returns. -/
theorem accepts_of_verifyWithHash {S : Bytes → Option Digest320} {Kc : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof}
    (h : verifyWithHash (m := Option) S Kc F shape commitment claim proof = some true) :
    ∃ (first : Level) (rest : List Level) (oodPoint : List E) (seed : KeccakState)
      (folds : List E) (s : RunState 5),
      ladder shape.n shape.logInvRate = some (first :: rest) ∧
      oodPointWithHash (m := Option) Kc shape commitment.root = some oodPoint ∧
      claimSeedWithHash (m := Option) S F shape commitment claim = some seed ∧
      runWithHashC (m := Option) kit Completion.stock S F
        (verifyWhir (first :: rest) shape.n claim.point.toList claim.value oodPoint
          commitment.oodValue)
        ⟨⟨seed, [], none⟩, proof,
          [(commitment.root, rootHeight shape, 2 ^ laneBits, 2 ^ laneBits)]⟩ [] =
        some (some (folds, s)) := by
  rw [verifyWithHash] at h
  obtain ⟨r, hr, hsome⟩ := Option.bind_eq_some_iff.mp h
  have hr' : r.isSome = true := Option.some.inj hsome
  unfold verifyFoldsWithHash at hr
  rcases hl : ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · simp only [hl] at hr
    obtain rfl : none = r := Option.some.inj hr
    exact absurd hr' (by decide)
  · simp only [hl] at hr
    obtain rfl : none = r := Option.some.inj hr
    exact absurd hr' (by decide)
  · simp only [hl] at hr
    obtain ⟨oodPoint, ho, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨seed, hseed, hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨res, hres, hr⟩ := Option.bind_eq_some_iff.mp hr
    rcases res with _ | ⟨folds, s⟩
    · obtain rfl : none = r := Option.some.inj hr
      exact absurd hr' (by decide)
    · rw [levelHeight_first hl] at hres
      exact ⟨first, rest, oodPoint, seed, folds, s, rfl, ho, hseed, hres⟩

/-! ## The out-of-domain point -/

/-- **The out-of-domain point the verifier computes is the point the answers hold**, complete: if
`oodPointWithHash` returns `o` under the answers, every coordinate of the root's point is answered,
and `partialPoint` reads `o`. -/
theorem partialPoint_of_oodPoint {answers : Bytes → Option Digest256} {shape : Shape}
    {root : Digest320} {o : List E}
    (h : oodPointWithHash (m := Option) answers shape root = some o) :
    partialPoint answers shape.n root = o.map some := by
  refine partialPoint_of_mapM (Eq.trans ?_ h)
  rw [oodPointWithHash]
  refine congrArg (fun f ↦ List.mapM f (List.range shape.n)) (funext fun b ↦ ?_)
  show (answers (oodInput shape.n root b)).map oodCoordinate =
    (answers (oodInput shape.n root b) >>= fun digest ↦ pure (oodCoordinate digest))
  cases answers (oodInput shape.n root b) <;> rfl

/-- **A point a log answers is the table's**, if the log's entries of 55 bytes hold the table's
answers. -/
theorem eq_oodAt_of_pointAt {O : Bytes → Digest320} {ℓ : Rom.Log 5}
    (hp : ProgLog pcsRefs.prog O ℓ) {n : ℕ} {root : Digest320} {o : List E}
    (h : pointAt ℓ n root = o.map some) : o = oodAt O n root := by
  apply List.map_injective_iff.mpr (Option.some_injective E)
  rw [← h, oodAt, List.map_map]
  show (List.range n).map
    (fun b ↦ (keccakOf (Rom.lookL ℓ) (oodInput n root b)).map oodCoordinate) = _
  refine List.map_congr_left fun b hb ↦ ?_
  have hb' : b < n := List.mem_range.mp hb
  have e : (pointAt ℓ n root)[b]? = (o.map some)[b]? := by rw [h]
  rw [show pointAt ℓ n root = (List.range n).map
      fun b ↦ (keccakOf (Rom.lookL ℓ) (oodInput n root b)).map oodCoordinate from rfl,
    List.getElem?_map, List.getElem?_range hb', Option.map_some, List.getElem?_map] at e
  rcases hd : Rom.lookL ℓ (oodInput n root b ++ [keccakTag]) with _ | d
  · rw [show keccakOf (Rom.lookL ℓ) (oodInput n root b) = none by simp only [keccakOf, hd,
      Option.map_none]] at e
    rcases o[b]? with _ | v <;> simp at e
  · obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ _ d).mp hd
    obtain rfl := hp _ d (hei ▸ List.getElem_mem hi) (by
      show (oodInput n root b ++ [keccakTag]).length = 55
      rw [List.length_append, length_oodInput]
      rfl)
    simp only [keccakOf, hd, Option.map_some, Function.comp_apply]
    rfl

/-! ## The run -/

/-- **An accepted run of the opening has an extracted history**, from any history: if the run of
`verifyWhir` returns under answers in `Option`, the opening that returns its trace, followed by
`true`, accepts in the engine's reading from the history `h₀`, with the same final state. -/
theorem xrunC_of_verifyWhir {H : Bytes → Option Digest320} {F : KeccakState → Option KeccakState}
    {levels : List Level} {n : ℕ} {point oodPoint : List E} {value oodValue : E}
    {s₀ s : RunState 5} {folds : List E}
    (h : runWithHashC (m := Option) kit Completion.stock H F
      (verifyWhir levels n point value oodPoint oodValue) s₀ [] = some (some (folds, s)))
    (h₀ : List Ev) :
    ∃ hist, xrunC kit Completion.stock H F
        ((verifyWhirG levels n point value oodPoint oodValue).bind fun _ ↦
          VerifierProgram.ret true) s₀ h₀ = some (true, s, h₀ ++ hist) := by
  obtain ⟨hist, hx⟩ := xrunC_of_runWithHashC kit Completion.skeletal_stock H F _ s₀ [] h
  rw [verifyWhir_eq, xrunC_bind] at hx
  obtain ⟨⟨tr, s', hist'⟩, hr, hret⟩ := Option.bind_eq_some_iff.mp hx
  simp only [xrunC, Option.some.injEq, Prod.mk.injEq] at hret
  obtain ⟨-, rfl, rfl⟩ := hret
  refine ⟨hist', ?_⟩
  have ha := xrunC_stock_append_hist kit H F h₀
    ((verifyWhirG levels n point value oodPoint oodValue).bind fun _ ↦ VerifierProgram.ret true)
    s₀ []
  rw [List.append_nil] at ha
  rw [ha, xrunC_bind, hr]
  rfl

/-! ## The verifier's queries -/

/-- A computation of cost at most `Q`, each query costing at least one, makes at most `Q`
queries. -/
theorem isTotalQueryBound_of_cost {ι α : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
    (hw : ∀ t, 1 ≤ w t) {oa : OracleComp spec α} {Q : ℕ} (h : Common.QueryCostAtMost oa w Q) :
    IsTotalQueryBound oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    have := hw t
    exact isTotalQueryBound_query_bind_iff.mpr
      ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

/-- **The verifier makes at most `verifierCallBound` queries** to the two random oracles. -/
theorem pcsV_queries (a : ExtractionInput) : IsTotalQueryBound (pcsV a) verifierCallBound :=
  isTotalQueryBound_of_cost (fun t ↦ by
    rcases t with x | s
    · rw [pcsBlocks_inl]
      exact Nat.le_add_left 1 _
    · exact le_rfl) (pcsV_cost a)

end LeanPcs

end
