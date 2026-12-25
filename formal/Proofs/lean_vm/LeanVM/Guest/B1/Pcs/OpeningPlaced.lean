/-
  LeanVM.Guest.B1.Pcs.OpeningPlaced

  `pcs_claim_opening`, placed: a node of `pcs_claim` and `pcs_open`, popping one claim's hints,
  exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenAt
public import LeanVM.Guest.B1.Pcs.OpenBody
public import LeanVM.Guest.B1.Pcs.ShapePlaced
public import LeanVM.Guest.B1.Pcs.GluedLeaves
public import LeanVM.Guest.B1.Pcs.StatementSound
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.Exact.Kids
public import LeanVM.Guest.Budget.PcsCount
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.StmtsAppend
import LeanVM.KernelRfl

/-!
# `pcs_claim_opening`, placed

`pcs_claim_opening(hl, tabs)` pops the claim's size, reads and hashes the claim (`pcs_claim`),
copies its hash's five lanes to `hl` and verifies its opening (`pcs_open`). On a claim whose
opening the verifier accepts, its honest memory is a layout holding the exponent table and the
hash's five lanes at `hl`; its own three buffers hold the claim's point, the commitment's
out-of-domain point and the claim's record.

* `PcsClaimPlaced`: what it takes of `pcs_claim`, in the form of `Placed.lean`;
* `PlacedAt.at`: a placed lemma at its shape's bound;
* `placedT_node2`: a valid node of two calls whose entered callees' trees are placed, its own
  entries popped before them, is a tree of the node's shape, popping its entries then theirs, exact
  at every node;
* `claimOpeningPre`, `claimOpeningVal`, `openingKids`: the body before its `ret`, its honest
  valuation and its two callees;
* **`pcs_claim_opening_placed`**: `PlacedAt` at the shape `openingShp n`, popping
  `Prover.pcsOpeningHints` of the claim's bytes and its opening;
  `pcs_claim_opening_placed_of_verify`: the same on bytes and an opening `LeanPcs.verify` accepts.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## What it takes of `pcs_claim` -/

/-- **`pcs_claim` is complete, placed, on every claim of a size of leanPCS**: on a layout holding
the exponent table, the claim's point, the commitment's out-of-domain point and the claim's record,
by a tree of the shape `claimShp n` popping the claim's hints. -/
def PcsClaimPlaced (cert : FnId → V → ℕ) : Prop :=
  ∀ (n : ℕ), 16 ≤ n → n ≤ 32 → ∀ (commitment : Commitment) (claim : PcsClaim n)
    (sqE pointE oodpE outE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
    (pointE, claim.point.toList) ∈ Lin →
    (oodpE, oodPointWith (M := Id) keccakF1600 n commitment.root) ∈ Lin →
    (outE, (claimRecOf n commitment claim).cells) ∈ Lin →
    PlacedAt cert fn_idx% «pcs_claim» Lin
      [gen ^ (n - pcsMinVars), ptr sqE * gen ^ winTabAt, ptr pointE, ptr oodpE, ptr outE]
      (Returns []) (claimShp n)
      (LeanVM.Guest.Prover.pcsClaimHints n (claimBytes commitment claim))

/-! ## Placed nodes -/

/-- **A placed lemma at its shape's bound.** -/
theorem PlacedAt.at {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {S : Shp} {ps : List Pop} {v : ℕ} (h : PlacedAt cert f Lin args Out S ps)
    (hv : S.eval true wcertOf Deployed.fs = some v) :
    CompleteAtDTBR Deployed.fs cert 16 f Lin args Out (PlacedT S ps) v := by
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact hc

/-- **A valid node of two calls whose entered callees' trees are placed**: with its own entries
`own` popped before its calls, it is a tree of the node's shape, popping `own` then its callees'
entries, exact at every node. A call not entered pops nothing. -/
theorem placedT_node2 {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {rd : Reader} {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {c1 c2 : Call} (hcs : calls es = [c1, c2])
    {own : List Pop}
    (hsp : ∀ qs : List (List Pop),
      splice rd σ es qs = own ++ (qs.headD [] ++ qs.tail.headD []))
    {S1 S2 : Shp} {p1 p2 : List Pop}
    (hK : KidsT [c1, c2] [PlacedT S1 p1 rd, PlacedT S2 p2 rd] ks)
    (h1 : c1.taken = false → p1 = []) (h2 : c2.taken = false → p2 = []) (heap : ℕ) :
    PlacedT (.node f heap [S1, S2]) (own ++ (p1 ++ p2)) rd (Memory.Tree.node f σ bufs ks) := by
  have hv' := hv
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv'
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [hcs] at hkv
  obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
    have hl := kidsValid_length hkv
    match ks, hl with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, hv1, -, hv2, -⟩ := hkv
  obtain ⟨hT1, hT2, -⟩ := hK
  -- a callee: its shape if entered, its entries, its exactness
  have key : ∀ (c : Call) (k : Memory.Tree) (S : Shp) (p : List Pop),
      (if c.taken then k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ)
        else (∃ g σ', k = .phantom g σ') ∧ Phantom coreProgram k (c.args.map σ)) →
      (c.taken = true → PlacedT S p rd k) → (c.taken = false → p = []) →
      (c.taken = true → S.Holds coreProgram k) ∧ SameStreams (k.pops coreProgram rd) p ∧
        k.Every (ExactAt coreProgram rd) := by
    intro c k S p hvk hT hp
    by_cases ht : c.taken = true
    · exact ⟨fun _ ↦ (hT ht).1.1, (hT ht).1.2, (hT ht).2⟩
    · rw [ite_eq_right ht] at hvk
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvk
      rw [hp (by simpa using ht)]
      exact ⟨fun h ↦ absurd h ht, SameStreams.refl _, Tree.every_phantom⟩
  obtain ⟨s1, q1, e1⟩ := key c1 k1 S1 p1 hv1 hT1 h1
  obtain ⟨s2, q2, e2⟩ := key c2 k2 S2 p2 hv2 hT2 h2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Shp.Holds]
    refine ⟨σ, bufs, [k1, k2], rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩
    obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
    rw [hw, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [hcs]
    simp only [Shp.HoldsL]
    exact ⟨le_rfl, s1, s2, trivial⟩
  · rw [Tree.pops_node hf hw, hsp]
    simp only [Tree.popsKids, List.headD_cons, List.tail_cons]
    exact (SameStreams.refl own).append (q1.append q2)
  · refine Tree.every_node.mpr ⟨exactAt_of_body hf hpin hv rd, ?_⟩
    rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
    exact ⟨e1, e2, trivial⟩

/-- A block with no dispatch: its dispatches find their callees. -/
theorem dispOk_of_none {σ : Val} {l : List Stmt}
    (h : ∀ y fs a r, Stmt.dispatch y fs a r ∉ l) : ∀ t ∈ l, DispOk σ t :=
  dispOk_of_dispatches fun y fs a r hm ↦ absurd hm (h y fs a r)

/-- A word of a run read at its pointer. -/
theorem load_of_readsAt {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ}
    (hk : k < xs.length) : LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact h k hk

/-! ## The body -/

/-- `pcs_claim_opening`'s statements before its `ret`. -/
def claimOpeningPre : List Stmt :=
  [.atom (.hint (.witness "pcs_n" (.stack [.n 2]))),
    .atom (.const (.n 3) (rcBound pcsNSizes)),
    .atom (.rangeCheck (.n 2) (.n 4) (.n 5) (.n 6) (.n 3)),
    .atom (.hint (.alloc (.n 7) pcsMaxVars)), .atom (.hint (.alloc (.n 8) pcsMaxVars)),
    .atom (.hint (.alloc (.n 9) pcsClaimRec)),
    .call fn_idx% «pcs_claim» [.n 2, .n 1, .n 7, .n 8, .n 9] [],
    .atom (.load (.n 10) (.n 9) 10), .atom (.load (.n 10) (.n 0) 0),
    .atom (.load (.n 11) (.n 9) 11), .atom (.load (.n 11) (.n 0) 1),
    .atom (.load (.n 12) (.n 9) 12), .atom (.load (.n 12) (.n 0) 2),
    .atom (.load (.n 13) (.n 9) 13), .atom (.load (.n 13) (.n 0) 3),
    .atom (.load (.n 14) (.n 9) 14), .atom (.load (.n 14) (.n 0) 4),
    .call fn_idx% «pcs_open» [.n 2, .n 9, .n 7, .n 8, .n 1] []]

/-- `pcs_claim_opening`'s template is its statements before its `ret`, then the `ret`. -/
theorem claimOpeningBody_eq : claimOpeningBody = claimOpeningPre ⧺ [.ret []] := rfl

/-- `pcs_claim_opening` has no computed hint. -/
theorem claimOpening_pinned :
    Stmt.blockNextOk isComputed pinsInverse claimOpeningBody = true := by decide +kernel

/-- The frames `pcs_claim_opening` sets up. -/
theorem claimOpening_calls (σ : Val) : flatCalls claimOpeningPre σ =
    [⟨fn_idx% «pcs_claim», [.n 2, .n 1, .n 7, .n 8, .n 9], [], true⟩,
      ⟨fn_idx% «pcs_open», [.n 2, .n 9, .n 7, .n 8, .n 1], [], true⟩] := rfl

/-! ## The honest values -/

/-- **`pcs_claim_opening`'s honest valuation**, its buffers from `g^b`: the size's selector, the
range check's witnesses `rc` and the claim's hash's five lanes `lanes`. -/
noncomputable def claimOpeningVal (hlE sqE n b : ℕ) (rc lanes : List E) : Val := fun v ↦
  [ptr hlE, ptr sqE * gen ^ winTabAt, gen ^ (n - pcsMinVars), rcBound pcsNSizes,
    rc.getD 0 0, rc.getD 1 0, rc.getD 2 0,
    ptr b, ptr (b + pcsMaxVars), ptr (b + pcsMaxVars + pcsMaxVars),
    lanes.getD 0 0, lanes.getD 1 0, lanes.getD 2 0, lanes.getD 3 0, lanes.getD 4 0].getD v.idx 0

/-- **`pcs_claim_opening`'s callees**, in call order, its buffers from `g^b`, each on the words
`Lk`. -/
noncomputable abbrev openingKids (n sqE b : ℕ) (Lk : Layout) : List Kid :=
  [⟨fn_idx% «pcs_claim», true,
      [gen ^ (n - pcsMinVars), ptr sqE * gen ^ winTabAt, ptr b, ptr (b + pcsMaxVars),
        ptr (b + pcsMaxVars + pcsMaxVars)], Lk, Returns []⟩,
    ⟨fn_idx% «pcs_open», true,
      pcsOpenArgs n (b + pcsMaxVars + pcsMaxVars) b (b + pcsMaxVars) sqE, Lk, Returns []⟩]

/-- **`pcs_claim_opening`'s own buffers**: the claim's point, the commitment's out-of-domain point
and the claim's record. -/
noncomputable abbrev claimOwn {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) :
    List (List E) :=
  [claim.point.toList, oodPointWith (M := Id) keccakF1600 n commitment.root,
    (claimRecOf n commitment claim).cells]

/-- The out-of-domain point of a commitment to `2^n` words has `n` coordinates. -/
theorem length_oodPoint (n : ℕ) (root : Digest320) :
    List.length (oodPointWith (M := Id) keccakF1600 n root) = n := by
  rw [oodPointWith_keccakF1600, List.length_map, List.length_range]

theorem length_digestLanes (d : Digest320) : (digestLanes d).length = 5 := by
  simp [digestLanes]

/-- A claim record's cells end with its hash's five lanes, from cell `claimHashAt`. -/
theorem ClaimRec.cells_hash (c : ClaimRec) :
    ∃ pre : List E, pre.length = claimHashAt ∧ c.cells = pre ++ digestLanes c.hash :=
  ⟨digestLanes c.root ++ [c.oodValue, c.value] ++ digestEven c.seed,
    by simp [digestLanes, digestEven, claimHashAt], rfl⟩

/-- **One claim's hints are its size, the claim's and its opening's.** -/
theorem pcsOpeningHints_eq {n : ℕ} {bytes : Bytes} {proof : Proof} {read : LeanPcs.Read}
    (h : LeanVM.Guest.Prover.pcsRead bytes proof = some (n, read)) :
    LeanVM.Guest.Prover.pcsOpeningHints bytes proof =
      [("pcs_n", [gen ^ (n - pcsMinVars)])] ++
        (LeanVM.Guest.Prover.pcsClaimHints n bytes ++ pcsOpenHints read) := by
  rw [LeanVM.Guest.Prover.pcsOpeningHints, h]
  simp only [pcsOpenHints, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## The placed lemma -/

/-- **`pcs_claim_opening(hl, tabs)` is complete, placed, on a claim whose opening the verifier
accepts**: for a claim `claim` on `commitment`, of `2^n` words, whose opening `proof` the honest
prover reads (`Prover.pcsRead`), on a layout holding the exponent table and, at `hl`, the five
lanes of the claim's hash, by a tree of the shape `openingShp n`, exact at every node, within that
shape's words, which pops one claim's hints (`Prover.pcsOpeningHints`). -/
theorem pcs_claim_opening_placed (hclaim : PcsClaimPlaced cert) (hopen : PcsOpenPlaced cert) {n : ℕ}
    (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) (read : LeanPcs.Read)
    (hread : LeanVM.Guest.Prover.pcsRead (claimBytes commitment claim) proof =
      some (n, read))
    (sqE hlE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, digestLanes (claimRecOf n commitment claim).hash) ∈ Lin) :
    PlacedAt cert fn_idx% «pcs_claim_opening» Lin [ptr hlE, ptr sqE * gen ^ winTabAt] (Returns [])
      (openingShp n)
      (LeanVM.Guest.Prover.pcsOpeningHints (claimBytes commitment claim) proof) := by
  obtain ⟨-, -, -, -, h16, h32, -⟩ := LeanPcs.pcsRead_eq_some hread
  obtain ⟨fn, hf, hps, hb⟩ := claimOpening_body
  -- the shape's words: the frame, the three buffers and the two callees'
  have hW := openingShp_words h16 h32
  rw [openingShp] at hW
  obtain ⟨N, hN, hV⟩ := Shp.eval_node_some hW
  obtain ⟨vc, r1, hvc, hr1, rfl⟩ := Shp.evalL_cons_some hN
  obtain ⟨vo, r2, hvo, hr2, rfl⟩ := Shp.evalL_cons_some hr1
  obtain rfl : r2 = 0 := by
    rw [Shp.evalL] at hr2
    exact (Option.some.inj hr2).symm
  refine ⟨_, openingShp_words h16 h32, ?_⟩
  -- the buffers
  have hlp : claim.point.toList.length = n := by simp
  have hlo := length_oodPoint n commitment.root
  have hlc : (claimRecOf n commitment claim).cells.length = pcsClaimRec := ClaimRec.length_cells _
  have hll := length_digestLanes (claimRecOf n commitment claim).hash
  obtain ⟨cpre, hcpl, hcells⟩ := (claimRecOf n commitment claim).cells_hash
  have h32' : n ≤ pcsMaxVars := h32
  have hrcn : n - pcsMinVars ≤ pcsNSizes - 1 := by
    have e1 : pcsNSizes = 17 := rfl
    have e2 : pcsMinVars = 16 := rfl
    omega
  have hmp : ∀ B, (B, claim.point.toList) ∈
      bufL B [pcsMaxVars, pcsMaxVars, pcsClaimRec] (claimOwn commitment claim) :=
    fun B ↦ mem_bufL_head _ _ _ _ _
  have hmo : ∀ B, (B + pcsMaxVars, oodPointWith (M := Id) keccakF1600 n commitment.root) ∈
      bufL B [pcsMaxVars, pcsMaxVars, pcsClaimRec] (claimOwn commitment claim) :=
    fun B ↦ mem_bufL_tail (mem_bufL_head _ _ _ _ _)
  have hmc : ∀ B, (B + pcsMaxVars + pcsMaxVars, (claimRecOf n commitment claim).cells) ∈
      bufL B [pcsMaxVars, pcsMaxVars, pcsClaimRec] (claimOwn commitment claim) :=
    fun B ↦ mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _))
  refine ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hf (by decide +kernel)
    16 Lin [ptr hlE, ptr sqE * gen ^ winTabAt] [] (pre := claimOpeningPre) (vs := [])
    rfl rfl [pcsMaxVars, pcsMaxVars, pcsClaimRec] (fun _ ↦ claimOwn commitment claim)
    (fun _ ↦ .cons (by rw [hlp]; exact h32') (.cons (by rw [hlo]; exact h32')
      (.cons hlc.le .nil)))
    (fun fp ↦ openingKids n sqE (fp + Deployed.fs fn_idx% «pcs_claim_opening»)
      (bufL (fp + Deployed.fs fn_idx% «pcs_claim_opening») [pcsMaxVars, pcsMaxVars, pcsClaimRec]
        (claimOwn commitment claim) ++ Lin))
    (fun _ σ ↦ σ (.n 2) = gen ^ (n - pcsMinVars))
    (fun rd ↦ [PlacedT (claimShp n)
        (LeanVM.Guest.Prover.pcsClaimHints n (claimBytes commitment claim)) rd,
      PlacedT (openShp n) (pcsOpenHints read) rd])
    [vc, vo] (vc + vo)
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ _ ↦ le_rfl)
    (fun fp k hk _ j hj ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd hlow hB hLin hKF ↦ ?_)).mono ?_ (fun _ _ h ↦ h)).monoNV
      fun rd t _ _ hv hT ↦ ?_
  · -- the claim
    exact (hclaim n h16 h32 commitment claim sqE _ _ _ _ (List.mem_append_right _ hsq)
      (List.mem_append_left _ (hmp _)) (List.mem_append_left _ (hmo _))
      (List.mem_append_left _ (hmc _))).at hvc
  · -- its opening
    exact (hopen n commitment claim proof read hread sqE _ _ _ _ (List.mem_append_right _ hsq)
      (List.mem_append_left _ (hmc _)) (List.mem_append_left _ (hmp _))
      (List.mem_append_left _ (hmo _))).at hvo
  · -- the callees read the caller's words and the buffers
    simp only [openingKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact regionL_of_append hj
    · exact regionL_of_append hj
  · simp only [openingKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
  · -- the valuation
    obtain ⟨y1, t1, u1, c1, d1, f1⟩ := low_rangeChecked hlow hrcn (by decide)
    -- the hash's lanes, in the record and at `hl`
    have hrec := hB _ (hmc (fp + Deployed.fs fn_idx% «pcs_claim_opening»))
    rw [hcells] at hrec
    have hlan := (readsAt_append.mp hrec).2
    rw [hcpl] at hlan
    have hR : ∀ k < 5, LoadHolds rd
        (ptr (fp + Deployed.fs fn_idx% «pcs_claim_opening» + pcsMaxVars + pcsMaxVars))
        (claimHashAt + k) ((digestLanes (claimRecOf n commitment claim).hash).getD k 0) :=
      fun k hk ↦ (loadHolds_mul_gen_pow rd _ _ _ _).mp
        (load_of_readsAt hlan (by rw [hll]; exact hk))
    have hH : ∀ k < 5, LoadHolds rd (ptr hlE) k
        ((digestLanes (claimRecOf n commitment claim).hash).getD k 0) :=
      fun k hk ↦ load_of_memL hLin hhl (by rw [hll]; exact hk) rfl
    match outs, ho with
    | [o0, o1], ⟨h0, h1, _⟩ =>
    let σ : Val := claimOpeningVal hlE sqE n (fp + Deployed.fs fn_idx% «pcs_claim_opening»)
      [y1, t1, u1] (digestLanes (claimRecOf n commitment claim).hash)
    have hcm : CallsMatch σ (flatCalls claimOpeningPre σ)
        (openingKids n sqE (fp + Deployed.fs fn_idx% «pcs_claim_opening»)
          (bufL (fp + Deployed.fs fn_idx% «pcs_claim_opening») [pcsMaxVars, pcsMaxVars, pcsClaimRec]
            (claimOwn commitment claim) ++ Lin)) [o0, o1] := by
      rw [claimOpening_calls]
      exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h1 rfl).1.symm⟩, trivial⟩
    -- the callees' relations, from their trees
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [claimOpening_calls] at hkf
    have hcl : coreProgram.Rel rd fn_idx% «pcs_claim»
        [σ (.n 2), σ (.n 1), σ (.n 7), σ (.n 8), σ (.n 9)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «pcs_claim», [.n 2, .n 1, .n 7, .n 8, .n 9], [], true⟩
        (by simp) rfl
    have hop : coreProgram.Rel rd fn_idx% «pcs_open»
        [σ (.n 2), σ (.n 9), σ (.n 7), σ (.n 8), σ (.n 1)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «pcs_open», [.n 2, .n 9, .n 7, .n 8, .n 1], [], true⟩
        (by simp) rfl
    refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq' ↦ ?_, rfl⟩
    · rw [hb, claimOpeningBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_none fun y fs a r hm ↦ by
        simp [claimOpeningPre] at hm)
    · rw [hb, claimOpeningBody_eq]
      refine (holdsList_flat_ret claimOpeningPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [claimOpeningPre, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        List.map_cons, List.map_nil]
      exact ⟨rfl, ⟨c1, (rcBound_eq_gen_pow (n := pcsNSizes) (by decide)).trans d1, f1⟩, hcl,
        hR 0 (by omega), hH 0 (by omega), hR 1 (by omega), hH 1 (by omega),
        hR 2 (by omega), hH 2 (by omega), hR 3 (by omega), hH 3 (by omega),
        hR 4 (by omega), hH 4 (by omega), hop⟩
    · rw [flatMap_loadsEv _ _ rfl, show claimOpeningPre.filterMap Stmt.loadS =
        [(.n 9, 10), (.n 0, 0), (.n 9, 11), (.n 0, 1), (.n 9, 12), (.n 0, 2), (.n 9, 13),
          (.n 0, 3), (.n 9, 14), (.n 0, 4)] from rfl] at hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      have e15 : pcsClaimRec = 15 := rfl
      have rc : ∀ k < 15, RegionL Lin
          (fp + Deployed.fs fn_idx% «pcs_claim_opening» + pcsMaxVars + pcsMaxVars + k) ∨
          RegionL (bufL (fp + Deployed.fs fn_idx% «pcs_claim_opening»)
            [pcsMaxVars, pcsMaxVars, pcsClaimRec] (claimOwn commitment claim))
            (fp + Deployed.fs fn_idx% «pcs_claim_opening» + pcsMaxVars + pcsMaxVars + k) :=
        fun k hk ↦ Or.inr (regionL_entry (hmc _) (by omega) (by rw [hlc]; omega))
      have rh : ∀ k < 5, RegionL Lin (hlE + k) ∨
          RegionL (bufL (fp + Deployed.fs fn_idx% «pcs_claim_opening»)
            [pcsMaxVars, pcsMaxVars, pcsClaimRec] (claimOwn commitment claim)) (hlE + k) :=
        fun k hk ↦ Or.inl (regionL_entry hhl (by omega) (by rw [hll]; omega))
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, Main.addr_ofK _ _, rc 10 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 0 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 11 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 1 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 12 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 2 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 13 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 3 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 14 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 4 (by omega)⟩
  · -- the words
    rw [hV]
    simp only [pcsMaxVars, pcsClaimRec, List.sum_cons, List.sum_nil, Bool.cond_true]
    omega
  · -- the shape, the entries and exactness
    obtain ⟨σ, ks, rfl, hQ, -, -, hK⟩ := hT
    have hw : walk σ fn.body = .ret (claimOpeningPre.flatMap (flEvs σ)) [] := by
      rw [hb, claimOpeningBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_none fun y fs a r hm ↦ by
        simp [claimOpeningPre] at hm)
    rw [claimOpening_calls] at hK
    rw [pcsOpeningHints_eq hread, openingShp]
    refine placedT_node2 hf (by rw [hb]; exact claimOpening_pinned) hv hw
      ((flat_parts σ claimOpeningPre rfl).2.2.2.1.trans (claimOpening_calls σ)) (fun qs ↦ ?_) hK
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) _
    rw [Digest.splice_flatND claimOpeningPre rfl, show claimOpeningPre.filterMap Digest.popSD =
      [some ("pcs_n", .stack [.n 2]), none, none] from rfl]
    simp [Main.spliceS, Dest.words, hQ]

/-- A claim's bytes hold its number of variables. -/
theorem claimSize_claimBytes {m : ℕ} (h32 : m ≤ 32) (commitment : Commitment)
    (claim : PcsClaim m) : claimSize (claimBytes commitment claim) = m := by
  rw [claimSize, LeanPcs.claimBytes_eq]
  have hm : m.toUInt8.toNat = m := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [hm]

/-- **`pcs_claim_opening` is complete, placed, on a claim's bytes and an opening the verifier
accepts**: on a layout holding the exponent table and, at `hl`, the five lanes of the claim's
hash, by a tree of the shape of the size the bytes hold, popping the claim's hints. -/
theorem pcs_claim_opening_placed_of_verify (hclaim : PcsClaimPlaced cert) (hopen : PcsOpenPlaced cert)
    {bytes : Bytes} {proof : Proof} (hv : LeanPcs.verify bytes proof = true) (sqE hlE : ℕ)
    (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, digestLanes (digestOfBytes (h40 claimTag bytes))) ∈ Lin) :
    PlacedAt cert fn_idx% «pcs_claim_opening» Lin [ptr hlE, ptr sqE * gen ^ winTabAt] (Returns [])
      (openingShp (claimSize bytes)) (LeanVM.Guest.Prover.pcsOpeningHints bytes proof) := by
  have hs := LeanPcs.pcsRead_isSome bytes proof
  rw [hv] at hs
  obtain ⟨⟨m, read⟩, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨commitment, claim, -, -, -, h32, rfl, -⟩ := LeanPcs.pcsRead_eq_some hr
  rw [claimSize_claimBytes h32]
  exact pcs_claim_opening_placed hclaim hopen commitment claim proof read hr sqE hlE Lin hsq hhl

end
end LeanVM.Guest.B1.Pcs
