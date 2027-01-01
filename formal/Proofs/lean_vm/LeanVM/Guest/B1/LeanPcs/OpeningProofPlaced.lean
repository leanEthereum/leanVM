/-
  LeanVM.Guest.B1.LeanPcs.OpeningProofPlaced

  `lean_pcs_claim_opening_proof`, placed: a node of `lean_pcs_claim` and `lean_pcs_open`, popping
  one claim's hints, exact at every node, within its shape's words.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenAt
public import LeanVM.Guest.B1.LeanPcs.OpenBody
public import LeanVM.Guest.B1.LeanPcs.ShapePlaced
public import LeanVM.Guest.B1.LeanPcs.GluedLeaves
public import LeanVM.Guest.B1.LeanPcs.PlacedNode
public import LeanVM.Guest.B1.LeanPcs.StatementSound
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.Budget.LeanPcsCount
public import LeanVM.Guest.B1.LeanPcs.ClaimRole
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.VerifySub.H.SubOf

/-!
# `lean_pcs_claim_opening_proof`, placed

`lean_pcs_claim_opening_proof(hl, tabs)` pops the claim's size, reads and hashes the claim
(`lean_pcs_claim`), copies its hash's five lanes to `hl` and verifies its opening proof
(`lean_pcs_open`). `lean_pcs_claim_opening_proof_placed`: on a claim whose opening proof the
verifier accepts, it is `PlacedAt` at the shape `openingProofShp n`, popping
`Prover.leanPcsOpeningProofHints` of the claim's bytes and its opening proof.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr SubOf subOf_self subOf_take subOf_region subOf_memL)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## What it takes of `lean_pcs_claim` -/

/-- **`lean_pcs_claim` is complete, placed, on every claim of a size of leanPCS**: on a layout
holding the exponent table, at `point` the elements the pairs pop (the claim's point, then its value
at an odd size) and the claim's record, by a tree of the shape `claimShp n` popping the claim's
hints. -/
def LeanPcsClaimPlaced (cert : FnId → V → ℕ) : Prop :=
  ∀ (n : ℕ), 16 ≤ n → n ≤ 32 → ∀ (claim : LeanPcs.Claim), claim.point.length = n →
    ∀ (sqE pointE outE : ℕ) (Lin : Layout), (sqE, expTabAllWords) ∈ Lin →
    (pointE, (claimElements claim).take (2 * ((n + 1) / 2))) ∈ Lin →
    (outE, (claimRecOf claim).cells) ∈ Lin →
    PlacedAt cert fn_idx% «lean_pcs_claim» Lin
      [gen ^ (n - leanPcsMinVars), ptr sqE * gen ^ winTabAt, ptr pointE, ptr outE]
      (Returns []) (claimShp n)
      (LeanVM.Guest.Prover.leanPcsClaimHints n claim.encode)

/-! ## A placed lemma's bound, a run's word -/

/-- **A placed lemma at its shape's bound.** -/
theorem PlacedAt.at {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop}
    {S : Shp} {ps : List Pop} {v : ℕ} (h : PlacedAt cert f Lin args Out S ps)
    (hv : S.eval true wcertOf Deployed.fs = some v) :
    CompleteAtDTBR Deployed.fs cert 16 f Lin args Out (PlacedT S ps) v := by
  obtain ⟨v', hv', hc⟩ := h
  obtain rfl : v' = v := Option.some.inj (hv'.symm.trans hv)
  exact hc

/-! ## The body -/

/-- `lean_pcs_claim_opening_proof`'s statements before its `ret`. -/
def claimOpeningProofPre : List Stmt := claimOpeningProofBody.dropLast

/-- `lean_pcs_claim_opening_proof`'s template is its statements before its `ret`, then the `ret`. -/
theorem claimOpeningProofBody_eq : claimOpeningProofBody = claimOpeningProofPre ⧺ [.ret []] := rfl

/-- `lean_pcs_claim_opening_proof` has no computed hint. -/
theorem claimOpeningProof_pinned :
    Stmt.blockNextOk isComputed pinsInverse claimOpeningProofBody = true := by decide +kernel

/-- The frames `lean_pcs_claim_opening_proof` sets up. -/
theorem claimOpeningProof_calls (σ : Val) : flatCalls claimOpeningProofPre σ =
    [⟨fn_idx% «lean_pcs_claim», [.n 2, .n 1, .n 7, .n 8], [], true⟩,
      ⟨fn_idx% «lean_pcs_open», [.n 2, .n 8, .n 7, .n 1], [], true⟩] := rfl

/-! ## The honest values -/

/-- **`lean_pcs_claim_opening_proof`'s honest valuation**, its buffers from `g^b`: the size's
selector, the range check's witnesses `rc` and the claim's hash's five lanes `lanes`. -/
noncomputable def claimOpeningProofVal (hlE sqE n b : ℕ) (rc lanes : List E) : Val := fun v ↦
  [ptr hlE, ptr sqE * gen ^ winTabAt, gen ^ (n - leanPcsMinVars), rcBound leanPcsNSizes,
    rc.getD 0 0, rc.getD 1 0, rc.getD 2 0,
    ptr b, ptr (b + leanPcsMaxVars), lanes.getD 0 0, lanes.getD 1 0, lanes.getD 2 0, lanes.getD 3 0, lanes.getD 4 0].getD v.idx 0

/-- **`lean_pcs_claim_opening_proof`'s callees**, in call order, its buffers from `g^b`, each on the
words `Lk`. -/
noncomputable abbrev openingProofKids (n sqE b : ℕ) (Lk : Layout) : List Kid :=
  [⟨fn_idx% «lean_pcs_claim», true,
      [gen ^ (n - leanPcsMinVars), ptr sqE * gen ^ winTabAt, ptr b, ptr (b + leanPcsMaxVars)], Lk,
      Returns []⟩,
    ⟨fn_idx% «lean_pcs_open», true, leanPcsOpenArgs n (b + leanPcsMaxVars) b sqE, Lk, Returns []⟩]

/-- **`lean_pcs_claim_opening_proof`'s own buffers**: the point, which holds the elements the claim's
pairs pop (its value after its point at an odd size), and the claim's record. -/
noncomputable abbrev claimOwn (n : ℕ) (claim : LeanPcs.Claim) : List (List E) :=
  [(claimElements claim).take (2 * ((n + 1) / 2)), (claimRecOf claim).cells]

theorem length_digestLanes (d : Digest320) : (digestLanes d).length = 5 := by
  simp [digestLanes]

/-- A claim record's cells end with its hash's five lanes, from cell `claimHashAt`. -/
theorem ClaimRec.cells_hash (c : ClaimRec) :
    ∃ pre : List E, pre.length = claimHashAt ∧ c.cells = pre ++ digestLanes c.hash :=
  ⟨digestLanes c.root ++ [c.value] ++ digestCells0 c.seed,
    by simp [digestLanes, digestCells0, claimHashAt], rfl⟩

/-- **One claim's hints are its size, the claim's and its opening proof's.** -/
theorem leanPcsOpeningProofHints_eq {n : ℕ} {bytes : Bytes} {proof : Proof} {read : LeanPcs.Read}
    (h : LeanVM.Guest.Prover.leanPcsRead bytes proof = some (n, read)) :
    LeanVM.Guest.Prover.leanPcsOpeningProofHints bytes proof =
      [("lean_pcs_n", [gen ^ (n - leanPcsMinVars)])] ++
        (LeanVM.Guest.Prover.leanPcsClaimHints n bytes ++ leanPcsOpenHints read) := by
  rw [LeanVM.Guest.Prover.leanPcsOpeningProofHints, h]
  simp only [leanPcsOpenHints, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## The placed lemma -/

/-- **`lean_pcs_claim_opening_proof(hl, tabs)` is complete, placed, on a claim whose opening proof
the verifier accepts**: for a claim of `2^n` words whose opening proof the honest prover reads
(`Prover.leanPcsRead`), on a layout holding the exponent table and, at `hl`, the five lanes of the
claim's hash, by a tree of the shape `openingProofShp n`, exact at every node, which pops one
claim's hints (`Prover.leanPcsOpeningProofHints`). -/
theorem lean_pcs_claim_opening_proof_placed (hclaim : LeanPcsClaimPlaced cert) (hopen : LeanPcsOpenPlaced cert) {n : ℕ}
    (claim : LeanPcs.Claim) (proof : Proof) (read : LeanPcs.Read)
    (hread : LeanVM.Guest.Prover.leanPcsRead claim.encode proof = some (n, read))
    (sqE hlE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, digestLanes (claimRecOf claim).hash) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_claim_opening_proof» Lin [ptr hlE, ptr sqE * gen ^ winTabAt] (Returns [])
      (openingProofShp n)
      (LeanVM.Guest.Prover.leanPcsOpeningProofHints claim.encode proof) := by
  obtain ⟨-, -, -, -, h16, h32, -⟩ := LeanPcs.leanPcsRead_eq_some hread
  obtain ⟨fn, hf, hps, hb⟩ := claimOpeningProof_body
  -- the shape's words: the frame, the two buffers and the two callees'
  have hW := openingProofShp_words h16 h32
  rw [openingProofShp] at hW
  obtain ⟨N, hN, hV⟩ := Shp.eval_node_some hW
  obtain ⟨vc, r1, hvc, hr1, rfl⟩ := Shp.evalL_cons_some hN
  obtain ⟨vo, r2, hvo, hr2, rfl⟩ := Shp.evalL_cons_some hr1
  obtain rfl : r2 = 0 := by
    rw [Shp.evalL] at hr2
    exact (Option.some.inj hr2).symm
  refine ⟨_, openingProofShp_words h16 h32, ?_⟩
  -- the buffers
  have hlp : claim.point.length = n := LeanPcs.length_point_of_leanPcsRead hread
  have hlc : (claimRecOf claim).cells.length = leanPcsClaimRec := ClaimRec.length_cells _
  have hll := length_digestLanes (claimRecOf claim).hash
  obtain ⟨cpre, hcpl, hcells⟩ := (claimRecOf claim).cells_hash
  have h32' : n ≤ leanPcsMaxVars := h32
  have h32'' : 2 * ((n + 1) / 2) ≤ leanPcsMaxVars := by
    have : leanPcsMaxVars = 32 := rfl
    omega
  have hrcn : n - leanPcsMinVars ≤ leanPcsNSizes - 1 := by
    have e1 : leanPcsNSizes = 17 := rfl
    have e2 : leanPcsMinVars = 16 := rfl
    omega
  have hmp : ∀ B, (B, (claimElements claim).take (2 * ((n + 1) / 2))) ∈
      bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) :=
    fun B ↦ mem_bufL_head _ _ _ _ _
  have hmc : ∀ B, (B + leanPcsMaxVars, (claimRecOf claim).cells) ∈
      bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) :=
    fun B ↦ mem_bufL_tail (mem_bufL_head _ _ _ _ _)
  -- the claim's point, the first `n` words of the point's buffer, as `lean_pcs_open` reads it
  have hsubP : ∀ B, SubOf (bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim))
      (B, claim.point) := fun B ↦ by
    have h := subOf_take (subOf_self (hmp B)) n
    rwa [List.take_take, Nat.min_eq_left (by omega), claimElements, List.take_left' hlp] at h
  have hreg : ∀ B j, RegionL ((B, claim.point) ::
      (bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) ++ Lin)) j →
      RegionL Lin j ∨ RegionL (bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim)) j := by
    rintro B j ⟨q, hq, h1, h2⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inr (subOf_region (hsubP B) h1 h2)
    · exact regionL_of_append ⟨q, hq, h1, h2⟩
  have hmem : ∀ B rd, MemL rd (bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim)) →
      MemL rd Lin → MemL rd ((B, claim.point) ::
        (bufL B [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) ++ Lin)) := by
    intro B rd hB hLin q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact subOf_memL hB (hsubP B)
    · exact Main.memL_append.mpr ⟨hB, hLin⟩ q hq
  refine ((Digest.completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) hf (by decide +kernel)
    16 Lin [ptr hlE, ptr sqE * gen ^ winTabAt] [] (pre := claimOpeningProofPre) (vs := [])
    rfl rfl [leanPcsMaxVars, leanPcsClaimRec] (fun _ ↦ claimOwn n claim)
    (fun _ ↦ .cons (by rw [List.length_take]; exact le_trans (Nat.min_le_left _ _) h32'')
      (.cons hlc.le .nil))
    (fun fp ↦ openingProofKids n sqE (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
      ((fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof», claim.point) ::
        (bufL (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
          [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) ++ Lin)))
    (fun _ σ ↦ σ (.n 2) = gen ^ (n - leanPcsMinVars))
    (fun rd ↦ [PlacedT (claimShp n)
        (LeanVM.Guest.Prover.leanPcsClaimHints n claim.encode) rd,
      PlacedT (openShp n) (leanPcsOpenHints read) rd])
    [vc, vo] (vc + vo)
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ _ ↦ le_rfl)
    (fun fp k hk _ j hj ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd hlow hB hLin hKF ↦ ?_)).mono ?_ (fun _ _ h ↦ h)).monoNV
      fun rd t _ _ hv hT ↦ ?_
  · -- the claim
    exact (hclaim n h16 h32 claim hlp sqE _ _ _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hsq))
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hmp _)))
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hmc _)))).at hvc
  · -- its opening proof
    exact (hopen n claim proof read hread sqE _ _ _
      (List.mem_cons_of_mem _ (List.mem_append_right _ hsq))
      (List.mem_cons_of_mem _ (List.mem_append_left _ (hmc _))) List.mem_cons_self).at hvo
  · -- the callees read the caller's words and the buffers
    simp only [openingProofKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hreg _ _ hj
    · exact hreg _ _ hj
  · simp only [openingProofKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hmem _ _ hB hLin
    · exact hmem _ _ hB hLin
  · -- the valuation
    obtain ⟨y1, t1, u1, c1, d1, f1⟩ := low_rangeChecked hlow hrcn (by decide)
    -- the hash's lanes, in the record and at `hl`
    have hrec := hB _ (hmc (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»))
    rw [hcells] at hrec
    have hlan := (readsAt_append.mp hrec).2
    rw [hcpl] at hlan
    have hR : ∀ k < 5, LoadHolds rd
        (ptr (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof» + leanPcsMaxVars))
        (claimHashAt + k) ((digestLanes (claimRecOf claim).hash).getD k 0) :=
      fun k hk ↦ (loadHolds_mul_gen_pow rd _ _ _ _).mp
        (load_of_readsAt hlan (by rw [hll]; exact hk))
    have hH : ∀ k < 5, LoadHolds rd (ptr hlE) k
        ((digestLanes (claimRecOf claim).hash).getD k 0) :=
      fun k hk ↦ load_of_memL hLin hhl (by rw [hll]; exact hk) rfl
    match outs, ho with
    | [o0, o1], ⟨h0, h1, _⟩ =>
    let σ : Val := claimOpeningProofVal hlE sqE n (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
      [y1, t1, u1] (digestLanes (claimRecOf claim).hash)
    have hcm : CallsMatch σ (flatCalls claimOpeningProofPre σ)
        (openingProofKids n sqE (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
          ((fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof», claim.point) ::
            (bufL (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
              [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim) ++ Lin))) [o0, o1] := by
      rw [claimOpeningProof_calls]
      exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h1 rfl).1.symm⟩, trivial⟩
    -- the callees' relations, from their trees
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [claimOpeningProof_calls] at hkf
    have hcl : coreProgram.Rel rd fn_idx% «lean_pcs_claim»
        [σ (.n 2), σ (.n 1), σ (.n 7), σ (.n 8)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_claim», [.n 2, .n 1, .n 7, .n 8], [], true⟩
        (by simp) rfl
    have hop : coreProgram.Rel rd fn_idx% «lean_pcs_open»
        [σ (.n 2), σ (.n 8), σ (.n 7), σ (.n 1)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_open», [.n 2, .n 8, .n 7, .n 1], [], true⟩
        (by simp) rfl
    refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq' ↦ ?_, rfl⟩
    · rw [hb, claimOpeningProofBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_noDisp rfl)
    · rw [hb, claimOpeningProofBody_eq]
      refine (holdsList_flat_ret claimOpeningProofPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [claimOpeningProofPre, claimOpeningProofBody, rcT, List.dropLast, List.cons_append,
        List.nil_append, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        List.map_cons, List.map_nil]
      exact ⟨rfl, ⟨c1, (rcBound_eq_gen_pow (n := leanPcsNSizes) (by decide)).trans d1, f1⟩, hcl,
        hR 0 (by omega), hH 0 (by omega), hR 1 (by omega), hH 1 (by omega),
        hR 2 (by omega), hH 2 (by omega), hR 3 (by omega), hH 3 (by omega),
        hR 4 (by omega), hH 4 (by omega), hop⟩
    · rw [flatMap_loadsEv _ _ rfl, show claimOpeningProofPre.filterMap Stmt.loadS =
        [(.n 8, 9), (.n 0, 0), (.n 8, 10), (.n 0, 1), (.n 8, 11), (.n 0, 2), (.n 8, 12),
          (.n 0, 3), (.n 8, 13), (.n 0, 4)] from rfl] at hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      have e14 : leanPcsClaimRec = 14 := rfl
      have rc : ∀ k < 14, RegionL Lin
          (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof» + leanPcsMaxVars + k) ∨
          RegionL (bufL (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
            [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim))
            (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof» + leanPcsMaxVars + k) :=
        fun k hk ↦ Or.inr (regionL_of_mem (hmc _) (by omega) (by rw [hlc]; omega))
      have rh : ∀ k < 5, RegionL Lin (hlE + k) ∨
          RegionL (bufL (fp + Deployed.fs fn_idx% «lean_pcs_claim_opening_proof»)
            [leanPcsMaxVars, leanPcsClaimRec] (claimOwn n claim)) (hlE + k) :=
        fun k hk ↦ Or.inl (regionL_of_mem hhl (by omega) (by rw [hll]; omega))
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, Main.addr_ofK _ _, rc 9 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 0 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 10 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 1 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 11 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 2 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 12 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 3 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rc 13 (by omega)⟩
      · exact ⟨_, Main.addr_ofK _ _, rh 4 (by omega)⟩
  · -- the words
    rw [hV]
    simp only [leanPcsMaxVars, leanPcsClaimRec, List.sum_cons, List.sum_nil, Bool.cond_true]
    omega
  · -- the shape, the entries and exactness
    obtain ⟨σ, ks, rfl, hQ, -, -, hK⟩ := hT
    have hw : walk σ fn.body = .ret (claimOpeningProofPre.flatMap (flEvs σ)) [] := by
      rw [hb, claimOpeningProofBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_noDisp rfl)
    rw [claimOpeningProof_calls] at hK
    rw [leanPcsOpeningProofHints_eq hread, openingProofShp]
    refine placedT_node2 hf (by rw [hb]; exact claimOpeningProof_pinned) hv hw
      ((flat_parts σ claimOpeningProofPre rfl).2.2.2.1.trans (claimOpeningProof_calls σ)) (fun qs ↦ ?_) hK
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide)) _
    rw [Digest.splice_flatND claimOpeningProofPre rfl, show claimOpeningProofPre.filterMap Digest.popSD =
      [some ("lean_pcs_n", .stack [.n 2]), none, none] from rfl]
    simp [Main.spliceS, Dest.words, hQ]

/-- A claim's bytes hold its number of variables. -/
theorem claimSize_encode {m : ℕ} (h32 : m ≤ 32) (claim : LeanPcs.Claim)
    (hsz : claim.point.length = m) : claimSize claim.encode = m := by
  rw [claimSize, claim.encode_eq, hsz]
  have hm : m.toUInt8.toNat = m := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [hm]

/-- **`lean_pcs_claim_opening_proof` is complete, placed, on a claim's bytes and an opening proof
the verifier accepts**: on a layout holding the exponent table and, at `hl`, the five lanes of the
claim's hash, by a tree of the shape of the size the bytes hold, popping the claim's hints. -/
theorem lean_pcs_claim_opening_proof_placed_of_verify (hclaim : LeanPcsClaimPlaced cert) (hopen : LeanPcsOpenPlaced cert)
    {bytes : Bytes} {proof : Proof} (hv : LeanPcs.verify bytes proof = true) (sqE hlE : ℕ)
    (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, digestLanes (digestOfBytes (h40 claimTag bytes))) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_claim_opening_proof» Lin [ptr hlE, ptr sqE * gen ^ winTabAt] (Returns [])
      (openingProofShp (claimSize bytes)) (LeanVM.Guest.Prover.leanPcsOpeningProofHints bytes proof) := by
  have hs := LeanPcs.leanPcsRead_isSome bytes proof
  rw [hv] at hs
  obtain ⟨⟨m, read⟩, hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨claim, -, -, hsz, -, h32, rfl, -⟩ := LeanPcs.leanPcsRead_eq_some hr
  rw [claimSize_encode h32 claim hsz]
  exact lean_pcs_claim_opening_proof_placed hclaim hopen claim proof read hr sqE hlE Lin hsq hhl

end
end LeanVM.Guest.B1.LeanPcs
