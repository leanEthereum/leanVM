/-
  LeanVM.Guest.B1.Pcs.StatementNodePlaced

  `verify_lean_pcs_statement` and its loop over the claims, placed: each a node of its shape,
  popping the statement's hints, exact at every node, within its shape's words; and the
  completeness of `verify_lean_pcs_statement` in the form `main` reads.
-/

module

public import LeanVM.Guest.B1.Pcs.OpeningPlaced
public import LeanVM.Guest.Budget.BoundedL
public import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Main.KidsT
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.B1.Main.SpliceS
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.ClaimCells
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl

/-!
# `verify_lean_pcs_statement`, placed

`verify_lean_pcs_statement(slot, tabs)` pops the claims' count less one, allocates the buffer `hl`
of the claims' hashes, runs its loop over the claims (`pcs_claim_opening` on `hl · xc^5` at the
counter `xc`), hashes the hashes into the slot (`pcs_statement`) and returns `g^k` for its `k`
claims. On claims whose openings the verifier accepts, its honest memory is a layout holding the
exponent table and the statement's three cells; its own buffer holds the hashes' lanes
(`hashLanes`).

* `PcsStatementPlaced`: what it takes of `pcs_statement`, in the form of `Placed.lean`;
* `stmtLoopPre`, `stmtLoopTail`, `stmtLoopσ`: the loop's body and honest valuation;
  `stmtLoop_step`: one iteration, placed, given the claim's opening and the rest of the loop;
  **`stmtLoop_placed`**: the loop from its first claim, at the shape `claimsShp` of the claims'
  sizes;
* `stmtPre`, `stmtVal`, `stmtKids`: `verify_lean_pcs_statement`'s body, honest valuation and two
  callees; **`verify_lean_pcs_statement_placed`**: `PlacedAt` at the shape `statementShp`, popping
  `Prover.pcsStatementHints`;
* **`pcsCompleteW`**: `PcsCompleteW` at the deployed frame sizes and certificates, from the placed
  lemmas of `pcs_claim`, `pcs_open` and `pcs_statement`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Node
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ)
open LeanPcs

@[expose] public section

/-! ## What it takes of `pcs_statement` -/

/-- **`pcs_statement` is complete, placed, on `1` to `PCS_MAX_CLAIMS` hashes of `40` bytes**: on a
layout holding the hashes' lanes at `hl` and the statement's three cells at `slot`, by a tree that
is its leaf in the statement's shape, pops nothing and is exact at every node. -/
def PcsStatementPlaced : Prop :=
  ∀ (hashes : List Bytes), 1 ≤ hashes.length → hashes.length ≤ pcsMaxClaims →
    (∀ x ∈ hashes, x.length = 40) → ∀ (hlE slotE : ℕ) (Lin : Layout),
    (hlE, hashes.flatMap fun x ↦ digestLanes (digestOfBytes x)) ∈ Lin →
    (slotE, LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag hashes.flatten ++ List.replicate 8 0)) ∈ Lin →
    PlacedAt fn_idx% «pcs_statement» Lin [ptr hlE, ptr slotE, gen ^ (hashes.length - 1)]
      (Returns []) (.leaf fn_idx% «pcs_statement» []) []

/-! ## The claims' hashes and the statement's hints -/

/-- The hashes of the claims `w`, each of its bytes. -/
def claimHashes (w : List (Bytes × Proof)) : List Bytes := (w.map (·.1)).map (h40 claimTag)

/-- **The words of `verify_lean_pcs_statement`'s buffer `hl`**: the five lanes of each claim's
hash, in order. -/
def hashLanes (w : List (Bytes × Proof)) : List E :=
  (claimHashes w).flatMap fun x ↦ digestLanes (digestOfBytes x)

theorem hashLanes_cons (o : Bytes × Proof) (w : List (Bytes × Proof)) :
    hashLanes (o :: w) = digestLanes (digestOfBytes (h40 claimTag o.1)) ++ hashLanes w := by
  rw [hashLanes, claimHashes, List.map_cons, List.map_cons, List.flatMap_cons]
  rfl

theorem length_hashLanes : ∀ w : List (Bytes × Proof), (hashLanes w).length = 5 * w.length
  | [] => rfl
  | o :: w => by
    rw [hashLanes_cons, List.length_append, length_digestLanes, length_hashLanes w,
      List.length_cons]
    omega

/-- Claim `c`'s hash's lanes lie five cells a claim in the buffer. -/
theorem readsAt_hashLanes {rd : Reader} : ∀ {w : List (Bytes × Proof)} {p : E},
    ReadsAt rd p (hashLanes w) → ∀ c (hc : c < w.length),
      ReadsAt rd (p * gen ^ (5 * c)) (digestLanes (digestOfBytes (h40 claimTag w[c].1)))
  | [], _, _, c, hc => absurd hc (by simp)
  | o :: w, p, h, c, hc => by
    rw [hashLanes_cons, readsAt_append, length_digestLanes] at h
    rcases c with _ | c
    · simpa using h.1
    · have := readsAt_hashLanes h.2 c (by simpa using hc)
      rw [mul_assoc, ← pow_add, show 5 + 5 * c = 5 * (c + 1) by omega] at this
      simpa using this

/-- **A raw statement's hints are its claims' count less one, then each claim's.** -/
theorem pcsStatementHints_eq (w : List (Bytes × Proof)) :
    LeanVM.Guest.Prover.pcsStatementHints w =
      [("pcs_claims", [gen ^ (w.length - 1)])] ++
        ((w.flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2) ++ []) := by
  rw [List.append_nil, List.singleton_append, LeanVM.Guest.Prover.pcsStatementHints]
  exact congrArg₂ List.cons rfl
    (congrArg (fun f ↦ List.flatMap f w) (funext fun o ↦ by obtain ⟨b, p⟩ := o; rfl))

/-- **The statement's three cells are the cells of the hash of the claims' hashes**, then eight
zero bytes. -/
theorem pcsStatementCells_eq {w : List (Bytes × Proof)} {st : LeanPcs.Statement}
    (hst : LeanPcs.statement (w.map (·.1)) = some st) :
    LeanVM.Guest.Prover.pcsStatementCells st = LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag (claimHashes w).flatten ++ List.replicate 8 0) := by
  have hl := LeanPcs.length_of_statement_eq_some hst
  have hq := statement_eq hl.1 hl.2
  rw [hst] at hq
  obtain rfl := Option.some.inj hq
  have hx := length_h40 statementTag ((w.map (·.1)).map (h40 claimTag)).flatten
  rw [LeanVM.Guest.Prover.pcsStatementCells, pcsStatementBytes, toList_bytesVector hx.ge,
    List.take_of_length_le hx.le]
  rfl

/-! ## The loop over the claims -/

/-- The loop's statements before its tail call. -/
def stmtLoopPre : List Stmt :=
  [.atom (.mul (.n 4) (.n 0) (.n 0)), .atom (.mul (.n 5) (.n 4) (.n 4)),
    .atom (.mul (.n 6) (.n 5) (.n 0)), .atom (.mul (.n 7) (.n 2) (.n 6)),
    .call fn_idx% «pcs_claim_opening» [.n 7, .n 3] [],
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 0) (.n 8)),
    .atom (.add (.n 10) (.n 9) (.n 1)), .atom (.const (.n 11) (word 2 0)),
    .atom (.mul (.n 12) (.n 0) (.n 11))]

/-- The arguments of the loop's tail call. -/
def stmtLoopTailArgs : List V := [.n 12, .n 1, .n 2, .n 3]

/-- The loop's tail call. -/
def stmtLoopTail : Stmt :=
  .callIf (.n 10) fn_idx% «verify_lean_pcs_statement_loop0» stmtLoopTailArgs

/-- The loop's template is its statements, its tail call and its `ret`. -/
theorem stmtLoopBody_eq : stmtLoopBody = stmtLoopPre ++ [stmtLoopTail, .ret []] := rfl

theorem stmtLoopPre_straight : (stmtLoopPre ++ [stmtLoopTail]).all Main.Stmt.straight = true := by
  decide

theorem stmtLoop_loop : coreProgram.loop fn_idx% «verify_lean_pcs_statement_loop0» = true := by
  decide +kernel

/-- The loop has no computed hint. -/
theorem stmtLoop_pinned : Stmt.blockNextOk isComputed pinsInverse stmtLoopBody = true := by
  decide +kernel

theorem stmtLoop_walk {fn : Fn} (hb : fn.body = stmtLoopBody) (σ : Val) :
    walk σ fn.body = .ret ((stmtLoopPre ++ [stmtLoopTail]).flatMap (Main.slEvs σ)) [] := by
  have h := Main.walk_straight σ [] (stmtLoopPre ++ [stmtLoopTail]) stmtLoopPre_straight
  rw [hb, stmtLoopBody_eq]
  simpa using h

/-- **The loop's calls at `σ`**: `pcs_claim_opening`, then the tail call, taken when its guard is
nonzero. -/
theorem stmtLoop_callList (σ : Val) :
    calls ((stmtLoopPre ++ [stmtLoopTail]).flatMap (Main.slEvs σ)) =
      [⟨fn_idx% «pcs_claim_opening», [.n 7, .n 3], [], true⟩,
        ⟨fn_idx% «verify_lean_pcs_statement_loop0», stmtLoopTailArgs, [],
          decide (σ (.n 10) ≠ 0)⟩] := by
  obtain ⟨-, -, -, hpc⟩ := Main.straight_parts σ _ stmtLoopPre_straight
  rw [hpc]
  rfl

/-- The words the loop is called on at the counter `g^c`, for `k` claims whose hashes' buffer is
at `g^hlE`. -/
noncomputable def stmtLoopArgs (c k hlE : ℕ) (tabs : E) : List E :=
  [gen ^ c, gen ^ k, ptr hlE, tabs]

/-- **The loop's honest values** at claim `c` of `k`. -/
noncomputable def stmtLoopVals (c k hlE : ℕ) (tabs : E) : List E :=
  [gen ^ c, gen ^ k, ptr hlE, tabs, gen ^ c * gen ^ c, gen ^ c * gen ^ c * (gen ^ c * gen ^ c),
    gen ^ c * gen ^ c * (gen ^ c * gen ^ c) * gen ^ c,
    ptr hlE * (gen ^ c * gen ^ c * (gen ^ c * gen ^ c) * gen ^ c),
    word 2 0, gen ^ c * word 2 0, gen ^ c * word 2 0 + gen ^ k, word 2 0, gen ^ c * word 2 0]

/-- The loop's honest valuation. -/
noncomputable def stmtLoopσ (c k hlE : ℕ) (tabs : E) : Val :=
  B1.Val.ofArgs (stmtLoopVals c k hlE tabs)

section Honest

variable {c k hlE : ℕ} {tabs : E}

theorem stmtLoopσ_n (i : ℕ) :
    stmtLoopσ c k hlE tabs (.n i) = (stmtLoopVals c k hlE tabs).getD i 0 := rfl

/-- The claim's hash's pointer `hl · xc^5`. -/
theorem ptr_mul_pow5 (b c : ℕ) :
    ptr b * (gen ^ c * gen ^ c * (gen ^ c * gen ^ c) * gen ^ c) = ptr (b + 5 * c) := by
  have e : gen ^ c * gen ^ c * (gen ^ c * gen ^ c) * gen ^ c = gen ^ (5 * c) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [e]
  exact ofK_addr_mul_gen_pow b (5 * c)

/-- The words of the `pcs_claim_opening` call. -/
theorem stmtLoop_callArgs :
    [V.n 7, .n 3].map (stmtLoopσ c k hlE tabs) = [ptr (hlE + 5 * c), tabs] := by
  show [ptr hlE * (gen ^ c * gen ^ c * (gen ^ c * gen ^ c) * gen ^ c), tabs] = _
  rw [ptr_mul_pow5]

/-- The tail call's words are the next iteration's. -/
theorem stmtLoop_tailArgs :
    stmtLoopTailArgs.map (stmtLoopσ c k hlE tabs) = stmtLoopArgs (c + 1) k hlE tabs := by
  show [gen ^ c * word 2 0, gen ^ k, ptr hlE, tabs] = [gen ^ (c + 1), gen ^ k, ptr hlE, tabs]
  rw [word_gen, ← pow_succ]

/-- **The loop's block holds at its honest values.** -/
theorem stmtLoop_holds (rd : Reader) :
    ∀ e ∈ (stmtLoopPre ++ [stmtLoopTail]).flatMap (Main.slEvs (stmtLoopσ c k hlE tabs)),
      e.Holds rd (stmtLoopσ c k hlE tabs) := by
  refine slEvs_holds fun st hst ↦ ?_
  simp only [stmtLoopPre, stmtLoopTail, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [SlOk, Atom.Holds, stmtLoopσ_n, stmtLoopVals, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [word_gen, ← pow_succ]
  exact Digest.gen_pow_add_isInK _ _

end Honest

/-- **One claim of the loop, placed, given the rest of the loop**: the claim's opening by a tree
of the shape `S1` popping `p1`, the next iteration's by one of `S2` popping `p2`, nothing after the
last claim. The iteration is a node of the two. -/
theorem stmtLoop_step {Bt Bp : ℕ} {Lin : Layout} {c k hlE : ℕ} {tabs : E} {S1 S2 : Shp}
    {p1 p2 : List Pop} (hk : k < 2 ^ 34) (hc : c + 1 ≤ k) (hp2 : c + 1 = k → p2 = [])
    (htail : c + 1 < k → CompleteAtLR B2C.fs B2C.cert 16
      fn_idx% «verify_lean_pcs_statement_loop0» Lin (stmtLoopArgs (c + 1) k hlE tabs)
      (Returns []) (PlacedT S2 p2) (· ≤ Bt))
    (hPT : CompleteAtDTBR B2C.fs B2C.cert 16 fn_idx% «pcs_claim_opening» Lin
      [ptr (hlE + 5 * c), tabs] (Returns []) (PlacedT S1 p1) Bp) :
    CompleteAtLR B2C.fs B2C.cert 16 fn_idx% «verify_lean_pcs_statement_loop0» Lin
      (stmtLoopArgs c k hlE tabs) (Returns [])
      (PlacedT (.node fn_idx% «verify_lean_pcs_statement_loop0» 0 [S1, S2]) (p1 ++ p2))
      (· ≤ B2C.fs fn_idx% «verify_lean_pcs_statement_loop0» +
        (if c + 1 < k then Bt
          else B2C.fs (tailKey fn_idx% «verify_lean_pcs_statement_loop0»)) + Bp) := by
  obtain ⟨fn, hf, hps, hb⟩ := stmtLoop_body
  -- the rest of the loop
  obtain ⟨Bt', hRest⟩ := completeAtLR_tail (fs := B2C.fs) (cert := B2C.cert)
    (g := fn_idx% «verify_lean_pcs_statement_loop0») (last := c + 1 = k)
    fun h ↦ htail (by omega)
  refine ⟨B2C.fs fn_idx% «verify_lean_pcs_statement_loop0» + Bt', fun fp cur hcur ↦ ?_⟩
  -- the callee
  let ks : List Kid :=
    [⟨fn_idx% «pcs_claim_opening», true, [ptr (hlE + 5 * c), tabs], Lin, Returns []⟩]
  have hokB : KidsDTBR B2C.fs B2C.cert 16 ks (fun rd ↦ [PlacedT S1 p1 rd]) [Bp] :=
    ⟨fun _ ↦ hPT, trivial⟩
  obtain ⟨Nk, Lk, outs, hNB, hoo, hW, hD, -, hKids⟩ :=
    B1.kidsFromInT_of_kidsDTBR (fs := B2C.fs) (cert := B2C.cert) 16 ks
      (fun rd ↦ [PlacedT S1 p1 rd]) [Bp] hokB cur
  have hNB' : Nk ≤ Bp := by
    refine hNB.trans ?_
    simp [ks, kidsBoundL]
  obtain ⟨o1, t1, rfl, hl1⟩ := exists_of_length_succ hoo.length
  obtain rfl := List.eq_nil_of_length_eq_zero hl1
  obtain ⟨h1, -⟩ := hoo
  obtain ⟨nt, Lt, hlt, hBdt, hWt, hDt, hRt⟩ :=
    hRest (fp + B2C.fs fn_idx% «verify_lean_pcs_statement_loop0») (cur + Nk) (by omega)
  -- the layout
  refine ⟨Nk + nt, Lk ++ Lt, [], [], ?_, ⟨rfl, rfl⟩, ?_,
    by rw [List.nil_append]; exact disj_append hD hDt hW hWt le_rfl, fun rd hlow hm ↦ ?_⟩
  · show _ ≤ _
    by_cases hlast : c + 1 = k
    · obtain ⟨rfl, rfl⟩ := hlt hlast
      simp only [show ¬ c + 1 < k by omega, ↓reduceIte]
      omega
    · have := hBdt hlast
      simp only [show c + 1 < k by omega, ↓reduceIte]
      omega
  · rw [List.nil_append, within_append]
    exact ⟨hW.mono le_rfl (by omega), hWt.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hLk, hmt⟩ := Main.memL_append.mp hm1
  have ht := hRt rd hlow (Main.memL_append.mpr ⟨hmt, hLin⟩)
  -- the block
  set σ := stmtLoopσ c k hlE tabs with hσ
  have hev := stmtLoop_holds (c := c) (k := k) (hlE := hlE) (tabs := tabs) rd
  rw [← hσ] at hev
  -- the path
  have hw' := stmtLoop_walk hb σ
  obtain ⟨hpd, hpa, hpad, -⟩ := Main.straight_parts σ _ stmtLoopPre_straight
  have hal : allocs σ ((stmtLoopPre ++ [stmtLoopTail]).flatMap (Main.slEvs σ)) = [] := by
    rw [hpa, show (stmtLoopPre ++ [stmtLoopTail]).filterMap Main.Stmt.allocSz = [] from rfl]
    rfl
  have hg : decide (σ (.n 10) ≠ 0) = decide (c + 1 ≠ k) := Main.guard_taken hk hc
  have hcalls : calls ((stmtLoopPre ++ [stmtLoopTail]).flatMap (Main.slEvs σ)) =
      [⟨fn_idx% «pcs_claim_opening», [.n 7, .n 3], [], true⟩] ++
      [⟨fn_idx% «verify_lean_pcs_statement_loop0», stmtLoopTailArgs, [],
        decide (c + 1 ≠ k)⟩] := by
    rw [← hg]
    exact stmtLoop_callList σ
  have h := relAtInWT_of_walk_loop (P := coreProgram) (Tt := PlacedT S2 p2 rd)
    (Ts := [PlacedT S1 p1 rd]) (fs := B2C.fs) (cert := B2C.cert) (σ := σ) (rd := rd)
    (R := RegionL Lin) (D := RegionL []) (Rt := RegionL Lin) (Dt := RegionL []) (fp := fp)
    (c := cur) (Bt := Bt') (m := nt) (N := Nk) (args := stmtLoopArgs c k hlE tabs)
    (Dk := fun i ↦ (fun _ ↦ False) i ∨ B1.outRegion ks [o1] i)
    coreProgram_wf hf stmtLoop_loop (by rw [hps]; rfl) hw' rfl hev hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      by_cases hlast : c + 1 = k
      · simpa [hlast] using ht
      · simp only [ne_eq, hlast, not_false_eq_true, decide_true, ↓reduceIte] at ht ⊢
        rw [hσ, stmtLoop_tailArgs]
        exact ht)
    (by
      rw [hal, hpd,
        show (stmtLoopPre ++ [stmtLoopTail]).filterMap Main.Stmt.allocSz = [] from rfl]
      rfl)
    (fun q hq ↦ by
      rw [hpad, show (stmtLoopPre ++ [stmtLoopTail]).filterMap Main.Stmt.addrS = [] from rfl]
        at hq
      simp at hq)
    rfl ?_ (fun i hi ↦ Or.inl hi) ?_ (fun i hi ↦ by obtain ⟨q, hq, -⟩ := hi; simp at hq)
  · rw [hal, List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht', ks', rfl, hk'⟩ := h
    refine ⟨_, ht', ?_⟩
    rw [hcalls] at hk'
    refine placedT_node2 hf (by rw [hb]; exact stmtLoop_pinned) ht'.2.1 hw' hcalls
      (own := []) (fun qs ↦ ?_) hk' (fun h' ↦ absurd h' (by decide))
      (fun h' ↦ hp2 (by simpa using h')) 0
    rw [Main.splice_straight _ stmtLoopPre_straight,
      show (stmtLoopPre ++ [stmtLoopTail]).filterMap Main.Stmt.popS = [none, none] from rfl]
    simp [Main.spliceS]
  · rw [hal]
    refine hKids rd σ _ _ _ ?_ hlow hLk ?_ (regionsOk_of fun kd hkd _ i hi ↦ ?_)
    · refine ⟨rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
      · rw [hσ]
        exact stmtLoop_callArgs
      · rw [(h1 rfl).1]
        rfl
    · intro q hq
      simp only [B1.Kid.lins, ks, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
      exact hLin q hq
    · simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hkd
      subst hkd
      exact Or.inl (Or.inl hi)
  · intro A hA
    rw [B1.loadAddrs_straight σ _ stmtLoopPre_straight,
      show (stmtLoopPre ++ [stmtLoopTail]).filterMap B1.Stmt.loadS = [] from rfl] at hA
    simp at hA

/-- A node of two shapes with bounds has its frame's, its `HeapBuf`s' and theirs. -/
theorem _root_.LeanVM.Guest.Budget.Shp.eval_node2 {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ}
    {f : FnId} {heap : ℕ} {a b : Shp} {va vb : ℕ} (ha : a.eval α cert ω = some va)
    (hb : b.eval α cert ω = some vb) :
    (Shp.node f heap [a, b]).eval α cert ω =
      some (ω f + (bif α then heap else 0) + (va + (vb + 0))) := by
  simp only [Shp.eval, Shp.evalL, ha, hb, Option.map_some]

/-- **The loop over the claims is complete, placed, from every claim**: on claims `w` whose
openings the verifier accepts, on a layout holding the exponent table and the hashes' lanes at
`hl`, from claim `c`, by a tree of the shape `claimsShp` of the sizes from `c`, popping the
remaining claims' hints, exact at every node. -/
theorem stmtLoop_chain (hclaim : PcsClaimPlaced) (hopen : PcsOpenPlaced)
    {w : List (Bytes × Proof)} (hv : ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true)
    (hk : w.length < 2 ^ 34) (sqE hlE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, hashLanes w) ∈ Lin) : ∀ t c, c + 1 + t = w.length →
    ∃ v, (claimsShp (pcsSizes (w.drop c))).eval true wcertOf B2C.fs = some v ∧
      CompleteAtLR B2C.fs B2C.cert 16 fn_idx% «verify_lean_pcs_statement_loop0» Lin
        (stmtLoopArgs c w.length hlE (ptr sqE * gen ^ winTabAt)) (Returns [])
        (PlacedT (claimsShp (pcsSizes (w.drop c)))
          ((w.drop c).flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2))
        (· ≤ v) := by
  -- one claim, given the rest
  have step : ∀ c (hc : c < w.length) (vr : ℕ),
      (claimsShp (pcsSizes (w.drop (c + 1)))).eval true wcertOf B2C.fs = some vr →
      (c + 1 = w.length → vr = B2C.fs (tailKey fn_idx% «verify_lean_pcs_statement_loop0»)) →
      (c + 1 < w.length → CompleteAtLR B2C.fs B2C.cert 16
        fn_idx% «verify_lean_pcs_statement_loop0» Lin
        (stmtLoopArgs (c + 1) w.length hlE (ptr sqE * gen ^ winTabAt)) (Returns [])
        (PlacedT (claimsShp (pcsSizes (w.drop (c + 1))))
          ((w.drop (c + 1)).flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2))
        (· ≤ vr)) →
      ∃ v, (claimsShp (pcsSizes (w.drop c))).eval true wcertOf B2C.fs = some v ∧
        CompleteAtLR B2C.fs B2C.cert 16 fn_idx% «verify_lean_pcs_statement_loop0» Lin
          (stmtLoopArgs c w.length hlE (ptr sqE * gen ^ winTabAt)) (Returns [])
          (PlacedT (claimsShp (pcsSizes (w.drop c)))
            ((w.drop c).flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2))
          (· ≤ v) := by
    intro c hc vr hvr hlast htail
    have hmem : w[c] ∈ w := List.getElem_mem hc
    obtain ⟨h16, h32⟩ := pcsSizes_bounds hv (claimSize w[c].1)
      (List.mem_map.mpr ⟨w[c], hmem, rfl⟩)
    have hvo := openingShp_words h16 h32
    -- the claim's opening, on the caller's words
    have hlen := length_hashLanes w
    have hll := length_digestLanes (digestOfBytes (h40 claimTag w[c].1))
    have hPT : CompleteAtDTBR B2C.fs B2C.cert 16 fn_idx% «pcs_claim_opening» Lin
        [ptr (hlE + 5 * c), ptr sqE * gen ^ winTabAt] (Returns [])
        (PlacedT (openingShp (claimSize w[c].1))
          (LeanVM.Guest.Prover.pcsOpeningHints w[c].1 w[c].2))
        (pcsOpenW.getD (claimSize w[c].1 - pcsMinVars) 0) := by
      refine ((pcs_claim_opening_placed_of_verify hclaim hopen (hv _ hmem) sqE (hlE + 5 * c)
        [(sqE, expTabAllWords),
          (hlE + 5 * c, digestLanes (digestOfBytes (h40 claimTag w[c].1)))]
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)).at hvo).linMono
        (fun rd hM q hq ↦ ?_) fun i hi ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hM _ hsq
        · have := readsAt_hashLanes (hM _ hhl) c hc
          rw [ofK_addr_mul_gen_pow] at this
          exact this
      · obtain ⟨q, hq, h1, h2⟩ := hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨_, hsq, h1, h2⟩
        · simp only at h1 h2
          rw [hll] at h2
          exact regionL_entry hhl (by omega) (by rw [hlen]; omega)
    -- the shape, the entries and the words
    have hd : w.drop c = w[c] :: w.drop (c + 1) := List.drop_eq_getElem_cons hc
    rw [hd]
    refine ⟨_, Shp.eval_node2 hvo hvr, ?_⟩
    refine (stmtLoop_step hk (by omega)
      (fun h ↦ by rw [List.drop_of_length_le (by omega)]; rfl) htail hPT).mono
      (fun x hx ↦ le_trans hx ?_) fun _ _ h ↦ h
    by_cases hl : c + 1 < w.length
    · simp only [hl, ↓reduceIte, Bool.cond_true]
      omega
    · have := hlast (by omega)
      simp only [hl, ↓reduceIte, Bool.cond_true]
      omega
  intro t
  induction t with
  | zero =>
    intro c hc
    refine step c (by omega) _ ?_ (fun _ ↦ rfl) fun h ↦ absurd h (by omega)
    rw [List.drop_of_length_le (by omega)]
    rfl
  | succ t ih =>
    intro c hc
    obtain ⟨vr, hvr, hR⟩ := ih (c + 1) (by omega)
    exact step c (by omega) vr hvr (fun h ↦ absurd h (by omega)) fun _ ↦ hR

/-- **The loop over the claims is complete, placed, from its first claim**: on at least one claim,
each opening accepted, by a tree of the shape `claimsShp` of the claims' sizes, popping every
claim's hints, exact at every node. -/
theorem stmtLoop_placed (hclaim : PcsClaimPlaced) (hopen : PcsOpenPlaced)
    {w : List (Bytes × Proof)} (hv : ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) (h1 : 1 ≤ w.length)
    (hk : w.length < 2 ^ 34) (sqE hlE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hhl : (hlE, hashLanes w) ∈ Lin) :
    PlacedAt fn_idx% «verify_lean_pcs_statement_loop0» Lin
      (stmtLoopArgs 0 w.length hlE (ptr sqE * gen ^ winTabAt)) (Returns [])
      (claimsShp (pcsSizes w))
      (w.flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2) := by
  obtain ⟨v, hev, h⟩ := stmtLoop_chain hclaim hopen hv hk sqE hlE Lin hsq hhl (w.length - 1) 0
    (by omega)
  rw [List.drop_zero] at hev h
  exact ⟨v, hev, h.toDTBR⟩

/-! ## `verify_lean_pcs_statement` -/

/-- `verify_lean_pcs_statement`'s statements before its `ret`. -/
def stmtPre : List Stmt :=
  [.atom (.hint (.witness "pcs_claims" (.stack [.n 2]))),
    .atom (.const (.n 3) (rcBound pcsMaxClaims)),
    .atom (.rangeCheck (.n 2) (.n 4) (.n 5) (.n 6) (.n 3)),
    .atom (.hint (.alloc (.n 7) (5 * pcsMaxClaims))),
    .atom (.const (.n 8) (word 2 0)), .atom (.mul (.n 9) (.n 2) (.n 8)),
    .atom (.const (.n 10) (word 1 0)), .atom (.add (.n 11) (.n 10) (.n 9)),
    .atom (.const (.n 12) (word 1 0)),
    .callIf (.n 11) fn_idx% «verify_lean_pcs_statement_loop0» [.n 12, .n 9, .n 7, .n 1],
    .call fn_idx% «pcs_statement» [.n 7, .n 0, .n 2] [],
    .atom (.copy (.n 13) (.n 9))]

/-- `verify_lean_pcs_statement`'s template is its statements before its `ret`, then the `ret`. -/
theorem stmtBody_eq : stmtBody = stmtPre ⧺ [.ret [.n 13]] := rfl

/-- `verify_lean_pcs_statement` has no computed hint. -/
theorem stmt_pinned : Stmt.blockNextOk isComputed pinsInverse stmtBody = true := by
  decide +kernel

/-- The frames `verify_lean_pcs_statement` sets up: its loop, entered when its guard is nonzero,
and `pcs_statement`. -/
theorem stmt_calls (σ : Val) : flatCalls stmtPre σ =
    [⟨fn_idx% «verify_lean_pcs_statement_loop0», [.n 12, .n 9, .n 7, .n 1], [],
        decide (σ (.n 11) ≠ 0)⟩,
      ⟨fn_idx% «pcs_statement», [.n 7, .n 0, .n 2], [], true⟩] := rfl

/-- **`verify_lean_pcs_statement`'s honest valuation** on `k` claims, its buffer at `g^b`, the
range check's witnesses `rc`. -/
noncomputable def stmtVal (slotE sqE k b : ℕ) (rc : List E) : Val := fun v ↦
  [ptr slotE, ptr sqE * gen ^ winTabAt, gen ^ (k - 1), rcBound pcsMaxClaims,
    rc.getD 0 0, rc.getD 1 0, rc.getD 2 0, ptr b, word 2 0, gen ^ k, word 1 0,
    word 1 0 + gen ^ k, gen ^ 0, gen ^ k].getD v.idx 0

/-- **`verify_lean_pcs_statement`'s callees**, in call order, its buffer at `g^b`, each on the
words `Lk`: the loop from the first claim, and the statement's hash. -/
noncomputable abbrev stmtKids (k slotE sqE b : ℕ) (Lk : Layout) : List Kid :=
  [⟨fn_idx% «verify_lean_pcs_statement_loop0», true,
      stmtLoopArgs 0 k b (ptr sqE * gen ^ winTabAt), Lk, Returns []⟩,
    ⟨fn_idx% «pcs_statement», true, [ptr b, ptr slotE, gen ^ (k - 1)], Lk, Returns []⟩]

/-- **`verify_lean_pcs_statement(slot, tabs)` is complete, placed, on the claims and openings of a
statement, each opening accepted**: on a layout holding the exponent table and the statement's
three cells at `slot`, it returns `g^k` for its `k` claims, by a tree of the shape `statementShp`
of the claims' sizes, exact at every node, within that shape's words, which pops the statement's
hints (`Prover.pcsStatementHints`). -/
theorem verify_lean_pcs_statement_placed (hclaim : PcsClaimPlaced) (hopen : PcsOpenPlaced)
    (hstmt : PcsStatementPlaced) (st : LeanPcs.Statement) (w : List (Bytes × Proof))
    (hst : LeanPcs.statement (w.map (·.1)) = some st)
    (hv : ∀ o ∈ w, LeanPcs.verify o.1 o.2 = true) (sqE slotE : ℕ) (Lin : Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hslot : (slotE, LeanVM.Guest.Prover.pcsStatementCells st) ∈ Lin) :
    PlacedAt fn_idx% «verify_lean_pcs_statement» Lin (pcsCallArgs slotE sqE)
      (Returns (pcsRets w)) (statementShp (pcsSizes w)) (pcsHints st w) := by
  obtain ⟨fn, hf, hps, hb⟩ := stmt_body
  -- the claims' count
  have hl := LeanPcs.length_of_statement_eq_some hst
  rw [List.length_map] at hl
  obtain ⟨h1, h16⟩ := hl
  have h16' : w.length ≤ pcsMaxClaims := h16.trans (by decide)
  have e16 : pcsMaxClaims = 16 := rfl
  have hlh : (claimHashes w).length = w.length := by
    rw [claimHashes, List.length_map, List.length_map]
  have hlen := length_hashLanes w
  rw [pcsStatementCells_eq hst] at hslot
  -- the shape's words: the frame, the buffer, the loop's and the hash's
  have hbounds := pcsSizes_bounds hv
  obtain ⟨vl, hvl⟩ : ∃ vl, (claimsShp (pcsSizes w)).eval true wcertOf B2C.fs = some vl :=
    ⟨_, claimsShp_eval (row := fun n ↦ pcsOpenW.getD (n - pcsMinVars) 0) fun n hn ↦
      openingShp_words (hbounds n hn).1 (hbounds n hn).2⟩
  have hW0 := statementShp_nil_words
  rw [statementShp] at hW0
  obtain ⟨N0, hN0, -⟩ := Shp.eval_node_some hW0
  obtain ⟨-, r1, -, hr1, -⟩ := Shp.evalL_cons_some hN0
  obtain ⟨vs, -, hvs, -, -⟩ := Shp.evalL_cons_some hr1
  refine ⟨_, Shp.eval_node2 hvl hvs, ?_⟩
  -- the range check, the guard and the returned word
  have hrck : w.length - 1 ≤ pcsMaxClaims - 1 := by omega
  have hk9 : gen ^ w.length = gen ^ (w.length - 1) * word 2 0 := by
    rw [word_gen, ← pow_succ, Nat.sub_add_cancel h1]
  have hin : IsInK (word 1 0 + gen ^ w.length) := by
    rw [word_one, ← pow_zero gen]
    exact Digest.gen_pow_add_isInK 0 _
  have hne : word 1 0 + gen ^ w.length ≠ 0 := by
    rw [word_one, ← pow_zero gen]
    exact gen_pow_add_ne (by omega) (by omega) (by omega)
  refine ((Digest.completeAt_selDTBRK (fs := B2C.fs) (cert := B2C.cert) hf (by decide +kernel)
    16 Lin (pcsCallArgs slotE sqE) (pcsRets w) (pre := stmtPre) (vs := [.n 13])
    rfl rfl [5 * pcsMaxClaims] (fun _ ↦ [hashLanes w])
    (fun _ ↦ .cons (by rw [hlen]; omega) .nil)
    (fun fp ↦ stmtKids w.length slotE sqE (fp + B2C.fs fn_idx% «verify_lean_pcs_statement»)
      (bufL (fp + B2C.fs fn_idx% «verify_lean_pcs_statement») [5 * pcsMaxClaims] [hashLanes w]
        ++ Lin))
    (fun _ σ ↦ σ (.n 2) = gen ^ (w.length - 1) ∧ σ (.n 11) ≠ 0)
    (fun rd ↦ [PlacedT (claimsShp (pcsSizes w))
        (w.flatMap fun o ↦ LeanVM.Guest.Prover.pcsOpeningHints o.1 o.2) rd,
      PlacedT (.leaf fn_idx% «pcs_statement» []) [] rd])
    [vl, vs] (vl + vs)
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ _ ↦ le_rfl)
    (fun fp k hk _ j hj ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd hlow hB hLin hKF ↦ ?_)).mono ?_ (fun _ _ h ↦ h)).monoNV
      fun rd t _ _ hv' hT ↦ ?_
  · -- the loop over the claims
    exact (stmtLoop_placed hclaim hopen hv h1 (by omega) sqE _ _ (List.mem_append_right _ hsq)
      (List.mem_append_left _ (mem_bufL_head _ _ _ _ _))).at hvl
  · -- the statement's hash
    have h := (hstmt (claimHashes w) (by rw [hlh]; exact h1) (by rw [hlh]; exact h16')
      (fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        exact length_h40 _ _)
      (fp + B2C.fs fn_idx% «verify_lean_pcs_statement») slotE
      (bufL (fp + B2C.fs fn_idx% «verify_lean_pcs_statement») [5 * pcsMaxClaims] [hashLanes w]
        ++ Lin)
      (List.mem_append_left _ (mem_bufL_head _ _ _ _ _)) (List.mem_append_right _ hslot)).at hvs
    rw [hlh] at h
    exact h
  · -- the callees read the caller's words and the buffer
    simp only [stmtKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact regionL_append hj
    · exact regionL_append hj
  · simp only [stmtKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
  · -- the valuation
    obtain ⟨y1, t1, u1, c1, d1, f1⟩ := low_rangeChecked hlow hrck (by decide)
    match outs, ho with
    | [o0, o1], ⟨h0, h1', _⟩ =>
    let σ : Val := stmtVal slotE sqE w.length (fp + B2C.fs fn_idx% «verify_lean_pcs_statement»)
      [y1, t1, u1]
    have hcm : CallsMatch σ (flatCalls stmtPre σ)
        (stmtKids w.length slotE sqE (fp + B2C.fs fn_idx% «verify_lean_pcs_statement»)
          (bufL (fp + B2C.fs fn_idx% «verify_lean_pcs_statement») [5 * pcsMaxClaims]
            [hashLanes w] ++ Lin)) [o0, o1] := by
      rw [stmt_calls]
      exact ⟨rfl, decide_eq_true hne, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h1' rfl).1.symm⟩, trivial⟩
    -- the callees' relations, from their trees
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [stmt_calls] at hkf
    have hlp : coreProgram.Rel rd fn_idx% «verify_lean_pcs_statement_loop0»
        [σ (.n 12), σ (.n 9), σ (.n 7), σ (.n 1)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «verify_lean_pcs_statement_loop0»,
        [.n 12, .n 9, .n 7, .n 1], [], decide (σ (.n 11) ≠ 0)⟩ (by simp) (decide_eq_true hne)
    have hps' : coreProgram.Rel rd fn_idx% «pcs_statement» [σ (.n 7), σ (.n 0), σ (.n 2)] [] :=
      kidsFromInT_rel hkf ⟨fn_idx% «pcs_statement», [.n 7, .n 0, .n 2], [], true⟩ (by simp) rfl
    refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq' ↦ ?_, rfl, hne⟩
    · rw [hb, stmtBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_none fun y fs a r hm ↦ by simp [stmtPre] at hm)
    · rw [hb, stmtBody_eq]
      refine (holdsList_flat_ret stmtPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [stmtPre, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        List.map_cons, List.map_nil]
      exact ⟨rfl, ⟨c1, (rcBound_eq_gen_pow (n := pcsMaxClaims) (by decide)).trans d1, f1⟩, rfl,
        hk9, rfl, rfl, (pow_zero gen).trans word_one.symm, ⟨hin, fun _ ↦ hlp⟩, hps', rfl⟩
    · rw [flatMap_loadsEv _ _ rfl, show stmtPre.filterMap Stmt.loadS = [] from rfl] at hq'
      exact absurd hq' List.not_mem_nil
  · -- the words
    simp only [pcsMaxClaims, List.sum_cons, List.sum_nil, Bool.cond_true]
    omega
  · -- the shape, the entries and exactness
    obtain ⟨σ, ks, rfl, ⟨hQ, hQ'⟩, -, -, hK⟩ := hT
    have hw : walk σ fn.body = .ret (stmtPre.flatMap (flEvs σ)) [.n 13] := by
      rw [hb, stmtBody_eq]
      exact walk_flat _ _ _ rfl (dispOk_of_none fun y fs a r hm ↦ by simp [stmtPre] at hm)
    rw [stmt_calls] at hK
    rw [pcsHints, pcsStatementHints_eq, statementShp]
    refine placedT_node2 hf (by rw [hb]; exact stmt_pinned) hv' hw
      ((flat_parts σ stmtPre rfl).2.2.2.1.trans (stmt_calls σ)) (fun qs ↦ ?_) hK
      (fun h ↦ absurd hQ' (of_decide_eq_false h)) (fun h ↦ absurd h (by decide)) _
    rw [Digest.splice_flatND stmtPre rfl, show stmtPre.filterMap Digest.popSD =
      [some ("pcs_claims", .stack [.n 2]), none, none] from rfl]
    simp [Main.spliceS, Dest.words, hQ]

/-! ## Completeness, as `main` reads it -/

/-- **`verify_lean_pcs_statement` is complete on the claims and openings of a statement**, at the
deployed frame sizes and certificates, by a tree of the statement's shape, popping its honest
hints, exact at every node, within its shape's words: from the placed lemmas of `pcs_claim`,
`pcs_open` and `pcs_statement`. -/
theorem pcsCompleteW (hclaim : PcsClaimPlaced) (hopen : PcsOpenPlaced)
    (hstmt : PcsStatementPlaced) : PcsCompleteW B2C.fs B2C.cert pcsHints pcsT pcsB :=
  pcsCompleteW_of_placed (verify_lean_pcs_statement_placed hclaim hopen hstmt)

end
end LeanVM.Guest.B1.Pcs
