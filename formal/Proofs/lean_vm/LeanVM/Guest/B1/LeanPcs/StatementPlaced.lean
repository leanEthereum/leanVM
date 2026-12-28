/-
  LeanVM.Guest.B1.LeanPcs.StatementPlaced

  `lean_pcs_pack` and `lean_pcs_statement` complete, placed: a statement's hash of its claims'
  hashes.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashPlaced
public import LeanVM.Guest.B1.LeanPcs.Statement
public import LeanVM.Guest.B1.LeanPcs.SelWalk
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.LeanPcs.PlacedNode
public import LeanVM.Guest.B1.LeanPcs.RoundsPlaced
public import LeanVM.Guest.Budget.LeanPcsShape
import LeanVM.Guest.B1.LeanPcs.PowerAt
import LeanVM.Guest.B1.LeanPcs.BytePlaced
import LeanVM.Guest.B1.LeanPcs.FoldRoundsAtGrind
import LeanVM.Guest.B1.LeanPcs.GluedLeaves
import LeanVM.Guest.B1.Place.ArmFinal
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Exact.Ok
import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Program.LeanPcsClaim
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Lemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_statement»
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD

/-!
# `lean_pcs_statement`, placed

`lean_pcs_statement` writes its message (`statementCells`) in its own `HeapBuf` of `5 k / 2 + 3`
cells, hashes it with `lean_pcs_shake` and writes the statement's three cells at `out`. Its body is
a `match` on `rsel` of constants, then a flat run with a branch on the count's parity. At the honest
`ksel = g^(k - 1)`, `k - 1 = LEAN_PCS_PERIOD · m + r`, `g^m` popped, the body walks the flat run at
the arm `r` (`walk_selFlat`), with the same calls, buffer, hint and loads at every arm
(`snSel_parts`); it is placed as a node of the shape `stmtHashShp k` (`lean_pcs_statement_placed`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Count LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open _root_.LeanPcs (h40 tag32 digestOfBytes)

@[expose] public section

variable {cert : FnId → V → ℕ}

variable {rd : Reader}

/-! ## `lean_pcs_pack` -/

/-- `lean_pcs_pack` and its loop place nothing. -/
theorem pack_pure : coreProgram.PureIn [fn_idx% «lean_pcs_pack», fn_idx% «lean_pcs_pack_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`lean_pcs_pack` is complete, placed**: on `m ≥ 1` cells, the lanes `ls` (`2 m` at least) at
`g^lanesE` and their pairs' cells at `g^cellsE` among the caller's words. -/
theorem lean_pcs_pack_completeAt (κ : ℕ) {Lin : Layout} {lanesE cellsE m : ℕ} {ls : List UInt64}
    (hm0 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) (hls : 2 * m ≤ ls.length)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ lanesE) (ls.map fun w ↦ ofK (K.ofLane w)) ∧
      ∀ j < m, LoadHolds rd (gen ^ cellsE) j (pairCell ls j)) :
    CompleteAtDTB Deployed.fs cert κ fn_idx% «lean_pcs_pack» Lin [gen ^ lanesE, gen ^ cellsE, gen ^ m]
      (Returns []) (fun _ ↦ True) (packC + packS * m) :=
  (completeAt_of_rel_pureBat pack_pure List.mem_cons_self (fun rd hL ↦
    (lean_pcs_pack_iff rd _ _ _ _).mpr ⟨rfl, m, hm, rfl, fun j hj ↦
      (packAt_iff (hmem rd hL).1 (by omega)).mpr ((hmem rd hL).2 j hj)⟩) κ
    fun _ _ hn hv hb ↦ pack_total_le (args := [gen ^ lanesE, gen ^ cellsE, gen ^ m]) hm0 hm hn hv hb
      (gen_pow_eq_ofK m)).toDTB

/-- `lean_pcs_pack` hints nothing. -/
theorem pack_noWit : NoWitG fn_idx% «lean_pcs_pack» :=
  noWitG_of_callee (j := idx% «lean_pcs_statement») (by decide +kernel)

/-- `lean_pcs_pack` is exact on every valid tree. -/
theorem pack_exactOk : ExactOk fn_idx% «lean_pcs_pack» :=
  .free (exactFreeG_of_callee (j := idx% «lean_pcs_statement») (by decide +kernel))

/-- **`lean_pcs_pack`, placed**: `lean_pcs_pack_completeAt` as a leaf, `n_g = g^m`. -/
theorem lean_pcs_pack_placed {Lin : Layout} {lanesE cellsE m : ℕ} {ls : List UInt64}
    (hm0 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) (hls : 2 * m ≤ ls.length)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ lanesE) (ls.map fun w ↦ ofK (K.ofLane w)) ∧
      ∀ j < m, LoadHolds rd (gen ^ cellsE) j (pairCell ls j)) :
    PlacedAt cert fn_idx% «lean_pcs_pack» Lin [gen ^ lanesE, gen ^ cellsE, gen ^ m] (Returns [])
      (.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", m)]) [] := by
  obtain ⟨v, hv, hle⟩ := pack_words_le hm0 hm
  refine placedAt_of_leaf hv hle (fun q hq ↦ ?_)
    (CompleteAtDTBR.static pack_noWit pack_exactOk (lean_pcs_pack_completeAt 16 hm0 hm hls hmem).toR)
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK m

/-! ## `lean_pcs_statement`'s body -/

/-- `lean_pcs_statement`'s statements before its `ret`. -/
noncomputable def snPre : List Stmt := (fn% «lean_pcs_statement»).body.dropLast

theorem sn_body : (fn% «lean_pcs_statement»).body = snPre ⧺ [.ret []] := by kernel_rfl

theorem sn_not_loop : coreProgram.loop fn_idx% «lean_pcs_statement» = false := by decide +kernel

/-- `lean_pcs_statement` is exact on every valid tree. -/
theorem sn_exactOk : ExactOk fn_idx% «lean_pcs_statement» :=
  .free (exactFreeG_of_callee (j := idx% «verify_lean_pcs_statement») (by decide +kernel))

/-- **The run at the arm `r` of the `match` on `rsel`.** -/
noncomputable def snSel (r : ℕ) : List Stmt :=
  Memory.selL (val% «lean_pcs_statement» "rsel") r snPre

/-- Every `match` on `rsel` has at most `LEAN_PCS_PERIOD` arms. -/
theorem sn_arms : Memory.armLeL (val% «lean_pcs_statement» "rsel") leanPcsPeriod snPre = true := by
  decide +kernel

/-- The loads a flat statement can make, on either side of a branch. -/
def loadsAll : Stmt → List (V × ℕ)
  | .ite _ z n => (z ++ n).filterMap B1.Stmt.loadS
  | s => (B1.Stmt.loadS s).toList

theorem mem_loadsAll {σ : Val} {q : V × ℕ} : ∀ {pre : List Stmt},
    q ∈ pre.flatMap (loadsEv σ) → q ∈ pre.flatMap loadsAll
  | [], h => h
  | s :: pre, h => by
    rw [List.flatMap_cons, List.mem_append] at h ⊢
    rcases h with h | h
    · left
      cases s with
      | ite c z n =>
        simp only [loadsEv, loadsAll, List.filterMap_append, List.mem_append] at h ⊢
        split at h
        · exact Or.inl h
        · exact Or.inr h
      | _ => exact h
    · exact Or.inr (mem_loadsAll h)

/-- The loads of `lean_pcs_statement`: the count's word in the window table, its message's tag
cells, the last lane, the cell after the whole cells and the three cells at `out`. -/
def snLoads : List (V × ℕ) :=
  [(.n (val% «lean_pcs_statement» "tab_at"), 0), (.n (val% «lean_pcs_statement» "msg"), 0),
    (.n (val% «lean_pcs_statement» "msg"), 1), (.n (val% «lean_pcs_statement» "lane_at"), 4),
    (.n (val% «lean_pcs_statement» "tail"), 2), (.n (val% «lean_pcs_statement» "out"), 0),
    (.n (val% «lean_pcs_statement» "out"), 1), (.n (val% «lean_pcs_statement» "out"), 2)]

/-- The run at an arm: flat, its branch's arms atoms that hint nothing, and what it places, pops,
calls and loads. -/
noncomputable def snSelOk (r : ℕ) : Prop :=
  (snSel r).all Core.Stmt.flat = true ∧ (snSel r).all notDisp = true ∧
    (snSel r).all Digest.flatND = true ∧ (snSel r).filterMap Main.Stmt.addrS = [] ∧
    (snSel r).filterMap Main.Stmt.allocSz =
      [(.n (val% «lean_pcs_statement» "msg"), .inr (.n (val% «lean_pcs_statement» "msg_cells")))] ∧
    (snSel r).filterMap Digest.popSD =
      [some ("lean_pcs_periods", .stack [.n (val% «lean_pcs_statement» "periods")]), none, none] ∧
    (snSel r).filterMap Main.Stmt.callS =
      [(none, fn_idx% «lean_pcs_pack», [.n (val% «lean_pcs_statement» "hl"),
          .n (val% «lean_pcs_statement» "s6#1"), .n (val% «lean_pcs_statement» "half_g")], []),
        (none, fn_idx% «lean_pcs_shake», [.n (val% «lean_pcs_statement» "msg"),
          .n (val% «lean_pcs_statement» "pairs_g"), .n (val% «lean_pcs_statement» "sel"),
          .n (val% «lean_pcs_statement» "pad")],
          [.n (val% «lean_pcs_statement» "d01"), .n (val% «lean_pcs_statement» "d23"),
            .n (val% «lean_pcs_statement» "d45")])] ∧
    ((snSel r).flatMap loadsAll).all (fun q ↦ snLoads.contains q) = true

noncomputable instance (r : ℕ) : Decidable (snSelOk r) := by unfold snSelOk; infer_instance

/-- **The run at every arm is flat, with the same buffer, hint, calls and loads.** -/
theorem snSel_parts {r : ℕ} (hr : r < leanPcsPeriod) : snSelOk r := by
  have h : ((List.range leanPcsPeriod).all fun r ↦ decide (snSelOk r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))

/-- **The core values at a valuation of `snRef`'s names.** -/
theorem snσ (ρ : SnName → E) :
    snMap.sig ρ (.n (val% «lean_pcs_statement» "rsel")) = ρ .rsel ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "periods")) = ρ .periods ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "msg")) = ρ .msg ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "msg_cells")) = snHalf.eval ρ * word 8 0 ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "hl")) = ρ .hl ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "out")) = ρ .out ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "half_g")) = snHalf.eval ρ ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "s6#1")) = ρ .msg * word 4 0 ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "pairs_g")) = snPairs.eval ρ ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "sel")) = ρ .sel ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "pad")) = ρ .cnt * ρ .place + ρ .pad ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "d01")) = ρ .d0 ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "d23")) = ρ .d1 ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "d45")) = ρ .d2 ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "tab_at")) = ρ .tabs * snKg.eval ρ ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "lane_at")) =
      ρ .hl * ((Tm.v SnName.ksel).powC 5).eval ρ ∧
    snMap.sig ρ (.n (val% «lean_pcs_statement» "tail")) = snTail.eval ρ :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## `lean_pcs_statement`, placed -/

/-- `lean_pcs_statement`'s callees at `k` hashes: `lean_pcs_pack` on the lanes and the message,
`lean_pcs_shake` on the message, at the buffer `g^c`. -/
noncomputable def snKids (hashes : List Bytes) (hlE c : ℕ) : List Kid :=
  [⟨fn_idx% «lean_pcs_pack», true,
      [gen ^ hlE, gen ^ (c + 2), gen ^ statementHalf hashes.length],
      [(hlE, (hashLanes hashes).map fun w ↦ ofK (K.ofLane w)), (c, statementCells hashes)],
      Returns []⟩,
    ⟨fn_idx% «lean_pcs_shake», true,
      [gen ^ c, gen ^ (statementWhole hashes.length / 2), gen ^ statementSel hashes.length,
        statementPad hashes.length],
      [(c, statementCells hashes)],
      Returns [cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 0,
        cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 1,
        cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 2]⟩]

/-- A node of two shapes with bounds has its frame's, its `HeapBuf`s' and theirs. -/
theorem _root_.LeanVM.Guest.Budget.Shp.eval_node2 {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ}
    {f : FnId} {heap : ℕ} {a b : Shp} {va vb : ℕ} (ha : a.eval α cert ω = some va)
    (hb : b.eval α cert ω = some vb) :
    (Shp.node f heap [a, b]).eval α cert ω =
      some (ω f + (bif α then heap else 0) + (va + (vb + 0))) := by
  simp only [Shp.eval, Shp.evalL, ha, hb, Option.map_some]

/-- **The words of the hash of a statement of `k` claims**: its frame, its message and its callees'
bounds, `lean_pcs_pack`'s on the whole cells and `lean_pcs_shake`'s on the block pairs. -/
theorem stmtHashShp_words {k : ℕ} (h1 : 1 ≤ k) (h255 : k ≤ leanPcsMaxClaims) :
    ∃ vp vs, (Shp.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", statementHalf k)]).eval
        true wcertOf Deployed.fs = some vp ∧
      (Shp.leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", statementWhole k / 2)]).eval
        true wcertOf Deployed.fs = some vs ∧
      (stmtHashShp k).eval true wcertOf Deployed.fs =
        some (Deployed.fs fn_idx% «lean_pcs_statement» + (statementHalf k + 3) + (vp + (vs + 0))) := by
  have hM : leanPcsMaxClaims = 255 := rfl
  obtain ⟨vp, hvp, -⟩ := pack_words_le (m := statementHalf k) (by simp only [statementHalf]; omega)
    (by simp only [statementHalf]; omega)
  obtain ⟨vs, hvs, -⟩ := shake_words_le (p := statementWhole k / 2) (by simp only [statementWhole]; omega)
  exact ⟨vp, vs, hvp, hvs, Shp.eval_node2 hvp hvs⟩

/-- A range check's words on a memory defined below `2^16`, at `g^e`, `e < n ≤ 2^16`. -/
theorem rangeAt_low {rd : Reader} (hlow : LowDef 16 rd) {e n : ℕ} (he : e < n) (hn : n ≤ 2 ^ 16) :
    ∃ y t1 t2, LoadHolds rd (gen ^ e) 0 t1 ∧ snBound n = gen ^ e * y ∧ LoadHolds rd y 0 t2 := by
  obtain ⟨h1, hk, h2⟩ := rc_complete_low hlow (K := n) hn he
  exact ⟨_, _, _, by rw [gen_pow_eq_ofK]; exact h1,
    by rw [snBound_eq (by omega), gen_pow_eq_ofK, gen_pow_eq_ofK]; exact hk, h2⟩

/-- **`lean_pcs_statement`, placed**, on `k` hashes of `40` bytes, `1 ≤ k ≤ LEAN_PCS_MAX_CLAIMS`,
their lanes at `g^hlE`, the statement's three cells at `g^outE` and the exponent table at `g^sqE`
among the caller's words: it returns nothing, by a node of the shape `stmtHashShp k` that pops
`g^m`, `k - 1 = LEAN_PCS_PERIOD · m + r` (`Prover.leanPcsPeriods`). -/
theorem lean_pcs_statement_placed {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h255 : hashes.length ≤ leanPcsMaxClaims) (hb40 : ∀ x ∈ hashes, x.length = 40)
    (hlE outE sqE : ℕ) (Lin : Layout)
    (hhl : (hlE, hashes.flatMap fun x ↦ digestLanes (digestOfBytes x)) ∈ Lin)
    (hout : (outE, LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag (statementInput hashes) ++ List.replicate 8 0)) ∈ Lin)
    (hsq : (sqE, expTabAllWords) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_statement» Lin
      [VerifySub.ptr hlE, VerifySub.ptr outE, gen ^ (hashes.length - 1),
        VerifySub.ptr sqE * gen ^ winTabAt] (Returns [])
      (stmtHashShp hashes.length) [LeanVM.Guest.Prover.leanPcsPeriods hashes.length] := by
  set k := hashes.length with hk
  have hP : leanPcsPeriod = 34 := rfl
  have hM : leanPcsMaxClaims = 255 := rfl
  -- the arm and the periods
  set r := (k - 1) % leanPcsPeriod with hr_def
  set m := (k - 1) / leanPcsPeriod with hm_def
  have hr : r < leanPcsPeriod := Nat.mod_lt _ (by decide)
  have hkm : k = leanPcsPeriod * m + r + 1 := by rw [hr_def, hm_def, Nat.div_add_mod]; omega
  have hm8 : m < leanPcsMaxClaims / leanPcsPeriod + 1 := by rw [hm_def, hP, hM]; omega
  obtain ⟨hflat, hnd, hfnd, haddrs, halloc, hpops, hcalls, hloads⟩ := snSel_parts hr
  obtain ⟨hok, hlc, hD⟩ := statement_shape h1 h255 hb40
  have hlenC : (statementCells hashes).length = statementHalf k + 3 := length_statementCells hashes
  have hlanes : (hashLanes hashes).length = 5 * k := length_hashLanes hashes
  have hpm : statementWhole k / 2 ≤ leanPcsMaxBlockPairs := by
    rw [show leanPcsMaxBlockPairs = 37 from rfl]
    unfold statementWhole
    rw [hM] at h255
    omega
  rw [← hashLanes_words] at hhl
  rw [slotCells_eq] at hout
  set d0 := cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 0
  set d1 := cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 1
  set d2 := cellN (spongeState 0x1F (tag32 statementTag ++ statementInput hashes)) false 2
  -- the callees' shapes and words
  obtain ⟨vp, vs, hvp, hvs, hev⟩ := stmtHashShp_words h1 h255
  have hpk : ∀ c, PlacedAt cert fn_idx% «lean_pcs_pack»
      [(hlE, (hashLanes hashes).map fun w ↦ ofK (K.ofLane w)), (c, statementCells hashes)]
      [gen ^ hlE, gen ^ (c + 2), gen ^ statementHalf k] (Returns [])
      (.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", statementHalf k)]) [] := fun c ↦
    lean_pcs_pack_placed (by unfold statementHalf; omega) (by unfold statementHalf; omega)
      (by rw [hlanes]; unfold statementHalf; omega) fun rd hL ↦ by
        have hm : ReadsAt rd (gen ^ c) (statementCells hashes) :=
          Da.reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        refine ⟨Da.reads_of_memL hL List.mem_cons_self, fun j hj ↦ ?_⟩
        rw [pow_add]
        exact ((statementCells_reads hashes _).mp hm).2.1 j hj
  have hsk : ∀ c, PlacedAt cert fn_idx% «lean_pcs_shake» [(c, statementCells hashes)]
      [gen ^ c, gen ^ (statementWhole k / 2), gen ^ statementSel k, statementPad k]
      (Returns [d0, d1, d2])
      (.leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", statementWhole k / 2)]) [] :=
    fun c ↦ by
      have h := lean_pcs_shake_sponge_byte_placed (cert := cert) (v := k)
        (lt_of_le_of_lt h255 (by decide)) hok hpm hlc (statementCells_tops hashes)
        (statement_holdsBytes hb40) (by rw [hD]; omega) c _ (List.mem_singleton_self _)
      rw [hD, List.append_assoc, show VerifySub.ptr c = gen ^ c from (gen_pow_eq_ofK c).symm] at h
      rwa [statementPad]
  refine ⟨_, hev, ?_⟩
  rw [show VerifySub.ptr hlE = gen ^ hlE from (gen_pow_eq_ofK hlE).symm,
    show VerifySub.ptr outE = gen ^ outE from (gen_pow_eq_ofK outE).symm]
  refine ((completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) (find% «lean_pcs_statement»)
    sn_not_loop 16 Lin [gen ^ hlE, gen ^ outE, gen ^ (k - 1), VerifySub.ptr sqE * gen ^ winTabAt] []
    (pre := snSel r) (vs := []) hflat haddrs [statementHalf k + 3] (fun _ ↦ [statementCells hashes])
    (fun _ ↦ List.Forall₂.cons (by rw [hlenC]) List.Forall₂.nil)
    (fun fp ↦ snKids hashes hlE (fp + Deployed.fs fn_idx% «lean_pcs_statement»))
    (fun _ σ ↦ σ (.n (val% «lean_pcs_statement» "rsel")) = gen ^ r ∧
      σ (.n (val% «lean_pcs_statement» "periods")) = gen ^ m)
    (fun rd ↦ [PlacedT (.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", statementHalf k)])
        [] rd,
      PlacedT (.leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", statementWhole k / 2)])
        [] rd])
    [vp, vs] (vp + (vs + 0))
    (fun fp ↦ ⟨fun _ ↦ (hpk _).at hvp, fun _ ↦ (hsk _).at hvs, trivial⟩)
    (fun fp ↦ by simp [snKids, kidsBoundL]) (fun _ _ ↦ le_rfl) (fun fp kd hkd _ i hi ↦ ?_)
    (fun fp rd hB hLin kd hkd ↦ ?_) ?_).mono (by simp only [List.sum_singleton]; exact le_rfl)
      fun _ _ h ↦ h).monoNV fun rd t _ _ hv' hT ↦ ?_
  · -- the callees read the caller's words and the message
    simp only [snKids, List.mem_cons, List.not_mem_nil, or_false] at hkd
    obtain ⟨q, hq, h1', h2'⟩ := hi
    rcases hkd with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Or.inl ⟨_, hhl, h1', h2'⟩
      · exact Or.inr ⟨_, List.mem_singleton_self _, h1', h2'⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact Or.inr ⟨_, List.mem_singleton_self _, h1', h2'⟩
  · simp only [snKids, List.mem_cons, List.not_mem_nil, or_false] at hkd
    have hm := hB _ (List.mem_singleton_self _)
    rcases hkd with rfl | rfl
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hLin _ hhl
      · exact hm
    · intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact hm
  · -- the honest valuation
    intro fp outs ho rd hlow hB hLin hKF
    set c := fp + Deployed.fs fn_idx% «lean_pcs_statement» with hc
    obtain ⟨o1, o2, rfl⟩ : ∃ a b, outs = [a, b] := by
      rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
      all_goals first | exact ⟨a, b, rfl⟩ | exact (show False from ho).elim |
        exact (show _ ∧ False from ho).2.elim | exact (show _ ∧ _ ∧ False from ho).2.2.elim
    obtain ⟨ho1, ho2, -⟩ : (true = true → o1.1 = [] ∧ o1.2 = []) ∧
        (true = true → o2.1 = [d0, d1, d2] ∧ o2.2 = []) ∧ True := ho
    have hm : ReadsAt rd (gen ^ c) (statementCells hashes) :=
      Da.reads_of_memL hB (List.mem_singleton_self _)
    have hLs : ReadsAt rd (gen ^ hlE) ((hashLanes hashes).map fun w ↦ ofK (K.ofLane w)) :=
      Da.reads_of_memL hLin hhl
    have hsl : ReadsAt rd (gen ^ outE) [d0, d1, ofK (d2.limb 0)] := Da.reads_of_memL hLin hout
    have htag : ReadsAt rd (gen ^ c) statementTagCells := ((statementCells_reads hashes _).mp hm).1
    have hwin := winTabs_of_expTab (by
      rw [show VerifySub.ptr sqE = gen ^ sqE from (gen_pow_eq_ofK sqE).symm]
      exact Da.reads_of_memL hLin hsq)
    obtain ⟨hpack, hlast⟩ := (statementAt_cells h1 h255 hLs htag).mpr hm
    -- the arm's words and the periods'
    obtain ⟨ehalf, epairs, esel, eodd, eoff⟩ := statement_arm_eq r m
    rw [← hkm] at ehalf epairs esel eodd eoff
    obtain ⟨last, hite⟩ : ∃ last, if (r + 1) % 2 = 1 then
        LoadHolds rd (gen ^ hlE * (gen ^ (k - 1)) ^ 5) 4 last ∧
          LoadHolds rd (gen ^ c * (gen ^ statementHalf (r + 1) * (gen ^ m) ^ leanPcsPeriodCells)) 2 last
        else LoadHolds rd (gen ^ c *
          (gen ^ statementHalf (r + 1) * (gen ^ m) ^ leanPcsPeriodCells)) 2 0 := by
      have e5 : (gen ^ (k - 1)) ^ 5 = gen ^ (5 * (k - 1)) := by rw [← pow_mul, Nat.mul_comm]
      rw [eodd, ehalf, e5]
      by_cases hodd : k % 2 = 1
      · rw [ite_pos' hodd] at hlast
        obtain ⟨last, h⟩ := hlast
        exact ⟨last, by rw [ite_pos' hodd]; exact h⟩
      · rw [ite_neg' hodd] at hlast
        exact ⟨0, by rw [ite_neg' hodd]; exact hlast⟩
    have hksel : gen ^ (k - 1) = gen ^ r * (gen ^ m) ^ leanPcsPeriod := by
      rw [← pow_mul, ← pow_add]; congr 1; rw [hkm]; ring_nf; omega
    obtain ⟨y, t1, t2, hr1⟩ := rangeAt_low hlow (e := k - 1) (n := leanPcsMaxClaims) (by omega) (by decide)
    obtain ⟨py, pt1, pt2, hr2⟩ := rangeAt_low hlow (e := m) hm8 (by decide)
    obtain ⟨ry, rt1, rt2, hr3⟩ := rangeAt_low hlow (e := r) hr (by decide)
    obtain ⟨ky, kt1, kt2, hr4⟩ := rangeAt_low hlow (e := k) (n := 256) (by omega) (by decide)
    obtain ⟨hy, ht1, ht2, hr5⟩ := rangeAt_low hlow (e := statementHalf k) (n := leanPcsStmtCells + 1)
      (by simp only [statementHalf, leanPcsStmtCells]; omega) (by decide)
    have ekg : gen ^ (k - 1) * gen = gen ^ k := by rw [← pow_succ]; congr 1; omega
    rw [← ekg] at hr4
    rw [← ehalf] at hr5 hpack
    have hcnt : LoadHolds rd (VerifySub.ptr sqE * gen ^ winTabAt * (gen ^ (k - 1) * gen)) 0 (word k 0) := by
      rw [ekg, loadHolds_mul_gen_pow, Nat.add_zero, word_eOfNat]
      exact hwin k (lt_of_le_of_lt h255 (by simp only [leanPcsMaxClaims, winTabBits]; norm_num))
    set ρ := snVal (gen ^ hlE) (gen ^ outE) (gen ^ (k - 1)) (VerifySub.ptr sqE * gen ^ winTabAt)
      y t1 t2 (gen ^ m) py pt1 pt2 (gen ^ r) ry rt1 rt2 (word ((r + 1) % 2) 0)
      (litField (2 ^ (8 * statementOff (r + 1)))) (litField (31 * 2 ^ (8 * statementOff (r + 1) + 8)))
      (gen ^ statementHalf (r + 1)) (gen ^ (statementWhole (r + 1) / 2)) (gen ^ statementSel (r + 1))
      ky kt1 kt2 (word k 0) hy ht1 ht2 (gen ^ c) last d0 d1 d2 with hρ
    obtain ⟨sRsel, sPer, sMsg, sMsgC, sHl, sOut, sHalf, sCells, sPairs, sSel, sPad, sD0, sD1, sD2,
      sTab, sLane, sTail⟩ := snσ ρ
    obtain ⟨-, ehalf', epairs', ekg', e5', etail'⟩ := sn_pows ρ
    simp only [hρ, snVal] at sRsel sPer sMsg sMsgC sHl sOut sHalf sCells sPairs sSel sPad sD0
    simp only [hρ, snVal] at sD1 sD2 sTab sLane sTail ehalf' epairs' ekg' e5' etail'
    rw [ehalf'] at sHalf sMsgC
    rw [epairs'] at sPairs
    rw [ekg'] at sTab
    rw [e5'] at sLane
    rw [etail'] at sTail
    rw [ehalf] at sHalf sMsgC sTail
    rw [epairs] at sPairs
    have hpad : word k 0 * litField (2 ^ (8 * statementOff (r + 1))) +
        litField (31 * 2 ^ (8 * statementOff (r + 1) + 8)) = statementPad k := by
      rw [eoff, statementPad_eq]
    rw [hpad] at sPad
    set σ := snMap.sig ρ with hσ
    have hfc : flatCalls (snSel r) σ =
        [⟨fn_idx% «lean_pcs_pack», [.n (val% «lean_pcs_statement» "hl"),
            .n (val% «lean_pcs_statement» "s6#1"), .n (val% «lean_pcs_statement» "half_g")], [], true⟩,
          ⟨fn_idx% «lean_pcs_shake», [.n (val% «lean_pcs_statement» "msg"),
            .n (val% «lean_pcs_statement» "pairs_g"), .n (val% «lean_pcs_statement» "sel"),
            .n (val% «lean_pcs_statement» "pad")],
            [.n (val% «lean_pcs_statement» "d01"), .n (val% «lean_pcs_statement» "d23"),
              .n (val% «lean_pcs_statement» "d45")], true⟩] := by
      unfold flatCalls
      rw [filterMap_callSF _ hnd, hcalls]
      rfl
    have e4 : (word 4 0 : E) = gen ^ 2 := word_two_pow (a := 2) (by decide)
    have hcm : CallsMatch σ (flatCalls (snSel r) σ) (snKids hashes hlE c) [o1, o2] := by
      rw [hfc]
      refine ⟨rfl, rfl, fun _ ↦ ⟨?_, (ho1 rfl).1.symm⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
      · simp only [List.map_cons, List.map_nil, sHl, sCells, sHalf, e4, ← pow_add]
        rfl
      · simp only [List.map_cons, List.map_nil, sMsg, sPairs, sSel, sPad, esel]
        rfl
      · rw [(ho2 rfl).1]
        simp only [List.map_cons, List.map_nil, sD0, sD1, sD2]
    -- `lean_pcs_shake`'s relation, from its placed tree
    have hkRel : coreProgram.Rel rd fn_idx% «lean_pcs_shake»
        [gen ^ c, gen ^ (statementWhole k / 2), gen ^ statementSel k, statementPad k] [d0, d1, d2] := by
      obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
      rw [hfc] at hkf
      have := kidsFromInT_rel hkf ⟨fn_idx% «lean_pcs_shake», [.n (val% «lean_pcs_statement» "msg"),
        .n (val% «lean_pcs_statement» "pairs_g"), .n (val% «lean_pcs_statement» "sel"),
        .n (val% «lean_pcs_statement» "pad")], [.n (val% «lean_pcs_statement» "d01"),
        .n (val% «lean_pcs_statement» "d23"), .n (val% «lean_pcs_statement» "d45")], true⟩
        (by simp) rfl
      simpa only [List.map_cons, List.map_nil, sMsg, sPairs, sSel, sPad, sD0, sD1, sD2, esel] using this
    rw [← epairs, ← esel, ← hpad] at hkRel
    have hsat := snRef_sat (rd := rd) fn_idx% «lean_pcs_pack» fn_idx% «lean_pcs_shake»
      (fun rd ↦ coreProgram.Rel rd fn_idx% «lean_pcs_pack»)
      (fun rd ↦ coreProgram.Rel rd fn_idx% «lean_pcs_shake») (last := last) hr hr1 hr2 hksel hr3 hr4 hcnt
      hr5 htag hpack hite hkRel (limb2_cellN _ _ _) hsl
    obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := snMap) (pos := []) (kret := fun r ↦ r = [])
      sn_linked rfl hsat rfl (sn_callsOk rd)
    have hdo : ∀ s ∈ snSel r, DispOk σ s := dispOk_of hnd
    have hw : walk σ (fn% «lean_pcs_statement»).body = .ret ((snSel r).flatMap (flEvs σ)) [] := by
      have hsat' := walk_sat (P := coreProgram) (fn% «lean_pcs_statement»).body
        (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_statement»))) hh
      rw [sn_body] at hsat' ⊢
      exact walk_selFlat (by rw [sRsel, gen_pow_eq_ofK]) hr (by decide) sn_arms hflat hdo hsat'
    refine ⟨σ, hp', hw, hh, ?_, ?_, hcm, fun q hq ↦ ?_, sRsel, sPer⟩
    · rw [halloc]
      simp only [List.map_cons, List.map_nil, Sum.elim_inr, sMsgC]
      rw [show (word 8 0 : E) = gen ^ 3 from word_two_pow (a := 3) (by decide), ← pow_add,
        logG_gen_pow (by unfold statementHalf; omega)]
    · rw [halloc]
      simp only [List.map_cons, List.map_nil, bases, sMsg, gen_pow_eq_ofK]
    · -- the loads
      have hq' := List.all_eq_true.mp hloads q (mem_loadsAll hq)
      simp only [snLoads, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq'
      have hown : ∀ i, c ≤ i → i < c + (statementHalf k + 3) →
          RegionL (bufL c [statementHalf k + 3] [statementCells hashes]) i := fun i h1' h2' ↦
        ⟨_, List.mem_singleton_self _, h1', by rw [hlenC]; exact h2'⟩
      have hsl3 : ∀ i, outE ≤ i → i < outE + 3 → RegionL Lin i := fun i h1' h2' ↦
        ⟨_, hout, h1', h2'⟩
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · obtain ⟨e, hreg⟩ := tab_region hsq (b := k) (by omega)
        refine ⟨_, ?_, Or.inl hreg⟩
        rw [sTab, ekg]
        exact e
      · exact ⟨c + 0, by rw [sMsg]; exact Da.limb0_gen_pow_mul c 0,
          Or.inr (hown _ (by omega) (by omega))⟩
      · exact ⟨c + 1, by rw [sMsg]; exact Da.limb0_gen_pow_mul c 1,
          Or.inr (hown _ (by omega) (by omega))⟩
      · refine ⟨hlE + 5 * (k - 1) + 4, by
          rw [sLane, ← pow_mul, ← pow_add, Nat.mul_comm (k - 1)]; exact Da.limb0_gen_pow_mul _ 4,
          Or.inl ⟨_, hhl, by omega, ?_⟩⟩
        show hlE + 5 * (k - 1) + 4 < hlE + ((hashLanes hashes).map fun w ↦ ofK (K.ofLane w)).length
        rw [List.length_map, hlanes]
        omega
      · exact ⟨c + statementHalf k + 2, by rw [sTail, ← pow_add]; exact Da.limb0_gen_pow_mul _ 2,
          Or.inr (hown _ (by omega) (by omega))⟩
      · exact ⟨outE + 0, by rw [sOut]; exact Da.limb0_gen_pow_mul _ 0,
          Or.inl (hsl3 _ (by omega) (by omega))⟩
      · exact ⟨outE + 1, by rw [sOut]; exact Da.limb0_gen_pow_mul _ 1,
          Or.inl (hsl3 _ (by omega) (by omega))⟩
      · exact ⟨outE + 2, by rw [sOut]; exact Da.limb0_gen_pow_mul _ 2,
          Or.inl (hsl3 _ (by omega) (by omega))⟩
  · -- the shape, the hint and exactness
    obtain ⟨σ, ks, rfl, ⟨hQr, hQp⟩, -, -, hK⟩ := hT
    obtain ⟨fn, hf, -, es, vs', hw, -⟩ := id hv'
    obtain rfl : fn = fn% «lean_pcs_statement» :=
      Option.some.inj (hf.symm.trans (find% «lean_pcs_statement»))
    rw [sn_body] at hw
    obtain rfl := walk_sel_ret (by rw [hQr, gen_pow_eq_ofK]) hr (by decide) sn_arms hflat
      (dispOk_of hnd) hw
    rw [← sn_body] at hw
    have hfc : flatCalls (snSel r) σ =
        [⟨fn_idx% «lean_pcs_pack», [.n (val% «lean_pcs_statement» "hl"),
            .n (val% «lean_pcs_statement» "s6#1"), .n (val% «lean_pcs_statement» "half_g")], [], true⟩,
          ⟨fn_idx% «lean_pcs_shake», [.n (val% «lean_pcs_statement» "msg"),
            .n (val% «lean_pcs_statement» "pairs_g"), .n (val% «lean_pcs_statement» "sel"),
            .n (val% «lean_pcs_statement» "pad")],
            [.n (val% «lean_pcs_statement» "d01"), .n (val% «lean_pcs_statement» "d23"),
              .n (val% «lean_pcs_statement» "d45")], true⟩] := by
      unfold flatCalls
      rw [filterMap_callSF _ hnd, hcalls]
      rfl
    rw [hfc] at hK
    have hcs : calls ((Memory.selL (val% «lean_pcs_statement» "rsel") r snPre).flatMap (flEvs σ)) = _ :=
      (flat_parts σ _ hflat).2.2.2.1.trans hfc
    have h := placedT_node (find% «lean_pcs_statement») hv' hw
      (Tree.every_node.mp (every_exact_of_ok sn_exactOk hv' rfl)).1
      (shps := [.leaf fn_idx% «lean_pcs_pack» [(param% lean_pcs_pack "n_g", statementHalf k)],
        .leaf fn_idx% «lean_pcs_shake» [(param% lean_pcs_shake "pairs_g", statementWhole k / 2)]])
      (pops := [[], []]) (by rw [hcs]; exact hK)
      (by rw [hcs]; exact .cons (fun _ ↦ rfl) (.cons (fun _ ↦ rfl) .nil)) rfl (5 * k / 2 + 3)
    rw [Digest.splice_flatND (Memory.selL (val% «lean_pcs_statement» "rsel") r snPre) hfnd,
      show (Memory.selL (val% «lean_pcs_statement» "rsel") r snPre).filterMap Digest.popSD = _ from hpops]
      at h
    simp [Main.spliceS, Dest.words, hQp, hm_def] at h
    exact h

end
end LeanVM.Guest.B1.LeanPcs
