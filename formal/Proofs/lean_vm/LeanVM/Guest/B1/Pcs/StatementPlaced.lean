/-
  LeanVM.Guest.B1.Pcs.StatementPlaced

  `pcs_pack` and `pcs_statement` complete, placed: a statement's hash of its claims' hashes.
-/

module

public import LeanVM.Guest.B1.Pcs.HashPlaced
public import LeanVM.Guest.B1.Pcs.Statement
public import LeanVM.Guest.B1.Pcs.SelWalk
public import LeanVM.Guest.B1.Digest.PlacedPops
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Core.StmtsAppend
import LeanVM.Core.Lemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_statement»
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `pcs_statement`, placed

`pcs_statement` writes its message in its own `HeapBuf`: the tag's two cells, the claims' hashes'
lanes two a cell (`pcs_pack`), then the last lane alone or a zero cell (`statementCells`). It
hashes the message with `pcs_keccak` and writes the statement's three cells at `slot`.

Its body is a `match` on `ksel` of constants, then a flat run with a branch on the count's parity.
At the honest valuation the selector's word is `g^(k - 1)`, so the body walks the flat run at that
arm (`walk_selFlat`), the same calls, buffer and loads at every arm (`snSel_parts`).

* `pcs_pack_completeAt`: `pcs_pack` places nothing, so it is complete placed from its relation.
* **`pcs_statement_placed`**: `pcs_statement` as a leaf of the statement's shape (`PlacedAt`), on
  the claims' hashes' lanes at `g^hlE` and the statement's three cells at `g^slotE` among the
  caller's words.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Count LeanVM.Guest.Budget
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanPcs (h40 tag32 digestOfBytes)

@[expose] public section

variable {cert : FnId → V → ℕ}

variable {rd : Reader}

/-! ## `pcs_pack` -/

/-- `pcs_pack` and its loop place nothing. -/
theorem pack_pure : coreProgram.PureIn [fn_idx% «pcs_pack», fn_idx% «pcs_pack_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`pcs_pack` is complete, placed**: on `m ≥ 1` cells, the lanes `ls` (`2 m` at least) at
`g^lanesE` and their pairs' cells at `g^cellsE` among the caller's words. -/
theorem pcs_pack_completeAt (κ : ℕ) {Lin : Layout} {lanesE cellsE m : ℕ} {ls : List UInt64}
    (hm0 : 1 ≤ m) (hm : m < 2 ^ 64 - 1) (hls : 2 * m ≤ ls.length)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ lanesE) (ls.map fun w ↦ ofK (K.ofLane w)) ∧
      ∀ j < m, LoadHolds rd (gen ^ cellsE) j (pairCell ls j)) :
    CompleteAtDTB Deployed.fs cert κ fn_idx% «pcs_pack» Lin [gen ^ lanesE, gen ^ cellsE, gen ^ m]
      (Returns []) (fun _ ↦ True) (packC + packS * m) :=
  (completeAt_of_rel_pureBat pack_pure List.mem_cons_self (fun rd hL ↦
    (pcs_pack_iff rd _ _ _ _).mpr ⟨rfl, m, hm, rfl, fun j hj ↦
      (packAt_iff (hmem rd hL).1 (by omega)).mpr ((hmem rd hL).2 j hj)⟩) κ
    fun _ _ hn hv hb ↦ pack_total_le (args := [gen ^ lanesE, gen ^ cellsE, gen ^ m]) hm0 hm hn hv hb
      (gen_pow_eq_ofK m)).toDTB

/-! ## `pcs_statement`'s body -/

/-- `pcs_statement`'s statements before its `ret`. -/
noncomputable def snPre : List Stmt := (fn% «pcs_statement»).body.dropLast

theorem sn_body : (fn% «pcs_statement»).body = snPre ⧺ [.ret []] := by kernel_rfl

theorem sn_not_loop : coreProgram.loop fn_idx% «pcs_statement» = false := by decide +kernel

/-- **The run at the arm `r` of the `match` on `ksel`.** -/
noncomputable def snSel (r : ℕ) : List Stmt :=
  Memory.selL (val% «pcs_statement» "ksel") r snPre

/-- Every `match` on `ksel` has at most `PCS_MAX_CLAIMS` arms. -/
theorem sn_arms : Memory.armLeL (val% «pcs_statement» "ksel") pcsMaxClaims snPre = true := by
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

/-- The loads of `pcs_statement`: its message's tag cells, the last lane, the cell after the whole
cells and the three cells at `slot`. -/
def snLoads : List (V × ℕ) :=
  [(.n (val% «pcs_statement» "msg"), 0), (.n (val% «pcs_statement» "msg"), 1),
    (.n (val% «pcs_statement» "s8.t.s0#0"), 0), (.n (val% «pcs_statement» "tail"), 2),
    (.n (val% «pcs_statement» "slot"), 0), (.n (val% «pcs_statement» "slot"), 1),
    (.n (val% «pcs_statement» "slot"), 2)]

/-- The run at an arm: flat, and what it places, calls and loads. -/
noncomputable def snSelOk (r : ℕ) : Prop :=
  (snSel r).all Core.Stmt.flat = true ∧ (snSel r).all notDisp = true ∧
    (snSel r).filterMap Main.Stmt.addrS = [] ∧
    (snSel r).filterMap Main.Stmt.allocSz =
      [(.n (val% «pcs_statement» "msg"), .inl pcsStmtMsg)] ∧
    (snSel r).filterMap Main.Stmt.callS =
      [(none, fn_idx% «pcs_pack», [.n (val% «pcs_statement» "hl"),
          .n (val% «pcs_statement» "s6#1"), .n (val% «pcs_statement» "half_g")], []),
        (none, fn_idx% «pcs_keccak», [.n (val% «pcs_statement» "msg"),
          .n (val% «pcs_statement» "pairs_g"), .n (val% «pcs_statement» "sel"),
          .n (val% «pcs_statement» "pad0"), .n (val% «pcs_statement» "pad1")],
          [.n (val% «pcs_statement» "d01"), .n (val% «pcs_statement» "d23"),
            .n (val% «pcs_statement» "d45")])] ∧
    ((snSel r).flatMap loadsAll).all (fun q ↦ snLoads.contains q) = true

noncomputable instance (r : ℕ) : Decidable (snSelOk r) := by unfold snSelOk; infer_instance

/-- **The run at every arm is flat, with the same buffer, calls and loads.** -/
theorem snSel_parts {r : ℕ} (hr : r < pcsMaxClaims) : snSelOk r := by
  have h : ((List.range pcsMaxClaims).all fun r ↦ decide (snSelOk r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r (List.mem_range.mpr hr))

/-- **The core values at a valuation of `snRef`'s names.** -/
theorem snσ (ρ : SnName → E) :
    snMap.sig ρ (.n (val% «pcs_statement» "ksel")) = ρ .ksel ∧
    snMap.sig ρ (.n (val% «pcs_statement» "msg")) = ρ .msg ∧
    snMap.sig ρ (.n (val% «pcs_statement» "hl")) = ρ .hl ∧
    snMap.sig ρ (.n (val% «pcs_statement» "slot")) = ρ .slot ∧
    snMap.sig ρ (.n (val% «pcs_statement» "half_g")) = ρ .half ∧
    snMap.sig ρ (.n (val% «pcs_statement» "s6#1")) = ρ .msg * word 4 0 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "pairs_g")) = ρ .pairs ∧
    snMap.sig ρ (.n (val% «pcs_statement» "sel")) = ρ .sel ∧
    snMap.sig ρ (.n (val% «pcs_statement» "pad0")) = ρ .pad0 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "pad1")) = ρ .pad1 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "d01")) = ρ .d0 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "d23")) = ρ .d1 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "d45")) = ρ .d2 ∧
    snMap.sig ρ (.n (val% «pcs_statement» "s8.t.s0#0")) = ρ .hl * ρ .lane ∧
    snMap.sig ρ (.n (val% «pcs_statement» "tail")) = ρ .msg * ρ .half :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl,
    by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- `pcs_statement` pops nothing and is exact on every valid tree. -/
theorem sn_static : NoWitG fn_idx% «pcs_statement» ∧ ExactOk fn_idx% «pcs_statement» :=
  ⟨noWitG_of_callee (j := idx% «verify_lean_pcs_statement») (by decide +kernel),
    .free (exactFreeG_of_callee (j := idx% «verify_lean_pcs_statement») (by decide +kernel))⟩

/-! ## `pcs_statement`, placed -/

/-- The words of `pcs_statement` at `k` claims. -/
noncomputable def statementB (k : ℕ) : ℕ :=
  Deployed.fs fn_idx% «pcs_statement» + pcsStmtMsg +
    (packC + packS * statementHalf k +
      (hashC fn_idx% «pcs_keccak» ktailFns + absorbIter * (statementWhole k / 2)))

/-- `pcs_statement`'s callees at `k` hashes: `pcs_pack` on the lanes and the message, `pcs_keccak`
on the message, at the buffer `g^c`. -/
noncomputable def snKids (hashes : List Bytes) (hlE c : ℕ) : List Kid :=
  [⟨fn_idx% «pcs_pack», true,
      [gen ^ hlE, gen ^ (c + 2), gen ^ statementHalf hashes.length],
      [(hlE, (hashLanes hashes).map fun w ↦ ofK (K.ofLane w)), (c, statementCells hashes)],
      Returns []⟩,
    ⟨fn_idx% «pcs_keccak», true,
      [gen ^ c, gen ^ (statementWhole hashes.length / 2), gen ^ statementSel hashes.length,
        counterPad (tag32 statementTag ++ hashes.flatten).length 0,
        counterPad (tag32 statementTag ++ hashes.flatten).length 1],
      [(c, statementCells hashes)],
      Returns [cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [0])) false 0,
        cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [0])) false 1,
        cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [1])) false 0]⟩]

/-- The shape of a statement's hash, on its message's cells. -/
theorem statement_shape' {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h16 : hashes.length ≤ pcsMaxClaims) (hb40 : ∀ x ∈ hashes, x.length = 40) :
    KeccakShapeOk (tag32 statementTag ++ hashes.flatten).length (statementWhole hashes.length / 2)
        (statementSel hashes.length) ∧
      (statementCells hashes).length =
        hashLast (statementWhole hashes.length / 2) (statementSel hashes.length) + 1 ∧
      (tag32 statementTag ++ hashes.flatten).length = 32 + 40 * hashes.length := by
  obtain ⟨hK, hKl, -⟩ := statementShape_ok h1 h16
  have hD : (tag32 statementTag ++ hashes.flatten).length = 32 + 40 * hashes.length := by
    rw [List.length_append, show (tag32 statementTag).length = 32 by decide +kernel,
      ← hashLanes_bytes hb40, length_flatMap_wordBytes, length_hashLanes]
    ring
  exact ⟨by rw [hD]; exact hK, by rw [length_statementCells, hKl]; rfl, hD⟩

/-- **`pcs_statement` is complete, placed**, by a tree that pops nothing and is exact: for `k`
hashes of `40` bytes, `1 ≤ k ≤ PCS_MAX_CLAIMS`, their lanes at `g^hlE` and the statement's three
cells at `g^slotE` among the caller's words. -/
theorem pcs_statement_completeAt {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h16 : hashes.length ≤ pcsMaxClaims) (hb40 : ∀ x ∈ hashes, x.length = 40) {hlE slotE : ℕ}
    {Lin : Layout}
    (hhl : (hlE, hashes.flatMap fun x ↦ digestLanes (digestOfBytes x)) ∈ Lin)
    (hslot : (slotE, LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag hashes.flatten ++ List.replicate 8 0)) ∈ Lin) :
    CompleteAtDTBR Deployed.fs cert 16 fn_idx% «pcs_statement» Lin
      [gen ^ hlE, gen ^ slotE, gen ^ (hashes.length - 1)] (Returns [])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (statementB hashes.length) := by
  set k := hashes.length with hk
  have hk16 : k ≤ 16 := h16
  obtain ⟨hflat, hnd, haddrs, halloc, hcalls, hloads⟩ := snSel_parts (r := k - 1)
    (show k - 1 < pcsMaxClaims by simp only [pcsMaxClaims]; omega)
  obtain ⟨hok, hlc, hD⟩ := statement_shape' h1 h16 hb40
  have hhalf : statementHalf k = 5 * k / 2 := rfl
  have hlenC : (statementCells hashes).length = 5 * k / 2 + 3 := length_statementCells hashes
  have hlanes : (hashLanes hashes).length = 5 * k := length_hashLanes hashes
  have hpm : statementWhole k / 2 ≤ pcsMaxBlockPairs := by
    simp only [statementWhole, pcsMaxBlockPairs]; omega
  rw [← hashLanes_words] at hhl
  rw [slotCells_eq] at hslot
  set d0 := cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [0])) false 0
  set d1 := cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [0])) false 1
  set d2 := cellN (spongeState 0x01 (tag32 statementTag ++ hashes.flatten ++ [1])) false 0
  have key := completeAt_selDTBRK (fs := Deployed.fs) (cert := cert) (find% «pcs_statement»)
    sn_not_loop 16 Lin [gen ^ hlE, gen ^ slotE, gen ^ (k - 1)] [] (pre := snSel (k - 1)) (vs := [])
    hflat haddrs [pcsStmtMsg] (fun _ ↦ [statementCells hashes])
    (fun _ ↦ List.Forall₂.cons (by rw [hlenC]; simp only [pcsStmtMsg]; omega) List.Forall₂.nil)
    (fun fp ↦ snKids hashes hlE (fp + Deployed.fs fn_idx% «pcs_statement»)) (fun _ _ ↦ True)
    (fun _ ↦ [fun _ ↦ True, fun _ ↦ True])
    [packC + packS * statementHalf k,
      hashC fn_idx% «pcs_keccak» ktailFns + absorbIter * (statementWhole k / 2)]
    (packC + packS * statementHalf k +
      (hashC fn_idx% «pcs_keccak» ktailFns + absorbIter * (statementWhole k / 2)))
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun fp ↦ by simp [snKids, kidsBoundL])
    (fun _ _ ↦ le_rfl) (fun fp kd hkd _ i hi ↦ ?_) (fun fp rd hB hLin kd hkd ↦ ?_) ?_
  · exact (CompleteAtDTBR.static sn_static.1 sn_static.2 key).mono
      (by simp only [statementB, List.sum_singleton]; exact le_rfl) fun _ _ h ↦ h
  · -- `pcs_pack`
    refine (pcs_pack_completeAt 16 (ls := hashLanes hashes) (by rw [hhalf]; omega)
      (by rw [hhalf]; omega) (by rw [hlanes, hhalf]; omega) fun rd hL ↦ ?_).toR
    have hm : ReadsAt rd (gen ^ (fp + Deployed.fs fn_idx% «pcs_statement»)) (statementCells hashes) :=
      Da.reads_of_memL hL (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    refine ⟨Da.reads_of_memL hL List.mem_cons_self, fun j hj ↦ ?_⟩
    rw [pow_add]
    exact ((statementCells_reads hashes _).mp hm).2.1 j hj
  · -- `pcs_keccak`
    have h := pcs_keccak_counter_completeAt (cert := cert) hok hpm hlc (statementCells_tops hashes)
      (statement_holdsBytes hb40)
      (msgE := fp + Deployed.fs fn_idx% «pcs_statement»)
      (Lin := [(fp + Deployed.fs fn_idx% «pcs_statement», statementCells hashes)])
      fun _ hL ↦ Da.reads_of_memL hL (List.mem_singleton_self _)
    exact CompleteAtDTBR.mono (T := exT) h (hash_bound _ _ _).le fun _ _ _ ↦ trivial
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
  -- the honest valuation
  intro fp outs ho rd hlow hB hLin hKF
  set c := fp + Deployed.fs fn_idx% «pcs_statement» with hc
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
  have hsl : ReadsAt rd (gen ^ slotE) [d0, d1, ofK (d2.limb 0)] := Da.reads_of_memL hLin hslot
  have htag : ReadsAt rd (gen ^ c) statementTagCells := ((statementCells_reads hashes _).mp hm).1
  obtain ⟨hpack, hlast⟩ := (statementAt_cells h16 hLs htag).mpr hm
  obtain ⟨last, hite⟩ : ∃ last, if k % 2 = 1 then
      LoadHolds rd (gen ^ hlE * gen ^ (5 * k - 1)) 0 last ∧
        LoadHolds rd (gen ^ c * gen ^ statementHalf k) 2 last
      else LoadHolds rd (gen ^ c * gen ^ statementHalf k) 2 0 := by
    by_cases hodd : k % 2 = 1
    · rw [ite_pos' hodd] at hlast
      obtain ⟨last, h⟩ := hlast
      exact ⟨last, by rw [ite_pos' hodd]; exact h⟩
    · rw [ite_neg' hodd] at hlast
      exact ⟨0, by rw [ite_neg' hodd]; exact hlast⟩
  obtain ⟨y, t1, t2, hr⟩ := range_of_lowDef hlow (k := k - 1) (K := pcsMaxClaims - 1)
    (by simp only [pcsMaxClaims]; omega) (by decide)
  obtain ⟨y', t1', t2', hr'⟩ := range_of_lowDef hlow (k := statementHalf k) (K := pcsStmtCells)
    (by rw [hhalf]; simp only [pcsStmtCells]; omega) (by decide)
  set ρ := snVal (gen ^ hlE) (gen ^ slotE) (gen ^ (k - 1)) y t1 t2 (word (k % 2) 0)
    (counterPad (32 + 40 * k) 0) (counterPad (32 + 40 * k) 1) (gen ^ statementHalf k)
    (gen ^ (5 * k - 1)) (gen ^ (statementWhole k / 2)) (gen ^ statementSel k) (gen ^ c) y' t1' t2'
    last d0 d1 d2 with hρ
  obtain ⟨sKsel, sMsg, sHl, sSlot, sHalf, sCells, sPairs, sSel, sPad0, sPad1, sD0, sD1, sD2,
    sLane, sTail⟩ := snσ ρ
  simp only [hρ, snVal] at sKsel sMsg sHl sSlot sHalf sCells sPairs sSel
  simp only [hρ, snVal] at sPad0 sPad1 sD0 sD1 sD2 sLane sTail
  set σ := snMap.sig ρ with hσ
  have hfc : flatCalls (snSel (k - 1)) σ =
      [⟨fn_idx% «pcs_pack», [.n (val% «pcs_statement» "hl"), .n (val% «pcs_statement» "s6#1"),
          .n (val% «pcs_statement» "half_g")], [], true⟩,
        ⟨fn_idx% «pcs_keccak», [.n (val% «pcs_statement» "msg"),
          .n (val% «pcs_statement» "pairs_g"), .n (val% «pcs_statement» "sel"),
          .n (val% «pcs_statement» "pad0"), .n (val% «pcs_statement» "pad1")],
          [.n (val% «pcs_statement» "d01"), .n (val% «pcs_statement» "d23"),
            .n (val% «pcs_statement» "d45")], true⟩] := by
    unfold flatCalls
    rw [filterMap_callSF _ hnd, hcalls]
    rfl
  have e4 : (word 4 0 : E) = gen ^ 2 := word_two_pow (a := 2) (by decide)
  have hcm : CallsMatch σ (flatCalls (snSel (k - 1)) σ) (snKids hashes hlE c) [o1, o2] := by
    rw [hfc]
    refine ⟨rfl, rfl, fun _ ↦ ⟨?_, (ho1 rfl).1.symm⟩, rfl, rfl, fun _ ↦ ⟨?_, ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, sHl, sCells, sHalf, e4, ← pow_add]
      rfl
    · simp only [List.map_cons, List.map_nil, sMsg, sPairs, sSel, sPad0, sPad1, hD]
      rfl
    · rw [(ho2 rfl).1]
      simp only [List.map_cons, List.map_nil, sD0, sD1, sD2]
  -- `pcs_keccak`'s relation, from its placed tree
  have hkRel : coreProgram.Rel rd fn_idx% «pcs_keccak»
      [gen ^ c, gen ^ (statementWhole k / 2), gen ^ statementSel k, counterPad (32 + 40 * k) 0,
        counterPad (32 + 40 * k) 1] [d0, d1, d2] := by
    obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
    rw [hfc] at hkf
    obtain ⟨m1, n1, Rk1, Dk1, -, -, -, m2, n2, Rk2, Dk2, -, -, h2, -⟩ := hkf
    obtain ⟨t, ⟨htn, hv, -⟩, -⟩ := h2
    have := Tree.Valid.rel t hv
    simp only [List.map_cons, List.map_nil, sMsg, sPairs, sSel, sPad0, sPad1, sD0, sD1, sD2,
      htn] at this
    exact this
  have hsat := snRef_sat (rd := rd) fn_idx% «pcs_pack» fn_idx% «pcs_keccak»
    (fun rd ↦ coreProgram.Rel rd fn_idx% «pcs_pack»)
    (fun rd ↦ coreProgram.Rel rd fn_idx% «pcs_keccak») (last := last) h1 h16 hr htag hr' hpack hite
    hkRel (limb2_cellN _ _ _) hsl
  obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := snMap) (pos := []) (kret := fun r ↦ r = [])
    sn_linked rfl hsat rfl (sn_callsOk rd)
  have hdo : ∀ s ∈ snSel (k - 1), DispOk σ s := dispOk_of hnd
  have hw : walk σ (fn% «pcs_statement»).body = .ret ((snSel (k - 1)).flatMap (flEvs σ)) [] := by
    have hsat' := walk_sat (P := coreProgram) (fn% «pcs_statement»).body
      (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «pcs_statement»))) hh
    rw [sn_body] at hsat' ⊢
    exact walk_selFlat (by rw [sKsel, gen_pow_eq_ofK])
      (show k - 1 < pcsMaxClaims by simp only [pcsMaxClaims]; omega) (by decide) sn_arms hflat hdo
      hsat'
  refine ⟨σ, hp', hw, hh, by rw [halloc]; rfl, ?_, hcm, fun q hq ↦ ?_, trivial⟩
  · rw [halloc]
    simp only [List.map_cons, List.map_nil, bases, sMsg, gen_pow_eq_ofK]
  · -- the loads
    have hq' := List.all_eq_true.mp hloads q (mem_loadsAll hq)
    simp only [snLoads, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at hq'
    have hown : ∀ i, c ≤ i → i < c + (5 * k / 2 + 3) →
        RegionL (bufL c [pcsStmtMsg] [statementCells hashes]) i := fun i h1' h2' ↦
      ⟨_, List.mem_singleton_self _, h1', by rw [hlenC]; exact h2'⟩
    have hsl3 : ∀ i, slotE ≤ i → i < slotE + 3 → RegionL Lin i := fun i h1' h2' ↦
      ⟨_, hslot, h1', h2'⟩
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c + 0, by rw [sMsg]; exact Da.limb0_gen_pow_mul c 0,
        Or.inr (hown _ (by omega) (by omega))⟩
    · exact ⟨c + 1, by rw [sMsg]; exact Da.limb0_gen_pow_mul c 1,
        Or.inr (hown _ (by omega) (by omega))⟩
    · refine ⟨hlE + (5 * k - 1) + 0, by rw [sLane, ← pow_add]; exact Da.limb0_gen_pow_mul _ 0,
        Or.inl ⟨_, hhl, by omega, ?_⟩⟩
      show hlE + (5 * k - 1) + 0 < hlE + ((hashLanes hashes).map fun w ↦ ofK (K.ofLane w)).length
      rw [List.length_map, hlanes]
      omega
    · exact ⟨c + statementHalf k + 2, by rw [sTail, ← pow_add]; exact Da.limb0_gen_pow_mul _ 2,
        Or.inr (hown _ (by omega) (by rw [hhalf]; omega))⟩
    · exact ⟨slotE + 0, by rw [sSlot]; exact Da.limb0_gen_pow_mul _ 0,
        Or.inl (hsl3 _ (by omega) (by omega))⟩
    · exact ⟨slotE + 1, by rw [sSlot]; exact Da.limb0_gen_pow_mul _ 1,
        Or.inl (hsl3 _ (by omega) (by omega))⟩
    · exact ⟨slotE + 2, by rw [sSlot]; exact Da.limb0_gen_pow_mul _ 2,
        Or.inl (hsl3 _ (by omega) (by omega))⟩

/-- **`pcs_statement`, placed**: the statement of `k` claims' hashes, `1 ≤ k ≤ PCS_MAX_CLAIMS`,
each `40` bytes, their lanes at `g^hlE` in claim order and the statement's three cells at
`g^slotE` among the caller's words. -/
theorem pcs_statement_placed {hashes : List Bytes} (h1 : 1 ≤ hashes.length)
    (h16 : hashes.length ≤ pcsMaxClaims) (hb40 : ∀ x ∈ hashes, x.length = 40) (hlE slotE : ℕ)
    (Lin : Layout) (hhl : (hlE, hashes.flatMap fun x ↦ digestLanes (digestOfBytes x)) ∈ Lin)
    (hslot : (slotE, LeanVM.Guest.Prover.cellsOfBytes
      (h40 statementTag hashes.flatten ++ List.replicate 8 0)) ∈ Lin) :
    PlacedAt cert fn_idx% «pcs_statement» Lin
      [VerifySub.ptr hlE, VerifySub.ptr slotE, gen ^ (hashes.length - 1)] (Returns [])
      (.leaf fn_idx% «pcs_statement» []) [] := by
  obtain ⟨v, hv, hle⟩ := pcsStatement_words_le
  rw [show VerifySub.ptr hlE = gen ^ hlE from (gen_pow_eq_ofK hlE).symm,
    show VerifySub.ptr slotE = gen ^ slotE from (gen_pow_eq_ofK slotE).symm]
  refine placedAt_of_leaf hv (le_trans ?_ hle) (fun _ hq ↦ absurd hq List.not_mem_nil)
    (pcs_statement_completeAt h1 h16 hb40 hhl hslot)
  have ha : statementHalf hashes.length ≤ guest_const% PCS_STMT_CELLS := by
    simp only [statementHalf, pcsMaxClaims] at h16 ⊢; omega
  have hb : statementWhole hashes.length / 2 ≤ stmtPairsMax := by
    simp only [statementWhole, stmtPairsMax, pcsMaxClaims] at h16 ⊢; omega
  have ha' := Nat.mul_le_mul_left packS ha
  have hb' := Nat.mul_le_mul_left absorbIter hb
  simp only [statementB]
  omega

end
end LeanVM.Guest.B1.Pcs
