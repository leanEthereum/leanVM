/-
  LeanVM.Guest.B1.Pcs.AbsorbPlaced

  `pcs_absorb_pair`, `pcs_absorb`'s loop and `pcs_absorb` complete, placed: the whole blocks of a
  claim's and a statement's hashes on the honest chain of records.
-/

module

public import LeanVM.Guest.B1.Pcs.Absorb
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Guest.B1.Digest.ClaimChainPlaced
public import LeanVM.Guest.Budget.PcsHashWords
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.Fwd.PureIn
public import LeanVM.Guest.Memory.NoWitness
import LeanVM.Guest.B1.Digest.CompleteSmall
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_absorb»
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# `pcs_absorb`, placed

`pcs_absorb` writes the states after each pair of blocks in a chain of records, its own `HeapBuf`:
record `j` holds the state after `2 j` blocks of the pairs' cells, record `0` the zero state
(`absorbChain`). Its loop and `pcs_absorb_pair` place nothing, so they are complete placed from
their relations on a memory holding the cells and the chain (`absorbLoop_rel`).

`pcs_absorb` returns a pointer into its own buffer, which its caller's tail reads. So its
completeness is at the frame pointer (`CompleteAtFBT`): its output layout is the chain's records
at `fp + fs pcs_absorb`, the returned record the last of them.

* `CompleteAtDTB.toFBTE`, `CompleteAtFBT.noPops`, `flat_exact`, `range_of_lowDef`: tools, the
  tree of a function exact on every valid path or without a witness hint, the events of a flat
  body whose computed hints are pinned by the next atom, and a range check's reads.
* `absorbChain`, `absorbChain_rec`: the honest chain and its records.
* `pcs_absorb_pair_completeAt`, `pcs_absorb_loop_completeAt`: the pair and the loop, placed.
* **`pcs_absorb_completeAt`**: `pcs_absorb` at `p ≤ PCS_MAX_BLOCK_PAIRS` pairs.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 LeanVM.Guest.B1.Digest LeanVM.Guest.Count
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Tools -/

section Tools

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A function exact on every valid tree is complete by exact trees**, at words and an output
fixed before the frame pointer. -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTB.toFBTE {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {T : Tree → Prop} {B : ℕ} (he : ExactOk f)
    (h : CompleteAtDTB fs cert κ f Lin args Out T B) :
    CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args (fun _ ↦ Out) exT B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, _⟩ := hr rd hl hm
    ⟨t, ht, every_exact_of_ok he ht.2.1 ht.1⟩⟩

/-- **A function without a witness hint, complete by exact trees, is complete by trees that pop
nothing and are exact.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtFBT.noPops {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {B : ℕ} (hw : NoWitG f)
    (h : CompleteAtFBT fs cert κ f (fun _ ↦ Lin) args (fun _ ↦ Out) exT B) :
    CompleteAtDTBR fs cert κ f Lin args Out
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hwi, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hwi, hd, fun rd hl hm ↦
    let ⟨t, ht, hE⟩ := hr rd hl hm
    ⟨t, ht, pops_nil_of_noWitness hw ht.2.1 ht.1 rd, hE⟩⟩

/-- **The events of a flat body whose computed hints are pinned by the next atom are exact**,
where the body holds. -/
theorem flat_exact {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt}
    {vs : List V} (hb : fn.body = pre ⧺ [.ret vs]) (hst : pre.all Core.Stmt.flat = true)
    (hpin : Stmt.blockNextOk isComputed pinsInverse fn.body = true) {C : CallRel} {rd : Reader}
    {σ : Val} (hdo : ∀ s ∈ pre, DispOk σ s) {kret : List E → Prop}
    (hh : Stmt.HoldsList C rd σ fn.body False kret) :
    ∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ := by
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hsat := walk_sat (P := coreProgram) fn.body
    (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  exact exact_of_pinned hpin hw (fun e he ↦ (hsat.1 e he).1) rd

/-- **A range check of `g^k` against `2^K` reads its words** on a memory defined below `2^16`,
`k ≤ K < 64`. -/
theorem range_of_lowDef {rd : Reader} (hlow : LowDef 16 rd) {k K : ℕ} (hk : k ≤ K) (hK : K < 64) :
    ∃ y t1 t2, LoadHolds rd (gen ^ k) 0 t1 ∧ word (2 ^ K) 0 = gen ^ k * y ∧
        LoadHolds rd y 0 t2 := by
  obtain ⟨t1, t2, h1, e, h2⟩ := rc_holds' hlow hk (show K < 2 ^ 16 by omega)
  exact ⟨_, t1, t2, h1, by rw [word_two_pow hK, e], h2⟩

end Tools

variable {rd : Reader}

/-! ## The honest chain -/

/-- **Record `j` of the honest chain** over the pairs' cells: the state after their first `2 j`
blocks. -/
noncomputable def absorbRec (cells : List E) (j : ℕ) : List E :=
  Digest.stateCells (absorbChunks (2 * j) zeroState (cellsBytes cells))

/-- **The honest chain**: its first `r` records. -/
noncomputable def absorbChain (cells : List E) (r : ℕ) : List E :=
  (List.range (keccakState * r)).map fun i ↦
    (absorbRec cells (i / keccakState)).getD (i % keccakState) 0

theorem length_absorbChain (cells : List E) (r : ℕ) :
    (absorbChain cells r).length = keccakState * r := by
  simp [absorbChain]

/-- **Record `q` of the honest chain at `g^c`.** -/
theorem absorbChain_rec {c r q : ℕ} {cells : List E}
    (h : ReadsAt rd (gen ^ c) (absorbChain cells r)) (hq : q < r) :
    RecState rd (gen ^ c * gen ^ (keccakState * q))
      (absorbChunks (2 * q) zeroState (cellsBytes cells)) := by
  refine ⟨length_stateCells _, fun k hk ↦ ?_⟩
  have hk' : k < keccakState := by rw [length_stateCells] at hk; exact hk
  have hi : keccakState * q + k < (absorbChain cells r).length := by
    rw [length_absorbChain]
    have : keccakState * (q + 1) ≤ keccakState * r := Nat.mul_le_mul_left _ hq
    rw [Nat.mul_succ] at this; omega
  have := h (keccakState * q + k) hi
  have e1 : (keccakState * q + k) / keccakState = q := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk', Nat.zero_add]
  have e2 : (keccakState * q + k) % keccakState = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk']
  simp only [absorbChain, absorbRec, List.getElem_map, List.getElem_range, e1, e2,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
  rw [loadHolds_mul_gen_pow]
  exact this

/-- The honest chain's first record is the zero state's. -/
theorem absorbChain_zero {c r : ℕ} {cells : List E}
    (h : ReadsAt rd (gen ^ c) (absorbChain cells r)) (hr : 0 < r) : RecAt rd (gen ^ c) zeroRec := by
  have h0 := absorbChain_rec h hr
  rw [Nat.mul_zero, pow_zero, mul_one, Nat.mul_zero] at h0
  have e : Digest.stateCells (absorbChunks 0 zeroState (cellsBytes cells)) = zeroRec := by
    rw [absorbChunks]
    exact (InitR.eq_stateCells (by simp) InitR.zeroRec).symm
  rw [RecState, e] at h0
  exact h0

/-- `PCS_CHAIN_CELLS` is the records of the most pairs, and the zero record. -/
theorem pcsChainCells_eq : pcsChainCells = keccakState * (pcsMaxBlockPairs + 1) := by decide

/-! ## The pair and the loop -/

/-- `pcs_absorb`'s loop and `pcs_absorb_pair` place nothing. -/
theorem absorbLoop_pure :
    coreProgram.PureIn [fn_idx% «pcs_absorb_loop0», fn_idx% «pcs_absorb_pair»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- `pcs_absorb_pair` places nothing. -/
theorem absorbPair_pure : coreProgram.PureIn [fn_idx% «pcs_absorb_pair»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- `pcs_absorb`'s loop is exact on every valid tree. -/
theorem absorbLoop_exactOk : ExactOk fn_idx% «pcs_absorb_loop0» :=
  .free (exactFreeG_of_callee (j := idx% «pcs_absorb») (by decide +kernel))

/-- **`pcs_absorb_pair` is complete, placed**: on the pair's seventeen cells at `g^blkE` and the
records of `S` and of the state after the two blocks at `g^stE`, within any bound of its trees'
words. -/
theorem pcs_absorb_pair_completeAt {fs : FnId → ℕ} {cert : FnId → V → ℕ} (κ : ℕ) {Lin : Layout}
    {blkE stE : ℕ} {S : KeccakState} {cells : List E} (hl : cells.length = pairCells)
    (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ blkE) cells ∧ RecState rd (gen ^ stE) S ∧
      RecState rd (gen ^ stE * gen ^ keccakState) (absorbChunks 2 S (cellsBytes cells))) {B : ℕ}
    (hB : TotalLe coreProgram fs fn_idx% «pcs_absorb_pair» (fun _ ↦ B)) :
    CompleteAtDTB fs cert κ fn_idx% «pcs_absorb_pair» Lin [gen ^ blkE, gen ^ stE] (Returns [])
      (fun _ ↦ True) B :=
  (completeAt_of_rel_pureBat absorbPair_pure (List.mem_singleton_self _) (fun rd hL ↦
    (pcs_absorb_pair_iff rd _ _).mpr (absorbPairM_of_state (hmem rd hL).2.1 hl (hmem rd hL).1 htop
      (hmem rd hL).2.2)) κ fun rd t hn hv hb ↦ hB rd t _ _ hn hv hb).toDTB

/-- **`pcs_absorb`'s loop on the honest memory**: `17 p` cells with zero top limbs at `msg`, and a
chain whose record `j ≤ p` holds the state after their first `2 j` blocks. -/
theorem absorbLoop_rel {msg chain : E} {p : ℕ} {cells : List E} (hp0 : p ≠ 0) (hp : p < ordG)
    (hl : cells.length = pairCells * p) (hrd : ReadsAt rd msg cells)
    (htop : ∀ c ∈ cells, c.limb 2 = 0)
    (hS : ∀ j ≤ p, RecState rd (chain * gen ^ (keccakState * j))
      (absorbChunks (2 * j) zeroState (cellsBytes cells))) :
    coreProgram.Rel rd fn_idx% «pcs_absorb_loop0» [1, gen ^ p, msg, chain] [] := by
  obtain ⟨-, h⟩ := (pcs_absorb_loop_iff rd (gen ^ p) msg chain).mpr
    ⟨p, hp, rfl, pairsAt_of_states hl hrd htop hS⟩
  exact h fun h0 ↦ hp0 ((gen_pow_eq_one_iff hp).mp (e_add_eq_zero_iff.mp h0).symm)

/-- **`pcs_absorb`'s relation on the honest memory**: `p ≤ PCS_MAX_BLOCK_PAIRS` pairs of cells with
zero top limbs at `g^msgE`, and the honest chain at `g^c`, on a memory defined below `2^16`. -/
theorem absorb_rel_of_chain {msgE c p : ℕ} {cells : List E} (hlow : LowDef 16 rd)
    (hp : p ≤ pcsMaxBlockPairs) (hl : cells.length = pairCells * p)
    (hrd : ReadsAt rd (gen ^ msgE) cells) (htop : ∀ x ∈ cells, x.limb 2 = 0)
    (hz : ReadsAt rd (gen ^ c) (absorbChain cells (p + 1))) :
    coreProgram.Rel rd fn_idx% «pcs_absorb» [gen ^ msgE, gen ^ p]
      [gen ^ (c + keccakState * p), gen ^ (msgE + pairCells * p)] := by
  have h := (pcs_absorb_iff rd _ _).mpr (absorbM_of_pairs (lt_of_le_of_lt hp (by decide))
    (range_of_lowDef hlow hp (by decide)) (absorbChain_zero hz (by omega))
    (pairsAt_of_states hl hrd htop fun j hj ↦ absorbChain_rec hz (by omega)))
  rwa [← pow_add, ← pow_add] at h

/-- **`pcs_absorb`'s loop from `1` to `g^p` is complete, placed**, by an exact tree: the `17 p`
cells at `g^msgE` and the honest chain's `p + 1` records at `g^c` among the caller's words. -/
theorem pcs_absorb_loop_completeAt (κ : ℕ) {Lin : Layout} {msgE c p : ℕ} {cells : List E}
    (hp0 : p ≠ 0) (hp : p < ordG) (hl : cells.length = pairCells * p)
    (htop : ∀ x ∈ cells, x.limb 2 = 0)
    (hmem : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells ∧
      ReadsAt rd (gen ^ c) (absorbChain cells (p + 1))) :
    CompleteAtFBT B2C.fs B2C.cert κ fn_idx% «pcs_absorb_loop0» (fun _ ↦ Lin)
      [gen ^ 0, gen ^ p, gen ^ msgE, gen ^ c] (fun _ ↦ Returns []) exT
      (p * absorbIter + B2C.fs fn_idx% «pcs_absorb_loop0») :=
  CompleteAtDTB.toFBTE absorbLoop_exactOk
    (completeAt_of_rel_pureBat absorbLoop_pure List.mem_cons_self (fun rd hL ↦ by
      rw [pow_zero]
      exact absorbLoop_rel hp0 hp hl (hmem rd hL).1 htop fun j hj ↦
        absorbChain_rec (hmem rd hL).2 (by omega)) κ fun rd t hn hv hb ↦
      absorbLoop_total_le (args := [gen ^ 0, gen ^ p, gen ^ msgE, gen ^ c])
        (Nat.pos_of_ne_zero hp0) hp hn hv hb (gen_pow_eq_ofK 0) (gen_pow_eq_ofK p)).toDTB

/-! ## `pcs_absorb`'s body -/

/-- `pcs_absorb`'s statements before its `ret`. -/
noncomputable def abPre : List Stmt := (fn% «pcs_absorb»).body.dropLast

theorem ab_body : (fn% «pcs_absorb»).body =
    abPre ⧺ [.ret [.n (val% «pcs_absorb» "s4#0"), .n (val% «pcs_absorb» "s4#0[1]")]] := by
  kernel_rfl

theorem ab_not_loop : coreProgram.loop fn_idx% «pcs_absorb» = false := by decide +kernel

/-- The run is flat: what it places, loads and calls, and its hints. -/
theorem abPre_parts : abPre.all Core.Stmt.flat = true ∧ abPre.all B1.noLoadIte = true ∧
    abPre.all notDisp = true ∧ abPre.filterMap Main.Stmt.addrS = [] ∧
    abPre.filterMap Main.Stmt.allocSz =
      [(.n (val% «pcs_absorb» "chain"), .inl pcsChainCells)] ∧
    abPre.filterMap B1.Stmt.loadS =
      (List.range keccakState).map (fun i ↦ ((.n (val% «pcs_absorb» "chain") : V), i)) ∧
    abPre.filterMap Main.Stmt.callS =
      [(some (.n (val% «pcs_absorb» "s3#1")), fn_idx% «pcs_absorb_loop0»,
        [.n (val% «pcs_absorb» "s3#2"), .n (val% «pcs_absorb» "pairs_g"),
          .n (val% «pcs_absorb» "msg"), .n (val% «pcs_absorb» "chain")], [])] ∧
    Stmt.blockNextOk isComputed pinsInverse (fn% «pcs_absorb»).body = true := by
  decide +kernel

/-- A valuation of `abRef`'s names. -/
def abVal (msg pg chain y t1 t2 : E) : AbName → E
  | .msg => msg | .pg => pg | .chain => chain | .y => y | .t1 => t1 | .t2 => t2

/-- **The core values at a valuation of `abRef`'s names.** -/
theorem abσ (ρ : AbName → E) :
    abMap.sig ρ (.n (val% «pcs_absorb» "chain")) = ρ .chain ∧
    abMap.sig ρ (.n (val% «pcs_absorb» "s3#1")) = word 1 0 + ρ .pg ∧
    abMap.sig ρ (.n (val% «pcs_absorb» "s3#2")) = word 1 0 ∧
    abMap.sig ρ (.n (val% «pcs_absorb» "pairs_g")) = ρ .pg ∧
    abMap.sig ρ (.n (val% «pcs_absorb» "msg")) = ρ .msg :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-! ## `pcs_absorb`, placed -/

/-- **`pcs_absorb` is complete, placed at its frame pointer**, by an exact tree: at `p` pairs,
`p ≤ PCS_MAX_BLOCK_PAIRS`, on their `17 p` cells with zero top limbs at `g^msgE` among the caller's
words. It returns its chain's records as its output layout, the pointer to the last and the cells
after the pairs. -/
theorem pcs_absorb_completeAt {p : ℕ} (hp : p ≤ pcsMaxBlockPairs) {cells : List E}
    (hl : cells.length = pairCells * p) (htop : ∀ c ∈ cells, c.limb 2 = 0) {msgE : ℕ}
    {Lin : Layout} (hmsg : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ msgE) cells) :
    CompleteAtFBT B2C.fs B2C.cert 16 fn_idx% «pcs_absorb» (fun _ ↦ Lin) [gen ^ msgE, gen ^ p]
      (fun fp rets Lout ↦
        rets = [gen ^ (fp + B2C.fs fn_idx% «pcs_absorb» + keccakState * p),
          gen ^ (msgE + pairCells * p)] ∧
        Lout = [(fp + B2C.fs fn_idx% «pcs_absorb», absorbChain cells (p + 1))])
      exT (B2C.fs fn_idx% «pcs_absorb» + pcsChainCells +
        (p * absorbIter + B2C.fs fn_idx% «pcs_absorb_loop0»)) := by
  obtain ⟨hflat, hnl, hnd, haddrs, halloc, hloads, hcalls, hpin⟩ := abPre_parts
  have hpo : p < ordG := lt_of_le_of_lt hp (by decide)
  have hlen : (absorbChain cells (p + 1)).length ≤ pcsChainCells := by
    rw [length_absorbChain, pcsChainCells_eq]
    exact Nat.mul_le_mul_left _ (by omega)
  have key := completeAt_flatGRBE (fs := B2C.fs) (cert := B2C.cert) (find% «pcs_absorb») ab_not_loop
    16 (fun _ ↦ Lin) [gen ^ msgE, gen ^ p] ab_body hflat hnl [pcsChainCells]
    (fun _ _ ↦ [absorbChain cells (p + 1)])
    (fun _ _ ↦ List.Forall₂.cons hlen List.Forall₂.nil)
    (fun _ _ ↦ []) (fun _ _ ↦ []) (fun _ _ q hq ↦ absurd hq List.not_mem_nil)
    (fun _ _ ↦ List.Pairwise.nil)
    (fun fp _ ↦ [gen ^ (fp + B2C.fs fn_idx% «pcs_absorb» + keccakState * p),
      gen ^ (msgE + pairCells * p)])
    (fun fp rets Lout ↦
      rets = [gen ^ (fp + B2C.fs fn_idx% «pcs_absorb» + keccakState * p),
        gen ^ (msgE + pairCells * p)] ∧
      Lout = [(fp + B2C.fs fn_idx% «pcs_absorb», absorbChain cells (p + 1))])
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ [⟨fn_idx% «pcs_absorb_loop0», decide (p ≠ 0),
      fun _ ↦ [gen ^ 0, gen ^ p, gen ^ msgE, gen ^ (fp + B2C.fs fn_idx% «pcs_absorb»)],
      fun _ ↦ Lin ++ [(fp + B2C.fs fn_idx% «pcs_absorb», absorbChain cells (p + 1))],
      fun _ ↦ Returns []⟩])
    [p * absorbIter + B2C.fs fn_idx% «pcs_absorb_loop0»]
    (p * absorbIter + B2C.fs fn_idx% «pcs_absorb_loop0»)
    (fun fp ↦ ⟨fun ht ps ↦ pcs_absorb_loop_completeAt 16 (of_decide_eq_true ht) hpo hl htop
      fun rd hL ↦ ⟨hmsg rd (Main.memL_append.mp hL).1,
        Da.reads_of_memL (Main.memL_append.mp hL).2 (List.mem_singleton_self _)⟩, trivial⟩)
    (fun fp ↦ by
      have := B2C.fs_tailKey_le fn_idx% «pcs_absorb_loop0»
      simp only [kidsGBound, List.headD_cons, Nat.add_zero]
      split_ifs <;> omega)
    ?_
  · simpa only [List.sum_singleton] using key
  intro fp fps outs hlf _ ho rd hlow _ hB hLin _
  obtain ⟨p1, rfl⟩ : ∃ a, fps = [a] := by
    rcases fps with _ | ⟨a, _ | ⟨_, _⟩⟩ <;> simp at hlf
    exact ⟨a, rfl⟩
  obtain ⟨o1, rfl⟩ : ∃ a, outs = [a] := by
    rcases outs with _ | ⟨a, _ | ⟨_, _⟩⟩
    · exact (show False from ho).elim
    · exact ⟨a, rfl⟩
    · exact (show _ ∧ False from ho).2.elim
  set c := fp + B2C.fs fn_idx% «pcs_absorb» with hc
  have hz : ReadsAt rd (gen ^ c) (absorbChain cells (p + 1)) :=
    Da.reads_of_memL hB (List.mem_singleton_self _)
  have hrd := hmsg rd hLin
  have hS : ∀ j ≤ p, RecState rd (gen ^ c * gen ^ (keccakState * j))
      (absorbChunks (2 * j) zeroState (cellsBytes cells)) :=
    fun j hj ↦ absorbChain_rec hz (by omega)
  obtain ⟨y, t1, t2, hr1, hr2, hr3⟩ := range_of_lowDef hlow hp (by decide)
  set ρ := abVal (gen ^ msgE) (gen ^ p) (gen ^ c) y t1 t2 with hρ
  have hK : IsInK (1 + gen ^ p) := by
    have := isInK_gen_add 0 p
    rwa [pow_zero] at this
  have hsat : Cmd.SatList rd ρ (abRef fn_idx% «pcs_absorb_loop0»
      fun rd ↦ coreProgram.Rel rd fn_idx% «pcs_absorb_loop0»).body := by
    simp only [abRef, Cmd.satList_append, zeroLoads_iff, Cmd.satList_cons, Cmd.satList_nil,
      and_true, Cmd.Sat, List.map_cons, List.map_nil, Tm.eval, abOne, word_one, hρ, abVal]
    exact ⟨⟨⟨hr1, hr2, hr3⟩, absorbChain_zero hz (by omega)⟩, hK, fun _ ↦ trivial, fun h0 ↦
      absorbLoop_rel (fun e ↦ h0 (by rw [e, pow_zero]; exact e_add_eq_zero_iff.mpr rfl)) hpo hl
        hrd htop hS⟩
  have hret : (abRef fn_idx% «pcs_absorb_loop0»
      fun rd ↦ coreProgram.Rel rd fn_idx% «pcs_absorb_loop0»).rets.map (Tm.eval ρ) =
      [gen ^ (c + keccakState * p), gen ^ (msgE + pairCells * p)] := by
    simp only [abRef, List.map_cons, List.map_nil, Tm.eval,
      Tm.powC_eval ρ _ (show 1 ≤ keccakState by decide),
      Tm.powC_eval ρ _ (show 1 ≤ pairCells by decide)]
    show [gen ^ c * (gen ^ p) ^ keccakState, gen ^ msgE * (gen ^ p) ^ pairCells] = _
    rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm p, Nat.mul_comm p]
  obtain ⟨hp', -, hh⟩ := Map.checkC_bwd_at (m := abMap) (pos := [])
    (kret := fun r ↦ r = [gen ^ (c + keccakState * p), gen ^ (msgE + pairCells * p)])
    ab_linked rfl hsat hret (ab_callsOk rd)
  obtain ⟨sChain, sCond, sOne, sPg, sMsg⟩ := abσ ρ
  simp only [hρ, abVal] at sChain sCond sOne sPg sMsg
  set σ := abMap.sig ρ with hσ
  have hdo : ∀ s ∈ abPre, DispOk σ s := dispOk_of hnd
  refine ⟨?_, ⟨fun _ i hi ↦ Or.inl ?_, trivial⟩, σ, hp', hdo,
    holdsList_mono (fun _ _ _ _ ↦ trivial) _ (fun h ↦ h) (fun _ h ↦ h) hh, ?_, ?_, ?_, ?_, ?_, ?_,
    flat_exact (find% «pcs_absorb») ab_body hflat hpin hdo hh⟩
  · -- the callee's words
    intro q hq
    simp only [atAllG, Kid.lins, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hLin q hq
    · exact hB _ (List.mem_singleton_self _)
  · -- the callee reads the caller's words and the chain
    obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr (Or.inr ⟨_, List.mem_singleton_self _, h1, h2⟩)
  · rw [halloc]; rfl
  · rw [halloc]
    simp only [List.map_cons, List.map_nil, bases, sChain, gen_pow_eq_ofK]
  · rw [haddrs]; exact fun q hq ↦ absurd hq List.not_mem_nil
  · rintro i ⟨q, hq, -⟩; exact absurd hq List.not_mem_nil
  · -- the call
    have hfc : flatCalls abPre σ = [⟨fn_idx% «pcs_absorb_loop0»,
        [.n (val% «pcs_absorb» "s3#2"), .n (val% «pcs_absorb» "pairs_g"),
          .n (val% «pcs_absorb» "msg"), .n (val% «pcs_absorb» "chain")], [],
        decide (p ≠ 0)⟩] := by
      unfold flatCalls
      rw [filterMap_callSF _ hnd, hcalls]
      simp only [List.map_cons, List.map_nil, Main.mkCall, sCond, Ne, word1_add_eq_zero hpo]
    rw [hfc]
    refine ⟨rfl, rfl, fun ht ↦ ⟨?_, ?_⟩, trivial⟩
    · simp only [List.map_cons, List.map_nil, sOne, sPg, sMsg, sChain, word_one, pow_zero]
    · exact (ho.1 ht).1.symm
  · -- the loads
    rw [hloads]
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hi
    refine ⟨c + i, by rw [sChain]; exact Da.limb0_gen_pow_mul c i,
      Or.inr (Or.inr (Or.inl ⟨_, List.mem_singleton_self _, Nat.le_add_right _ _, ?_⟩))⟩
    show c + i < c + (absorbChain cells (p + 1)).length
    rw [length_absorbChain]
    have : keccakState * 1 ≤ keccakState * (p + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

end
end LeanVM.Guest.B1.Pcs
