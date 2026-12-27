/-
  LeanVM.Guest.B1.LeanPcs.AbsorbRef

  `lean_pcs_absorb_pair`, `lean_pcs_absorb` and its loop: their reference functions and what they mean.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashChain
public import LeanVM.Guest.B1.Digest.ChainCat
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The whole blocks of a claim's and a statement's hashes, from their source

A claim's hash and a statement's hash absorb their whole blocks in pairs, a pair a loop frame
(`lean_pcs_absorb`), through a heap chain of state records as a claim list's (`B1/Digest/RecRef.lean`):
record `j` holds the state after `j` pairs, record `0` the zero state.

* `apRef`: `lean_pcs_absorb_pair(blk, st)` read line by line, the seventeen cells at `blk` absorbed in
  two blocks from the record at `st` into the record after it; `AbsorbPairM` is its meaning
  (`apRef_sem`).
* `alRef`: the loop's body, the pair at `x` then the self-call (`alRef_semC`).
* `abRef`: `lean_pcs_absorb(msg, pairs_g)`, the range check, the zero record, the loop, the returned
  record and cells; `AbsorbM` is its meaning (`abRef_sem`).
* `AbsorbM.out`, `absorbM_of_pairs`: `AbsorbM` at `pairs_g = g^p` is `p` pairs of blocks of the
  `17 p` cells at `msg`, absorbed from the zero state into the returned record.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The cells of a pair of blocks, `272` bytes. -/
abbrev pairCells : ℕ := 17

/-- `LEAN_PCS_MAX_BLOCK_PAIRS`: the most pairs of whole blocks of a claim's or a statement's hash. -/
abbrev leanPcsMaxBlockPairs : ℕ := guest_const% LEAN_PCS_MAX_BLOCK_PAIRS

variable {rd : Reader}

/-! ## A pair of blocks -/

/-- The names of `lean_pcs_absorb_pair`. -/
inductive ApName where
  | blk | st
  /-- Cell `i` of the pair's blocks. -/
  | cell (i : ℕ)
  /-- Cell `c` of the record `st`. -/
  | rc (c : ℕ)
  /-- Cell `j` of the first block's state. -/
  | run (j : ℕ)
  /-- Cell `j` the second block writes. -/
  | out (j : ℕ)
  deriving DecidableEq

instance : Coded ApName where
  code
    | .blk => 0
    | .st => 1
    | .cell i => 4 * i + 4
    | .rc c => 4 * c + 5
    | .run j => 4 * j + 6
    | .out j => 4 * j + 7

/-- The pair's cells. -/
def apMsg : List (Tm ApName) := (List.range pairCells).map fun i => .v (.cell i)

/-- **`lean_pcs_absorb_pair(blk, st)`**: the cells read, the record's state, their two whole blocks
continuing it, the new state stored in the next record. -/
def apRef : Func ApName where
  params := [.blk, .st]
  body := unroll 0 pairCells (fun i => [.load (.v (.cell i)) (.v .blk) i]) ++
    recLoads .rc (.v .st) 0 ++
    chainC (recTms .rc) (fun j => .v (.run j)) apMsg 2 false (recTms .out) ++
    recLoads .out (.v .st) keccakState
  rets := []

/-- **`lean_pcs_absorb_pair(blk, st)`'s meaning**: it returns nothing, and the seventeen cells at `blk`
are hashed in two whole blocks from the state `init` of the record at `st` into the record after
it. -/
def AbsorbPairM (rd : Reader) : List E → List E → Prop
  | [blk, st], rets => rets = [] ∧ ∃ init, RecAt rd st init ∧
      ∃ cells : List E, cells.length = pairCells ∧ ReadsAt rd blk cells ∧
        ∃ out, ChainR init cells 2 false out ∧ RecAt rd (st * gen ^ keccakState) out
  | _, _ => False

private theorem apMsg_eval (ρ : ApName → E) :
    apMsg.map (Tm.eval ρ) = (List.range pairCells).map fun i => ρ (.cell i) := by
  simp [apMsg, Tm.eval]

/-- `apRef`'s commands at a valuation. -/
private theorem apRef_body_iff (ρ : ApName → E) :
    Cmd.SatList rd ρ apRef.body ↔
      (∀ i < pairCells, LoadHolds rd (ρ .blk) i (ρ (.cell i))) ∧
        RecAt rd (ρ .st) ((recTms ApName.rc).map (Tm.eval ρ)) ∧
        Cmd.SatList rd ρ (chainC (recTms .rc) (fun j => .v (.run j)) apMsg 2 false (recTms .out)) ∧
        RecAt rd (ρ .st * gen ^ keccakState) ((recTms ApName.out).map (Tm.eval ρ)) := by
  simp only [apRef, Cmd.satList_append, Cmd.satList_unroll, recLoads_iff, recAt_zero, Tm.eval,
    Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Nat.zero_le, true_implies, and_assoc]

/-- **`apRef`'s relation is `AbsorbPairM`.** -/
theorem apRef_sem (args rets : List E) : apRef.Sem rd args rets ↔ AbsorbPairM rd args rets := by
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    obtain ⟨hr, hst, hc, hs⟩ := (apRef_body_iff ρ).mp hb
    refine ⟨rfl, _, hst, (List.range pairCells).map fun i => ρ (.cell i), by simp,
      fun i hi => ?_, _, ?_, hs⟩
    · have hi' : i < pairCells := by simpa using hi
      simpa using hr i hi'
    · have := chainC_chainR hc
      rwa [apMsg_eval] at this
  · rcases args with _ | ⟨blk, _ | ⟨st, _ | ⟨_, _⟩⟩⟩ <;> try exact fun h => h.elim
    rintro ⟨rfl, init, hinit, cells, hl, hrd, out, hch, hst⟩
    obtain ⟨f, hf⟩ := chainC_of_chainR (rd := rd) (st := recTms ApName.rc)
      (tk := fun j => .v (.run j)) (P := apMsg) (out := recTms ApName.out) hch
    let ρ : ApName → E := fun
      | .blk => blk | .st => st
      | .cell i => cells.getD i 0 | .rc c => init.getD c 0 | .run j => f j | .out j => out.getD j 0
    have hi : (recTms ApName.rc).map (Tm.eval ρ) = init := recTms_of hinit.1 fun _ => rfl
    have ho : (recTms ApName.out).map (Tm.eval ρ) = out := recTms_of hst.1 fun _ => rfl
    refine ⟨ρ, rfl, (apRef_body_iff ρ).mpr ⟨fun i hi' => ?_, hi ▸ hinit, hf ρ hi ?_ ho fun _ => rfl,
      ho ▸ hst⟩, rfl⟩
    · have := hrd i (by omega)
      rwa [← List.getD_eq_getElem _ 0] at this
    · rw [apMsg_eval]
      refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
      simp [ρ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **A pair from a record's state**: its seventeen cells, their top limbs zero, and the record
after it holding the state after their two blocks. -/
theorem AbsorbPairM.state {blk st : E} {rets : List E} {S : KeccakState}
    (h : AbsorbPairM rd [blk, st] rets) (hS : RecState rd st S) :
    rets = [] ∧ ∃ cells : List E, cells.length = pairCells ∧ ReadsAt rd blk cells ∧
      (∀ c ∈ cells, c.limb 2 = 0) ∧
      RecState rd (st * gen ^ keccakState) (absorbChunks 2 S (cellsBytes cells)) := by
  obtain ⟨hr, init, hinit, cells, hl, hrd, out, hch, hout⟩ := h
  exact ⟨hr, cells, hl, hrd,
    hch.cells_tops (hS.initR hinit) (by rw [hl]; rfl), hS.of_chain hinit (by decide) hch hout⟩

/-- **The honest pair**: seventeen cells with zero top limbs at `blk`, the record at `st` holding
`S` and the record after it the state after their two blocks. -/
theorem absorbPairM_of_state {blk st : E} {S : KeccakState} {cells : List E}
    (hS : RecState rd st S) (hl : cells.length = pairCells) (hrd : ReadsAt rd blk cells)
    (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hout : RecState rd (st * gen ^ keccakState) (absorbChunks 2 S (cellsBytes cells))) :
    AbsorbPairM rd [blk, st] [] :=
  ⟨rfl, _, hS, cells, hl, hrd, _,
    ChainR.of_stateFrom (InitR.stateCells S) hc (by decide), hout⟩

/-! ## The loop over the pairs -/

/-- The names of `lean_pcs_absorb`'s loop. -/
inductive AlName where
  | x | n | msg | chain
  deriving DecidableEq

instance : Coded AlName where
  code
    | .x => 0
    | .n => 1
    | .msg => 2
    | .chain => 3

/-- The next counter, `x · g`. -/
def alNext : Tm AlName := .mul (.v .x) (.const (word 2 0))

/-- **`lean_pcs_absorb`'s loop body**: the pair of blocks at `msg · x^17` from the record
`chain · x^KECCAK_STATE` (`pair`), then itself (`self`, relation `R`) at `x · g`. -/
def alRef (pair self : FnId) (R : Reader → List E → List E → Prop) : Func AlName where
  params := [.x, .n, .msg, .chain]
  body := [.call pair AbsorbPairM
      [.mul (.v .msg) ((Tm.v .x).powC pairCells), .mul (.v .chain) ((Tm.v .x).powC keccakState)] [],
    .ifNz (.add alNext (.v .n)) [] [.call self R [alNext, .v .n, .v .msg, .v .chain] []]]
  rets := []

theorem alNext_eval (ρ : AlName → E) : alNext.eval ρ = ρ .x * gen := by
  rw [alNext, Tm.eval, Tm.eval, Tm.eval, word_gen]

/-- **The loop's body, its calls under `C`**: the pair at `x`, then the call at `x · g` unless
`x · g = n`. -/
theorem alRef_semC {C : CallRel} (pair self : FnId) (R : Reader → List E → List E → Prop)
    (x n msg chain : E) :
    (alRef pair self R).SemC C rd [x, n, msg, chain] [] ↔
      C pair [msg * x ^ pairCells, chain * x ^ keccakState] [] ∧ IsInK (x * gen + n) ∧
        (x * gen + n ≠ 0 → C self [x * gen, n, msg, chain] []) := by
  have hp : ∀ (ρ : AlName → E) (k : ℕ), 1 ≤ k → ((Tm.v AlName.x).powC k).eval ρ = ρ .x ^ k :=
    fun ρ k hk => Tm.powC_eval ρ _ hk
  constructor
  · rintro ⟨ρ, hp', hb, -⟩
    simp only [alRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
    simp only [alRef, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, List.map_cons,
      List.map_nil, Tm.eval, hp ρ pairCells (by decide), hp ρ keccakState (by decide),
      alNext_eval] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
  · rintro ⟨hc, hK, hcall⟩
    let ρ : AlName → E := fun
      | .x => x | .n => n | .msg => msg | .chain => chain
    refine ⟨ρ, rfl, ?_, rfl⟩
    simp only [alRef, Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC, List.map_cons,
      List.map_nil, Tm.eval, hp ρ pairCells (by decide), hp ρ keccakState (by decide), alNext_eval]
    exact ⟨hc, hK, fun _ => trivial, hcall⟩

/-! ## `lean_pcs_absorb` -/

/-- The names of `lean_pcs_absorb`. -/
inductive AbName where
  | msg | pg | chain | y | t1 | t2
  deriving DecidableEq

instance : Coded AbName where
  code
    | .msg => 0
    | .pg => 1
    | .chain => 2
    | .y => 3
    | .t1 => 4
    | .t2 => 5

/-- `1`. -/
def abOne : Tm AbName := .const (word 1 0)

/-- **`lean_pcs_absorb(msg, pairs_g)`**: the range check of `pairs_g`, the zero record at the heap chain,
the loop (`loop`, relation `R`) from `1` unless `pairs_g = 1`; it returns the record and the cells
after the pairs. -/
def abRef (loop : FnId) (R : Reader → List E → List E → Prop) : Func AbName where
  params := [.msg, .pg]
  body := [.range (.v .pg) (.v .y) (.v .t1) (.v .t2) (.const (word (2 ^ leanPcsMaxBlockPairs) 0))] ++
    zeroLoads (.v .chain) ++
    [.ifNz (.add abOne (.v .pg)) [] [.call loop R [abOne, .v .pg, .v .msg, .v .chain] []]]
  rets := [.mul (.v .chain) ((Tm.v .pg).powC keccakState),
      .mul (.v .msg) ((Tm.v .pg).powC pairCells)]

/-- The words `lean_pcs_absorb`'s range check of `pairs_g` reads. -/
def AbsorbRange (rd : Reader) (pg : E) : Prop :=
  ∃ y t1 t2, LoadHolds rd pg 0 t1 ∧ word (2 ^ leanPcsMaxBlockPairs) 0 = pg * y ∧ LoadHolds rd y 0 t2

/-- **`lean_pcs_absorb(msg, pairs_g)` on the record chain `chain`, its loop's relation `R`**: the range
check, the zero record, the loop from `1` unless `pairs_g = 1`, and the returned record and
cells. -/
def AbsorbAt (R : List E → List E → Prop) (rd : Reader) (chain : E) : List E → List E → Prop
  | [msg, pg], rets => AbsorbRange rd pg ∧ RecAt rd chain zeroRec ∧
      (IsInK (1 + pg) ∧ (1 + pg ≠ 0 → R [1, pg, msg, chain] [])) ∧
      rets = [chain * pg ^ keccakState, msg * pg ^ pairCells]
  | _, _ => False

/-- **`abRef`'s relation**: `AbsorbAt` at some record chain. -/
theorem abRef_sem (loop : FnId) (R : Reader → List E → List E → Prop) (args rets : List E) :
    (abRef loop R).Sem rd args rets ↔ ∃ chain, AbsorbAt (R rd) rd chain args rets := by
  have hp : ∀ (ρ : AbName → E) (k : ℕ), 1 ≤ k → ((Tm.v AbName.pg).powC k).eval ρ = ρ .pg ^ k :=
    fun ρ k hk => Tm.powC_eval ρ _ hk
  have h1 : ∀ ρ : AbName → E, abOne.eval ρ = 1 := fun _ => word_one
  constructor
  · rintro ⟨ρ, rfl, hb, rfl⟩
    simp only [abRef, Cmd.satList_append, zeroLoads_iff, Cmd.satList_cons, Cmd.satList_nil,
      and_true, Cmd.Sat, List.map_cons, List.map_nil, Tm.eval, h1] at hb
    obtain ⟨⟨hrange, hz⟩, hK, -, hcall⟩ := hb
    refine ⟨ρ .chain, ⟨_, _, _, hrange⟩, hz, ⟨hK, hcall⟩, ?_⟩
    simp only [abRef, List.map_cons, List.map_nil, Tm.eval, hp ρ keccakState (by decide),
      hp ρ pairCells (by decide)]
  · rcases args with _ | ⟨msg, _ | ⟨pg, _ | ⟨_, _⟩⟩⟩ <;> try exact fun ⟨_, h⟩ => h.elim
    rintro ⟨chain, ⟨y, t1, t2, hrange⟩, hz, ⟨hK, hcall⟩, rfl⟩
    let ρ : AbName → E := fun
      | .msg => msg | .pg => pg | .chain => chain | .y => y | .t1 => t1 | .t2 => t2
    refine ⟨ρ, rfl, ?_, ?_⟩
    · simp only [abRef, Cmd.satList_append, zeroLoads_iff, Cmd.satList_cons, Cmd.satList_nil,
        and_true, Cmd.Sat, List.map_cons, List.map_nil, Tm.eval, h1]
      exact ⟨⟨hrange, hz⟩, hK, fun _ => trivial, hcall⟩
    · simp only [abRef, List.map_cons, List.map_nil, Tm.eval, hp ρ keccakState (by decide),
        hp ρ pairCells (by decide)]
      rfl

/-! ## The pairs, as one absorption -/

/-- **The pairs `0 ..< p` of a record chain**: the pair at `msg · g^(17 j)` from the record
`chain · g^(KECCAK_STATE j)`, for every `j < p`. -/
def PairsAt (rd : Reader) (msg chain : E) (p : ℕ) : Prop :=
  ∀ j < p, AbsorbPairM rd [msg * (gen ^ j) ^ pairCells, chain * (gen ^ j) ^ keccakState] []

/-- **What `p` pairs of blocks leave**: the `17 p` cells at `msg`, their top limbs zero, and the
record `st` holding the state after their `2 p` blocks from the zero state. -/
def AbsorbOut (rd : Reader) (msg : E) (p : ℕ) (st : E) : Prop :=
  ∃ cells : List E, cells.length = pairCells * p ∧ ReadsAt rd msg cells ∧
    (∀ c ∈ cells, c.limb 2 = 0) ∧
    RecState rd st (absorbChunks (2 * p) zeroState (cellsBytes cells))

private theorem ptr_pow (a : E) (j k : ℕ) : a * (gen ^ j) ^ k = a * gen ^ (k * j) := by
  rw [← pow_mul, Nat.mul_comm]

/-- The zero record holds the zero state. -/
theorem recState_zero {chain : E} (h : RecAt rd chain zeroRec) : RecState rd chain zeroState :=
  h.recState InitR.zeroRec

/-- **The pairs from the zero record are one absorption** of the cells they read. -/
theorem PairsAt.out {msg chain : E} (hz : RecAt rd chain zeroRec) :
    ∀ p, PairsAt rd msg chain p → AbsorbOut rd msg p (chain * gen ^ (keccakState * p))
  | 0, _ => ⟨[], rfl, readsAt_nil _ _, fun _ h => absurd h (by simp), by
      rw [Nat.mul_zero, pow_zero, mul_one]; exact recState_zero hz⟩
  | p + 1, h => by
    obtain ⟨cells, hl, hrd, hc, hS⟩ := PairsAt.out hz p fun j hj => h j (by omega)
    have hp := h p (by omega)
    rw [ptr_pow, ptr_pow] at hp
    obtain ⟨-, cs, hl', hrd', hc', hS'⟩ := hp.state hS
    refine ⟨cells ++ cs, by rw [List.length_append, hl, hl', Nat.mul_succ],
      readsAt_append.mpr ⟨hrd, by rw [hl]; exact hrd'⟩, fun c hm => ?_, ?_⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact hc c hm
      · exact hc' c hm
    · have hb : (cellsBytes cells).length = rate * (2 * p) := by
        rw [length_cellsBytes, hl]; simp only [rate, pairCells]; ring
      rw [cellsBytes_append, show 2 * (p + 1) = 2 * p + 2 by ring,
        absorbChunks_append _ _ _ _ _ hb, Nat.mul_succ, pow_add, ← mul_assoc]
      exact hS'

/-- **The honest pairs**: `17 p` cells with zero top limbs at `msg` and a record chain whose record
`j` holds the state after the first `2 j` blocks, for every `j ≤ p`. -/
theorem pairsAt_of_states {msg chain : E} {p : ℕ} {cells : List E}
    (hl : cells.length = pairCells * p) (hrd : ReadsAt rd msg cells)
    (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hS : ∀ j ≤ p, RecState rd (chain * gen ^ (keccakState * j))
      (absorbChunks (2 * j) zeroState (cellsBytes cells))) : PairsAt rd msg chain p := by
  intro j hj
  rw [ptr_pow, ptr_pow]
  have hl2 : ((cells.drop (pairCells * j)).take pairCells).length = pairCells := by
    rw [List.length_take, List.length_drop, hl]
    simp only [pairCells]
    omega
  have e : absorbChunks (2 * (j + 1)) zeroState (cellsBytes cells) =
      absorbChunks 2 (absorbChunks (2 * j) zeroState (cellsBytes cells))
        (cellsBytes ((cells.drop (pairCells * j)).take pairCells)) := by
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, absorbChunks_add, cellsBytes_take, cellsBytes_drop,
      show 16 * pairCells = rate * 2 from rfl, absorbChunks_take,
      show 16 * (pairCells * j) = rate * (2 * j) by simp only [rate, pairCells]; ring]
  have hnext := hS (j + 1) hj
  rw [Nat.mul_succ, pow_add, ← mul_assoc, e] at hnext
  exact absorbPairM_of_state (hS j hj.le) hl2 (readsAt_sub hrd _ _)
    (fun c hm => hc c (List.mem_of_mem_drop (List.mem_of_mem_take hm))) hnext

/-! ## `lean_pcs_absorb`'s meaning -/

/-- **`lean_pcs_absorb(msg, pairs_g)`'s meaning**: the range check's reads, and a record chain from the
zero record on which `pairs_g = g^m` pairs of blocks are absorbed (`PairsAt`); it returns the
record and the cells after the pairs. -/
def AbsorbM (rd : Reader) : List E → List E → Prop
  | [msg, pg], rets => AbsorbRange rd pg ∧ ∃ chain, RecAt rd chain zeroRec ∧
      (∃ m < ordG, pg = gen ^ m ∧ PairsAt rd msg chain m) ∧
      rets = [chain * pg ^ keccakState, msg * pg ^ pairCells]
  | _, _ => False

/-- **`lean_pcs_absorb` at `pairs_g = g^p`**: it returns a record holding the state after the `2 p`
blocks of the `17 p` cells at `msg`, and the cells after them. -/
theorem AbsorbM.out {msg : E} {p : ℕ} {rets : List E} (hp : p < ordG)
    (h : AbsorbM rd [msg, gen ^ p] rets) :
    ∃ st, rets = [st, msg * gen ^ (pairCells * p)] ∧ AbsorbOut rd msg p st := by
  obtain ⟨-, chain, hz, ⟨m, hm, hpm, hpairs⟩, rfl⟩ := h
  obtain rfl : p = m := gen_pow_inj hp hm hpm
  refine ⟨_, ?_, PairsAt.out hz p hpairs⟩
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p, Nat.mul_comm p]

/-- **The honest `lean_pcs_absorb`**: the range check's reads, the zero record and the pairs. -/
theorem absorbM_of_pairs {msg chain : E} {p : ℕ} (hp : p < ordG) (hr : AbsorbRange rd (gen ^ p))
    (hz : RecAt rd chain zeroRec) (hpairs : PairsAt rd msg chain p) :
    AbsorbM rd [msg, gen ^ p]
      [chain * gen ^ (keccakState * p), msg * gen ^ (pairCells * p)] := by
  refine ⟨hr, chain, hz, ⟨p, hp, rfl, hpairs⟩, ?_⟩
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p, Nat.mul_comm p]

end
end LeanVM.Guest.B1.LeanPcs
