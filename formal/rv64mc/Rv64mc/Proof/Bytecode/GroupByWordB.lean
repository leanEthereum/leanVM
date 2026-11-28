/-
  Rv64mc.Proof.Bytecode.GroupByWordB

  `group_by_word(block)` never aborts (`total`), under `PreB`: its total precondition, the block at most `2^14`
  words and `Fits` of `gbBudget`, linear in the block's length `N`. The postcondition (`PostB`) is the total one and
  what `block_members` and `Bytecode::evaluate` read of the groups: every group's positions' count at most `N`, every
  position below `N` (`BytecodeOkB.PositionsOk`).

  The parts up to the grouping loop are `GroupByWordPartsB`'s. The grouping loop's parts restate `GroupByWordT`'s
  with the groups taken fresh since the loop's entry `M0` (`Grp env M0`, so apart from the pairs, which lie below
  `M0`'s `NEXT` and which the loop keeps, `env.Frame` from `M0`), each pair's position below `N` (the pairs'
  `PosOk` at `M0`), the groups' positions (`GroupByWordGrpB.GrpD`) and the heap's potential (`NextD`).

  ## Main definitions

  * `LoopBase`, `LInvCB`, `InvSameB`, `InvNewB`, `InvRetB`, `PostB`, `SpecB`

  ## Main results

  * `afterSorts`, `same302`, `new324`, `loopC`, `retPart`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.GroupByWordPartsB
import Rv64mc.Proof.Bytecode.GroupByWordGrpB
import Rv64mc.Proof.Bytecode.BytecodeOkB

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB growOneBudget)
open Rv64mc.Proof.Bytecode.GroupByWordGrowB (GrowOnePostD)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- What the grouping loop keeps from its entry `M0`, with `k + 1` of the `np` pairs from `P0` left: the frame from
    `M0`, the pairs below `M0`'s `NEXT` with their positions below `N`, `NEXT` at `M0` within the scans' and sorts'
    budget, the groups at most the pairs consumed, the pairs allocated since the entry. -/
def LoopBase (env : Env) (m : MachineState) (top : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (np k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  env.Frame top (SretVecOut regs m) M0 M ∧ (R .x21).toNat = P0.toNat + 16 * np ∧
    P0.toNat + 16 * np ≤ (env.next M0).toNat ∧ k + 1 ≤ np ∧ np ≤ (regs .x12).toNat ∧
    PosOk M0 P0 np (regs .x12).toNat ∧ (env.next m).toNat ≤ (env.next M0).toNat ∧
    (env.next M0).toNat ≤ (env.next m).toNat + 526 * (regs .x12).toNat + 18223 ∧ (R .x18).toNat ≤ np - (k + 1) ∧
    (env.next m).toNat ≤ P0.toNat

/-- The grouping loop's head with `k + 1` pairs left: `LInvC` with the groups fresh since `M0`, `LoopBase`, the
    groups' positions (`GrpD`, `np - (k + 1)` pairs consumed) and the heap's potential (`NextD`). -/
def LInvCB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (np k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ GroupsHdr env M0 top (R .x22) (R .x18) M) ∧
  LoopBase env m top regs M0 P0 np k R M ∧
  GrpD M (R .x22) (R .x18).toNat (regs .x12).toNat (np - (k + 1)) ∧
  NextD env M0 M (M.getMem (top + 18446744073709551504#64)).toNat (R .x22) (R .x18).toNat (np - (k + 1))

/-- After a position's store into the last group (instruction 302), `k + 1` pairs left: `InvSame` with the groups
    fresh since `M0`, `LoopBase`, the groups' positions and potential as at the head (the new position at the last
    group's count, below `N`), `x23` that count plus one. -/
def InvSameB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (np k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x9 = R .x22 + R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ 0 < (R .x18).toNat ∧
    (R .x23).toNat ≤ (M.getMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 8#64)).toNat ∧
    GroupsHdr env M0 top (R .x22) (R .x18) M) ∧
  LoopBase env m top regs M0 P0 np k R M ∧
  GrpD M (R .x22) (R .x18).toNat (regs .x12).toNat (np - (k + 1)) ∧
  NextD env M0 M (M.getMem (top + 18446744073709551504#64)).toNat (R .x22) (R .x18).toNat (np - (k + 1)) ∧
  (R .x23).toNat = lenG M (R .x22) ((R .x18).toNat - 1) + 1 ∧
  (M.getHalfword (ptrG M (R .x22) ((R .x18).toNat - 1) +
    BitVec.ofNat 64 (2 * lenG M (R .x22) ((R .x18).toNat - 1)))).toNat < (regs .x12).toNat

/-- A new group's positions' buffer `blk` (instruction 324), `k + 1` pairs left: `InvNew` with the groups fresh since
    `M0`, `LoopBase`, the groups' positions as at the head, `blk`'s position below `N` and `blk` above every group's
    buffer, the potential with `alloc`'s `9` bytes spent. -/
def InvNewB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (np k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x25 = R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧
    (env.next M0).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat + 2 ≤ (env.next M).toNat ∧ (R .x9).toNat % 8 = 0 ∧
    ∃ C : Word, R .x10 = C ∧ M.getMem (top + 18446744073709551504#64) = C ∧
      M.getMem (top + 18446744073709551512#64) = R .x22 ∧ M.getMem (top + 18446744073709551520#64) = R .x18 ∧
      Grp env M0 M (R .x22) C (R .x18) ∧ (C.toNat = 0 ∨ (R .x22).toNat + C.toNat * 32 ≤ (R .x9).toNat)) ∧
  LoopBase env m top regs M0 P0 np k R M ∧
  GrpD M (R .x22) (R .x18).toNat (regs .x12).toNat (np - (k + 1)) ∧
  ((env.next M).toNat + 62 * lastL M (R .x22) (R .x18).toNat ≤
      (env.next M0).toNat + 391 * (M.getMem (top + 18446744073709551504#64)).toNat + 62 * (np - (k + 1)) +
        257 * (R .x18).toNat + 31 * lastC M (R .x22) (R .x18).toNat + 9 ∧
    (M.getMem (top + 18446744073709551504#64)).toNat ≤ 2 * (R .x18).toNat + 8) ∧
  (M.getHalfword (R .x9)).toNat < (regs .x12).toNat ∧
  ∀ j, j < (R .x18).toNat → capG M (R .x22) j = 0 ∨ (ptrG M (R .x22) j).toNat + 2 * capG M (R .x22) j ≤ (R .x9).toNat

/-- The return (instruction 336): the groups' header, the groups fresh since an `M0` no older than the entry, their
    counts at most `N` and their positions below `N`. -/
def InvRetB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ ∃ M0 B n, GroupsHdr env M0 top B n M ∧ (env.next m).toNat ≤ (env.next M0).toNat ∧
    GrpD M B n.toNat (regs .x12).toNat (regs .x12).toNat

/-- The groups fresh since `M0` are fresh since an older `m`. -/
theorem grp_older {env : Env} {m M0 M : MachineState} {B C n : Word} (h : Grp env M0 M B C n)
    (hm : (env.next m).toNat ≤ (env.next M0).toNat) : Grp env m M B C n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ?_, h5, fun j hj => ?_⟩
  · rcases h4 with h | ⟨f1, f2⟩
    · exact .inl h
    · exact .inr ⟨by omega, f2⟩
  · rcases h6 j hj with h | ⟨i1, i2, i3⟩
    · exact .inl h
    · exact .inr ⟨by omega, i2, i3⟩

/-- The postcondition with no abort: the total one, and every group's positions' count at most the block's length
    `N` and every position below it. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    (∀ e, e < (vecLen m' (regs .x10)).toNat →
      (m'.getMem (vecPtr m' (regs .x10) + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ≤ (regs .x12).toNat) ∧
    BytecodeOkB.PositionsOk m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat (regs .x12).toNat

/-- **`group_by_word` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) SretVecOut

/-- **The result's three stores keep the groups' counts and positions**: the slot `s` (a caller's, below the entry's
    `NEXT` or above the stack pointer) apart from the groups, fresh since `M0`. -/
theorem slot_keep {env : Env} {m M0 M : MachineState} {top s B C n : Word} {N : Nat}
    (hG : Grp env M0 M B C n) (hD : GrpD M B n.toNat N N) (hm : (env.next m).toNat ≤ (env.next M0).toNat)
    (hown : env.Owned m top s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hs8 : s.toNat % 8 = 0) :
    let F := ((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n
    (∀ e, e < n.toNat → (F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ≤ N) ∧
      BytecodeOkB.PositionsOk F B n.toNat N := by
  intro F
  have hlay := env.layout
  have s24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hF : ∀ a : Word, (env.next m).toNat ≤ a.toNat → a.toNat < env.heapEnd.toNat → F.getMem a = M.getMem a :=
    fun a h1 h2 => by
      have hsep : s.toNat + 24 ≤ a.toNat ∨ a.toNat + 8 ≤ s.toNat := by rcases hown.1 with h | h <;> omega
      show MachineState.getMem (MachineState.setMem _ _ _) a = _
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  obtain ⟨g1, -, g3, g4, g5, g6⟩ := hG
  obtain ⟨d1, -, -⟩ := hD
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · exact ⟨fun e he => absurd he (by omega), fun e he => absurd he (by omega)⟩
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  obtain ⟨hf1, hf2⟩ := g4.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ e, e < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * e + o := fun e he o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ e, e < n.toNat → ∀ o, o < 32 → F.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) := fun e he o ho =>
    hF _ (by rw [ea e he o ho]; omega) (by rw [ea e he o ho]; omega)
  refine ⟨fun e he => ?_, fun e he t ht => ?_⟩
  · rw [hw e he 24 (by omega)]
    exact (d1 e he).1
  · have h24 := hw e he 24 (by omega)
    have h16 := hw e he 16 (by omega)
    change F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64) = _ at h24
    change F.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) = _ at h16
    rw [h24] at ht
    rw [h16]
    obtain ⟨k1, -, k3, k4⟩ := g5 e he
    have hcap0 : (M.getMem (B + BitVec.ofNat 64 (32 * e) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hcap0
    unfold Env.Live at p2
    obtain ⟨i1, i2, -⟩ := (g6 e he).resolve_left hcap0
    have et : (M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t)).toNat =
        (M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64)).toNat + 2 * t := toNat_add_ofNat (by omega)
    have hal := toNat_alignToDword (M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))
    simp only [MachineState.getHalfword]
    rw [hF _ (by omega) (by omega)]
    exact (d1 e he).2 t ht

/-- A halfword in a group's positions' buffer, kept by a doubleword's store into the groups' buffer (`InnerT`). -/
theorem inner_half_keep {env : Env} {m M : MachineState} {B C e a v : Word} {t : Nat} (hI : InnerT env m M B C e)
    (hE : ElemT env M e) (ht : t < (M.getMem (e + 8#64)).toNat) (ha1 : B.toNat ≤ a.toNat)
    (ha2 : a.toNat + 8 ≤ B.toNat + C.toNat * 32) :
    (M.setMem a v).getHalfword (M.getMem (e + 16#64) + BitVec.ofNat 64 (2 * t)) =
      M.getHalfword (M.getMem (e + 16#64) + BitVec.ofNat 64 (2 * t)) := by
  obtain ⟨k1, -, -, -⟩ := hE
  have hc0 : (M.getMem (e + 8#64)).toNat ≠ 0 := by omega
  obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
  unfold Env.Live at p2
  obtain ⟨-, -, i3⟩ := hI.resolve_left hc0
  have et : (M.getMem (e + 16#64) + BitVec.ofNat 64 (2 * t)).toNat = (M.getMem (e + 16#64)).toNat + 2 * t :=
    toNat_add_ofNat (by have := (env.next M).isLt; omega)
  have hal := toNat_alignToDword (M.getMem (e + 16#64) + BitVec.ofNat 64 (2 * t))
  simp only [MachineState.getHalfword]
  rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]

/-- **The last group's count stored** (`same302`): `GrpD` with one more pair consumed, the new position below `N`. -/
theorem grpD_len {env : Env} {M0 M : MachineState} {B C n l : Word} {N cons : Nat} (hG : Grp env M0 M B C n)
    (hD : GrpD M B n.toNat N cons) (h0 : 0 < n.toNat) (hl : l.toNat = lenG M B (n.toNat - 1) + 1)
    (hlc : l.toNat ≤ capG M B (n.toNat - 1))
    (hh : (M.getHalfword (ptrG M B (n.toNat - 1) + BitVec.ofNat 64 (2 * lenG M B (n.toNat - 1)))).toNat < N) :
    GrpD (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B n.toNat N (cons + 1) := by
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e24 := ea (n.toNat - 1) (by omega) 24 (by omega)
  have hw : ∀ j, j < n.toNat → ∀ o, o < 32 → o ≠ 24 →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getMem
        (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) :=
    fun j hj o ho h24 => MachineState.getMem_setMem_ne (ne_of_toNat (by
      rw [ea j hj o ho]; change ¬(B.toNat + 32 * j + o = (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64).toNat)
      rw [e24]; omega))
  have hw24 : ∀ j, j + 1 < n.toNat →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getMem (B + BitVec.ofNat 64 (32 * j) + 24#64) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + 24#64) := fun j hj =>
    MachineState.getMem_setMem_ne (ne_of_toNat (by
      have := ea j (by omega) 24 (by omega); change _ = _ → False at *; rw [e24]
      change ¬((B + BitVec.ofNat 64 (32 * j) + 24#64).toNat = _); rw [this]; omega))
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getHalfword
        (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) :=
    fun j hj t ht => inner_half_keep (g6 j hj) (g5 j hj) (Nat.lt_of_lt_of_le ht (g5 j hj).2.2.1)
      (by rw [e24]; omega) (by rw [e24]; omega)
  have hrd : lenG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B (n.toNat - 1) = l.toNat := by
    unfold lenG; rw [MachineState.getMem_setMem_eq]
  have hptr : ∀ j, j < n.toNat → ptrG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B j =
      ptrG M B j := fun j hj => hw j hj 16 (by omega) (by omega)
  have hcap : ∀ j, j < n.toNat → capG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B j =
      capG M B j := fun j hj => by unfold capG; rw [hw j hj 8 (by omega) (by omega)]
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  refine grpD_last ⟨d1, d2, d3, d4, d5⟩ h0 (Nat.le_succ cons) (fun j hj => ⟨hptr j (by omega), hcap j (by omega),
    by unfold lenG; rw [hw24 j hj]⟩) (fun j hj t ht => hp j (by omega) t ht) ?_ ?_ ?_ ?_ (by rw [hrd, hl]; omega)
  · rw [hrd, hl]; have := (d1 _ (Nat.sub_lt h0 Nat.one_pos)).1; omega
  · intro t ht
    rw [hrd, hl] at ht
    rw [hptr _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [hp _ (by omega) t ht]; exact (d1 _ (by omega)).2 t ht
    · unfold ptrG
      rw [inner_half_keep (e := B + BitVec.ofNat 64 (32 * (n.toNat - 1))) (g6 _ (by omega)) (g5 _ (by omega))
        (by have h := hlc; rw [hl] at h; unfold capG lenG at h; unfold lenG; omega) (by rw [e24]; omega)
        (by rw [e24]; omega)]
      exact hh
  · intro j hj; rw [hptr _ (by omega)]; exact d2 j hj
  · rw [hcap _ (by omega), hrd, hl]; have := d3 h0; omega

theorem half_bytes_w (w : Word) (p : Nat) :
    extractHalfword w p = extractByte w (2 * p + 1) ++ extractByte w (2 * p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [hi, h8]; congr 1; omega
  · have h88 : i - 8 < 8 := by omega
    simp [hi, h8, h88]; congr 1; omega

/-- A halfword at an even address, as its two bytes. -/
theorem half_bytes {s : MachineState} {a : Word} (ha : a.toNat % 2 = 0) (ha1 : a.toNat + 1 < 2 ^ 64) :
    s.getHalfword a = s.getByte (a + 1#64) ++ s.getByte a := by
  have e1 : (a + 1#64).toNat = a.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hal : alignToDword (a + 1#64) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, toNat_alignToDword, e1]; omega
  simp only [MachineState.getHalfword, MachineState.getByte, hal, byteOffset_eq_toNat_mod, e1]
  rw [half_bytes_w]
  congr 2 <;> omega

theorem extract_replace_same (w : Word) (h : BitVec 16) {q : Nat} (hq : q < 4) :
    extractHalfword (replaceHalfword w q h) q = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, replaceHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  have hk : q * 16 + i < 64 := by omega
  have e0 : q * 16 + i - q * 16 = i := by omega
  have e1 : (65535#64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (65535 : Nat) = 2 ^ 16 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    simp; omega
  simp [hi, hk, e0, e1, show i < 64 by omega]

/-- A halfword stored at `a`, read back. -/
theorem half_store2 {M : MachineState} {a : Word} {h : BitVec 16} :
    (M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)).getHalfword a =
      h := by
  simp only [MachineState.getHalfword, MachineState.getMem_setMem_eq]
  have := byteOffset_eq_toNat_mod a
  exact extract_replace_same _ h (by omega)

/-- A halfword's store as the code makes it: through the `u16`'s zero extension. -/
theorem trunc_zext (h : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 h) = h := by
  simp only [BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- **Everything `GrpD` reads lies in the heap below `NEXT`**: a memory that keeps it keeps `GrpD`, the last group's
    count and capacity, and every group's words. -/
theorem grpD_below {env : Env} {M0 M X : MachineState} {B C n : Word} {N cons : Nat} (hG : Grp env M0 M B C n)
    (hD : GrpD M B n.toNat N cons)
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) :
    GrpD X B n.toNat N cons ∧ lastL X B n.toNat = lastL M B n.toNat ∧ lastC X B n.toNat = lastC M B n.toNat ∧
      ∀ j, j < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j := by
  obtain ⟨g1, -, g3, -, g5, -⟩ := hG
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · rw [h0] at hD ⊢
    exact ⟨grpD_zero, by simp [lastL], by simp [lastC], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ j, j < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j :=
    fun j hj => by
      have e8 := ea j hj 8 (by omega)
      have e16 := ea j hj 16 (by omega)
      have e24 := ea j hj 24 (by omega)
      unfold ptrG capG lenG
      exact ⟨hk _ (by omega) (by omega), by rw [hk _ (by omega) (by omega)], by rw [hk _ (by omega) (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) =
      M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨k1, -, k3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
    unfold Env.Live at p2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    have hal := toNat_alignToDword (ptrG M B j + BitVec.ofNat 64 (2 * t))
    unfold ptrG at et hal ⊢
    simp only [MachineState.getHalfword]
    rw [hk _ (by omega) (by omega)]
  refine ⟨grpD_of hD (Nat.le_refl _) hw hp, ?_, ?_, hw⟩
  · simp only [lastL, show n.toNat ≠ 0 by omega, ↓reduceIte, (hw (n.toNat - 1) (by omega)).2.2]
  · simp only [lastC, show n.toNat ≠ 0 by omega, ↓reduceIte, (hw (n.toNat - 1) (by omega)).2.1]

/-- **`GrpD` kept when the groups' words move** from `B` to `B1`, with every group's positions kept. -/
theorem grpD_move {M X : MachineState} {B B1 : Word} {n N cons : Nat} (h : GrpD M B n N cons)
    (hw : ∀ j, j < n → ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j ∧ lenG X B1 j = lenG M B j)
    (hp : ∀ j, j < n → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t))) :
    GrpD X B1 n N cons := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun hn => ?_, h4, fun j hj => by rw [(hw j hj).2.2]; exact h5 j hj⟩
  · obtain ⟨e1, -, e3⟩ := hw j hj
    obtain ⟨l1, l2⟩ := h1 j hj
    refine ⟨by omega, fun t ht => ?_⟩
    rw [e1, hp j hj t (by omega)]
    exact l2 t (by omega)
  · obtain ⟨e1, e2, -⟩ := hw j (by omega)
    obtain ⟨f1, -, -⟩ := hw (n - 1) (by omega)
    rw [e1, e2, f1]; exact h2 j hj
  · obtain ⟨-, e2, e3⟩ := hw (n - 1) (by omega)
    rw [e2, e3]; exact h3 hn

/-- **The groups' words moved by a grow** of their buffer from `B` (full, `C` groups) to `B1`, whose first `32 C`
    bytes are `B`'s, the memory below `NEXT` (every group's positions) kept: `GrpD` and the last group's count and
    capacity at `B1`. -/
theorem grpD_moved {env : Env} {M0 M X : MachineState} {B C n B1 : Word} {N cons : Nat} (hG : Grp env M0 M B C n)
    (hD : GrpD M B n.toNat N cons) (hnC : n.toNat = C.toNat) (hB18 : B1.toNat % 8 = 0)
    (hB1 : B1.toNat + C.toNat * 32 < 2 ^ 64)
    (hb : ∀ k, k < C.toNat * 32 → X.getByte (B1 + BitVec.ofNat 64 k) = M.getByte (B + BitVec.ofNat 64 k))
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) :
    GrpD X B1 n.toNat N cons ∧ lastL X B1 n.toNat = lastL M B n.toNat ∧ lastC X B1 n.toNat = lastC M B n.toNat ∧
      ∀ j, j < n.toNat → ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j := by
  obtain ⟨g1, -, g3, -, g5, -⟩ := id hG
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · rw [h0] at hD ⊢
    exact ⟨grpD_zero, by simp [lastL], by simp [lastC], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨hB1', hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have hmv : ∀ j, j < n.toNat → ∀ o, o < 32 → o % 8 = 0 →
      X.getMem (B1 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho ho8 => by
    rw [elem_word, elem_word]
    exact word_moved (N := C.toNat * 32) hb hB8 hB18 (by omega) hB1 (by omega) (by omega)
  have hw : ∀ j, j < n.toNat → ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j ∧ lenG X B1 j = lenG M B j :=
    fun j hj => by
      unfold ptrG capG lenG
      exact ⟨hmv j hj 16 (by omega) rfl, by rw [hmv j hj 8 (by omega) rfl], by rw [hmv j hj 24 (by omega) rfl]⟩
  refine ⟨grpD_move hD hw fun j hj t ht => ?_, ?_, ?_, fun j hj => ⟨(hw j hj).1, (hw j hj).2.1⟩⟩
  · obtain ⟨k1, -, k3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
    unfold Env.Live at p2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    have hal := toNat_alignToDword (ptrG M B j + BitVec.ofNat 64 (2 * t))
    unfold ptrG at et hal ⊢
    simp only [MachineState.getHalfword]
    rw [hk _ (by omega) (by omega)]
  · simp only [lastL, show n.toNat ≠ 0 by omega, ↓reduceIte, (hw (n.toNat - 1) (by omega)).2.2]
  · simp only [lastC, show n.toNat ≠ 0 by omega, ↓reduceIte, (hw (n.toNat - 1) (by omega)).2.1]

/-- **A new group pushed with room** at `X + 32 n` (its word, capacity `1`, the buffer `blk`, count `1`) and the
    groups' count stored at `top - 96`: `GrpD` with the new group, its count and capacity `1`. -/
theorem grpD_push {env : Env} {M0 Y : MachineState} {top X C n blk w : Word} {N cons : Nat}
    (hG : Grp env M0 Y X C n) (hD : GrpD Y X n.toNat N cons) (hlt : n.toNat < C.toNat) (hk8 : blk.toNat % 8 = 0)
    (hk2 : blk.toNat + 2 ≤ (env.next Y).toNat) (hap : blk.toNat + 2 ≤ X.toNat ∨ X.toNat + C.toNat * 32 ≤ blk.toNat)
    (hh : (Y.getHalfword blk).toNat < N)
    (ho : ∀ j, j < n.toNat → capG Y X j = 0 ∨ (ptrG Y X j).toNat + 2 * capG Y X j ≤ blk.toNat)
    (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) :
    let F := (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64))
    GrpD F X (n + 1#64).toNat N (cons + 1) ∧ lastL F X (n + 1#64).toNat = 1 ∧ lastC F X (n + 1#64).toNat = 1 := by
  intro F
  have hlay := env.layout
  obtain ⟨g1, g2, g3, -, g5, g6⟩ := hG
  obtain ⟨hX1, hX2, hX8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hX2
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have ea : ∀ j, j ≤ n.toNat → ∀ o, o < 32 → (X + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      X.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (X + BitVec.ofNat 64 (32 * n.toNat)).toNat = X.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea n.toNat le_rfl 8 (by omega)
  have e16 := ea n.toNat le_rfl 16 (by omega)
  have e24 := ea n.toNat le_rfl 24 (by omega)
  have one : (1#64 : Word).toNat = 1 := rfl
  have hn' : (n + 1#64).toNat = n.toNat + 1 := by rw [BitVec.toNat_add, one]; omega
  -- every word outside the five stores is kept
  have hrd : ∀ a : Word, (a.toNat + 8 ≤ X.toNat + 32 * n.toNat ∨ X.toNat + 32 * n.toNat + 32 ≤ a.toNat) →
      a.toNat + 8 ≤ top.toNat - 96 → F.getMem a = Y.getMem a := fun a h1 h2 => by
    show MachineState.getMem (MachineState.setMem _ _ _) a = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have hrdn : ∀ o, o < 32 → o % 8 = 0 → o ≠ 0 →
      F.getMem (X + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o) =
        if o = 8 then 1#64 else if o = 16 then blk else 1#64 := fun o ho ho8 h0 => by
    have eo := ea n.toNat le_rfl o ho
    show MachineState.getMem (MachineState.setMem _ _ _) _ = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
    rcases (by omega : o = 8 ∨ o = 16 ∨ o = 24) with rfl | rfl | rfl
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_eq]; rfl
  have hl1 : lenG F X n.toNat = 1 := by unfold lenG; rw [hrdn 24 (by omega) rfl (by omega)]; rfl
  have hc1 : capG F X n.toNat = 1 := by unfold capG; rw [hrdn 8 (by omega) rfl (by omega)]; rfl
  have hp1 : ptrG F X n.toNat = blk := by unfold ptrG; rw [hrdn 16 (by omega) rfl (by omega)]; rfl
  have hw : ∀ j, j < n.toNat → ptrG F X j = ptrG Y X j ∧ capG F X j = capG Y X j ∧ lenG F X j = lenG Y X j :=
    fun j hj => by
      have f8 := ea j (by omega) 8 (by omega)
      have f16 := ea j (by omega) 16 (by omega)
      have f24 := ea j (by omega) 24 (by omega)
      unfold ptrG capG lenG
      exact ⟨hrd _ (by omega) (by omega), by rw [hrd _ (by omega) (by omega)], by rw [hrd _ (by omega) (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG Y X j → F.getHalfword (ptrG Y X j + BitVec.ofNat 64 (2 * t)) =
      Y.getHalfword (ptrG Y X j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨k1, -, k3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (Y.getMem (X + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
    unfold Env.Live at p2
    obtain ⟨-, -, i3⟩ := (g6 j hj).resolve_left hc0
    have et : (ptrG Y X j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG Y X j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next Y).isLt; omega)
    have hal := toNat_alignToDword (ptrG Y X j + BitVec.ofNat 64 (2 * t))
    unfold ptrG at et hal ⊢
    simp only [MachineState.getHalfword]
    rw [hrd _ (by omega) (by omega)]
  have hhF : F.getHalfword blk = Y.getHalfword blk := by
    simp only [MachineState.getHalfword, CountingSortPairsB.align_self hk8]
    rw [hrd _ (by omega) (by omega)]
  rw [hn']
  refine ⟨grpD_snoc hD hw hp hl1 hc1 (by rw [hp1, hhF]; exact hh) (fun j hj => by rw [hp1]; exact ho j hj), ?_, ?_⟩
  · simp only [lastL, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, hl1]
  · simp only [lastC, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, hc1]

/-- **The current pair's position below `N`**: the pairs, below `M0`'s `NEXT`, apart from the result's slot, kept
    since `M0`. -/
theorem pair_half {env : Env} {m M0 M : MachineState} {top x P0 : Word} {regs : Reg → Word} {np c N : Nat}
    (hF0 : env.Frame top (SretVecOut regs m) M0 M) (hnx0 : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hPm : (env.next m).toNat ≤ P0.toNat) (hpos : PosOk M0 P0 np N) (hc : c < np)
    (hx : x.toNat = P0.toNat + 16 * c) (hP : P0.toNat + 16 * np ≤ (env.next M0).toNat) (hP8 : P0.toNat % 8 = 0) :
    (M.getHalfword (x + 8#64)).toNat < N := by
  have hlay := env.layout
  have ea := pos_addr (P := P0) (c := c) (by have := (env.next M0).isLt; omega)
  have e : x + 8#64 = P0 + BitVec.ofNat 64 (16 * c) + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [ea, toNat_add_ofNat (by have := (env.next M0).isLt; omega), hx])
  rw [e]
  have h := hpos c hc
  simp only [MachineState.getHalfword, CountingSortPairsB.align_self (by rw [ea]; omega)] at h ⊢
  rw [hF0.getMem_below_next hnx0 (by rw [ea]; omega) fun ho => by
    unfold SretVecOut InRange at ho; rw [ea] at ho
    simp only [Layouts.Vec.byteSize] at ho
    rcases hown.1 with h1 | h1 <;> omega]
  exact h

theorem lastC_le {M : MachineState} {B : Word} {n N cons : Nat} (h : GrpD M B n N cons) :
    lastC M B n ≤ 2 * lastL M B n + 8 := by
  unfold lastC lastL
  split
  · omega
  · exact h.2.2.1 (by omega)

/-- **The frame from `M0` after a new group's stores** into the groups' buffer (fresh since `M0`) and the groups'
    count's store in the frame. -/
theorem frame_push {env : Env} {M0 Y : MachineState} {top X C n w blk : Word} {out : Word → Prop}
    (hF : env.Frame top out M0 Y) (hX0 : (env.next M0).toNat ≤ X.toNat)
    (hX : X.toNat + C.toNat * 32 ≤ (env.next Y).toNat) (hlt : n.toNat < C.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat)
    (hnext : env.next (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64)) =
      env.next Y) :
    env.Frame top out M0 (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64)) := by
  have hlay := env.layout
  have hnY := hF.2.1
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have ea : ∀ o, o < 32 → (X + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o).toNat = X.toNat + 32 * n.toNat + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (X + BitVec.ofNat 64 (32 * n.toNat)).toNat = X.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea 8 (by omega)
  have e16 := ea 16 (by omega)
  have e24 := ea 24 (by omega)
  refine ⟨by rw [hnext]; exact hF.1, by rw [hnext]; exact hnY, fun a ha => ?_⟩
  have hne : ∀ b : Word, ((env.next M0).toNat ≤ b.toNat ∧ b.toNat < (env.next Y).toNat) ∨
      (env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat) → a ≠ b := fun b hb e => ha (by
    subst e
    rcases hb with h | h
    · exact Or.inr (Or.inl ⟨h.1, by rw [hnext]; exact h.2⟩)
    · exact Or.inl h)
  have hY : ¬ env.MayWrite top out M0 Y a := fun h => ha (by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h.1, by rw [hnext]; exact h.2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h)))
  rw [MachineState.getMem_setMem_ne (hne _ (.inr ⟨by omega, by omega⟩)),
    MachineState.getMem_setMem_ne (hne _ (.inl ⟨by omega, by omega⟩)),
    MachineState.getMem_setMem_ne (hne _ (.inl ⟨by omega, by omega⟩)),
    MachineState.getMem_setMem_ne (hne _ (.inl ⟨by omega, by omega⟩)),
    MachineState.getMem_setMem_ne (hne _ (.inl ⟨by omega, by omega⟩))]
  exact hF.2.2 a hY

theorem lin_new {nx nx' L Cl n0 C cons n : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * Cl + 9) (hc : Cl ≤ 2 * L + 8) (hn : nx' ≤ nx) :
    nx' + 62 * 1 ≤ n0 + 391 * C + 62 * (cons + 1) + 257 * (n + 1) + 31 * 1 := by
  omega

theorem lin_grow {nx nx1 L Cl n0 C C1 cons n : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * Cl + 9) (h1 : nx1 ≤ nx + ((3 * C + 9) * 32 + 7))
    (h2 : 2 * C ≤ C1) (h3 : C + 1 ≤ C1) :
    nx1 + 62 * L ≤ n0 + 391 * C1 + 62 * cons + 257 * n + 31 * Cl + 9 := by
  omega

theorem lin_inner {nx nx5 L n0 C c' cons n : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * L) (h1 : nx5 ≤ nx + ((3 * L + 9) * 2 + 7))
    (h2 : 2 * L ≤ c') (h3 : L + 1 ≤ c') :
    nx5 + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * c' := by
  omega

theorem lin_alloc {nx nx1 L Cl n0 C cons n : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * Cl) (h1 : nx1 ≤ nx + (2 + 7)) :
    nx1 + 62 * L ≤ n0 + 391 * C + 62 * cons + 257 * n + 31 * Cl + 9 := by
  omega

theorem lin_gfit {nx L Cl n0 C cs n e N H : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cs + 257 * n + 31 * Cl + 9) (hc : Cl ≤ 2 * L + 8)
    (h0 : n0 ≤ e + 526 * N + 18223) (hC : n = C) (hn : n ≤ cs) (hcs : cs ≤ N) (hf : e + (2000 * N + 25000) ≤ H) :
    nx + ((3 * C + 9) * 32 + 7) ≤ H := by
  subst hC
  have h1 : nx ≤ n0 + 710 * N + 257 := by clear h0 hf; omega
  clear h hc
  omega
theorem lin_ifit {nx L C cs n n0 e N H Cl : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cs + 257 * n + 31 * Cl) (hcap : Cl = L) (hC : C ≤ 2 * n + 8)
    (h0 : n0 ≤ e + 526 * N + 18223) (hn : n ≤ cs) (hcs : cs ≤ N) (hL : L ≤ cs) (hf : e + (2000 * N + 25000) ≤ H) :
    nx + ((3 * L + 9) * 2 + 7) ≤ H := by
  subst hcap
  have h1 : nx ≤ n0 + 391 * (2 * N + 8) + 62 * N + 257 * N := by clear h0 hf; omega
  clear h
  omega
theorem lin_afit {nx L C cs n n0 e N H Cl : Nat}
    (h : nx + 62 * L ≤ n0 + 391 * C + 62 * cs + 257 * n + 31 * Cl) (hcl : Cl ≤ 2 * L + 8) (hC : C ≤ 2 * n + 8)
    (h0 : n0 ≤ e + 526 * N + 18223) (hn : n ≤ cs) (hcs : cs ≤ N) (hf : e + (2000 * N + 25000) ≤ H) :
    nx + (2 + 7) ≤ H := by
  have h1 : nx ≤ n0 + 391 * (2 * N + 8) + 62 * N + 257 * N + 248 := by clear h0 hf; omega
  clear h
  omega

/-- **The slots, the static data and the code after a new group's stores** into the groups' buffer in the heap and
    the groups' count's store in the frame. -/
theorem push_common {env : Env} {m Y : MachineState} {top X C n w blk ret : Word} {regs : Reg → Word}
    (hX : X.toNat + C.toNat * 32 ≤ env.heapEnd.toNat) (hlt : n.toNat < C.toNat)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hS : env.Static Y) (hsl : Slots Y top ret regs)
    (hc : Y.code = m.code) :
    let F := (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64))
    Slots F top ret regs ∧ env.Static F ∧ F.code = m.code := by
  intro F
  have hlay := env.layout
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have ea : ∀ o, o < 32 → (X + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o).toNat = X.toNat + 32 * n.toNat + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (X + BitVec.ofNat 64 (32 * n.toNat)).toNat = X.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea 8 (by omega)
  have e16 := ea 16 (by omega)
  have e24 := ea 24 (by omega)
  have hk : ∀ a : Word, (env.heapEnd.toNat ≤ a.toNat ∧ a.toNat < env.stackLimit.toNat) ∨
      top.toNat - 88 ≤ a.toNat → F.getMem a = Y.getMem a := fun a ha => by
    show MachineState.getMem (MachineState.setMem _ _ _) a = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  refine ⟨slots_keep (by omega) (fun a h1 _ => hk a (.inr h1)) hsl,
    env.static_frame _ _ (fun a h1 h2 => hk a (.inl ⟨by omega, by omega⟩)) hS, hc⟩

theorem grpD_mono {M : MachineState} {B : Word} {n N cons cons' : Nat} (h : GrpD M B n N cons) (hc : cons ≤ cons') :
    GrpD M B n N cons' :=
  grpD_of h hc (fun _ _ => ⟨rfl, rfl, rfl⟩) fun _ _ _ _ => rfl

/-- **The potential after a count's store**: one more position in the last group, one more pair consumed. -/
theorem nextD_len {env : Env} {M0 M X : MachineState} {C : Nat} {B : Word} {n cons : Nat}
    (h : NextD env M0 M C B n cons) (h0 : 0 < n) (hl : lenG X B (n - 1) = lenG M B (n - 1) + 1)
    (hc : capG X B (n - 1) = capG M B (n - 1)) (hn : env.next X = env.next M) : NextD env M0 X C B n (cons + 1) := by
  obtain ⟨h1, h2⟩ := h
  have hn0 : n ≠ 0 := by omega
  unfold NextD
  simp only [lastL, lastC, hn0, ↓reduceIte] at h1 ⊢
  rw [hl, hc, hn]
  exact ⟨by omega, h2⟩

set_option rv_sym.heap true in
/-- **After the sorts**, from instruction 227: the groups' empty header, then the grouping loop's head (instruction
    266, its entry `M0` the memory there) or, with no pairs, the return (instruction 336). -/
theorem afterSorts {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h266 : ∀ M0 P0 np k R M, LInvCB env m top ret regs M0 P0 np k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSB env m top ret regs (526 * (regs .x12).toNat + 18223) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hI, hn0, hpos0, hnx0, hfr0⟩ := hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hV⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hb8 := pairs_buf hV
  obtain ⟨r0, r8, r16⟩ := hdr_reads (X := M) (top := top) (by omega)
  have hsl' : Slots (((M.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
      8#64).setMem (top + 18446744073709551520#64) 0#64) top ret regs :=
    slots_keep (by omega) (fun a h1 _ => hdr3_keep (by omega) h1) hsl
  have hnX : env.next (((M.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
      8#64).setMem (top + 18446744073709551520#64) 0#64) = env.next M := by
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  · -- no pairs: the return
    refine h336 _ _ ⟨?_, _, 8#64, 0#64, groups_empty r0 r8 r16, by rw [hnX]; exact hnm, grpD_zero⟩
    unfold Common
    rv_closeT
  · -- the grouping loop
    have hl0 : (MachineState.getMem M (top + 18446744073709551520#64)).toNat ≠ 0 :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨b1, b2, b3⟩ := hb8.resolve_left hl0
    unfold Env.Live at b2
    have hsh : (MachineState.getMem M (top + 18446744073709551520#64) <<< 4).toNat =
        16 * (MachineState.getMem M (top + 18446744073709551520#64)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h21 : (MachineState.getMem M (top + 18446744073709551512#64) +
        MachineState.getMem M (top + 18446744073709551520#64) <<< 4).toNat =
        (MachineState.getMem M (top + 18446744073709551512#64)).toNat +
          16 * (MachineState.getMem M (top + 18446744073709551520#64)).toNat := by
      rw [BitVec.toNat_add, hsh]; omega
    have hs : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 →
        (MachineState.getMem M (top + 18446744073709551512#64)).toNat +
          16 * (MachineState.getMem M (top + 18446744073709551520#64)).toNat ≤ (top + c).toNat :=
      fun c q hc hq => by rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega
    refine h266 _ (MachineState.getMem M (top + 18446744073709551512#64))
      (MachineState.getMem M (top + 18446744073709551520#64)).toNat
      ((MachineState.getMem M (top + 18446744073709551520#64)).toNat - 1) _ _
      ⟨⟨?_, rfl, ?_, b1, ?_, b3, groups_empty r0 r8 r16⟩, ⟨Env.Frame.refl (by rw [hnX]; exact hnM), ?_, ?_,
        by omega, hn0, ?_, by rw [hnX]; exact hnm, by rw [hnX, Nat.add_assoc]; exact hnx0, ?_,
        hfr0.resolve_left hl0⟩, grpD_zero, ?_⟩
    · unfold Common
      rv_closeT
    · show (MachineState.getMem M (top + 18446744073709551512#64)).toNat + 16 * (_ - 1 + 1) =
        (MachineState.getMem M (top + 18446744073709551512#64) +
          MachineState.getMem M (top + 18446744073709551520#64) <<< 4).toNat
      rw [h21]; omega
    · show (_ + _ : Word).toNat ≤ _
      rw [h21, hnX]; omega
    · show (_ + _ : Word).toNat = _
      rw [h21]
    · rw [hnX]; omega
    · exact posOk_setMem (posOk_setMem (posOk_setMem hpos0 b3 (by omega) (.inr (hs _ 112 rfl (by omega)))) b3
        (by omega) (.inr (hs _ 104 rfl (by omega)))) b3 (by omega) (.inr (hs _ 96 rfl (by omega)))
    · show (0#64 : Word).toNat ≤ _
      exact Nat.zero_le _
    · refine ⟨?_, ?_⟩ <;> simp only [lastL, lastC, Tactic.rf, r0, show (0#64 : Word).toNat = 0 from rfl,
        ↓reduceIte] <;> omega

-- The result's three stores and the groups' positions read through them exceed the default budget.
set_option maxHeartbeats 400000 in
attribute [local irreducible] PostT PostB GrpD Grp in
set_option rv_sym.heap true in
/-- **The return**, from instruction 336: the groups' header copied to the result's slot. -/
theorem retPart {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0) :
    ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, M0, B, n, ⟨C, hC0, hC8, hC16, hG⟩, hm0, hD⟩ := id hI
  obtain ⟨hcom, -⟩ := hI
  have hG' := grp_older hG hm0
  unfold Grp at hG'
  obtain ⟨hnC, hC63, hBC, hfr, hmem, -⟩ := hG'
  rv_introT hcom
  rv_symT hp stop [372] with [_hL]
  subst hC0 hC8 hC16
  have hP := fun r' => ret_post (r' := r') rfl hown hwin hal (by omega) hF.2.1 hF.1 hW.next_ge hnC hC63 hBC hfr hmem
  rv_symT hp with [_hL]
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF ?_ (hne _ (by omega) (by omega))) ?_
      (hne _ (by omega) (by omega))) ?_ (hne _ (by omega) (by omega)) <;>
      exact ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩
  · unfold PostB
    refine ⟨hP _, ?_, ?_⟩
    all_goals
      have hS := slot_keep (top := top) (s := regs .x10)
        (C := MachineState.getMem M (top + 18446744073709551504#64)) hG hD hm0 hown (by omega) hF.2.1 hal
      have s24 := hown.2
      have hrd : vecPtr (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
          (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
          (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
          MachineState.getMem M (top + 18446744073709551512#64) ∧
          vecLen (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
          (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
          (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
          MachineState.getMem M (top + 18446744073709551520#64) := by
        have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
        have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
        refine ⟨?_, MachineState.getMem_setMem_eq⟩
        show MachineState.getMem _ (regs .x10 + 8#64) = _
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [hrd.1, hrd.2]; exact hS.1
    · rw [hrd.1, hrd.2]; exact hS.2

-- Both paths with the groups' positions and potential carried exceed the default budget.
set_option maxHeartbeats 400000 in
attribute [local irreducible] GrpD NextD in
set_option rv_sym.heap true in
/-- **The last group's count stored** (from instruction 302), then the next pair or the return. -/
theorem same302 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need) {k : Nat} {M0 : MachineState} {P0 : Word} {np : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ih : ∀ k' R M, k' < k → LInvCB env m top ret regs M0 P0 np k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSameB env m top ret regs M0 P0 np k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 302, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, h9, hcur, hx20, hx21, hx20a, hn0, hl1, C, hC0, hC8, hC16, hG⟩, hLB, hD, hND, hx23, hhalf⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩ := hLB
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  obtain ⟨hf1, hf2⟩ := g4.resolve_left (by omega)
  unfold Env.Live at hB2
  have hsh : (R .x18 <<< 5).toNat = 32 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hw24 : (R .x22 + R .x18 <<< 5 + 18446744073709551608#64).toNat = (R .x22).toNat + 32 * (R .x18).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh]; simp only [BitVec.toNat_ofNat]; omega
  have hL24 := last_len (B := R .x22) hn0 (by omega)
  have hD' := grpD_len hG hD hn0 hx23 (by unfold capG; exact hl1) hhalf
  have eE : (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1))).toNat =
      (R .x22).toNat + 32 * ((R .x18).toNat - 1) := toNat_add_ofNat (by omega)
  have eE8 : (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 8#64).toNat =
      (R .x22).toNat + 32 * ((R .x18).toNat - 1) + 8 := by rw [toNat_add_ofNat (by omega), eE]
  have eE24 : (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64).toNat =
      (R .x22).toNat + 32 * ((R .x18).toNat - 1) + 24 := by rw [toNat_add_ofNat (by omega), eE]
  have hneE : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64 ≠ env.nextAddr :=
    ne_of_toNat (by rw [eE24]; omega)
  have hND' := nextD_len (X := M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) hND
    hn0 (by unfold lenG; rw [MachineState.getMem_setMem_eq, hx23]; rfl) (by
      unfold capG; rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [eE8, eE24]; omega))])
    (Tactic.next_setMem hneE)
  have hI := And.intro hcom (And.intro h19 (And.intro h9 (And.intro hC0 (And.intro hC8 hC16))))
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  all_goals rw [hL24] at hw24 ⊢
  all_goals
    have hne : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64 ≠ env.nextAddr :=
      ne_of_toNat (by omega)
    have hgrp := grp_len hG hn0 hl1 hne
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem
        (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) (top + c) =
        M.getMem (top + c) := fun c q hc hq => MachineState.getMem_setMem_ne (ne_of_toNat (by
          rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega))
    have hnx' : env.next (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) =
        env.next M := Tactic.next_setMem hne
  · -- the next pair
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    have hcons : np - (k - 1 + 1) = np - (k + 1) + 1 := by omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, rfl, ?_, ?_, ?_, ?_, C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8]; rfl, by rw [rd _ 96 rfl (by omega), hC16]; rfl, hgrp⟩,
      ⟨Tactic.frame_fresh hF0 rfl (by omega) (by omega), hq21, hP0, by omega, hnpN, hpos, hm0, hM0, ?_, hPm⟩, ?_,
      ?_⟩
    · unfold Common
      rv_closeT
    · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show _ ≤ (R .x20 + 16#64).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x21).toNat ≤ _
      rw [hnx']; omega
    · show (R .x20 + 16#64).toNat % 8 = 0
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x18).toNat ≤ _
      omega
    · show GrpD _ (R .x22) (R .x18).toNat _ _
      rw [hcons]; exact hD'
    · show NextD _ _ _ _ (R .x22) (R .x18).toNat _
      rw [hcons, rd _ 112 rfl (by omega)]; exact hND'
  · -- the last pair: the return
    refine h336 _ _ ⟨?_, M0, R .x22, R .x18, ⟨C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8], by rw [rd _ 96 rfl (by omega), hC16], hgrp⟩, hm0,
      grpD_mono hD' (by omega)⟩
    unfold Common
    rv_closeT

set_option hygiene false in
/-- After the groups' `grow_one` in `new324`: the new buffer's facts and the group's stores' windows. -/
local macro "grow_setupB" : tactic => `(tactic| (
  have hn1 := hret1_14.2.1
  have hnC : (R .x18).toNat = C.toNat := by
    first | exact congrArg BitVec.toNat hc | exact congrArg BitVec.toNat hc_1
  have hC1 : C.toNat + 1 ≤ (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
    rw [← hC0]; exact hret1_16
  obtain ⟨hX1, hX2, hX8⟩ := hret1_21.resolve_left (by omega)
  unfold Env.Live at hX2
  have hw := elem_win (X := MachineState.getMem m1 (top + 18446744073709551512#64)) (n := R .x18)
    (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) hX1 (by omega) hW1 hX8 (by omega)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- Both paths (with room, after `grow_one`), each with five stores, the groups and their positions carried, exceed
-- the default budget.
set_option maxHeartbeats 2000000 in
set_option rv_sym.heap true in
/-- **A new group** (from instruction 324): the groups' buffer grown when full, the group stored, then the next pair
    or the return. -/
theorem new324 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hn : 112 ≤ need) (hnK : 112 + needK ≤ need)
    (hgk : HoldsT env p L.rawVecTKVecU16E_GrowOne.idx needK
      (GrowOnePreB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize)
      (fun regs m r' m' => GrowOnePostD env Layouts.KVecU16.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.KVecU16.byteSize regs m) GrowOut)
    {k : Nat} {M0 : MachineState} {P0 : Word} {np : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (_hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + gbBudget regs m ≤ env.heapEnd.toNat)
    (ih : ∀ k' R M, k' < k → LInvCB env m top ret regs M0 P0 np k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvNewB env m top ret regs M0 P0 np k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, h25, hcur, hx20, hx21, hx20a, hk1, hk2, hk8, C, h10, hC0, hC8, hC16, hG, hap⟩, hLB, hD,
    ⟨hNx, hCb⟩, hhb, hob⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩ := hLB
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM0 := hF0.1
  have hge0 : 0x10000000 ≤ (env.next M0).toNat := by omega
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  rw [hC0] at hNx hCb
  have hcl := hD.2.2
  have hI := And.intro hcom (And.intro h19 (And.intro h25 (And.intro h10 (And.intro hC0 (And.intro hC8 hC16)))))
  rv_introT hI
  have hbs : Layouts.KVecU16.byteSize = 32 := rfl
  have hba : Layouts.KVecU16.byteAlign = 8 := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  rv_symT hp stop [266, 336] through [248] with [hL] using [hgk]
  all_goals simp only [hcap, hptr, hbs, hba] at *
  -- the group's four stores' windows, with room
  all_goals try (
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2)
  -- the group stored with room
  iterate 2
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hG hlt hk1 hk2 hk8 hge0
      (.inr (hap.resolve_left (by omega))) hnM (by omega) hC0 hC8
    obtain ⟨hGD, hLL, hLC⟩ := grpD_push (w := R .x23) (top := top) hG hD hlt hk8 hk2
      (.inr (hap.resolve_left (by omega))) hhb hob hnM (by omega)
    have hF0' := frame_push (w := R .x23) (blk := R .x9) hF0 (g4.resolve_left (by omega)).1 (by omega) hlt (by omega) fn
    have hFm := frame_push (w := R .x23) (blk := R .x9) hF (by have := (g4.resolve_left (by omega)).1; omega)
      (by omega) hlt (by omega) fn
    have hND := lin_new hNx (lastC_le hD) (Nat.le_of_eq (congrArg BitVec.toNat fn))
    have hCbF : C.toNat ≤ 2 * (R .x18).toNat + 8 := hCb
    have hcomF := push_common (m := m) (X := R .x22) (C := C) (n := R .x18) (w := R .x23) (blk := R .x9)
      (by omega) hlt (by omega) hSt hsl hcode
    rotate_left
  -- `grow_one`'s precondition, the groups full
  · rw [hC0, hC8]; rcases g3 with h | ⟨-, h2, -⟩ <;> [exact .inl h; exact .inr h2]
  · rw [hC0]; exact g2
  · rw [hC0, hC8]; exact g3
  · rw [hC0]; exact g2
  · rw [hC0]
    have hnC : (R .x18).toNat = C.toNat := by
      first | exact congrArg BitVec.toNat hc | exact congrArg BitVec.toNat hc_1
    omega
  · have hnC : (R .x18).toNat = C.toNat := by
      first | exact congrArg BitVec.toNat hc | exact congrArg BitVec.toNat hc_1
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [(Runtime.SavedT.hdr_at top _ M).1, hC0]
    unfold gbBudget at hfit
    exact lin_gfit hNx (lastC_le hD) hM0 hnC hgn (by omega) hfit
  -- after `grow_one`: the groups moved
  iterate 8
    grow_setupB
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2
  iterate 2
    grow_setupB
    have hMm1 := hret1_14.1
    rw [hC0, hC8] at hret1_18
    have hg1 := grp_grown hG hnC hC1 hret1_22 hge0 hret1_17 hX8 hret1_18 hret1_14.1 hnM0
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s12.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x9) (top + 18446744073709551504#64) (R .x11) (R .x12) (R .x13)
        (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) 1#64 (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
        (R .x18 <<< 5) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 664#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hF01 : env.Frame top (SretVecOut regs m) M0 m1 :=
      hF0.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega) (fun a h1 h2 => keep1_1 a
      (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega) hsl
    have hkb : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a :=
      fun a _ h2 => hret1_14.getMem_below_next hnM h2 fun ho => by rcases hgo a ho with e | e <;> omega
    obtain ⟨hGD1, hLL1, hLC1, hw1⟩ := grpD_moved hG hD hnC hX8 (by omega) hret1_18 hkb
    have hhb1 : (MachineState.getHalfword m1 (R .x9)).toNat < (regs .x12).toNat := by
      simp only [MachineState.getHalfword, CountingSortPairsB.align_self hk8] at hhb ⊢
      rw [hkb _ (by omega) (by omega)]; exact hhb
    have hob1 : ∀ j, j < (R .x18).toNat → capG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j = 0 ∨
        (ptrG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j).toNat +
        2 * capG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j ≤ (R .x9).toNat := fun j hj => by
      rw [(hw1 j hj).1, (hw1 j hj).2]; exact hob j hj
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hg1 (by omega) hk1
      (by have := hret1_14.1; omega) hk8 hge0 (.inl (by have := hret1_17.1; omega)) hn1 (by omega) rfl rfl
    obtain ⟨hGD, hLL, hLC⟩ := grpD_push (w := R .x23) (top := top) hg1 hGD1 (by omega) hk8
      (by have := hret1_14.1; omega) (.inl (by have := hret1_17.1; omega)) hhb1 hob1 hn1 (by omega)
    have hF0' := frame_push (w := R .x23) (blk := R .x9) hF01 (by have := hret1_17.1; omega) hret1_17.2
      (by omega) (by omega) fn
    have hFm := frame_push (w := R .x23) (blk := R .x9) hF1 (by have := hret1_17.1; omega) hret1_17.2
      (by omega) (by omega) fn
    have h25 := hret1_25
    simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h25
    rw [(Runtime.SavedT.hdr_at top _ M).1, hC0] at h25
    have hNx1 := lin_grow hNx h25 (by rw [← hC0]; exact hret1_24) hC1
    rw [← hLL1, ← hLC1] at hNx1
    have hND := lin_new hNx1 (lastC_le hGD1) (Nat.le_of_eq (congrArg BitVec.toNat fn))
    have hCbF : (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat ≤ 2 * (R .x18).toNat + 8 := by
      have h23 := hret1_23
      unfold Runtime.GrowAmortizedB.CapBound at h23
      rw [← hC0] at hnC
      omega
    have hcomF := push_common (m := m) (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (C := MachineState.getMem m1 (top + 18446744073709551504#64)) (n := R .x18) (w := R .x23) (blk := R .x9)
      (by have := hret1_17.2; omega)
      (by omega) (by omega) hret1_15 hsl1 (hret1_26.trans hcode)
    clear hF01 hkb hw1 hGD1 hNx1 h25
    rotate_left
  -- the group stored: the next pair, or the return
  all_goals
    have hn' : (R .x18 + 1#64).toNat = (R .x18).toNat + 1 := toNat_add_ofNat (by clear * - g1 g2; omega)
  all_goals first
    | (have hcn : np - (k + 1) + 1 ≤ (regs .x12).toNat := by clear * - hknp hnpN; omega
       refine h336 _ _ ⟨?_, M0, _, _, ⟨_, f0, f8, f16, fg⟩, hm0, grpD_mono hGD hcn⟩
       exact ⟨rfl, rfl, rfl, rfl, hcomF.1, hFm, hcomF.2.1, hcomF.2.2⟩)
    | (have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
       have hcons : np - (k - 1 + 1) = np - (k + 1) + 1 := by omega
       refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, hcomF.1, hFm, hcomF.2.1, hcomF.2.2⟩, rfl, ?_, ?_,
         ?_, ?_, _, f0, f8, f16, fg⟩, ⟨hF0', hq21, hP0, by omega, hnpN, hpos, hm0, hM0, ?_, hPm⟩, ?_, ?_⟩
       · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show _ ≤ (R .x20 + 16#64).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show (R .x21).toNat ≤ _
         rw [fn]; omega
       · show (R .x20 + 16#64).toNat % 8 = 0
         rw [toNat_add_ofNat (by omega)]; omega
       · simp only [Tactic.rf]
         rw [hn']; omega
       · simp only [Tactic.rf]; rw [hcons]; exact hGD
       · simp only [Tactic.rf]; rw [hcons]
         refine ⟨?_, ?_⟩
         · rw [f0, hLL, hLC, hn']; exact hND
         · rw [f0, hn']; omega)

end Rv64mc.Proof.Bytecode.GroupByWordB
