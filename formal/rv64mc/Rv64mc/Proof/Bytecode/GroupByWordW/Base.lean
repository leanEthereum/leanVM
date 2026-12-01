/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Base

  What `group_by_word`'s functional proof (`GroupByWordW`) shares: the model's three stages as functions of a
  count (`scan`: the pairs of the first `j` words; `passes`: the first `b` sorts; `grp`: the groups of the first `j`
  pairs), each with its one-step equation, and the groups in memory (`MembersF`: each group's word, count and
  positions, read as `GroupByWordB`'s `ptrG`, `lenG`; `GrpF`: with every group's positions' buffer but the last's
  below the last's, which keeps the others' positions across a store into the last's). The invariants at the parts'
  cut points are the total proof's (`GroupByWordT`) with these carried: the scans' pairs (`LInvAF`, `LInvBF`,
  `Inv132F`), the sorts' (`InvSF`), the grouping loop's groups (`LInvCF`, after `GroupByWordB.LInvCB` without its
  budget) and the return's (`InvRetF`).

  ## Main definitions

  * `scan`, `passes`, `grp`, `MembersF`, `GrpF`
  * `PreF`, `PostF`, `LInvAF`, `LInvBF`, `Inv132F`, `InvSF`, `LoopBaseF`, `LInvCF`, `InvRetF`

  ## Main results

  * `scan_zero`, `scan_succ`, `scan_length_le`, `passes_succ`, `passes_length`, `grp_zero`, `grp_succ`,
    `groupByWord_eq`, `blk_word`
-/

import Rv64mc.Proof.Bytecode.GroupByWordB
import Rv64mc.Proof.Bytecode.CountingSortPairsW

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (capG ptrG lenG)

/-! ## The model's stages -/

/-- The pairs of the first `j` words: each nonzero word with its index as a `u16`. -/
def scan (block : List Word) (j : Nat) : List (Word × BitVec 16) :=
  ((block.take j).zipIdx.filter fun wp => wp.1 != 0).map fun wp => (wp.1, BitVec.ofNat 16 wp.2)

theorem scan_zero (block : List Word) : scan block 0 = [] := by simp [scan]

theorem scan_succ {block : List Word} {j : Nat} (hj : j < block.length) :
    scan block (j + 1) = scan block j ++ if block[j] = 0 then [] else [(block[j], BitVec.ofNat 16 j)] := by
  have ht : block.take (j + 1) = block.take j ++ [block[j]] := List.take_succ_eq_append_getElem hj
  have hl : (block.take j).length = j := List.length_take_of_le (by omega)
  simp only [scan, ht, List.zipIdx_append, hl, List.filter_append, List.map_append, zero_add]
  congr 1
  by_cases h : block[j] = 0
  · simp [h]
  · simp only [h, ↓reduceIte, List.zipIdx_cons, List.zipIdx_nil]
    rw [List.filter_cons_of_pos (by simpa using h)]
    rfl

theorem scan_length_le (block : List Word) (j : Nat) : (scan block j).length ≤ j := by
  simp only [scan, List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  simp only [List.length_zipIdx, List.length_take]
  omega

/-- The first `b` sorts, on the bytes `0` to `b - 1`. -/
def passes (ps : List (Word × BitVec 16)) (b : Nat) : List (Word × BitVec 16) :=
  (List.range b).foldl (fun ps byte => Model.countingSortRust ps 256 (Model.byteKey byte)) ps

theorem passes_succ (ps : List (Word × BitVec 16)) (b : Nat) :
    passes ps (b + 1) = Model.countingSortRust (passes ps b) 256 (Model.byteKey b) := by
  simp [passes, List.range_succ, List.foldl_append]

theorem byteKey_lt (byte : Nat) (x : Word × BitVec 16) : Model.byteKey byte x < 256 := by
  unfold Model.byteKey
  exact BitVec.isLt _

theorem sort_length (ps : List (Word × BitVec 16)) (byte : Nat) :
    (Model.countingSortRust ps 256 (Model.byteKey byte)).length = ps.length :=
  (Model.countingSortRust_perm _ ps 256 fun x _ => byteKey_lt byte x).length_eq

theorem passes_length (ps : List (Word × BitVec 16)) (b : Nat) : (passes ps b).length = ps.length := by
  induction b with
  | zero => rfl
  | succ b ih => rw [passes_succ, sort_length, ih]

/-- The groups of the first `j` pairs. -/
def grp (ps : List (Word × BitVec 16)) (j : Nat) : List (Word × List (BitVec 16)) :=
  (ps.take j).foldl Model.groupStep []

theorem grp_zero (ps : List (Word × BitVec 16)) : grp ps 0 = [] := by simp [grp]

theorem grp_succ {ps : List (Word × BitVec 16)} {j : Nat} (hj : j < ps.length) :
    grp ps (j + 1) = Model.groupStep (grp ps j) ps[j] := by
  rw [grp, grp, List.take_succ_eq_append_getElem hj, List.foldl_append]
  rfl

/-- **`group_by_word`'s model in stages**: the eight passes over the scan, then the groups of all pairs. -/
theorem groupByWord_eq (block : List Word) :
    Model.groupByWordRust block =
      grp (passes (scan block block.length) 8) (passes (scan block block.length) 8).length := by
  unfold Model.groupByWordRust grp passes scan
  dsimp only
  rw [List.take_length, List.take_length]

/-! ## The groups in memory -/

/-- **The groups `gs` at `B`**, `32` bytes apart: group `j`'s word at `B + 32 j`, its count (at `+ 24`) and its
    positions, halfword `t` at `t` halfwords past its pointer (at `+ 16`). -/
def MembersF (M : MachineState) (B : Word) (gs : List (Word × List (BitVec 16))) : Prop :=
  ∀ j (h : j < gs.length), M.getMem (B + BitVec.ofNat 64 (32 * j)) = gs[j].1 ∧ lenG M B j = gs[j].2.length ∧
    ∀ t (ht : t < gs[j].2.length), M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = gs[j].2[t]

/-- **The grouping loop's groups**: `MembersF`, and every group's positions' buffer but the last's (unless empty)
    below the last's. -/
def GrpF (M : MachineState) (B : Word) (gs : List (Word × List (BitVec 16))) : Prop :=
  MembersF M B gs ∧
    ∀ j, j + 1 < gs.length → capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG M B (gs.length - 1)).toNat

theorem grpF_nil (M : MachineState) (B : Word) : GrpF M B [] :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (by simp)⟩

/-! ## The contract -/

/-- The functional precondition: `PreT`, the result's slot at or above the stack pointer (a caller's frame, so apart
    from the block), and the block's words `block`. -/
def PreF (env : Env) (block : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x12).toNat = block.length ∧
    WordsAt m (regs .x11) block

/-- The functional postcondition: `PostT`, the result holding `Model.groupByWordRust block` (`MembersF`, its length
    the groups'), and every group's positions' buffer, unless empty, fresh and apart from the groups' buffer. -/
def PostF (env : Env) (block : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ (vecLen m' (regs .x10)).toNat = (Model.groupByWordRust block).length ∧
    MembersF m' (vecPtr m' (regs .x10)) (Model.groupByWordRust block) ∧
    ∀ e, e < (vecLen m' (regs .x10)).toNat →
      InnerT env m m' (vecPtr m' (regs .x10)) (vecCap m' (regs .x10)) (vecPtr m' (regs .x10) + BitVec.ofNat 64 (32 * e))

/-- **`group_by_word`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsT env p i need (PreF env block) (PostF env block) SretVecOut (Stop := AbortStop)

/-- **`group_by_word`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsW env p i need (PreF env block) (PostF env block) SretVecOut

/-! ## The parts' invariants -/

/-- The first scan's head with `k` words left: `LInvA`, `x20` the words scanned, all of them zero. -/
def LInvAF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (block : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInvA env m top ret regs k R M ∧ R .x20 = BitVec.ofNat 64 ((regs .x12).toNat - k) ∧
    scan block ((regs .x12).toNat - k) = []

/-- The second scan's head with `k` words left: `LInvB`, `x20` the words scanned, the pairs' buffer (`x10`) holding
    their pairs (`x12` of them). -/
def LInvBF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (block : List Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInvB env m top ret regs k R M ∧ R .x20 = BitVec.ofNat 64 ((regs .x12).toNat - k) ∧
    (R .x12).toNat = (scan block ((regs .x12).toNat - k)).length ∧
    ArrayAt 16 PairAt M (R .x10) (scan block ((regs .x12).toNat - k))

/-- The sorts' entry: `Inv132`, the pairs (`x11`, `x12`) the block's. -/
def Inv132F (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (block : List Word)
    (R : Reg → Word) (M : MachineState) : Prop :=
  Inv132 env m top ret regs R M ∧ (R .x12).toNat = (scan block (regs .x12).toNat).length ∧
    ArrayAt 16 PairAt M (R .x11) (scan block (regs .x12).toNat)

/-- Between the sorts: `InvS`, the header at `sp + 0` holding `ps`, its buffer (unless empty) allocated since the
    entry. -/
def InvSF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (ps : List (Word × BitVec 16))
    (R : Reg → Word) (M : MachineState) : Prop :=
  InvS env m top ret regs R M ∧ (M.getMem (top + 18446744073709551520#64)).toNat = ps.length ∧
    ArrayAt 16 PairAt M (M.getMem (top + 18446744073709551512#64)) ps ∧
    (ps.length = 0 ∨ (env.next m).toNat ≤ (M.getMem (top + 18446744073709551512#64)).toNat)

/-- What the grouping loop keeps from its entry `M0`, with `k + 1` of the pairs `ps` from `P0` left: the frame from
    `M0`, the pairs below `M0`'s `NEXT` and allocated since the entry, holding `ps` in `M0`. -/
def LoopBaseF (env : Env) (m : MachineState) (top : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (ps : List (Word × BitVec 16)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  env.Frame top (SretVecOut regs m) M0 M ∧ (R .x21).toNat = P0.toNat + 16 * ps.length ∧
    P0.toNat + 16 * ps.length ≤ (env.next M0).toNat ∧ k + 1 ≤ ps.length ∧
    (env.next m).toNat ≤ (env.next M0).toNat ∧ (env.next m).toNat ≤ P0.toNat ∧ ArrayAt 16 PairAt M0 P0 ps

/-- The grouping loop's head with `k + 1` pairs left: `LInvC` with the groups fresh since `M0`, `LoopBaseF`, and the
    groups (`x22`, `x18` of them) those of the pairs consumed (`GrpF`). -/
def LInvCF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (ps : List (Word × BitVec 16)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ GroupsHdr env M0 top (R .x22) (R .x18) M) ∧
  LoopBaseF env m top regs M0 P0 ps k R M ∧
  (R .x18).toNat = (grp ps (ps.length - (k + 1))).length ∧ GrpF M (R .x22) (grp ps (ps.length - (k + 1)))

/-- The return (instruction 336): the groups' header, the groups fresh since an `M0` no older than the entry, holding
    `gs`. -/
def InvRetF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (gs : List (Word × List (BitVec 16)))
    (R : Reg → Word) (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ ∃ M0 B n, GroupsHdr env M0 top B n M ∧ (env.next m).toNat ≤ (env.next M0).toNat ∧
    n.toNat = gs.length ∧ MembersF M B gs

/-! ## Reading the block -/

/-- **Word `j` of the block**, read in a memory with the frame from the entry: the block lies below the entry's
    `NEXT`, apart from the result's slot (at or above the stack pointer). -/
theorem blk_word {env : Env} {m M : MachineState} {top : Word} {regs : Reg → Word} {block : List Word} {j : Nat}
    (hF : env.Frame top (SretVecOut regs m) m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hx2 : top.toNat ≤ (regs .x10).toNat)
    (hB : BufT env m (regs .x12) (regs .x11) 8) (hN : (regs .x12).toNat = block.length)
    (hW : WordsAt m (regs .x11) block) (hj : j < block.length) :
    M.getMem (regs .x11 + BitVec.ofNat 64 (8 * j)) = block[j] := by
  have hlay := env.layout
  obtain ⟨b1, b2, -⟩ := hB.resolve_left (by omega)
  unfold Env.Live at b2
  have e : (regs .x11 + BitVec.ofNat 64 (8 * j)).toNat = (regs .x11).toNat + 8 * j := toNat_add_ofNat (by omega)
  rw [hF.getMem_below_next hnx (by omega) fun ho => by
    unfold SretVecOut InRange at ho; rw [e] at ho; omega]
  exact hW.2 j hj

end Rv64mc.Proof.Bytecode.GroupByWordW
