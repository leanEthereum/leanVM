/-
  Rv64mc.Proof.Bytecode.GroupByWordPartsT

  The parts of `group_by_word`'s total proof (`GroupByWordT`) up to its grouping loop, each from a program counter
  with an invariant: the contract (`PreT`, `PostT`, `SpecT`); the two scans that collect the nonzero words' pairs
  (`loopA` from instruction 34, `loopB` from instruction 74, its pairs' header in the frame, `PairsHdr`, grown by
  `do_reserve_and_handle`); the eight sorts (`sorts1`, `sorts2`, four calls each, the pairs a vector's between them,
  `InvS`); the groups' empty header (`afterSorts`). Every halfword store (a pair's position) is rewritten into its
  doubleword's store (`setHalfword_aligned`) before the executor goes on. The groups' header and what the grouping
  loop keeps of the groups are `GroupsHdr`, `Grp`, `InnerT` (each group's positions apart from the groups' buffer).

  ## Main definitions

  * `PreT`, `PostT`, `SpecT`, `Common`, `Blk`, `LInvA`, `Inv132`, `PairsHdr`, `LInvB`, `InnerT`, `Grp`, `GroupsHdr`,
    `InvS`, `InvRet`, `LInvC`

  ## Main results

  * `loopA`, `loopB`, `sorts1`, `sorts2`, `afterSorts`
-/

import Rv64mc.Proof.Bytecode.MembersReprT
import Rv64mc.Proof.Bytecode.CountingSortPairsT
import Rv64mc.Proof.Runtime.GrowOneT
import Rv64mc.Proof.Runtime.DoReserveT
import Rv64mc.Proof.Runtime.DropSliceT
import Rv64mc.Gen.Tmpl.Verifier.Bytecode.GroupByWord

namespace Rv64mc.Proof.Bytecode.GroupByWordT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Runtime.DoReserveT (DoReserveSpecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- The total precondition: the result's slot a caller's, in a window and 8-byte aligned; the block (`a1`, `a2`
    words) a slice of a block allocated before (`BufT`). -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SretPre env regs m ∧ InWin env (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ BufT env m (regs .x12) (regs .x11) 8

/-- The total postcondition: the result a `Vec<(K, Vec<u16>)>` (`MembersVecT`), its buffer fresh unless empty. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  MembersVecT env m' (regs .x10) ∧
    ((vecCap m' (regs .x10)).toNat = 0 ∨
      env.Fresh m m' (vecPtr m' (regs .x10)) ((vecCap m' (regs .x10)).toNat * 32))

/-- **The total contract of `group_by_word`**. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) SretVecOut AbortStop

/-- What every part keeps: the stack pointer, the result's slot in `s0`, `s10` and `s11` as at the entry, the
    slots, the frame. -/
def Common (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551504#64 ∧ R .x8 = regs .x10 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    Slots M top ret regs ∧ env.Frame top (SretVecOut regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- The block's words, as numbers: none, or from the input and heap window's start, below `NEXT`, aligned. -/
def Blk (env : Env) (m : MachineState) (regs : Reg → Word) : Prop :=
  (regs .x12).toNat = 0 ∨
    (0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧
      (regs .x11).toNat % 8 = 0)

/-- The first scan's head (instruction 34) with `k` words left: `x11` the cursor, `x12` the bytes left. -/
def LInvA (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x19 = regs .x11 + regs .x12 <<< 3 ∧
    R .x12 = BitVec.ofNat 64 (8 * k) ∧ (R .x11).toNat + 8 * k = (regs .x11).toNat + 8 * (regs .x12).toNat ∧
    (regs .x11).toNat ≤ (R .x11).toNat

/-- The sorts' entry (instruction 132): the pairs (`x11`, `x12`) a slice of a block allocated before. -/
def Inv132 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ BufT env M (R .x12) (R .x11) 16

/-- The pairs' header in the frame (`sp + 0`, `+ 8`, `+ 16`): capacity `C`, the buffer `P`, the length `n`; the
    buffer allocated since the entry, aligned, of `C > 0` pairs. -/
def PairsHdr (env : Env) (m : MachineState) (top : Word) (P n : Word) (M : MachineState) : Prop :=
  ∃ C : Word, M.getMem (top + 18446744073709551504#64) = C ∧ M.getMem (top + 18446744073709551512#64) = P ∧
    M.getMem (top + 18446744073709551520#64) = n ∧ n.toNat ≤ C.toNat ∧ 0 < C.toNat ∧ C.toNat * 16 < 2 ^ 63 ∧
    (env.next m).toNat ≤ P.toNat ∧ P.toNat + 16 * C.toNat ≤ (env.next M).toNat ∧ P.toNat % 8 = 0

/-- The second scan's head (instruction 74) with `k` words left: `x11` (and `x21`) the cursor; `x10` the pairs'
    buffer and `x12` their count, as their header says. -/
def LInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x19 = regs .x11 + regs .x12 <<< 3 ∧ R .x21 = R .x11 ∧
    (R .x11).toNat + 8 * k = (regs .x11).toNat + 8 * (regs .x12).toNat ∧ (regs .x11).toNat ≤ (R .x11).toNat ∧
    PairsHdr env m top (R .x10) (R .x12) M

/-- A group at `e` whose positions' buffer, unless empty, is fresh since the entry `m` and apart from the groups'
    buffer `B` of `C` elements. -/
def InnerT (env : Env) (m M : MachineState) (B C e : Word) : Prop :=
  (M.getMem (e + 8#64)).toNat = 0 ∨
    ((env.next m).toNat ≤ (M.getMem (e + 16#64)).toNat ∧
      (M.getMem (e + 16#64)).toNat + (M.getMem (e + 8#64)).toNat * 2 ≤ (env.next M).toNat ∧
      ((M.getMem (e + 16#64)).toNat + (M.getMem (e + 8#64)).toNat * 2 ≤ B.toNat ∨
        B.toNat + C.toNat * 32 ≤ (M.getMem (e + 16#64)).toNat))

/-- **The groups** in memory `M`: `n` of them, at most the capacity `C`, in the buffer `B` (`BufT` of `32`-byte
    elements, fresh since the entry `m` unless empty), each `MembersT`, each one's positions' buffer fresh since the
    entry and apart from the groups' buffer (`InnerT`). -/
def Grp (env : Env) (m M : MachineState) (B C n : Word) : Prop :=
  n.toNat ≤ C.toNat ∧ C.toNat * 32 < 2 ^ 63 ∧ BufT env M C B 32 ∧
    (C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) ∧ MembersT env M B n.toNat ∧
    ∀ j, j < n.toNat → InnerT env m M B C (B + BitVec.ofNat 64 (32 * j))

/-- The groups' header in the frame (`sp + 0`, `+ 8`, `+ 16`: capacity, buffer `B`, length `n`), and the groups
    (`Grp`). -/
def GroupsHdr (env : Env) (m : MachineState) (top : Word) (B n : Word) (M : MachineState) : Prop :=
  ∃ C : Word, M.getMem (top + 18446744073709551504#64) = C ∧ M.getMem (top + 18446744073709551512#64) = B ∧
    M.getMem (top + 18446744073709551520#64) = n ∧ Grp env m M B C n

/-- Between the sorts (instruction 179): the pairs a sort returned in the header at `sp + 0`, a vector's. -/
def InvS (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x19 = 1#64 ∧ VecT env M (top + 18446744073709551504#64) 16

/-- The return (instruction 336): the groups' header. -/
def InvRet (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ ∃ B n, GroupsHdr env m top B n M

/-- The grouping loop's head (instruction 266) with `k + 1` pairs left: `x20` the cursor, `x21` the pairs' end, `x22`
    the groups' buffer and `x18` their count, as their header says; `x19` holds `1`. -/
def LInvC (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret regs R M ∧ R .x19 = 1#64 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ GroupsHdr env m top (R .x22) (R .x18) M

/-- `top + c` for `c = 2^64 - k`, as a number. -/
theorem toNat_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k :=
  Runtime.CloneT.toNat_add_neg hc hk

/-- Two words whose numbers differ. -/
theorem ne_of_toNat {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-- Eight bytes fewer. -/
theorem pred8 {k : Nat} (h : 8 * (k + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (k + 1)) + 18446744073709551608#64 = BitVec.ofNat 64 (8 * k) := by
  have := h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  omega

/-- A pair's two stores, at `X + 16 n` and `X + 16 n + 8`, in a buffer of `c > n` pairs from the input and heap
    window's start, aligned. -/
theorem pair_win {env : Env} {X n : Word} {c : Nat} (hX1 : 0x10000000 ≤ X.toNat)
    (hX2 : X.toNat + 16 * c ≤ env.heapEnd.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000) (hX8 : X.toNat % 8 = 0)
    (hn : n.toNat < c) :
    (X + n <<< 4).toNat = X.toNat + 16 * n.toNat ∧ inWindow (X + n <<< 4) 8 = true ∧
      (X + n <<< 4).toNat % 8 = 0 ∧ (X + n <<< 4 + 8#64).toNat = X.toNat + 16 * n.toNat + 8 ∧
      inWindow (X + n <<< 4 + 8#64) 2 = true ∧ (X + n <<< 4 + 8#64).toNat % 2 = 0 := by
  have hsh : (n <<< 4).toNat = 16 * n.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e : (X + n <<< 4).toNat = X.toNat + 16 * n.toNat := by rw [BitVec.toNat_add, hsh]; omega
  have e8 : (X + n <<< 4 + 8#64).toNat = X.toNat + 16 * n.toNat + 8 := by rw [toNat_add_ofNat (by omega), e]
  refine ⟨e, ?_, by omega, e8, ?_, by omega⟩ <;> rw [inWindow_iff] <;> omega

/-- What a grow of the header at `top - 112` writes: its two words. -/
theorem growOut_hdr {R' : Reg → Word} {M : MachineState} {top a : Word}
    (hx : R' .x10 = top + 18446744073709551504#64) (h : GrowOut R' M a) :
    a = top + 18446744073709551504#64 ∨ a = top + 18446744073709551512#64 := by
  unfold GrowOut at h
  rw [hx, (Runtime.SavedT.hdr_at top _ M).1, (Runtime.SavedT.hdr_at top _ M).2.1] at h
  exact h

/-- The pairs a sort returned in the header at `top - 112`: its length and buffer a slice for the next sort. -/
theorem pairs_buf {env : Env} {M : MachineState} {top : Word} (h : VecT env M (top + 18446744073709551504#64) 16) :
    BufT env M (M.getMem (top + 18446744073709551520#64)) (M.getMem (top + 18446744073709551512#64)) 16 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  obtain ⟨c1, c2, c3, c4, c5⟩ := Runtime.SavedT.hdr_at top 18446744073709551504#64 M
  rw [c1, c2] at hb
  rw [c3, c5] at hl
  exact Runtime.DropSliceT.BufT.of_le hb hl

/-- What a sort writes: its result's header at `top - 112`. -/
theorem sret_hdr {R' : Reg → Word} {M : MachineState} {top a : Word} (h112 : 112 ≤ top.toNat)
    (hx : R' .x10 = top + 18446744073709551504#64) (h : SretVecOut R' M a) :
    top.toNat - 112 ≤ a.toNat ∧ a.toNat < top.toNat - 88 := by
  unfold SretVecOut InRange at h
  rw [hx, toNat_neg rfl h112] at h
  exact ⟨h.1, by have := h.2; simp only [Layouts.Vec.byteSize] at this; omega⟩

/-- No groups yet: the header `(0, 8, 0)`. -/
theorem groups_empty {env : Env} {m M : MachineState} {top : Word}
    (h0 : M.getMem (top + 18446744073709551504#64) = 0#64) (h8 : M.getMem (top + 18446744073709551512#64) = 8#64)
    (h16 : M.getMem (top + 18446744073709551520#64) = 0#64) : GroupsHdr env m top 8#64 0#64 M :=
  ⟨0#64, h0, h8, h16, Nat.le_refl _, by simp, .inl rfl, .inl rfl, MembersReprT.MembersT.zero,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The groups' empty header `(0, 8, 0)` stored at `top - 112`, read back. -/
theorem hdr_reads {X : MachineState} {top : Word} (h : 112 ≤ top.toNat) :
    MachineState.getMem (((X.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
        8#64).setMem (top + 18446744073709551520#64) 0#64) (top + 18446744073709551504#64) = 0#64 ∧
      MachineState.getMem (((X.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
        8#64).setMem (top + 18446744073709551520#64) 0#64) (top + 18446744073709551512#64) = 8#64 ∧
      MachineState.getMem (((X.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
        8#64).setMem (top + 18446744073709551520#64) 0#64) (top + 18446744073709551520#64) = 0#64 := by
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  refine ⟨?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]

/-- The three header stores at `top - 112` keep every word from `top - 88` on. -/
theorem hdr3_keep {X : MachineState} {top a v0 v1 v2 : Word} (h : 112 ≤ top.toNat) (ha : top.toNat - 88 ≤ a.toNat) :
    MachineState.getMem (((X.setMem (top + 18446744073709551504#64) v0).setMem (top + 18446744073709551512#64)
      v1).setMem (top + 18446744073709551520#64) v2) a = X.getMem a := by
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]

/-- **A halfword store** at a doubleword-aligned address: the doubleword's store. -/
theorem setHalfword_aligned {M : MachineState} {a : Word} {h : BitVec 16} (ha : a.toNat % 8 = 0) :
    M.setHalfword a h = M.setMem a (replaceHalfword (M.getMem a) 0 h) := by
  have e : alignToDword a = a := BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega)
  have o : byteOffset a = 0 := by rw [byteOffset_eq_toNat_mod]; exact ha
  simp only [MachineState.setHalfword, e, o]

set_option rv_sym.heap true in
/-- **The first scan**, from its head (instruction 34) to the first nonzero word's store (instruction 62) or, with
    none, to the sorts (instruction 132). -/
theorem loopA {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need) (hnH : 112 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs)
    (h132 : ∀ R M, Inv132 env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩)
    (h74 : ∀ k R M, LInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvA env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  refine Total.loop (I := rvIsa) (LInvA env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hx12, hx11, hge11⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  rcases k with _ | k
  · obtain ⟨hC, h18, -, h12, -⟩ := hI
    have hI0 : Common env m top ret regs R M ∧ R .x18 = 8#64 ∧ R .x12 = 0#64 := ⟨hC, h18, h12⟩
    rv_introT hI0
    rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal', hhe]
    exact h132 _ _ ⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, .inl rfl⟩
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  rv_introT hI
  rv_symT hp stop [34, 62, 132, 74] with [hL] using [hal', hhe]
  · exact absurd hc (by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat]; omega)
  · -- a zero word: back to the head
    refine ih k _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, hsl, hF, hSt, hcode⟩, rfl, rfl, ?_, ?_, ?_⟩
    all_goals simp only [Tactic.rf]
    · exact pred8 (by omega)
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  · -- the first nonzero word: the pairs' first store
    have e64 : (64#64 : Word).toNat = 64 := rfl
    have e8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine h74 k _ _ ?_
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have e4 : (4#64 : Word).toNat = 4 := rfl
    have e1 : (1#64 : Word).toNat = 1 := rfl
    unfold LInvB Common PairsHdr
    rv_closeT
    · have hn1 := hret1_14.2.1
      refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
      repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      exact keep1_1 a (BitVec.le_def.2 (by omega))
    · exact ⟨_, rfl, rfl, rfl, by omega, by omega, by omega, by omega, by omega, hret1_17⟩

-- The pair's two paths (with room, after `do_reserve_and_handle`) and their stores exceed the default budget.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The second scan**, from its head (instruction 74) to the sorts (instruction 132). -/
theorem loopB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hn : 112 ≤ need) (hnR : 112 + needR ≤ need)
    (hdr : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hB : Blk env m regs)
    (h132 : ∀ R M, Inv132 env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hcom, h18, h19', h21, hx11, hge11, C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩ := hI
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hI := And.intro hcom (And.intro h18 (And.intro h19' (And.intro h21 (And.intro hC0 (And.intro hC8 hC16)))))
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hsh : (R .x12 <<< 4).toNat = 16 * (R .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  have e16 : (16#64 : Word).toNat = 16 := rfl
  have e1 : (1#64 : Word).toNat = 1 := rfl
  have hP1' : 0x10000000 ≤ (R .x10).toNat := by omega
  have h19 : (regs .x11 + regs .x12 <<< 3).toNat = (regs .x11).toNat + 8 * (regs .x12).toNat := by
    rcases hB with h0 | ⟨-, h2, -⟩ <;> rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;> omega
  rcases k with _ | k
  · -- no words left: the sorts
    rv_introT hI
    rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
    all_goals try (first
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc
      | exact absurd (BitVec.eq_of_toNat_eq (by omega)) hc_1)
    refine h132 _ _ ?_
    unfold Inv132 Common
    rv_closeT
  have hk0 : (regs .x12).toNat ≠ 0 := by omega
  obtain ⟨hb1, hb2, hb3⟩ := hB.resolve_left hk0
  rv_introT hI
  rv_symT hp stop [74, 102, 132] through [92] with [hL] using [hdr]
  all_goals simp only [hcap, hptr, e16, e1, Env.Live, Env.Fresh] at *
  · exact absurd (congrArg BitVec.toNat hc) (by rw [h19]; omega)
  · -- a zero word: back to the head
    refine ih k _ _ (by omega) ?_
    unfold LInvB Common PairsHdr
    rv_closeT
    exact ⟨C, hC0, hC8, hC16, hnC, hC, hC63, hP1, hP2, hP8⟩
  · rw [hC0, hC8]; exact .inr (by omega)
  · rw [hC0]; omega
  · rw [hC0, hC8]; exact .inr ⟨by omega, by omega, hP8⟩
  · rw [hC0]; omega
  -- the pair's two stores' windows, after `do_reserve_and_handle` and with room
  all_goals try (
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  all_goals try (
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    first | exact hw.2.1 | exact hw.2.2.1 | exact hw.2.2.2.2.1 | exact hw.2.2.2.2.2)
  · -- the pair stored after `do_reserve_and_handle`
    have hn1 := hret1_14.2.1
    have hlt : (R .x12).toNat < (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by omega
    have hw := pair_win (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) (by omega) (by omega) hW1 (by omega) hlt
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s1.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x12) (top + 18446744073709551504#64) (R .x12) 1#64 8#64 16#64
        (R .x15) (R .x16) (R .x17) 8#64 (regs .x11 + regs .x12 <<< 3) (R .x20 + 1#64) (R .x11 + 8#64) (R .x20)
        (MachineState.getMem M (R .x11)) (R .x24) (R .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30)
        (R .x31)) .x1 (L.base + 240#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hX0 := hw.1
    have hX8 := hw.2.2.2.1
    rw [setHalfword_aligned (by omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ?_
    unfold LInvB Common PairsHdr
    rv_closeT
    · refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
      repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
      exact keep1_1 a (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega
    · refine ⟨_, rfl, rfl, rfl, ?_, by omega, by omega, by omega, by omega, by omega⟩
      rw [toNat_add_ofNat (by omega)]; omega
  · -- the pair stored with room
    have hlt : (R .x12).toNat < C.toNat :=
      Nat.lt_of_le_of_ne hnC fun h => hc (by rw [hC0]; exact BitVec.eq_of_toNat_eq h)
    have hw := pair_win (c := C.toNat) hP1' (by omega) hW1 hP8 hlt
    rw [setHalfword_aligned (by rw [hw.2.2.2.1]; omega)]
    rv_symT hp stop [74] through [70] with [hL]
    refine ih k _ _ (by omega) ?_
    unfold LInvB Common PairsHdr
    rv_closeT
    refine ⟨C, hC0, hC8, rfl, ?_, hC, hC63, hP1, hP2, hP8⟩
    rw [toNat_add_ofNat (by omega)]; omega

set_option hygiene false in
/-- The slots after four sorts. -/
local macro "slots4" : tactic => `(tactic| (
  refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl
  have hle : top + 18446744073709551504#64 ≤ a := BitVec.le_def.2 (by omega)
  have hns : ∀ (R' : Reg → Word) (X : MachineState), R' .x10 = top + 18446744073709551504#64 →
      ¬SretVecOut R' X a := fun R' X hx hs => absurd (sret_hdr (by omega) hx hs) (by omega)
  rw [keep4_1 a hle (hns _ _ rfl), keep3_1 a hle (hns _ _ rfl), keep2_1 a hle (hns _ _ rfl),
    keep1_1 a hle (hns _ _ rfl)]))

-- Four calls, their frames and the slots kept across them exceed the default budget.
set_option maxHeartbeats 1000000 in
set_option rv_sym.heap true in
/-- **The first four sorts**, from instruction 132 to instruction 179. -/
theorem sorts1 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : CountingSortPairsT.SpecT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h179 : ∀ R M, InvS env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv132 env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, hB⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rv_introT hI
  rv_symT hp stop [179] with [hL] using [hcs]
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  refine h179 _ _ ⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩
  unfold Common
  rv_closeT
  slots4

-- Four calls, their frames and the slots kept across them exceed the default budget.
set_option maxHeartbeats 1600000 in
set_option rv_sym.heap true in
/-- **The last four sorts**, from instruction 179 to instruction 227. -/
theorem sorts2 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hn : 112 ≤ need) (hnS : 112 + needS ≤ need)
    (hcs : CountingSortPairsT.SpecT env p L.countingSortTU64U16EGroupByWordClosure2.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h227 : ∀ R M, InvS env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvS env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 179, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, -, -, hV⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hB0 := pairs_buf hV
  rv_introT hI
  rv_symT hp stop [227] with [hL] using [hcs]
  · show BufT env m1 (MachineState.getMem m1 (top + 18446744073709551520#64))
      (MachineState.getMem m1 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  · show BufT env m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
      (MachineState.getMem m2 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  · show BufT env m3 (MachineState.getMem m3 (top + 18446744073709551520#64))
      (MachineState.getMem m3 (top + 18446744073709551512#64)) 16
    exact pairs_buf ⟨hret3_16, ⟨hret3_17, hret3_18, hret3_19, hret3_20⟩, hret3_21⟩
  refine h227 _ _ ⟨?_, rfl, rfl, ⟨hret4_16, ⟨hret4_17, hret4_18, hret4_19, hret4_20⟩, hret4_21⟩⟩
  unfold Common
  rv_closeT
  slots4

set_option rv_sym.heap true in
/-- **After the sorts**, from instruction 227: the groups' empty header, then the grouping loop's head (instruction
    266) or, with no pairs, the return (instruction 336). -/
theorem afterSorts {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h266 : ∀ k R M, LInvC env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRet env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvS env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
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
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  · -- no pairs: the return
    refine h336 _ _ ⟨?_, 8#64, 0#64, groups_empty r0 r8 r16⟩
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
    refine h266 ((MachineState.getMem M (top + 18446744073709551520#64)).toNat - 1) _ _
      ⟨?_, rfl, ?_, b1, ?_, b3, groups_empty r0 r8 r16⟩
    · unfold Common
      rv_closeT
    · show (MachineState.getMem M (top + 18446744073709551512#64)).toNat + 16 * (_ - 1 + 1) =
        (MachineState.getMem M (top + 18446744073709551512#64) +
          MachineState.getMem M (top + 18446744073709551520#64) <<< 4).toNat
      rw [BitVec.toNat_add, hsh]; omega
    · show (_ + _ : Word).toNat ≤ _
      rw [BitVec.toNat_add, hsh, Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
        Env.next_setMem_stack (by omega)]
      omega

end Rv64mc.Proof.Bytecode.GroupByWordT
