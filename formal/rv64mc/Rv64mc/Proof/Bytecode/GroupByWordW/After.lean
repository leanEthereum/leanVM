/-
  Rv64mc.Proof.Bytecode.GroupByWordW.After

  `group_by_word`'s parts after the sorts, with the pairs and the groups carried: the groups' empty header and the
  grouping loop's entry (`afterSortsF`, `GroupByWordB.afterSorts` without its budget, the sorted pairs `ps` held at
  the loop's entry `M0`), and the return (`retPartF`, `GroupByWordFreshB.retPartF`'s with the groups' values): the
  result's three stores, in the caller's frame above the stack pointer, keep the heap (`membersF_keep`) and every
  group's positions' buffer fresh and apart from the groups' (`inner_keep`).

  ## Main results

  * `membersF_keep`, `inner_keep`, `afterSortsF`, `retPartF`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Scan
import Rv64mc.Proof.Bytecode.GroupByWordW.Sorts

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (capG ptrG lenG grp_older)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- **The groups kept** by a memory that keeps every word below `H`, which the groups' buffer and their positions'
    buffers lie below (`Grp`, its buffers below `NEXT`). -/
theorem membersF_keep {env : Env} {m M F : MachineState} {B C n : Word} {H : Nat}
    {gs : List (Word × List (BitVec 16))} (hG : Grp env m M B C n) (hn : n.toNat = gs.length)
    (hM : MembersF M B gs) (hH : (env.next M).toNat ≤ H)
    (hk : ∀ a : Word, a.toNat < H → F.getMem a = M.getMem a) : MembersF F B gs := by
  obtain ⟨g1, -, g3, -, g5, -⟩ := hG
  intro j hj
  obtain ⟨hB1, hB2, -⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat = B.toNat + 32 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ o, o < 32 → F.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun o ho => hk _ (by rw [ea o ho]; omega)
  have e0 : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
  have h16 : ptrG F B j = ptrG M B j := hw 16 (by omega)
  have h24 : lenG F B j = lenG M B j := by unfold lenG; rw [hw 24 (by omega)]
  obtain ⟨m1, m2, m3⟩ := hM j hj
  refine ⟨by rw [hk _ (by rw [e0]; omega)]; exact m1, by rw [h24]; exact m2, fun t ht => ?_⟩
  rw [h16, ← m3 t ht]
  obtain ⟨k1, -, k3, -⟩ := g5 j (by omega)
  unfold lenG at m2
  have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
  obtain ⟨-, p2, -⟩ := k1.resolve_left hc0
  unfold Env.Live at p2
  have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
    toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
  have hal := toNat_alignToDword (ptrG M B j + BitVec.ofNat 64 (2 * t))
  unfold ptrG at et hal
  simp only [MachineState.getHalfword]
  rw [hk _ (by unfold ptrG; omega)]

/-- **Every group's positions' buffer kept fresh** since the entry `m` and apart from the groups' buffer, by a memory
    that keeps every word below `H` and `NEXT`. -/
theorem inner_keep {env : Env} {m M F : MachineState} {B C n : Word} {H : Nat} (hG : Grp env m M B C n)
    (hH : (env.next M).toNat ≤ H) (hk : ∀ a : Word, a.toNat < H → F.getMem a = M.getMem a)
    (hnF : env.next F = env.next M) :
    ∀ e, e < n.toNat → InnerT env m F B C (B + BitVec.ofNat 64 (32 * e)) := by
  obtain ⟨g1, -, g3, -, -, g6⟩ := hG
  intro e he
  obtain ⟨hB1, hB2, -⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o).toNat = B.toNat + 32 * e + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have h8 := hk (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 8) (by rw [ea 8 (by omega)]; omega)
  have h16 := hk (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 16) (by rw [ea 16 (by omega)]; omega)
  change F.getMem (B + BitVec.ofNat 64 (32 * e) + 8#64) = _ at h8
  change F.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) = _ at h16
  have hI := g6 e he
  unfold InnerT at hI ⊢
  rw [h8, h16, hnF]
  exact hI

set_option rv_sym.heap true in
/-- **After the sorts**, from instruction 227: the groups' empty header, then the grouping loop's head (instruction
    266, its entry `M0` the memory there, the sorted pairs `ps` held there) or, with no pairs, the return (instruction
    336). -/
theorem afterSortsF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {ps : List (Word × BitVec 16)}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h266 : ∀ M0 P0 k R M, LInvCF env m top ret regs M0 P0 ps k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetF env m top ret regs (grp ps ps.length) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSF env m top ret regs ps R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 227, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨hI, hl0, hA0, hfr0⟩ := hI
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
  have hnX : env.next (((M.setMem (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551512#64)
      8#64).setMem (top + 18446744073709551520#64) 0#64) = env.next M := by
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  · -- no pairs: the return
    have h0 : ps.length = 0 := by
      rw [← hl0]; exact congrArg BitVec.toNat hc
    refine h336 _ _ ⟨?_, m, 8#64, 0#64, groups_empty r0 r8 r16, le_rfl, ?_, ?_⟩
    · unfold Common
      rv_closeT
    · rw [h0, grp_zero]; rfl
    · rw [h0, grp_zero]; exact (grpF_nil _ _).1
  · -- the grouping loop
    have hl0' : (MachineState.getMem M (top + 18446744073709551520#64)).toNat ≠ 0 :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨b1, b2, b3⟩ := hb8.resolve_left hl0'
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
          16 * ps.length ≤ (top + c).toNat :=
      fun c q hc hq => by rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega
    have hk0 : ps.length - ((MachineState.getMem M (top + 18446744073709551520#64)).toNat - 1 + 1) = 0 := by
      omega
    refine h266 _ (MachineState.getMem M (top + 18446744073709551512#64))
      ((MachineState.getMem M (top + 18446744073709551520#64)).toNat - 1) _ _
      ⟨⟨?_, rfl, ?_, b1, ?_, b3, groups_empty r0 r8 r16⟩, ⟨Env.Frame.refl (by rw [hnX]; exact hnM), ?_, ?_,
        by omega, by rw [hnX]; exact hnm, hfr0.resolve_left (by omega), ?_⟩, ?_, ?_⟩
    · unfold Common
      rv_closeT
    · show (MachineState.getMem M (top + 18446744073709551512#64)).toNat + 16 * (_ - 1 + 1) =
        (MachineState.getMem M (top + 18446744073709551512#64) +
          MachineState.getMem M (top + 18446744073709551520#64) <<< 4).toNat
      rw [h21]; omega
    · show (_ + _ : Word).toNat ≤ _
      rw [h21, hnX]; omega
    · show (_ + _ : Word).toNat = _
      rw [h21, hl0]
    · rw [hnX]; omega
    · exact arr_setMem (arr_setMem (arr_setMem hA0 b3 (by omega) (.inr (hs _ 112 rfl (by omega)))) b3
        (by omega) (.inr (hs _ 104 rfl (by omega)))) b3 (by omega) (.inr (hs _ 96 rfl (by omega)))
    · rw [hk0, grp_zero]; rfl
    · rw [hk0, grp_zero]; exact grpF_nil _ _

attribute [local irreducible] PostT PostF Grp InnerT MembersF in
set_option rv_sym.heap true in
/-- **The return**, from instruction 336: the groups' header copied to the result's slot, concluding `PostF`. -/
theorem retPartF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {block : List Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env block) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    (hx2 : top.toNat ≤ (regs .x10).toNat) :
    ∀ R M, InvRetF env m top ret regs (Model.groupByWordRust block) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, hsl, hF, hSt, hcode⟩, M0, B, n, ⟨C, hC0, hC8, hC16, hG⟩, hm0, hn0, hMF⟩ := id hI
  obtain ⟨hcom, -⟩ := hI
  have hG' := grp_older hG hm0
  have hG2 := hG'
  unfold Grp at hG2
  obtain ⟨hnC, hC63, hBC, hfr, hmem, -⟩ := hG2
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
  · unfold PostF
    have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    have hnF : env.next (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) = env.next M := by
      rw [Tactic.next_setMem (hne _ (by omega) (by omega)), Tactic.next_setMem (hne _ (by omega) (by omega)),
        Tactic.next_setMem (hne _ (by omega) (by omega))]
    have hkF : ∀ a : Word, a.toNat < env.heapEnd.toNat →
        MachineState.getMem (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
          (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
          (MachineState.getMem M (top + 18446744073709551520#64))) a = M.getMem a := fun a ha => by
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
    have hrd : vecPtr (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551512#64) ∧
        vecLen (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551520#64) ∧
        vecCap (((M.setMem (regs .x10) (MachineState.getMem M (top + 18446744073709551504#64))).setMem
        (regs .x10 + 8#64) (MachineState.getMem M (top + 18446744073709551512#64))).setMem (regs .x10 + 16#64)
        (MachineState.getMem M (top + 18446744073709551520#64))) (regs .x10) =
        MachineState.getMem M (top + 18446744073709551504#64) := by
      refine ⟨?_, MachineState.getMem_setMem_eq, ?_⟩
      · show MachineState.getMem _ (regs .x10 + 8#64) = _
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      · show MachineState.getMem _ (regs .x10 + 0#64) = _
        rw [BitVec.add_zero, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    rw [hrd.1, hrd.2.1, hrd.2.2]
    exact ⟨hP _, hn0, membersF_keep hG' hn0 hMF hF.2.1 hkF, inner_keep hG' hF.2.1 hkF hnF⟩

end Rv64mc.Proof.Bytecode.GroupByWordW
