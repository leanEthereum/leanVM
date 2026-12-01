/-
  Rv64mc.Proof.Bytecode.GroupByWordLoopB

  `group_by_word`'s grouping loop with no abort (`loopC`, from instruction 266), over the parts of `GroupByWordB`
  (`GroupByWordTotalB` assembles the function's contract). The loop's body
  reads the current pair (its position below `N`: `GroupByWordB.pair_half`) and runs to a position's store into the
  last group (`same302`, the last group's buffer grown by `grow_one` when full) or a new group's buffer
  (`new324`, after `alloc(2)`), each with `GrpD` and the potential carried (`grpD_below`, `grpD_last`).

  ## Main results

  * `shl1`, `grpD_store`, `add_one_even`, `grpD_inner`, `loopC`
-/

import Rv64mc.Proof.Bytecode.GroupByWordB

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB growOneBudget)
open Rv64mc.Proof.Bytecode.GroupByWordGrowB (GrowOnePostD DoReservePostD)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB gaBudget)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots saved saved_ok slots_keep store_ok out_store hdr3)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- A shift by one, as a doubling. -/
theorem shl1 {x : Word} : x <<< 1 = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

/-- **A position's store into the last group with room** (at its count `l < cap`): `GrpD`, the groups' words, the
    last group's count and capacity and `NEXT` kept, the new position read back. -/
theorem grpD_store {env : Env} {M0 M : MachineState} {B C n : Word} {N cons : Nat} {h : BitVec 16}
    (hG : Grp env M0 M B C n) (hD : GrpD M B n.toNat N cons) (h0 : 0 < n.toNat)
    (hlt : lenG M B (n.toNat - 1) < capG M B (n.toNat - 1)) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) :
    let a := ptrG M B (n.toNat - 1) + BitVec.ofNat 64 (2 * lenG M B (n.toNat - 1))
    let X := M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)
    GrpD X B n.toNat N cons ∧ lastL X B n.toNat = lastL M B n.toNat ∧ lastC X B n.toNat = lastC M B n.toNat ∧
      env.next X = env.next M ∧ X.getHalfword a = h ∧ ptrG X B (n.toNat - 1) = ptrG M B (n.toNat - 1) ∧
      lenG X B (n.toNat - 1) = lenG M B (n.toNat - 1) ∧ (env.next M0).toNat ≤ (alignToDword a).toNat ∧
      (alignToDword a).toNat < (env.next M).toNat := by
  intro a X
  have hlay := env.layout
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  obtain ⟨k1, -, k3, k4⟩ := g5 _ (Nat.sub_lt h0 Nat.one_pos)
  unfold lenG capG at hlt
  obtain ⟨p1, p2, p8⟩ := k1.resolve_left (by omega)
  unfold Env.Live at p2
  obtain ⟨i1, -, i3⟩ := (g6 _ (Nat.sub_lt h0 Nat.one_pos)).resolve_left (by omega)
  have ea : (a).toNat = (ptrG M B (n.toNat - 1)).toNat + 2 * lenG M B (n.toNat - 1) :=
    toNat_add_ofNat (by unfold ptrG lenG; have := (env.next M).isLt; omega)
  have hal := toNat_alignToDword a
  have hoff := byteOffset_eq_toNat_mod a
  unfold ptrG lenG at ea
  have eB : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  -- the store lies in the last group's buffer, apart from the groups' buffer
  have hwB : ∀ j, j < n.toNat → ∀ o, o < 32 → X.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho =>
    MachineState.getMem_setMem_ne (ne_of_toNat (by rw [eB j hj o ho]; omega))
  have hw : ∀ j, j < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j :=
    fun j hj => by
      unfold ptrG capG lenG
      exact ⟨hwB j hj 16 (by omega), by rw [hwB j hj 8 (by omega)], by rw [hwB j hj 24 (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) =
      M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨q1, -, q3, q4⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨-, q2, -⟩ := q1.resolve_left hc0
    unfold Env.Live at q2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    unfold ptrG at et ⊢
    refine half_keep2 (by omega) (by omega) (ne_of_toNat ?_)
    by_cases hjl : j = n.toNat - 1
    · subst hjl; omega
    · have ho := d2 j (by omega)
      unfold capG ptrG at ho
      rcases ho with ho | ho
      · omega
      · omega
  have hcap := (hw _ (Nat.sub_lt h0 Nat.one_pos)).2.1
  have hlen := (hw _ (Nat.sub_lt h0 Nat.one_pos)).2.2
  refine ⟨grpD_of ⟨d1, d2, d3, d4, d5⟩ (Nat.le_refl _) hw hp, ?_, ?_,
    Tactic.next_setMem (ne_of_toNat (by omega)), half_store2, (hw _ (Nat.sub_lt h0 Nat.one_pos)).1, hlen,
    by omega, by omega⟩
  · simp only [lastL, show n.toNat ≠ 0 by omega, ↓reduceIte, hlen]
  · simp only [lastC, show n.toNat ≠ 0 by omega, ↓reduceIte, hcap]

/-- An even halfword address plus one byte. -/
theorem add_one_even {a : Word} {t : Nat} (h : a.toNat + 2 * t + 2 < 2 ^ 64) :
    a + BitVec.ofNat 64 (2 * t) + 1#64 = a + BitVec.ofNat 64 (2 * t + 1) :=
  BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
      toNat_add_ofNat (by omega)]; omega)

/-- **The last group's positions moved by its `grow_one`**: the memory below `NEXT` kept but the last group's
    capacity and pointer, its positions' bytes copied to the fresh buffer, its count kept, its new capacity at most
    `2 len + 8`: `GrpD` with the same pairs consumed. -/
theorem grpD_inner {env : Env} {M0 M X : MachineState} {B C n : Word} {N cons : Nat} (hG : Grp env M0 M B C n)
    (hD : GrpD M B n.toNat N cons) (h0 : 0 < n.toNat)
    (hkeep : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat →
      a ≠ B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 8#64 → a ≠ B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 16#64 →
      X.getMem a = M.getMem a)
    (hP' : (env.next M).toNat ≤ (ptrG X B (n.toNat - 1)).toNat)
    (hP'2 : (ptrG X B (n.toNat - 1)).toNat + 2 * capG M B (n.toNat - 1) + 2 < 2 ^ 64)
    (hb : ∀ k, k < capG M B (n.toNat - 1) * 2 →
      X.getByte (ptrG X B (n.toNat - 1) + BitVec.ofNat 64 k) = M.getByte (ptrG M B (n.toNat - 1) + BitVec.ofNat 64 k))
    (hlenX : lenG X B (n.toNat - 1) = lenG M B (n.toNat - 1))
    (hcapX : capG X B (n.toNat - 1) ≤ 2 * lenG M B (n.toNat - 1) + 8) (hP'e : (ptrG X B (n.toNat - 1)).toNat % 2 = 0) :
    GrpD X B n.toNat N cons := by
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have eB : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have l8 := eB (n.toNat - 1) (by omega) 8 (by omega)
  have l16 := eB (n.toNat - 1) (by omega) 16 (by omega)
  obtain ⟨d1, d2, d3, d4, d5⟩ := hD
  have hw : ∀ j, j + 1 < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j :=
    fun j hj => by
      have f8 := eB j (by omega) 8 (by omega)
      have f16 := eB j (by omega) 16 (by omega)
      have f24 := eB j (by omega) 24 (by omega)
      unfold ptrG capG lenG
      exact ⟨hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega)),
        by rw [hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))],
        by rw [hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))]⟩
  have hpos : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → ∀ a : Word, a.toNat = (ptrG M B j).toNat + 2 * t →
      (alignToDword a).toNat ≥ 0x10000000 ∧ (alignToDword a).toNat < (env.next M).toNat ∧
      ((alignToDword a).toNat + 8 ≤ B.toNat ∨ B.toNat + C.toNat * 32 ≤ (alignToDword a).toNat) :=
      fun j hj t ht a ha => by
    obtain ⟨q1, -, q3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := q1.resolve_left hc0
    unfold Env.Live at p2
    obtain ⟨-, -, i3⟩ := (g6 j hj).resolve_left hc0
    have hal := toNat_alignToDword a
    unfold ptrG at ha
    omega
  obtain ⟨k1, -, k3, k4⟩ := g5 _ (Nat.sub_lt h0 Nat.one_pos)
  refine grpD_last ⟨d1, d2, d3, d4, d5⟩ h0 (Nat.le_refl _) hw (fun j hj t ht => ?_) ?_ (fun t ht => ?_)
    (fun j hj => ?_) ?_ ?_
  · obtain ⟨q1, -, q3, -⟩ := g5 j (by omega)
    have ht' := ht
    unfold lenG at ht'
    obtain ⟨-, q2, -⟩ := q1.resolve_left (by omega)
    unfold Env.Live at q2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    obtain ⟨a1, a2, a3⟩ := hpos j (by omega) t ht _ et
    simp only [MachineState.getHalfword]
    rw [hkeep _ a1 a2 (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
      (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))]
  · rw [hlenX]; exact (d1 _ (by omega)).1
  · rw [hlenX] at ht
    have hl := (d1 _ (Nat.sub_lt h0 Nat.one_pos)).2 t ht
    unfold lenG capG at *
    unfold ptrG at hP' hP'2 hP'e hb hl ⊢
    obtain ⟨-, q2, q8⟩ := k1.resolve_left (by omega)
    unfold Env.Live at q2
    rw [half_bytes (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      add_one_even (by omega), hb _ (by omega), hb _ (by omega), ← add_one_even (by omega),
      ← half_bytes (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hl
  · obtain ⟨q1, -, -, -⟩ := g5 j (by omega)
    rcases q1 with h | ⟨-, q2, -⟩
    · exact .inl h
    · unfold Env.Live at q2
      exact .inr (by unfold ptrG at hP'; unfold ptrG capG; omega)
  · rw [hlenX]; exact hcapX
  · rw [hlenX]; exact d5 _ (Nat.sub_lt h0 Nat.one_pos)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- The body's paths to the two continuations, each carrying the groups' positions and the heap's potential, exceed
-- the default budget.
set_option maxHeartbeats 8000000 in
attribute [local irreducible] GrpD in
set_option rv_sym.heap true in
/-- **The grouping loop**, from its head (instruction 266) with `k + 1` pairs left. -/
theorem loopC {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needU needK needF : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need) (hnF : 112 + needF ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hgu : HoldsT env p L.rawVecU16_GrowOne.idx needU (GrowOnePreB env 2 2)
      (fun regs m r' m' => GrowOnePostD env 2 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget 2 regs m) GrowOut)
    (hgk : HoldsT env p L.rawVecTKVecU16E_GrowOne.idx needK
      (GrowOnePreB env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize)
      (fun regs m r' m' => GrowOnePostD env Layouts.KVecU16.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.KVecU16.byteSize regs m) GrowOut)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF)
    {M0 : MachineState} {P0 : Word} {np : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + gbBudget regs m ≤ env.heapEnd.toNat) (hown : env.Owned m top (regs .x10) 24)
    (h336 : ∀ R M, InvRetB env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvCB env m top ret regs M0 P0 np k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvCB env m top ret regs M0 P0 np) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, hcur, hx20, hx21, hx20a, C, hC0, hC8, hC16, hG⟩, hLB, hD, hND⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩ := id hLB
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM0 := hF0.1
  have hnx0 : (env.next M0).toNat ≤ env.heapEnd.toNat := by omega
  have hge0 : 0x10000000 ≤ (env.next M0).toNat := by omega
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  rw [hC0] at hND
  -- the current pair's position
  have hpair : (MachineState.getHalfword M (R .x20 + 8#64)).toNat < (regs .x12).toNat :=
    pair_half hF0 hnx0 hown (by omega) hPm hpos (c := np - (k + 1)) (by omega) (by omega) hP0 (by omega)
  have hI := And.intro hcom (And.intro h19 (And.intro hC0 (And.intro hC8 hC16)))
  rcases Nat.eq_zero_or_pos (R .x18).toNat with hn0 | hn0
  · -- no group yet: a new one
    have hz : R .x18 = 0#64 := BitVec.eq_of_toNat_eq hn0
    have hI := And.intro hz hI
    rv_introT hI
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal, hgu, hgk, hpf]
    · -- `alloc`'s `Fits`
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold gbBudget at hfit
      have hcl := lastC_le hD
      exact lin_afit hND.1 hcl hND.2 hM0 hgn (by omega) hfit
    · -- `alloc` returns no null
      intro _ _ _ _ _ _
      have h0 := congrArg BitVec.toNat hc
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      omega
    have e2 : (2#64 : Word).toNat = 2 := rfl
    have hF1 : env.Frame top (SretVecOut regs m) m m1 := Tactic.frame_callF hF hret1_14 (by omega)
    have hsl1 : Slots m1 top ret regs :=
      slots_keep (by omega) (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by omega))) hsl
    rw [setHalfword_aligned hret1_17]
    have hn1 := hret1_14.2.1
    have hn1' := hret1_14.1
    have hnX : env.next (MachineState.setMem m1 (r1 .x10) (replaceHalfword (MachineState.getMem m1 (r1 .x10)) 0
        (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) = env.next m1 :=
      Tactic.next_setMem (ne_of_toNat (by omega))
    have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem (MachineState.setMem m1
        (r1 .x10) (replaceHalfword (MachineState.getMem m1 (r1 .x10)) 0 (BitVec.truncate 16
          (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) (top + c) =
        M.getMem (top + c) := fun c q hc hq => by
      have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep1_1 _ (BitVec.le_def.2 (by omega))]
    refine new324 hp hL hn hnK hgk hstk hnx hW h16 hfit ih h336 _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Common
      rv_closeT
      rw [hz] at hG hC16
      refine ⟨C, hC0, hC0, hC8, hC16, grp_keep hG (fun j hj => absurd hj (by simp)) (by rw [hnX]; omega), ?_⟩
      rcases Nat.eq_zero_or_pos C.toNat with h0 | h0
      · exact .inl h0
      · obtain ⟨-, hB2, -⟩ := hG.2.2.1.resolve_left (by omega)
        unfold Env.Live at hB2
        exact .inr (by omega)
    · exact ⟨Tactic.frame_fresh (Tactic.frame_callF hF0 hret1_14 (by omega)) rfl (by omega) (by omega), hq21, hP0,
        hknp, hnpN, hpos, hm0, hM0, Nat.zero_le _, hPm⟩
    · exact grpD_zero
    · simp only [Tactic.rf, lastL, lastC, show (0#64 : Word).toNat = 0 from rfl, ↓reduceIte]
      have h19 := hret1_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e2] at h19
      obtain ⟨h1, h2⟩ := hND
      rw [hz] at h1 h2
      simp only [lastL, lastC, show (0#64 : Word).toNat = 0 from rfl, ↓reduceIte] at h1 h2
      rw [hnX, rd _ 112 rfl (by omega), hC0]
      constructor <;> omega
    · simp only [Tactic.rf]
      rw [half_store hret1_17, trunc_zext]
      exact hpair
    · simp only [Tactic.rf]
      intro j hj
      exact absurd hj (by simp)
  · -- the last group's word and positions, at `E`
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hsh : (R .x18 <<< 5).toNat = 32 * (R .x18).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have he : (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1))).toNat =
        (R .x22).toNat + 32 * ((R .x18).toNat - 1) := toNat_add_ofNat (by omega)
    have wq : ∀ c : Word, ∀ o : Nat, o < 32 → c.toNat = 2 ^ 64 - 32 + o →
        R .x22 + R .x18 <<< 5 + c = R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + BitVec.ofNat 64 o :=
      fun c o ho hc => by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat (by omega), he, BitVec.toNat_add, BitVec.toNat_add, hsh, hc]
        omega
    have w0 := wq 18446744073709551584#64 0 (by omega) rfl
    have w8 := wq 18446744073709551592#64 8 (by omega) rfl
    have w16 := wq 18446744073709551600#64 16 (by omega) rfl
    have w24 := wq 18446744073709551608#64 24 (by omega) rfl
    rw [BitVec.add_zero] at w0
    have hEl := g5 _ (Nat.sub_lt hn0 Nat.one_pos)
    have hIn := g6 _ (Nat.sub_lt hn0 Nat.one_pos)
    have hlast : lastL M (R .x22) (R .x18).toNat = lenG M (R .x22) ((R .x18).toNat - 1) ∧
        lastC M (R .x22) (R .x18).toNat = capG M (R .x22) ((R .x18).toNat - 1) := by
      simp only [lastL, lastC, show (R .x18).toNat ≠ 0 by omega, ↓reduceIte, and_self]
    have hcl := lastC_le hD
    obtain ⟨hND1, hND2⟩ := hND
    have hNDs := hND1
    rw [hlast.1, hlast.2] at hNDs hcl
    unfold lenG capG at hNDs hcl
    generalize hE : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) = E at w0 w8 w16 w24 he hEl hIn hNDs hcl
    have hE24 : (E + 24#64).toNat = E.toNat + 24 := toNat_add_ofNat (by omega)
    have hE16 : (E + 16#64).toNat = E.toNat + 16 := toNat_add_ofNat (by omega)
    have hE8 : (E + 8#64).toNat = E.toNat + 8 := toNat_add_ofNat (by omega)
    have hcapE : rvCapAt (E + 8#64) = E + 8#64 := BitVec.add_zero _
    have hptrE : rvPtrAt (E + 8#64) = E + 16#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [show rvPtrAt (E + 8#64) = E + 8#64 + 8#64 from rfl, toNat_add_ofNat (by omega), hE8, hE16]
    obtain ⟨hb, hc63, hlc, hp2⟩ := hEl
    have hC0' : C.toNat ≠ 0 := by have := g1; omega
    obtain ⟨hf1, hf2⟩ := g4.resolve_left hC0'
    rv_introT hI
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal, hgu, hgk, hpf]
    all_goals simp only [w0, w8, w16, w24, hcapE, hptrE] at *
    · -- not reached
      intro _ _ _ _ _ _
      exact absurd (congrArg BitVec.toNat hc_1) (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
    · exact absurd (congrArg BitVec.toNat hc_1) (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
    · -- `alloc`'s `Fits`
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      unfold gbBudget at hfit
      exact lin_afit hND1 (lastC_le hD) hND2 hM0 hgn (by omega) hfit
    · -- `alloc` returns no null
      intro _ _ _ _ _ _
      have h0 := congrArg BitVec.toNat hc
      rw [show (0#64 : Word).toNat = 0 from rfl] at h0
      omega
    · -- a new group: its positions' buffer
      have e2 : (2#64 : Word).toNat = 2 := rfl
      have hn1 := hret3_14.2.1
      have hn1' := hret3_14.1
      have hF1 : env.Frame top (SretVecOut regs m) m m3 := Tactic.frame_callF hF hret3_14 (by omega)
      have hsl1 : Slots m3 top ret regs :=
        slots_keep (by omega) (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by omega))) hsl
      rw [setHalfword_aligned hret3_17]
      have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem (MachineState.setMem m3
          (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0 (BitVec.truncate 16
            (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) (top + c) =
          M.getMem (top + c) := fun c q hc hq => by
        have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep3_1 _ (BitVec.le_def.2 (by omega))]
      have hnx1 : env.next (MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64)))))) =
          env.next m3 := Tactic.next_setMem (ne_of_toNat (by omega))
      have hgk' := grp_keep hG (elemEq_of_keep (by omega) fun a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), keep3_2 _ (.inl (by omega))])
        (X := MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3 (r3 .x10)) 0
          (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))))))
        (by rw [hnx1]; omega)
      have hbe := grpD_below (X := MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3
          (r3 .x10)) 0 (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))))))
        hG hD fun a h1 h2 => by
          rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
          exact hret3_14.getMem_below_next hnM h2 fun h => h
      have h19 := hret3_19
      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, e2] at h19
      refine new324 hp hL hn hnK hgk hstk hnx hW h16 hfit ih h336 _ _ ⟨?_, ?_, hbe.1, ?_, ?_, ?_⟩
      · unfold Common
        rv_closeT
        all_goals first
          | (refine slots_keep (by omega) (fun a h1 h2 => ?_) hsl1
             rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))])
          | (refine ⟨C, hC0, ?_, ?_, ?_, hgk', .inr (by omega)⟩
             · first | (rw [rd _ 112 rfl (by omega)]; exact hC0) | exact hC0
             · first | (rw [rd _ 104 rfl (by omega)]; exact hC8) | exact hC8
             · first | (rw [rd _ 96 rfl (by omega)]; exact hC16) | exact hC16)
      · exact ⟨Tactic.frame_fresh (Tactic.frame_callF hF0 hret3_14 (by omega)) rfl (by omega) (by omega), hq21, hP0,
          hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩
      · try simp only [Tactic.rf]
        rw [hbe.2.1, hbe.2.2.1, hnx1, rd _ 112 rfl (by omega), hC0]
        exact ⟨lin_alloc hND1 h19, hND2⟩
      · try simp only [Tactic.rf]
        rw [half_store hret3_17, trunc_zext]
        exact hpair
      · try simp only [Tactic.rf]
        intro j hj
        rw [(hbe.2.2.2 j hj).1, (hbe.2.2.2 j hj).2.1]
        obtain ⟨k1, -, -, -⟩ := g5 j hj
        rcases k1 with h0 | ⟨-, k2, -⟩
        · exact .inl h0
        · unfold Env.Live at k2
          exact .inr (by unfold ptrG capG; omega)
    -- the position's store with room
    all_goals try (
      have hlt : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem M (E + 8#64)).toNat :=
        Nat.lt_of_le_of_ne hlc fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hp1, hpl, -⟩ := hIn.resolve_left (by omega)
      obtain ⟨-, -, hp8⟩ := hb.resolve_left (by omega)
      have hw := pos_win (p := MachineState.getMem M (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (by omega) (by omega) hW1 hp8 hlt
      first | exact hw.2.1 | exact hw.2.2)
    · -- the position stored with room
      have hlt : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem M (E + 8#64)).toNat :=
        Nat.lt_of_le_of_ne hlc fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hp1, hpl, hap⟩ := hIn.resolve_left (by omega)
      obtain ⟨-, -, hp8⟩ := hb.resolve_left (by omega)
      have hw := pos_win (p := MachineState.getMem M (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (by omega) (by omega) hW1 hp8 hlt
      have hst := grpD_store (h := BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M
        (R .x20 + 8#64)))) hG hD hn0 (by unfold lenG capG; rw [hE]; exact hlt) hnM
      have ha : ptrG M (R .x22) ((R .x18).toNat - 1) + BitVec.ofNat 64 (2 * lenG M (R .x22) ((R .x18).toNat - 1)) =
          MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1 := by
        unfold ptrG lenG; rw [hE, shl1]
      dsimp only at hst
      rw [ha] at hst
      obtain ⟨sD, sL, sC, sN, sH, sP, sLn, sA1, sA2⟩ := hst
      have hwa := toNat_alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa sD sL sC sN sH sP sLn sA1 sA2 ⊢
      generalize replaceHalfword _ _ _ = v at sD sL sC sN sH sP sLn ⊢
      have hwa1 : (env.next m).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next M).toNat := by omega
      have hwB : wa.toNat + 8 ≤ (R .x22).toNat ∨ (R .x22).toNat + C.toNat * 32 ≤ wa.toNat := by omega
      have hnw : env.next (M.setMem wa v) = env.next M := Tactic.next_setMem (ne_of_toNat (by omega))
      have one : (1#64 : Word).toNat = 1 := rfl
      have rdC : (M.setMem wa v).getMem (top + 18446744073709551504#64) = C := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC0]
      have hND' : NextD env M0 (M.setMem wa v) ((M.setMem wa v).getMem (top + 18446744073709551504#64)).toNat
          (R .x22) (R .x18).toNat (np - (k + 1)) := by
        rw [rdC]; unfold NextD; rw [sL, sC, sN]; exact ⟨hND1, hND2⟩
      have hLB' : LoopBase env m top regs M0 P0 np k R (M.setMem wa v) :=
        ⟨Tactic.frame_fresh hF0 rfl (by omega) hwa2, hq21, hP0, hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩
      refine same302 hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_,
        ?_⟩, hLB', sD, hND', ?_, ?_⟩
      · clear sD sL sC sN sH sP sLn hND' hLB' hD hND1 hND2 hNDs hcl hpos
        unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [hnw]; exact hx21
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC16]
      · exact grp_keep hG (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [hnw])
      · rw [sLn]; unfold lenG; rw [hE, toNat_add_ofNat (by omega)]
      · rw [sP, sLn, ha, sH, trunc_zext]; exact hpair
    -- the last group full: `grow_one` on its positions
    · rcases hIn with h | ⟨-, h2, -⟩
      · exact .inl h
      · exact .inr h2
    · rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X]
      show (MachineState.getMem M (E + 8#64)).toNat * 2 < 2 ^ 63
      exact hc63
    · exact hb
    · rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X]
      show (MachineState.getMem M (E + 8#64)).toNat * 2 < 2 ^ 63
      exact hc63
    · rcases hIn with h | ⟨-, hpl, -⟩ <;> omega
    · have hD0 := hD
      unfold GrpD at hD0
      have hlcons := (hD0.1 _ (Nat.sub_lt hn0 Nat.one_pos)).1
      unfold lenG at hlcons
      rw [hE] at hlcons
      have hfl := congrArg BitVec.toNat hc
      simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X]
      unfold gbBudget at hfit
      rw [← hfl]
      exact lin_ifit hNDs hfl.symm hND2 hM0 hgn (by omega) hlcons hfit
    all_goals
      have hn5 := hret5_14.2.1
      have hM5 := hret5_14.1
      obtain ⟨hp5a, hp5b⟩ := hret5_17
      have hlc' : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem m5 (E + 8#64)).toNat := by
        have := congrArg BitVec.toNat hc; omega
      obtain ⟨hq1, hq2, hq8⟩ := hret5_21.resolve_left (by omega)
      unfold Env.Live at hq2
      have hw := pos_win (p := MachineState.getMem m5 (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (c := (MachineState.getMem m5 (E + 8#64)).toNat) hq1 (by omega) hW1 hq8 hlc'
    · exact hw.2.1
    · exact hw.2.2
    · -- the position stored after `grow_one`
      have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s10.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
          (R .x5) (R .x6) (R .x7) (regs .x10) (R .x22 + R .x18 <<< 5) (E + 8#64) (R .x11) (R .x12) (R .x13)
          (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) 1#64 (R .x20) (R .x21) (R .x22)
          (MachineState.getMem M (E + 24#64))
          (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))) (R .x18 <<< 5) (regs .x26) (regs .x27)
          (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 584#64)) M a →
          a.toNat = E.toNat + 8 ∨ a.toNat = E.toNat + 16 := fun a ha => growOut_inner (by omega) rfl ha
      have hF5 : env.Frame top (SretVecOut regs m) m m5 :=
        hF.trans hret5_14 (by omega) fun a ha => Or.inr (Or.inl (by rcases hgo a ha with e | e <;> omega))
      have hF05 : env.Frame top (SretVecOut regs m) M0 m5 :=
        hF0.trans hret5_14 (by omega) fun a ha => Or.inr (Or.inl (by rcases hgo a ha with e | e <;> omega))
      have hsl5 : Slots m5 top ret regs := slots_keep (by omega) (fun a h1 h2 => keep5_1 a
        (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega) hsl
      have k24 : MachineState.getMem m5 (E + 24#64) = M.getMem (E + 24#64) :=
        keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega
      have hG5 : Grp env M0 m5 (R .x22) C (R .x18) := by
        refine grp_set (jx := (R .x18).toNat - 1) hG (fun j hj hjx => ?_) (fun _ => ?_) (fun _ => ?_) hM5
        · have ea : ∀ o, o < 32 → (R .x22 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
              (R .x22).toNat + 32 * j + o := fun o ho => by
            rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
          have f8 := ea 8 (by omega)
          have f16 := ea 16 (by omega)
          have f24 := ea 24 (by omega)
          exact ⟨keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega,
            keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega,
            keep5_2 _ (.inl (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega⟩
        · rw [hE]
          exact ⟨hret5_21, hret5_22, by rw [k24]; omega, by omega⟩
        · rw [hE]
          exact .inr ⟨by omega, by omega, .inr (by omega)⟩
      have hfl := congrArg BitVec.toNat hc
      have hGD5 := grpD_inner (X := m5) hG hD hn0
        (fun a h1 h2 h8 h16 => hret5_14.getMem_below_next hnM h2 fun ho => by
          rcases hgo a ho with e | e
          · exact h8 (BitVec.eq_of_toNat_eq (by rw [e, hE, hE8]))
          · exact h16 (BitVec.eq_of_toNat_eq (by rw [e, hE, hE16])))
        (by unfold ptrG; rw [hE]; omega) (by unfold ptrG capG; rw [hE]; omega)
        (by unfold ptrG capG; rw [hE]; exact hret5_18) (by unfold lenG; rw [hE, k24])
        (by unfold capG lenG; rw [hE]; have h23 := hret5_23; omega) (by unfold ptrG; rw [hE]; omega)
      have h25 := hret5_25
      simp only [growOneBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h25
      rw [show ∀ X : Word, rvCapAt X = X from fun X => BitVec.add_zero X] at h25
      rw [← hfl] at h25 hret5_24 hret5_16 hNDs
      have hND5 := lin_inner hNDs h25 hret5_24 hret5_16
      have hst := grpD_store (h := BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M
        (R .x20 + 8#64)))) hG5 hGD5 hn0 (by unfold lenG capG; rw [hE, k24]; omega) hn5
      have ha : ptrG m5 (R .x22) ((R .x18).toNat - 1) + BitVec.ofNat 64 (2 * lenG m5 (R .x22) ((R .x18).toNat - 1)) =
          MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1 := by
        unfold ptrG lenG; rw [hE, k24, shl1]
      have hll5 : lastL m5 (R .x22) (R .x18).toNat = (MachineState.getMem M (E + 24#64)).toNat ∧
          lastC m5 (R .x22) (R .x18).toNat = (MachineState.getMem m5 (E + 8#64)).toNat := by
        simp only [lastL, lastC, show (R .x18).toNat ≠ 0 by omega, ↓reduceIte, lenG, capG, hE, k24, and_self]
      dsimp only at hst
      rw [ha] at hst
      obtain ⟨sD, sL, sC, sN, sH, sP, sLn, sA1, sA2⟩ := hst
      have hwa := toNat_alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa sD sL sC sN sH sP sLn sA1 sA2 ⊢
      generalize replaceHalfword _ _ _ = v at sD sL sC sN sH sP sLn ⊢
      have hwa1 : (env.next M).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next m5).toNat := by omega
      have hnw : env.next (m5.setMem wa v) = env.next m5 := Tactic.next_setMem (ne_of_toNat (by omega))
      have rd5 : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → q ≥ 96 → m5.getMem (top + c) = M.getMem (top + c) :=
        fun c q hc hq hq' => by
          have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
          exact keep5_1 _ (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega
      have rdC : (m5.setMem wa v).getMem (top + 18446744073709551504#64) = C := by
        rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 112 rfl (by omega) (by omega), hC0]
      have hND' : NextD env M0 (m5.setMem wa v) ((m5.setMem wa v).getMem (top + 18446744073709551504#64)).toNat
          (R .x22) (R .x18).toNat (np - (k + 1)) := by
        rw [rdC]; unfold NextD; rw [sL, sC, sN, hll5.1, hll5.2]; exact ⟨hND5, hND2⟩
      have hLB' : LoopBase env m top regs M0 P0 np k R (m5.setMem wa v) :=
        ⟨Tactic.frame_fresh hF05 rfl (by omega) hwa2, hq21, hP0, hknp, hnpN, hpos, hm0, hM0, hgn, hPm⟩
      refine same302 hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_,
        ?_⟩, hLB', sD, hND', ?_, ?_⟩
      · clear sD sL sC sN sH sP sLn hND' hLB' hD hND1 hND2 hNDs hcl hpos hGD5 hND5
        unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [hnw]; omega
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 112 rfl (by omega) (by omega), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 104 rfl (by omega) (by omega), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 96 rfl (by omega) (by omega), hC16]
      · exact grp_keep hG5 (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [hnw])
      · rw [sLn]; unfold lenG; rw [hE, k24, toNat_add_ofNat (by omega)]
      · rw [sP, sLn, ha, sH, trunc_zext]; exact hpair

end Rv64mc.Proof.Bytecode.GroupByWordB
