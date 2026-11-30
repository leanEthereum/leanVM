/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Loop

  `group_by_word`'s grouping loop, functionally (`loopCF`, from instruction 266): with `k + 1` of the pairs `ps` left
  and the groups in memory those of the pairs consumed (`LInvCF`), it runs to the return with the groups of all the
  pairs (`InvRetF`), or ends the run with the guest's abort. After `GroupByWordB.loopC` with no budget and with the
  total callee contracts (`AllocSpecT`, `GrowOneSpecT`, as `GroupByWordT.loopC`): the body reads the current pair
  through the frame from the loop's entry (`pair_read`) and goes to a position's store into the last group, whose word
  is the pair's (`same302F`, after its `grow_one` when full), or to a new group's buffer (`new324F`), each step the
  model's `groupStep` (`grp_same`, `grp_new_nil`, `grp_new_ne`).

  ## Main results

  * `loopCF`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Parts

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots slots_keep)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (capG ptrG lenG shl1 half_store trunc_zext)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- The body's paths to the two continuations, each carrying the groups, exceed the default budget.
set_option maxHeartbeats 2000000 in
attribute [local irreducible] GrpF grp in
set_option rv_sym.heap true in
/-- **The grouping loop, functionally**, from its head (instruction 266) with `k + 1` pairs left. -/
theorem loopCF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needU needK needF : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnU : 112 + needU ≤ need) (hnK : 112 + needK ≤ need) (hnF : 112 + needF ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hgu : GrowOneSpecT env 2 2 p L.rawVecU16_GrowOne.idx needU)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    (hpf : Aborts env p L.panicNounwindFmt.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {M0 : MachineState} {P0 : Word} {ps : List (Word × BitVec 16)}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hown : env.Owned m top (regs .x10) 24)
    (hx2 : top.toNat ≤ (regs .x10).toNat)
    (h336 : ∀ R M, InvRetF env m top ret regs (grp ps ps.length) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvCF env m top ret regs M0 P0 ps k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  refine Total.loop (I := rvIsa) (LInvCF env m top ret regs M0 P0 ps) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, hcur, hx20, hx21, hx20a, C, hC0, hC8, hC16, hG⟩, hLB, hlen, hD⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hm0, hPm, hA⟩ := id hLB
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
  -- the current pair
  have hcl : ps.length - (k + 1) < ps.length := by omega
  have hc1 : ps.length - (k + 1) + 1 = ps.length - k := by omega
  obtain ⟨hpw, hph⟩ := pair_read (x := R .x20) (c := ps.length - (k + 1)) hF0 hnx0 hown (by omega) hPm hA hcl
    (by omega) hP0 (by omega)
  have hI := And.intro hcom (And.intro h19 (And.intro hC0 (And.intro hC8 hC16)))
  rcases Nat.eq_zero_or_pos (R .x18).toNat with hn0 | hn0
  · -- no group yet: a new one
    have hz : R .x18 = 0#64 := BitVec.eq_of_toNat_eq hn0
    have hnil : grp ps (ps.length - (k + 1)) = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hgN : grp ps (ps.length - k) = grp ps (ps.length - (k + 1)) ++
        [((ps[ps.length - (k + 1)]'hcl).1, [(ps[ps.length - (k + 1)]'hcl).2])] := by
      rw [← hc1]; exact grp_new_nil hcl hnil
    clear hD
    have hI := And.intro hz hI
    rv_introT hI
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal', hgu, hgk, hpf]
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
    refine new324F hp hL hn hnK hgk hstop hstk hnx hW h16 ih h336 _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
        hknp, hm0, hPm, hA⟩
    · try simp only [Tactic.rf]
      rw [hnil]; rfl
    · rw [hnil]; exact grpF_nil _ _
    · try simp only [Tactic.rf]
      rw [half_store hret1_17, trunc_zext, hpw, hph]
      exact hgN
    · try simp only [Tactic.rf]
      intro j hj
      exact absurd hj (by simp)
  · -- the last group's word and positions, at `E`
    obtain ⟨gs0, g, hsplit⟩ : ∃ gs0 g, grp ps (ps.length - (k + 1)) = gs0 ++ [g] :=
      ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (by omega))).symm⟩
    obtain ⟨w, pos⟩ := g
    have hng : (R .x18).toNat = gs0.length + 1 := by rw [hlen, hsplit]; simp
    have hng' : (R .x18).toNat = (gs0 ++ [(w, pos)]).length := by rw [hng]; simp
    rw [hsplit] at hD
    have hw0 : M.getMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1))) = w := by
      have hlast := (grpF_members hD) gs0.length (by simp)
      simp only [List.getElem_concat_length] at hlast
      rw [show (R .x18).toNat - 1 = gs0.length by omega]
      exact hlast.1
    have hsame : w = (ps[ps.length - (k + 1)]'hcl).1 →
        grp ps (ps.length - k) = gs0 ++ [(w, pos ++ [(ps[ps.length - (k + 1)]'hcl).2])] := fun h => by
      rw [← hc1]; exact grp_same hcl hsplit h
    have hnew : w ≠ (ps[ps.length - (k + 1)]'hcl).1 → grp ps (ps.length - k) = grp ps (ps.length - (k + 1)) ++
        [((ps[ps.length - (k + 1)]'hcl).1, [(ps[ps.length - (k + 1)]'hcl).2])] := fun h => by
      rw [← hc1]; exact grp_new_ne hcl hsplit h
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
    generalize hE : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) = E at w0 w8 w16 w24 he hEl hIn hw0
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
    rv_symT hp stop [266, 302, 324, 336] with [hL] using [hal', hgu, hgk, hpf]
    all_goals simp only [w0, w8, w16, w24, hcapE, hptrE] at *
    · exact absurd (congrArg BitVec.toNat hc_1) (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
    · -- a new group: its positions' buffer
      have hne : w ≠ (ps[ps.length - (k + 1)]'hcl).1 := by
        intro h
        rw [← hpw, ← hw0] at h
        exact hc_2 h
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
      have hbe := grpF_below (X := MachineState.setMem m3 (r3 .x10) (replaceHalfword (MachineState.getMem m3
          (r3 .x10)) 0 (BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M (R .x20 + 8#64))))))
        hG hng' hD fun a h1 h2 => by
          rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
          exact hret3_14.getMem_below_next hnM h2 fun h => h
      refine new324F hp hL hn hnK hgk hstop hstk hnx hW h16 ih h336 _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
          hknp, hm0, hPm, hA⟩
      · try simp only [Tactic.rf]
        exact hlen
      · try simp only [Tactic.rf]
        rw [hsplit]; exact hbe.1
      · try simp only [Tactic.rf]
        rw [half_store hret3_17, trunc_zext, hpw, hph]
        exact hnew hne
      · try simp only [Tactic.rf]
        intro j hj
        rw [(hbe.2 j hj).1, (hbe.2 j hj).2.1]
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
      have heqw : w = (ps[ps.length - (k + 1)]'hcl).1 := by
        rw [← hpw, ← hw0]
        exact hc_2
      have hlt : (MachineState.getMem M (E + 24#64)).toNat < (MachineState.getMem M (E + 8#64)).toNat :=
        Nat.lt_of_le_of_ne hlc fun h => hc (BitVec.eq_of_toNat_eq h)
      obtain ⟨hp1, hpl, hap⟩ := hIn.resolve_left (by omega)
      obtain ⟨-, -, hp8⟩ := hb.resolve_left (by omega)
      have hw := pos_win (p := MachineState.getMem M (E + 16#64)) (l := MachineState.getMem M (E + 24#64))
        (by omega) (by omega) hW1 hp8 hlt
      have hst := grpF_store (h := BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M
        (R .x20 + 8#64)))) hG hng' hD hn0 (by unfold lenG capG; rw [hE]; exact hlt) hnM
      have ha : ptrG M (R .x22) ((R .x18).toNat - 1) + BitVec.ofNat 64 (2 * lenG M (R .x22) ((R .x18).toNat - 1)) =
          MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1 := by
        unfold ptrG lenG; rw [hE, shl1]
      dsimp only at hst
      rw [ha] at hst
      obtain ⟨sD, sN, sH, sP, sLn, sC, sA1, sA2⟩ := hst
      have hwa := toNat_alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem M (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa sD sN sH sP sLn sC sA1 sA2 ⊢
      generalize replaceHalfword _ _ _ = v at sD sN sH sP sLn sC ⊢
      have hwa1 : (env.next m).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next M).toNat := by omega
      have hwB : wa.toNat + 8 ≤ (R .x22).toNat ∨ (R .x22).toNat + C.toNat * 32 ≤ wa.toNat := by omega
      have hLB' : LoopBaseF env m top regs M0 P0 ps k R (M.setMem wa v) :=
        ⟨Tactic.frame_fresh hF0 rfl (by omega) hwa2, hq21, hP0, hknp, hm0, hPm, hA⟩
      refine same302F hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_,
        ?_⟩, hLB', ?_, gs0, w, pos, ?_, sD, ?_⟩
      · clear sD sH sP sLn sC hLB' hD hsame hnew
        unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [sN]; exact hx21
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), hC16]
      · exact grp_keep hG (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [sN])
      · rw [sLn]; unfold lenG; rw [hE, toNat_add_ofNat (by omega)]
      · exact hng
      · rw [sP, sLn, ha, sH, trunc_zext, hph]
        exact hsame heqw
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
      have heqw : w = (ps[ps.length - (k + 1)]'hcl).1 := by
        rw [← hpw, ← hw0]
        exact hc_2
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
      have hGD5 := grpF_inner (X := m5) hG hng hD
        (fun a h1 h2 h8 h16 => hret5_14.getMem_below_next hnM h2 fun ho => by
          rcases hgo a ho with e | e
          · exact h8 (BitVec.eq_of_toNat_eq (by rw [e, hE, hE8]))
          · exact h16 (BitVec.eq_of_toNat_eq (by rw [e, hE, hE16])))
        (by unfold ptrG; rw [hE]; omega) (by unfold ptrG capG; rw [hE]; omega)
        (by unfold ptrG capG; rw [hE]; exact hret5_18) (by unfold lenG; rw [hE, k24])
        (by unfold ptrG; rw [hE]; omega)
      have hst := grpF_store (h := BitVec.truncate 16 (BitVec.zeroExtend 64 (MachineState.getHalfword M
        (R .x20 + 8#64)))) hG5 hng' hGD5 hn0 (by unfold lenG capG; rw [hE, k24]; omega) hn5
      have ha : ptrG m5 (R .x22) ((R .x18).toNat - 1) + BitVec.ofNat 64 (2 * lenG m5 (R .x22) ((R .x18).toNat - 1)) =
          MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1 := by
        unfold ptrG lenG; rw [hE, k24, shl1]
      dsimp only at hst
      rw [ha] at hst
      obtain ⟨sD, sN, sH, sP, sLn, sC, sA1, sA2⟩ := hst
      have hwa := toNat_alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1)
      rw [setHalfword_eq]
      generalize alignToDword (MachineState.getMem m5 (E + 16#64) + MachineState.getMem M (E + 24#64) <<< 1) = wa
        at hwa sD sN sH sP sLn sC sA1 sA2 ⊢
      generalize replaceHalfword _ _ _ = v at sD sN sH sP sLn sC ⊢
      have hwa1 : (env.next M).toNat ≤ wa.toNat := by omega
      have hwa2 : wa.toNat < (env.next m5).toNat := by omega
      have rd5 : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → q ≥ 96 → m5.getMem (top + c) = M.getMem (top + c) :=
        fun c q hc hq hq' => by
          have := toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)
          exact keep5_1 _ (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo _ hg with e | e <;> omega
      have hLB' : LoopBaseF env m top regs M0 P0 ps k R (m5.setMem wa v) :=
        ⟨Tactic.frame_fresh hF05 rfl (by omega) hwa2, hq21, hP0, hknp, hm0, hPm, hA⟩
      refine same302F hp hL hn hstk hnx hW h16 ih h336 _ _ ⟨⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, C, ?_, ?_, ?_,
        ?_⟩, hLB', ?_, gs0, w, pos, ?_, sD, ?_⟩
      · clear sD sH sP sLn sC hLB' hD hsame hnew hGD5
        unfold Common
        rv_closeT
      all_goals try simp only [Tactic.rf]
      · exact hcur
      · exact hx20
      · rw [sN]; omega
      · exact hx20a
      · exact hn0
      · rw [hE, MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), toNat_add_ofNat (by omega)]
        omega
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 112 rfl (by omega) (by omega), hC0]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 104 rfl (by omega) (by omega), hC8]
      · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), rd5 _ 96 rfl (by omega) (by omega), hC16]
      · exact grp_keep hG5 (elemEq_of_keep (by omega) fun a h1 h2 =>
          MachineState.getMem_setMem_ne (ne_of_toNat (by omega))) (by rw [sN])
      · rw [sLn]; unfold lenG; rw [hE, k24, toNat_add_ofNat (by omega)]
      · exact hng
      · rw [sP, sLn, ha, sH, trunc_zext, hph]
        exact hsame heqw

end Rv64mc.Proof.Bytecode.GroupByWordW
