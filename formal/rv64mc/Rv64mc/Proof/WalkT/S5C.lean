/-
  Rv64mc.Proof.WalkT.S5C

  Part C of `walk`'s part `S5` (template labels 382 to 440): from the column claims' loop's end (`I382`), the
  public input's point. `c1` (labels 382 to 415): the claims' length saved at `sp + 0x70`, `Sponge::sample`, the
  public input's halves (`hvK`), `committed` (`cmK`, its placements from the `Layout`), its `Err` into the result and
  `X192`, else `J416`. `c2` (labels 416 to 439): `from_elem` (`feK`), an empty vector to `panic_bounds_check`, the
  sample stored as its first element (`fe2`: above the claims' buffer and the first state's `NEXT`), `clone` into
  `sp + 0x458` (`ckK`), `multilinear_eval::<K>` (`meK`), to `J440`. `partC` chains them.

  ## Main results

  * `T5.fresh`, `fe2`, `c1`, `c2`, `partC`
-/

import Rv64mc.Proof.WalkT.S5K
import Rv64mc.Proof.WalkT.S5Exit

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Part C, labels 382 to 415**: from `I382` through `sample`, `halves` and `committed` to `J416`, or `X192`. -/
theorem c1 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needH needC : Nat} (hnS : 1264 + needS ≤ need) (hnH : 1264 + needH ≤ need)
    (hnC : 1264 + needC ≤ need) (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gJ : Goes env p i Q ret top rest regs m 832 (J416 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn) := by
  intro R M ⟨hR, h8, h22, h28, h30, c, q, l, hS, h18, h25, hc8, hd0, hd8⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hT0 : T5 env ret top regs m Ms c0 q0 rq rn (M.setMem (top + 18446744073709550464#64) (R .x18)) c q l l := by
    have e70 : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    refine ⟨St5.frame hS hC hH hlim (by rw [e70]; omega) (by rw [e70]; omega) (.inl (by rw [e70]; omega))
      (by unfold W5; rw [e70]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne,
        ne_eq, BitVec.add_right_inj, not_false_eq_true]
    exacts [h28, h30, h18, hc8, hd0, hd8]
  have hsa' := saK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hsa hC hH hlim
  have hhv' := hvK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hhv hC hH hlim htop hal
  have hcm' := cmK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hcm hC hH hlim htop hal
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT0.st.base.1.2.2.1
  have hnx0 := hT0.st.base.1.1.2.1
  have hX := PLift.up hT0
  clear hS hT0 h28 h30 hc8 hd0 hd8
  rv_introT hR'
  rv_symT hp stop [832, 384] with [hL, hlim] using [hsa', hhv', hcm']
  · unfold SaP; exact ⟨rfl, rfl, hX.down⟩
  · unfold SaQ at hret1_16; exact hret1_16.st.base.1.1.2.1
  · unfold SaQ at hret1_16; unfold HvP; exact ⟨rfl, rfl, h22, hret1_16⟩
  · unfold HvQ at hret2_16; exact hret2_16.st.base.1.1.2.1
  · unfold HvQ at hret2_16; unfold CmP
    exact ⟨rfl, rfl, cmLay5 (hH.get hret2_16.st.rel).1 hret2_16.st.base.1.1.2.1, hret2_16⟩
  · unfold CmQ at hret3_16
    exact gJ _ _ ⟨rfl, h8, c, q, l, hret3_16, h25⟩
  · unfold CmQ at hret3_16
    rw [h8]
    exact g192 _ _ (x192_err hret3_16.st hH hC hlim rfl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **`T5` across a store into the heap** above the claims' buffer, the first state's `NEXT` and the entry's, below
    `NEXT`; `NEXT` unchanged. -/
theorem T5.fresh {Ms : MachineState} {c0 q0 rq rn c q l l0 a v : Word}
    (h : T5 env ret top regs m Ms c0 q0 rq rn M c q l l0) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hq : c.toNat = 0 ∨ q.toNat + 48 * c.toNat ≤ a.toNat) (hms : (env.next Ms).toNat ≤ a.toNat)
    (hm : (env.next m).toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    T5 env ret top regs m Ms c0 q0 rq rn (M.setMem a v) c q l l0 ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have htl := top.isLt
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.st.base.1.1.2.1
  have k : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨h.st.fresh hC hlim hq hms hm hhi, by rw [k _ (by tn)]; exact h.w28, by rw [k _ (by tn)]; exact h.w30,
    by rw [k _ (by tn)]; exact h.w70, by rw [k _ (by tn)]; exact h.wc, by rw [k _ (by tn)]; exact h.wq,
    by rw [k _ (by tn)]; exact h.wl⟩, (base_heap h.st.base hC hlim hm hhi).2⟩

/-- After `from_elem` with a nonempty vector, its first element's two words stored: their windows, `T5`, `NEXT`
    unchanged, the buffer. -/
theorem fe2 {Ms M1 : MachineState} {c0 q0 rq rn c q l l0 v1 v2 : Word} {r r' : Reg → Word}
    (h : FeQ env ret top regs m Ms c0 q0 rq rn c q l l0 r M r' M1) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hend : env.heapEnd.toNat ≤ 0x78000000)
    (hc : ¬ M1.getMem (top + 18446744073709551360#64) = 0#64) :
    inWindow (M1.getMem (top + 18446744073709551352#64)) 8 = true ∧
      (M1.getMem (top + 18446744073709551352#64)).toNat % 8 = 0 ∧
      inWindow (M1.getMem (top + 18446744073709551352#64) + 8#64) 8 = true ∧
      (M1.getMem (top + 18446744073709551352#64) + 8#64).toNat % 8 = 0 ∧
      T5 env ret top regs m Ms c0 q0 rq rn ((M1.setMem (M1.getMem (top + 18446744073709551352#64)) v1).setMem
        (M1.getMem (top + 18446744073709551352#64) + 8#64) v2) c q l l0 ∧
      env.next ((M1.setMem (M1.getMem (top + 18446744073709551352#64)) v1).setMem
        (M1.getMem (top + 18446744073709551352#64) + 8#64) v2) = env.next M1 ∧
      BufT env ((M1.setMem (M1.getMem (top + 18446744073709551352#64)) v1).setMem
        (M1.getMem (top + 18446744073709551352#64) + 8#64) v2) (M1.getMem (top + 18446744073709551360#64))
        (M1.getMem (top + 18446744073709551352#64)) 16 := by
  unfold FeQ at h
  obtain ⟨hT, hb, hf⟩ := h
  have hn0 : (M1.getMem (top + 18446744073709551360#64)).toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq e)
  obtain ⟨fq, fms, fm, fhi⟩ := hf.resolve_left hn0
  have hnM : (env.next M1).toNat ≤ env.heapEnd.toNat := hT.st.base.1.1.2.1
  rcases hb with h0 | ⟨b1, b2, b3⟩
  · exact absurd h0 hn0
  have e8 : (M1.getMem (top + 18446744073709551352#64) + 8#64).toNat =
      (M1.getMem (top + 18446744073709551352#64)).toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hT1, hn1⟩ := hT.fresh (v := v1) hC hlim fq fms fm (by omega)
  obtain ⟨hT2, hn2⟩ := hT1.fresh (v := v2) (a := M1.getMem (top + 18446744073709551352#64) + 8#64) hC hlim
    (by rw [e8]; omega) (by rw [e8]; omega) (by rw [e8]; omega) (by rw [e8, hn1]; omega)
  refine ⟨inWindow_iff.2 (.inl ⟨b1, by omega⟩), b3, inWindow_iff.2 (.inl ⟨by rw [e8]; omega, by rw [e8]; omega⟩),
    by rw [e8]; omega, hT2, by rw [hn2, hn1], .inr ⟨b1, by unfold Env.Live at b2 ⊢; rw [hn2, hn1]; exact b2, b3⟩⟩

/-- **Part C, labels 416 to 439**: from `J416` through `from_elem`, `clone` and `multilinear_eval::<K>` to
    `J440`, or the run ends. -/
theorem c2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needF needB needC needE : Nat} (hnF : 1264 + needF ≤ need) (hnB : 1264 + needB ≤ need)
    (hnC : 1264 + needC ≤ need) (hnE : 1264 + needE ≤ need)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hcl : Runtime.CloneT.CloneSpecT env 16 p L.clone.idx needC)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (gJ : Goes env p i Q ret top rest regs m 880 (J440 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 832 (J416 Ms c0 q0 rq rn) := by
  intro R M ⟨hR, h8, c, q, l, hT, h18⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hend := hW.heapEnd_le
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  have hfe' := feK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hfe hC hH hlim htop hal
  have hck' := ckK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hcl hC hH hlim htop hal
  have hme' := meK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l) (l0 := l) hme hC hH hlim htop hal
  have hX := PLift.up hT
  clear hT
  rv_introT hR'
  rv_symT hp stop [880] with [hL, hlim] using [hfe', hpb, hck', hme']
  · unfold FeP; exact ⟨rfl, rfl, hX.down⟩
  · unfold FeQ at hret1_16; exact hret1_16.1.st.base.1.1.2.1
  · exact (fe2 (v1 := 0#64) (v2 := 0#64) hret1_16 hC hlim hend hc).1
  · exact (fe2 (v1 := 0#64) (v2 := 0#64) hret1_16 hC hlim hend hc).2.1
  · exact (fe2 (v1 := 0#64) (v2 := 0#64) hret1_16 hC hlim hend hc).2.2.1
  · exact (fe2 (v1 := 0#64) (v2 := 0#64) hret1_16 hC hlim hend hc).2.2.2.1
  · exact (fe2 hret1_16 hC hlim hend hc).2.2.2.2.1.st.base.1.2.2.1
  · exact (fe2 hret1_16 hC hlim hend hc).2.2.2.2.1.st.base.1.1.2.1
  · obtain ⟨-, -, -, -, hT2, -, hb2⟩ := fe2 (v1 := R .x24) (v2 := R .x25) hret1_16 hC hlim hend hc
    unfold CkP; exact ⟨rfl, rfl, hb2, hT2⟩
  · rw [(fe2 hret1_16 hC hlim hend hc).2.2.2.2.2.1]; exact hret1_14.1
  · unfold CkQ at hret3_16; exact hret3_16.1.st.base.1.1.2.1
  · unfold CkQ at hret3_16; unfold MeP; exact ⟨rfl, rfl, hret3_16.1, hret3_16.2.1, hret3_16.2.2⟩
  · have a1 := hret1_14.1
    have a2 := hret3_14.1
    rw [(fe2 (v1 := R .x24) (v2 := R .x25) hret1_16 hC hlim hend hc).2.2.2.2.2.1] at a2
    omega
  · unfold MeQ at hret4_16
    exact gJ _ _ ⟨rfl, h8, hret4_16.2.2, hret4_16.2.1, c, q, l, hret4_16.1, h18⟩

/-- **Part C** (labels 382 to 439): from `I382` to `J440`, `X192`, or the run ends. -/
theorem partC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needH needC needF needB needK needE : Nat} (hnS : 1264 + needS ≤ need) (hnH : 1264 + needH ≤ need)
    (hnC : 1264 + needC ≤ need) (hnF : 1264 + needF ≤ need) (hnB : 1264 + needB ≤ need)
    (hnK : 1264 + needK ≤ need) (hnE : 1264 + needE ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hhv : HoldsT env p L.halves.idx needH (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hcl : Runtime.CloneT.CloneSpecT env 16 p L.clone.idx needK)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gJ : Goes env p i Q ret top rest regs m 880 (J440 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 764 (I382 Ms c0 q0 rq rn) :=
  c1 env p i L hp hL hnS hnH hnC hsa hhv hcm hstop hstk hal hW hC hH g192
    (c2 env p i L hp hL hnF hnB hnK hnE hfe hpb hcl hme hstop hstk hal hW hC hH gJ)

end Rv64mc.Proof.WalkT
