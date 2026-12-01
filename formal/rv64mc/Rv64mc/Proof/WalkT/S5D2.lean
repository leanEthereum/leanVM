/-
  Rv64mc.Proof.WalkT.S5D2

  Part D of `walk`'s part `S5`, its second half (template labels 473 to 523): the point cloned again (`ckK`), the
  second `multilinear_eval::<K>` (`meK`), its `Err` into the result and `X192`, else (`J494`) the clone's header
  copied, the claims grown when full (`gwK`), the second public claim pushed (`push1`) and the length `l + 2` stored, to
  `I524a` (`i524a_of`: `I524`, the length nonzero, `H5` of the claims' buffer). `partD` chains `d1`, `d2a`, `d2b`.

  ## Main definitions

  * `J494`

  ## Main results

  * `g2_get`, `i524a_of`, `d2a`, `d2b`, `partD`
-/

import Rv64mc.Proof.WalkT.S5D

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A frame word read through a claim's first two stores. -/
theorem g2_get {Ms B : MachineState} {c0 q0 c q l a v16 : Word} (h : St5 env ret top regs m Ms c0 q0 B c q l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlc : l.toNat < c.toNat)
    (ha : a = q + BitVec.ofNat 64 (48 * l.toNat)) {c' : Word} (hc' : top.toNat - 1264 ≤ (top + c').toNat) :
    (G2 B top a v16).getMem (top + c') = B.getMem (top + c') := by
  have htl := top.isLt
  have hlay := env.layout
  have hnB : (env.next B).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  obtain ⟨w0, q1, q2, q3⟩ := h.win (j := l.toNat) (o := 0) hlc (by omega)
  have ea : a.toNat = q.toNat + 48 * l.toNat := by rw [ha]; simpa using w0
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (a + 16#64).toNat = a.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold G2 G1
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega))]

/-- **`I524a` from `T5`** after the second public claim's push (length `l + 2`, `l` at `sp + 0x70`). -/
theorem i524a_of {Ms F : MachineState} {c0 q0 rq rn c q l : Word} {R : Reg → Word}
    (hT : T5 env ret top regs m Ms c0 q0 rq rn F c q (l + 1#64 + 1#64) l) (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hl1 : (l + 1#64).toNat < c.toNat) (h2 : R .x2 = sp top)
    (h8 : R .x8 = regs .x10) (h22 : R .x22 = l + 1#64 + 1#64) (h13 : R .x13 = 5#64) :
    I524a env ret top regs m R F := by
  obtain ⟨hL, h3, hO⟩ := hH.get hT.st.rel
  have hc63 := hT.st.cl.2.2.1
  refine ⟨⟨⟨h2, h8, hT.st.base, hO⟩, hL, h3, ?_, ?_, ?_, h13, ?_⟩, ?_, ?_⟩
  · rw [hT.wc, hT.wq, hT.wl]; exact hT.st.cl
  · rw [hT.wl]; exact h22
  · rw [hT.w30, hT.w28]; exact rowsV_of hRS hT.st.rel
  · simp only [hT.wl, hT.w70, BitVec.add_assoc, BitVec.reduceAdd]
  · rw [hT.wl]
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_add] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [hT.wc, hT.wq]; exact hT.st.h5 hH

set_option hygiene false in
/-- The window and alignment side goals of the second claim's stores, in either branch of the grow test. -/
local macro "wside2" : tactic => `(tactic| first
  | (have hT := hX.down.1
     have hlc : (l + 1#64).toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
       hc (by rw [h20, hT.wc]; exact BitVec.eq_of_toNat_eq e)
     rw [show R .x18 + (R .x20 <<< 5 + R .x20 <<< 4) = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat) by
       rw [h18, h20, sh48]]
     first
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).1
       | exact ((cwin hT.st hend hlc).1 _ (by decide) (by decide)).2
       | exact (cwin hT.st hend hlc).2.1
       | exact (cwin hT.st hend hlc).2.2)
  | (unfold GwQ at hret1_16
     obtain ⟨⟨c', q', hT1, hlc1⟩, -, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
       q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) by rw [hT1.wq, h20, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

/-- **After the second `multilinear_eval::<K>`'s `Ok`** (label 494, pc 988): as `J473`, and the clone at
    `sp + 0x458`. -/
def J494 (Ms : MachineState) (c0 q0 rq rn : Word) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BufT env M (R .x27) (R .x22) 16 ∧
    VecT env M (top + 18446744073709551464#64) 16 ∧
    ∃ c q l, T5 env ret top regs m Ms c0 q0 rq rn M c q (l + 1#64) l ∧ R .x20 = l + 1#64 ∧ R .x18 = q

set_option rv_sym.heap true in
/-- **Part D, labels 473 to 493**: from `J473`, the point cloned again, the second `multilinear_eval::<K>`, its
    `Err` into the result and `X192`, else `J494`. -/
theorem d2a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needE : Nat} (hnK : 1264 + needK ≤ need) (hnE : 1264 + needE ≤ need)
    (hcl : Runtime.CloneT.CloneSpecT env 16 p L.clone.idx needK)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gB : Goes env p i Q ret top rest regs m 988 (J494 Ms c0 q0 rq rn)) :
    Goes env p i Q ret top rest regs m 946 (J473 Ms c0 q0 rq rn) := by
  intro R M ⟨hR, h8, hb, c, q, l, hT, h20, h18⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  have hck' := ckK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) hcl hC hH hlim
    htop hal
  have hme' := meK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) hme hC hH hlim
    htop hal
  have hX := PLift.up (And.intro hT hb)
  clear hT hb
  rv_introT hR'
  rv_symT hp stop [988, 384] with [hL, hlim] using [hck', hme']
  · obtain ⟨hT, hb⟩ := hX.down
    unfold CkP; exact ⟨rfl, rfl, hb, hT⟩
  · unfold CkQ at hret1_16; unfold MeP; exact ⟨rfl, rfl, hret1_16.1, hret1_16.2.1, hret1_16.2.2⟩
  all_goals unfold MeQ at hret2_16
  · exact gB _ _ ⟨rfl, h8, hret2_16.2.2, hret2_16.2.1, c, q, l, hret2_16.1, h20, h18⟩
  · rw [h8]
    exact g192 _ _ (x192_err hret2_16.1.st hH hC hlim rfl)

/- One executor run through the copies, the grow and the claim's seven stores, then the two branches' closing (each
   claim store's window, the push, `I524a`) exceed the default heartbeats; Part D's first claim (`d1`), without
   `I524a`, stays under them. -/
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **Part D, labels 494 to 523**: from `J494`, the clone's header copied to `sp + 0x3f8`, the claims grown when
    full, the second public claim pushed, the length `l + 2` stored, to `I524a`. -/
theorem d2b (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (gE : Goes env p i Q ret top rest regs m 1048 I524a) :
    Goes env p i Q ret top rest regs m 988 (J494 Ms c0 q0 rq rn) := by
  intro R M ⟨hR, h8, hb, hV, c, q, l, hT, h20, h18⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hT.st.base.1.2.1 hT.st.base.1.1.1).callee (by tn)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hst0 := hT.st.base.1.2.2.1
  have hnx0 := hT.st.base.1.1.2.1
  have hgo' := gwK (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) hgo hC hH hlim
    htop hal
  have hT3 : T5 env ret top regs m Ms c0 q0 rq rn
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
        (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
        (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) c q (l + 1#64) l :=
    T5.frame (T5.frame (T5.frame hT hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩) hC hH hlim (by tn) (by tn)
      ⟨by tn, by tn, by tn⟩) hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have n3 : env.next
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
        (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
        (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) = env.next M := by
    unfold Env.next; rdm
  have hX := PLift.up (And.intro hT (And.intro hb (And.intro hV (And.intro hT3 n3))))
  clear hT hb hV hT3 n3
  rv_introT hR'
  rv_symT hp stop [1048] with [hL, hlim] using [hgo']
  iterate 12 wside2
  · obtain ⟨hT, -, hV, hT3, n3⟩ := hX.down
    have hlc : (l + 1#64).toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [h20, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    have ha : R .x18 + (R .x20 <<< 5 + R .x20 <<< 4) = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by
      rw [h18, h20, sh48]
    refine gE _ _ (i524a_of (push1 hT3 hC hH hlim hlc ha hV (by rw [n3]) ?_ ?_ rfl ?_).1 hH hRS hlc rfl h8 ?_ rfl)
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rw [g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · obtain ⟨-, hb, -, hT3, n3⟩ := hX.down
    unfold GwP
    exact ⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩
  iterate 12 wside2
  · obtain ⟨-, -, hV, -, n3⟩ := hX.down
    unfold GwQ at hret1_16
    obtain ⟨⟨c', q', hT1, hlc1⟩, -, hk1⟩ := hret1_16
    have hn1 := hret1_14.1
    rw [n3] at hn1
    have ha : m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
        q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by rw [hT1.wq, h20, sh48]
    refine gE _ _ (i524a_of (push1 hT1 hC hH hlim hlc1 ha hV hn1 ?_ ?_ ?_ ?_).1 hH hRS hlc1 rfl h8 ?_ rfl)
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-- **Part D** (labels 440 to 523): from `J440` to `I524a`, `X192`, or the run ends. -/
theorem partD (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needK needE : Nat} (hnG : 1264 + needG ≤ need) (hnK : 1264 + needK ≤ need)
    (hnE : 1264 + needE ≤ need) (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    (hcl : Runtime.CloneT.CloneSpecT env 16 p L.clone.idx needK)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gE : Goes env p i Q ret top rest regs m 1048 I524a) :
    Goes env p i Q ret top rest regs m 880 (J440 Ms c0 q0 rq rn) :=
  d1 env p i L hp hL hnG hgo hstop hstk hal hW hC hH g192
    (d2a env p i L hp hL hnK hnE hcl hme hstop hstk hal hW hC hH g192
      (d2b env p i L hp hL hnG hgo hstop hstk hal hW hC hH hRS gE))

end Rv64mc.Proof.WalkT
