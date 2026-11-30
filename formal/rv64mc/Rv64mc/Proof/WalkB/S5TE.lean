/-
  Rv64mc.Proof.WalkB.S5TE

  Part D of `walk`'s part `S5X` with no abort, its second half (template labels 494 to 523), `WalkT.d2b` re-run with
  `XT5`: the clone's header copied, the claims grown when full (`gwKB`, the capacity the length, at most `158`), the
  second public claim pushed (column `MEMORY_1`, the public point's length, `xt_F7`), the length stored, to `I524X`
  (`fin524X`): `WalkT.I524a` (from `WalkT.i524a_of`), `TB` within `k5` (`tb_of` from the first state's `SB5`,
  `nx_k5`), the Model layout of `SB5` at the final memory with `OodW`, the column claims fitting it (`claimOk_of`, at
  most `159`) and the rows `RowsW` (their words kept from the first state, `RowsS.word`), and `H5B` of the final
  claims' buffer (`H5B.reloc`).

  ## Main results

  * `fin524X`, `d2bB`
-/

import Rv64mc.Proof.WalkB.S5TD

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 T5 H5 W5 RowsS J494 X192 F7 G1 G2 GwP GwQ I524a sh48 cwin)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`I524X` at the end of `S5`**: from `WalkT.I524a`, the state `St5` (the claims, capacity `c`, pointer `q`, length
    `l`, at most `159`, in the frame's header) and `XT5` within the loop's and the tail's charges, the first state's
    `SB5` and rows. -/
theorem fin524X {ret top : Word} {regs R : Reg → Word} {m Ms F : MachineState} {c0 q0 rq rn c q l : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (hRS : RowsS env Ms c0 q0 rq rn) (hI : I524a env ret top regs m R F)
    (hS : St5 env ret top regs m Ms c0 q0 F c q l) (hwc : F.getMem (top + 18446744073709551320#64) = c)
    (hwq : F.getMem (top + 18446744073709551328#64) = q) (hwl : F.getMem (top + 18446744073709551336#64) = l)
    (h28 : F.getMem (top + 18446744073709550392#64) = rn) (h30 : F.getMem (top + 18446744073709550400#64) = rq)
    (hX : XT5 env top La q l (nB5 env Ms + cT5) F) (hl : l.toNat ≤ 159) : I524X env ret top regs m R F := by
  have htl := top.isLt
  have hRl := hS.rel
  have hRB : RelB env top Ms F c0 q0 := RelB.of_rl (by omega) hRl
  have hBL := hSB.lay F hRB
  have hOk := hSB.ok
  have hnm := hSB.nm
  refine ⟨⟨hI.1, ?_, ⟨La, bc, hBL, hOk, hSB.rok, ?_, ?_, ?_⟩⟩, hI.2.1, hI.2.2, ?_⟩
  · refine tb_of hC hSB.p328 ⟨hSB.gr, hSB.st, hSB.nx⟩ hRl.1 (fun b hb => hRl.2.1 b (by omega) ?_) hRl.2.2.1 ?_
      (hS.base.2.2.2.trans hSB.p328.symm) (nx_k5 hX.nx hSB.nx)
    · rcases hH.1 with h0 | h0
      · omega
      · omega
    · have h1 := hX.gr
      have h2 := hSB.gr
      unfold Ground at h1 h2
      rw [h1, h2]
  · have h := hSB.ood
    unfold OodW at h ⊢
    have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := by tn
    rw [hRl.2.2.2 _ (by unfold W5; rw [e60]; omega)]
    exact h
  · rw [hwq, hwl]
    exact ⟨hl, fun j hj => claimOk_of hBL hOk.ok (hX.fit j hj)⟩
  · rw [h30, h28]
    obtain ⟨hn6, hr⟩ := hSB.rows
    refine ⟨hn6, fun j hj => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hr j hj
    have hj' : j < rn.toNat := by omega
    have w : ∀ o, o + 8 ≤ 48 → F.getMem (rq + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
        Ms.getMem (rq + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) := fun o ho => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (WalkT.RowsS.word (k := j) (o := o) hRS hRl hj' ho).2.2.2.2
    have w' : ∀ o, o + 8 ≤ 24 → F.getMem (rq + BitVec.ofNat 64 (48 * j + 24) + BitVec.ofNat 64 o) =
        Ms.getMem (rq + BitVec.ofNat 64 (48 * j + 24) + BitVec.ofNat 64 o) := fun o ho => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      exact (WalkT.RowsS.word (k := j) (o := 24 + o) hRS hRl hj' (by omega)).2.2.2.2
    rw [Runtime.VecHdrT.vecLen_eq] at a1 a2 ⊢
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq]
    rw [Runtime.VecHdrT.vecPtr_eq] at a3
    refine ⟨by rw [w 16 (by omega)]; exact a1, by rw [w' 16 (by omega)]; exact a2, ?_⟩
    rw [w' 8 (by omega)]
    unfold Placed at a3 ⊢
    have := hRl.1
    omega
  · rw [hwc, hwq]
    have h0 : H5B env top Ms c0 q0 :=
      ⟨La, bc, hOk, hSB.rok, hSB.lay Ms ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, hSB.lay⟩
    exact h0.reloc hRB hS.buf

/-- **The second public claim pushed, to `I524X`**: `WalkT.push1` and `WalkT.i524a_of` at the claims' length `l + 1`,
    the claim of column `MEMORY_1` and the public point fitting (`xt_F7`), `fin524X`. -/
theorem push2B {ret top : Word} {regs R : Reg → Word} {m Ms B S : MachineState}
    {c0 q0 rq rn c q l a v16 v24 v32 v40 w : Word} {La : Model.LayoutRust} {bc : Model.BytecodeRust} {n0 : Nat}
    (h : T5 env ret top regs m Ms c0 q0 rq rn B c q (l + 1#64) l) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlc : (l + 1#64).toNat < c.toNat) (ha : a = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat))
    (hv : VecT env S (top + 18446744073709551464#64) 16) (hn : (env.next S).toNat ≤ (env.next B).toNat)
    (e0 : B.getMem (top + 18446744073709551368#64) = S.getMem (top + 18446744073709551464#64))
    (e8 : B.getMem (top + 18446744073709551376#64) = S.getMem (top + 18446744073709551472#64))
    (e16 : v16 = S.getMem (top + 18446744073709551480#64)) (hw : w = l + 1#64 + 1#64)
    (hRS : RowsS env Ms c0 q0 rq rn) (h2 : R .x2 = sp top) (h8 : R .x8 = regs .x10)
    (h22 : R .x22 = l + 1#64 + 1#64) (h13 : R .x13 = 5#64) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (hX : XT5 env top La q (l + 1#64) (nB5 env Ms + cT5) B) (hlb : l.toNat ≤ 157) (hp : PubLen5 La n0)
    (h24 : v24.toNat = 1) (h16v : v16.toNat = n0) :
    I524X env ret top regs m R (F7 B top a v16 v24 v32 v40 w) := by
  obtain ⟨hTF, -⟩ := WalkT.push1 (v24 := v24) (v32 := v32) (v40 := v40) (w := w) h hC hH hlim hlc ha hv hn e0 e8
    e16 hw
  have hI := WalkT.i524a_of hTF hH hRS hlc h2 h8 h22 h13
  have hXF := xt_F7 hX h.st hlim hlc ha hSB.ok.ok hp (col := 1) (by decide) h24 h16v (v32 := v32) (v40 := v40)
    (w := w)
  have e1 : (l + 1#64 + 1#64).toNat ≤ 159 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact fin524X hlim hC hH hSB hRS hI hTF.st hTF.wc hTF.wq hTF.wl hTF.w28 hTF.w30 hXF e1

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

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
  | (unfold GwQB GwQ at hret1_16
     obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, -⟩, -⟩ := hret1_16
     rw [show m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
       q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) by rw [hT1.wq, h20, sh48]]
     first
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).1
       | exact ((cwin hT1.st hend hlc1).1 _ (by decide) (by decide)).2
       | exact (cwin hT1.st hend hlc1).2.1
       | exact (cwin hT1.st hend hlc1).2.2))

/- One executor run through the copies, the grow and the claim's seven stores, then the two branches' closing (each
   claim store's window, the push, `I524X`) exceed the default heartbeats, as `WalkT.d2b`'s. -/
set_option maxHeartbeats 425000 in
set_option rv_sym.heap true in
/-- **Part D, labels 494 to 523, with no abort**: from `J494B`, the clone's header copied, the claims grown when
    full, the second public claim pushed, the length `l + 2` stored, to `I524X`. -/
theorem d2bB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc)
    (gE : Goes env p i Q ret top rest regs m 1048 I524X) :
    Goes env p i Q ret top rest regs m 988 (J494B Ms c0 q0 rq rn La) := by
  intro R M ⟨⟨hR, h8, hb, hV, c, q, l, hT, h20, h18⟩, hPL, h480, hlb, hXT⟩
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
  rw [hT.wq, hT.wl] at hXT
  rw [hT.w70] at hlb
  have hgo' := gwKB (ret := ret) (rq := rq) (rn := rn) (c := c) (q := q) (l := l + 1#64) (l0 := l) (L := La)
    (n := nB5 env Ms + cA5 + cGr5 + cC5 + cMl5) hgo hC hH hlim htop hal
  have hT1 := WalkT.T5.frame (a := top + 18446744073709551368#64) (v := M.getMem (top + 18446744073709551464#64))
    hT hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT2 := WalkT.T5.frame (a := top + 18446744073709551376#64) (v := M.getMem (top + 18446744073709551472#64))
    hT1 hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hT3 := WalkT.T5.frame (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
    hT2 hC hH hlim (by tn) (by tn) ⟨by tn, by tn, by tn⟩
  have hX3 := ((hXT.frame hT.st hlim (by tn) (by tn)).frame hT1.st hlim (by tn) (by tn)).frame hT2.st hlim
    (by tn) (by tn) (a := top + 18446744073709551384#64) (v := M.getMem (top + 18446744073709551480#64))
  have n3 : env.next
      (((M.setMem (top + 18446744073709551368#64) (M.getMem (top + 18446744073709551464#64))).setMem
      (top + 18446744073709551376#64) (M.getMem (top + 18446744073709551472#64))).setMem
      (top + 18446744073709551384#64) (M.getMem (top + 18446744073709551480#64))) = env.next M := by
    unfold Env.next; rdm
  have hfit : ∀ (N x c' : Nat), N ≤ nB5 env Ms + x → x + c' ≤ cT5 → N + c' ≤ env.heapEnd.toNat :=
    fun N x c' h1 h2 => fitT (by unfold nB5 at h1; exact h1) h2 hSB.nx hCB.fit
  have hX := PLift.up (And.intro hT (And.intro hb (And.intro hV (And.intro hT3 n3))))
  have hY := PLift.up (And.intro hPL (And.intro h480 (And.intro hlb (And.intro hX3 (And.intro hfit hSB)))))
  clear hT hb hV hT1 hT2 hT3 n3 hXT hX3 hPL h480 hlb hfit hSB
  rv_introT hR'
  rv_symT hp stop [1048] with [hL, hlim] using [hgo']
  iterate 12 wside2
  all_goals obtain ⟨hPL, h480, hlb, hX3, hfit, hSB⟩ := hY.down
  · obtain ⟨hT, -, hV, hT3, n3⟩ := hX.down
    have hlc : (l + 1#64).toNat < c.toNat := Nat.lt_of_le_of_ne hT.st.cl.2.1 fun e =>
      hc (by rw [h20, hT.wc]; exact BitVec.eq_of_toNat_eq e)
    have ha : R .x18 + (R .x20 <<< 5 + R .x20 <<< 4) = q + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by
      rw [h18, h20, sh48]
    refine gE _ _ (push2B hT3 hC hH hlim hlc ha hV (by rw [n3]) ?_ ?_ rfl ?_ hRS rfl h8 ?_ rfl hSB
      (hX3.mono (by unfold cT5 cA5; omega)) hlb hPL rfl ?_)
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rdm; rw [MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [WalkT.g2_get hT3.st hlim hlc ha (by tn), hT3.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [h480]
  · obtain ⟨hT, hb, -, hT3, n3⟩ := hX.down
    have e := congrArg BitVec.toNat hc
    rw [h20, hT.wc] at e
    unfold GwPB GwP
    refine ⟨⟨rfl, rfl, hT3, hb.mono (by rw [n3])⟩, hX3, ?_,
      hfit _ (cA5 + cGr5 + cC5 + cMl5) _ (by have := hX3.nx; omega) (by unfold cT5; omega)⟩
    rw [← e]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  iterate 12 wside2
  · obtain ⟨-, -, hV, -, n3⟩ := hX.down
    unfold GwQB GwQ at hret1_16
    obtain ⟨⟨⟨c', q', hT1, hlc1⟩, -, hk1⟩, hXg⟩ := hret1_16
    have hn1 := hret1_14.1
    rw [n3] at hn1
    have ha : m1.getMem (top + 18446744073709551328#64) + (R .x20 <<< 5 + R .x20 <<< 4) =
        q' + BitVec.ofNat 64 (48 * (l + 1#64).toNat) := by rw [hT1.wq, h20, sh48]
    rw [hT1.wq] at hXg
    refine gE _ _ (push2B hT1 hC hH hlim hlc1 ha hV hn1 ?_ ?_ ?_ ?_ hRS rfl h8 ?_ rfl hSB
      (hXg.mono (by unfold cT5 cA5; omega)) hlb hPL rfl ?_)
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn)]; rdm; rw [MachineState.getMem_setMem_eq]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq]
    · rw [WalkT.g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · simp only [Tactic.rf]
      rw [WalkT.g2_get hT1.st hlim hlc1 ha (by tn), hT1.w70]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    · rw [hk1 _ (by tn) (by tn) (by tn), MachineState.getMem_setMem_eq, h480]

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.fin524X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.fin524X

/-- info: 'Rv64mc.Proof.WalkB.push2B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.push2B

/-- info: 'Rv64mc.Proof.WalkB.d2bB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.d2bB
