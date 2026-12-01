/-
  Rv64mc.Proof.WalkT.S5IL

  The column claims' inner loop in `walk` (template labels 347 to 371), by `Total.loop` on row `k`'s values left: the
  value's two words read, the row's point cloned into `sp + 0x458` (`clSealed`), the clone, the column's offset and
  the value stored into the frame and as a claim at the claims' length (`St5.heap`, `push`), back to the head or, after
  the row's last value, on to the next row (label 321, `N321`).

  ## Main results

  * `il`
-/

import Rv64mc.Proof.WalkT.S5I

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.CloneT (CloneSpecT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `St5.heap` at an address equal to the claims' element `j`'s word `o`. -/
private theorem St5.heapAt {Ms : MachineState} {c0 q0 c q l v a : Word} {j : Nat} (o : Nat)
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hj : j < c.toNat) (hl : l.toNat ≤ j) (ho : o + 8 ≤ 48)
    (ha : a = q + BitVec.ofNat 64 (48 * j + o)) : St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  subst ha; exact h.heap hC hlim hj hl ho

/-- `St5` with a claim pushed at its length. -/
private theorem St5.push {Ms : MachineState} {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hl : l.toNat < c.toNat) (hv : VecT env M (q + BitVec.ofNat 64 (48 * l.toNat)) 16) :
    St5 env ret top regs m Ms c0 q0 M c q (l + 1#64) :=
  ⟨h.base, h.rel, WalkT.push h.cl hl hv, h.buf, h.ent⟩

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through the loop's stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- The claim's six stores and the frame's three, from the clone's state. -/
local macro "chain" : tactic => `(tactic| (
  refine St5.heapAt 0 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, Nat.add_zero])
  refine St5.heapAt 8 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 16 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 40 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 32 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 24 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  s5f; s5f; s5f; exact hS1))

/- One executor run through the clone and the nine stores, then the reads through the stores' chain, each store's
   address told apart by `omega`, together exceed the default heartbeats. -/
set_option maxHeartbeats 600000 in
set_option rv_sym.heap true in
/-- **The column claims' inner loop**, from its head: a claim pushed for each of row `k`'s values, then on to the
    next row. -/
theorem il (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need) (hcl : CloneSpecT env 16 p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) {k : Nat} {c q l0 vn vp : Word}
    (gN : Goes env p i Q ret top rest regs m 642 (N321 Ms c0 q0 rq rn k)) :
    ∀ n R M, (∃ t, n = vn.toNat - t ∧ IInv Ms c0 q0 rq rn k c q l0 vn vp t env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 694, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun n R M => ∃ t, n = vn.toNat - t ∧
    IInv Ms c0 q0 rq rn k c q l0 vn vp t env ret top regs m R M) fun n R M ⟨t, hn, hI⟩ ih => ?_
  obtain ⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, v1, v2, v3, hPt, ht, hlc, h26, h24, h18, h25, hS, hc8, hd0,
    h90⟩ := hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hna : 0xa0000000 + 8 ≤ env.stackLimit.toNat := by have := hW.nextAddr_ge; have := hlay.2.2.2; omega
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hst : env.Static M := hS.base.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hnMs := hS.rel.1
  have hcs := clSealed (ret := ret) (Ms := Ms) (c0 := c0) (q0 := q0) (c := c) (q := q)
    (l := BitVec.ofNat 64 (l0.toNat + t)) hcl hC hH hlim htop hal
  have hlv : l0.toNat + t < c.toNat := by omega
  have hl63 : (BitVec.ofNat 64 (l0.toNat + t)).toNat = l0.toNat + t := by
    have := hS.cl.2.2.1; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨w25, q1, q2, q3⟩ := hS.win (j := l0.toNat + t) (o := 0) hlv (by omega)
  rw [Nat.add_zero] at w25
  have e25 : (R .x25).toNat = q.toNat + 48 * (l0.toNat + t) := by rw [h25, w25]; omega
  have hnl := (env.next Ms).isLt
  have e26 : (R .x26).toNat = vp.toNat + 8 + 16 * t := by
    rw [h26, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e24 : (R .x24).toNat = vp.toNat + 8 + 16 * vn.toNat := by
    rw [h24, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨w27, r1, r2, r3, -⟩ := RowsS.word (k := k) (o := 0) hRS hS.rel hkn (by omega)
  simp only [Nat.add_zero] at w27
  have e27 : (R .x27).toNat = rq.toNat + 48 * k := by rw [h27, w27]
  have ehs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hX := PLift.up hS
  clear hS
  rv_introT hR'
  rv_symT hp stop [694, 642] with [hL, hlim] using [hcs]
  · have hS := hX.down
    unfold ClP
    obtain ⟨-, -, -, -, k8⟩ := RowsS.word (o := 8) hRS hS.rel hkn (by omega)
    obtain ⟨-, -, -, -, k16⟩ := RowsS.word (o := 16) hRS hS.rel hkn (by omega)
    refine ⟨rfl, rfl, ?_, hS⟩
    rw [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl,
      show ∀ (r : Reg → Word) v, updReg r .x1 v .x11 = r .x11 from fun _ _ => rfl]
    simp only [Tactic.rf]
    rw [h27, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, k8, k16]
    exact hPt.mono hnMs
  all_goals
    unfold ClQ at hret1_16
    obtain ⟨hS1, hV1, hk1⟩ := hret1_16
    have rdM : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat) →
        m1.getMem b = M.getMem b := fun b h1 h2 => hk1 b h1 fun h => by unfold InRange at h; rw [ehs] at h; omega
  · have hS := hX.down
    have ht1 : t + 1 < vn.toNat := Nat.lt_of_le_of_ne ht fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e26, e24]; simp only [BitVec.toNat_ofNat]; omega))
    have el : BitVec.ofNat 64 (l0.toNat + (t + 1)) = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      rw [← Nat.add_assoc, BitVec.ofNat_add]
    refine ih (n - 1) _ _ (by omega) ⟨t + 1, by omega, ⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, v1, v2, v3,
      hPt, ht1, hlc, ?_, h24, h18, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h88
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h28
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h30
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, e26]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, e25]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [el]
      refine St5.push ?_ (by rw [hl63]; omega) ?_
      · chain
      rw [hl63, ← h25]
      refine Layout.CloneFormsT.vecT_copy hV1 (.inl ⟨by rw [e25]; omega, by rw [e25]; omega⟩) (by rw [e25]; omega)
        ?_ ?_ ?_ ?_
      · unfold Env.next; rdm; exact Nat.le_refl _
      · rw [MachineState.getMem_setMem_eq]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hc8
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hd0
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h90
  · have hS := hX.down
    have ht1 : t + 1 = vn.toNat := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, e26, e24] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have el : l0 + vn = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have := hS.cl.2.2.1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine gN _ _ ⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, c, q, l0 + vn, ?_, h18, ?_, ?_, ?_, ?_⟩
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h88
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h28
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h30
    · rw [el]
      refine St5.push ?_ (by rw [hl63]; omega) ?_
      · chain
      rw [hl63, ← h25]
      refine Layout.CloneFormsT.vecT_copy hV1 (.inl ⟨by rw [e25]; omega, by rw [e25]; omega⟩) (by rw [e25]; omega)
        ?_ ?_ ?_ ?_
      · unfold Env.next; rdm; exact Nat.le_refl _
      · rw [MachineState.getMem_setMem_eq]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
    · simp only [Tactic.rf]; exact h90
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hc8
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hd0
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h90

end Rv64mc.Proof.WalkT
