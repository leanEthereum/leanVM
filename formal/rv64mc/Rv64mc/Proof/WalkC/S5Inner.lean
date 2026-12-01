/-
  Rv64mc.Proof.WalkC.S5Inner

  The column claims' inner loop of `walk`'s combined part `S5C` (template labels 347 to 371), `WalkB.ilB` re-run with
  the functional fact carried: from `IInvC` back to its head or on to `N321C`. Each pass clones row `k`'s point with
  `clone`'s combined contract (`clSealedC`: `WalkB.clSealedB`'s and track P13a's `CloneEFP.CloneSpecP`, finding F6),
  its source the row's point at the pass's memory (`row_at`, `row_words`), and the nine stores push the claim
  (`fl_push`), its value read from the row's values (`val_words`). After the row's last value, the claims are the first
  `k + 1` rows' (`tableClaims_succ`).

  `ilcC` states it as `S5Loop.ILC`, under `olC`'s `H5`, `RowsS` and `SB5`, and `s5bE` is `S5Loop.s5bC` with it: `S5C`'s
  prefix to label 382 with no inner-loop hypothesis.

  ## Main results

  * `back8`, `ilC`, `ilcC`, `s5bE`
-/

import Rv64mc.Proof.WalkC.S5InnerFL

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS IInv N321 ClP ClQ W5)
open Rv64mc.Proof.WalkW (Gh GhOk BusOk Rest Sep5 kPub)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (CtxB SB5 XL5 IInvB N321B ClPB ClQB chain9 chain9_get xl_chain heights_le cb5 cb5_le cC5 cR5
  room5 wPre5 wPre5_le wPre5_succ rowsW_words claimW)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `St5.heap` at an address equal to the claims' element `j`'s word `o`. -/
private theorem St5.heapAt {ret top : Word} {regs : Reg → Word} {m M : MachineState} {Ms : MachineState}
    {c0 q0 c q l v a : Word} {j : Nat} (o : Nat)
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hj : j < c.toNat) (hl : l.toNat ≤ j) (ho : o + 8 ≤ 48)
    (ha : a = q + BitVec.ofNat 64 (48 * j + o)) : St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  subst ha; exact h.heap hC hlim hj hl ho

/-- `St5` with a claim pushed at its length. -/
private theorem St5.push {ret top : Word} {regs : Reg → Word} {m M : MachineState} {Ms : MachineState}
    {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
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
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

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

/-- A value's first limb, eight bytes before the cursor `x + 8 + 16 t`. -/
theorem back8 {x : Word} {t : Nat} :
    x + BitVec.ofNat 64 (8 + 16 * t) + 18446744073709551608#64 = x + BitVec.ofNat 64 (16 * t) := by
  rw [BitVec.add_assoc]
  apply congrArg (x + ·)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod,
    show 8 + 16 * t + 18446744073709551608 % 2 ^ 64 = 16 * t + 2 ^ 64 by omega, Nat.add_mod_right]

/- One executor run through the clone and the nine stores, then the reads through the stores' chain, each store's
   address told apart by `omega`, and the functional fact's push, together exceed the default heartbeats; the limit
   is about 1.5 times the use measured with `#count_heartbeats` under `Elab.async false`. -/
set_option maxHeartbeats 1400000 in
set_option rv_sym.heap true in
/-- **The column claims' inner loop, functionally and with no abort**, from its head (`IInvC`): a claim pushed for
    each of row `k`'s values, row `k`'s claims after the first `k` rows', then on to the next row (`N321C`). -/
theorem ilC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hF6 : Runtime.CloneEFP.CloneSpecP env p L.clone.idx needC)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL) {k : Nat}
    {c q l0 vn vp : Word} (gN : Goes env p i Q ret top rest regs m 642 (N321C Ms c0 q0 rq rn La k bc pi pf)) :
    ∀ n R M, (∃ t, n = vn.toNat - t ∧ IInvC Ms c0 q0 rq rn La k c q l0 vn vp t bc pi pf env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 694, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun n R M => ∃ t, n = vn.toNat - t ∧
    IInvC Ms c0 q0 rq rn La k c q l0 vn vp t bc pi pf env ret top regs m R M) fun n R M ⟨t, hn, hI⟩ ih => ?_
  obtain ⟨hIB, ⟨hvn', hvp'⟩, hFL⟩ := hI
  obtain ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, v1, v2, v3, hPt, ht, hlc, h26, h24, h18, h25, hS, hc8, hd0,
    h90⟩, h20, hvn, hl0, hXL⟩ := hIB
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
  obtain ⟨g, bus, evs, tk, hR0, hgo, hbo, hsep, hel, hpm, hcc⟩ := hFL
  obtain ⟨hke, hrow⟩ := row_at (k := k) hsep hS.rel hpm hkn
  have hcs := clSealedC (ret := ret) (Ms := Ms) (c0 := c0) (q0 := q0) (c := c) (q := q)
    (l := BitVec.ofNat 64 (l0.toNat + t)) hcl hF6 hC hH hlim htop hal ((evs.getD k ([], [])).1.map Model.limbs)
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
  obtain ⟨w27, r1, r2, r3, -⟩ := WalkT.RowsS.word (k := k) (o := 0) hRS hS.rel hkn (by omega)
  simp only [Nat.add_zero] at w27
  have e27 : (R .x27).toNat = rq.toNat + 48 * k := by rw [h27, w27]
  have ehs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hOk := hSB.ok
  have hhk := (rowsW_words hSB.rows hk6).1
  have hh30 := heights_le hOk k
  have hlt157 : l0.toNat + t + 1 ≤ 157 := by
    have := wPre5_succ hk6; have := wPre5_le (k := k + 1) (by omega); omega
  have hroom : (env.next M).toNat + 1000000 ≤ env.heapEnd.toNat :=
    room5 hXL.nx hSB.nx hCB.fit (by omega) (by omega)
  have hX := PLift.up (And.intro hS hXL)
  have hZ := PLift.up (And.intro hR0 (And.intro hgo (And.intro hbo (And.intro hsep (And.intro hel (And.intro hpm
    (And.intro hcc (And.intro hke (And.intro hrow (And.intro hvn' hvp'))))))))))
  have hY := PLift.up (And.intro hvn (And.intro hl0 (And.intro hhk (And.intro hh30 (And.intro hlt157 hroom)))))
  clear hS hXL hvn hl0 hhk hh30 hlt157 hroom hR0 hgo hbo hsep hel hpm hcc hke hrow hvn' hvp'
  rv_introT hR'
  rv_symT hp stop [694, 642] with [hL, hlim] using [hcs]
  all_goals obtain ⟨hvn, hl0, hhk, hh30, hlt157, hroom⟩ := hY.down
  all_goals try (rw [inWindow_iff, BitVec.toNat_add, e27, BitVec.toNat_ofNat]; omega)
  · obtain ⟨hS, -⟩ := hX.down
    unfold ClPC ClPB ClP
    obtain ⟨-, -, -, -, k8⟩ := WalkT.RowsS.word (o := 8) hRS hS.rel hkn (by omega)
    obtain ⟨-, -, -, -, k16⟩ := WalkT.RowsS.word (o := 16) hRS hS.rel hkn (by omega)
    refine ⟨⟨⟨rfl, rfl, ?_, hS⟩, ?_, by unfold cC5; omega⟩, ?_⟩
    · rw [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl,
        show ∀ (r : Reg → Word) v, updReg r .x1 v .x11 = r .x11 from fun _ _ => rfl]
      simp only [Tactic.rf]
      rw [h27, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, k8, k16]
      exact hPt.mono hnMs
    · rw [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
      simp only [Tactic.rf]
      rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk]
      exact hh30
    · obtain ⟨-, -, -, -, -, -, -, -, hrow, -, -⟩ := hZ.down
      obtain ⟨hpE, hpL, hpLv, -, -⟩ := row_words hrow
      unfold Env.Live at hpLv
      have hnl := (env.next M).isLt
      refine Runtime.CloneEF.src_intro ?_ ?_ (.inr (.inl ?_)) <;>
        simp only [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl,
          show ∀ (r : Reg → Word) v, updReg r .x1 v .x11 = r .x11 from fun _ _ => rfl,
          show ∀ (r : Reg → Word) v, updReg r .x1 v .x10 = r .x10 from fun _ _ => rfl, Tactic.rf] <;>
        rw [h27]
      · exact hpE
      · rw [hpL, BitVec.toNat_ofNat, List.length_map]; exact Nat.mod_eq_of_lt (by omega)
      · rw [ehs, List.length_map]; omega
  all_goals
    unfold ClQC at hret1_16
    obtain ⟨hret1_16, hD⟩ := hret1_16
    unfold ClQB at hret1_16
    obtain ⟨hQ, hlen, hnx1, hbel⟩ := hret1_16
    unfold ClQ at hQ
    obtain ⟨hS1, hV1, hk1⟩ := hQ
    have rdM : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat) →
        m1.getMem b = M.getMem b := fun b h1 h2 => hk1 b h1 fun h => by unfold InRange at h; rw [ehs] at h; omega
    obtain ⟨hS, hXL⟩ := hX.down
    obtain ⟨-, -, -, -, k16⟩ := WalkT.RowsS.word (o := 16) hRS hS.rel hkn (by omega)
    have hXL1 : XL5 env top La q (BitVec.ofNat 64 (l0.toNat + t))
        ((env.next Ms).toNat + (cC5 * (l0.toNat + t + 1) + cR5 * (k + 1))) m1 := by
      refine hXL.keep ?_ (rdM _ (by tn) (.inl (by tn))) (fun k' hk' => rdM _ ?_ (.inl ?_)) fun j hj => ⟨?_, ?_⟩
      · have := hXL.nx; rw [Nat.mul_succ]; omega
      · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn,
          BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn,
          BitVec.toNat_ofNat]; omega
      · obtain ⟨e, b⟩ := claimW hS (o := 16) hj (by omega)
        exact hbel _ (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega)
      · obtain ⟨e, b⟩ := claimW hS (o := 24) hj (by omega)
        exact hbel _ (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega)
    clear hXL
    obtain ⟨hR0, hgo, hbo, hsep, hel, hpm, hcc, hke, hrow, hvn', hvp'⟩ := hZ.down
    obtain ⟨-, hpL, hpLv, hvE, hvL⟩ := row_words hrow
    obtain ⟨-, -, -, -, k32⟩ := WalkT.RowsS.word (o := 32) hRS hS.rel hkn (by omega)
    obtain ⟨-, -, -, -, k40⟩ := WalkT.RowsS.word (o := 40) hRS hS.rel hkn (by omega)
    rw [add_add] at hvE hvL
    rw [k32, ← hvp'] at hvE
    rw [k40, ← hvn'] at hvL
    have hnl := (env.next M).isLt
    have hnls := (env.next Ms).isLt
    unfold Env.Live at hpLv
    have hvlen : vn.toNat = (evs.getD k ([], [])).2.length := by
      have := hvE.1
      simp only [Layouts.E.byteSize, List.length_map] at this
      rw [hvL, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have ht' : t < (evs.getD k ([], [])).2.length := by omega
    obtain ⟨hw0, hw1⟩ := val_words hvE ht'
    have hlen1 : (vecLen m1 (top + 18446744073709551464#64)).toNat = (evs.getD k ([], [])).1.length := by
      rw [Runtime.VecHdrT.vecLen_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hlen, show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
      simp only [Tactic.rf]
      rw [h27, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hpL, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hv5 : M.getMem (R .x26 + 18446744073709551608#64) = (Model.limbs (evs.getD k ([], [])).2[t]).1 := by
      rw [← hw0, h26, back8]
    have hv6 : M.getMem (R .x26) = (Model.limbs (evs.getD k ([], [])).2[t]).2 := by
      rw [← hw1, h26, Nat.add_comm 8]
    have hpush := fl_push (x25 := R .x25) (v1 := R .x20) (v2 := M.getMem (R .x26 + 18446744073709551608#64))
      (v3 := M.getMem (R .x26)) (v7 := m1.getMem (top + 18446744073709551480#64))
      (v8 := m1.getMem (top + 18446744073709551472#64)) (v9 := m1.getMem (top + 18446744073709551464#64))
      hlim (by rw [hl63]; exact hlv) q2 (by rw [hl63]; exact h25) hret1_14.1
      (by have := cb5_le hk6; unfold cC5 at hnx1; omega) hbel hk1 hV1 hlen1 hD hk6 ht'
      (by have := cb5_le hk6; omega) h20 hv5 hv6
      (by rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by unfold vecPtr; simp only [Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd])
      (by unfold vecCap; simp only [Layouts.Vec.cap, add0]) hpm hcc
  · have ht1 : t + 1 < vn.toNat := Nat.lt_of_le_of_ne ht fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e26, e24]; simp only [BitVec.toNat_ofNat]; omega))
    have el : BitVec.ofNat 64 (l0.toNat + (t + 1)) = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      rw [← Nat.add_assoc, BitVec.ofNat_add]
    refine ih (n - 1) _ _ (by omega) ⟨t + 1, by omega, ⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, v1, v2, v3,
      hPt, ht1, hlc, ?_, h24, h18, ?_, ?_, ?_, ?_, ?_⟩, ?_, hvn, hl0, ?_⟩, (hZ.down.2.2.2.2.2.2.2.2.2), ?_⟩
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
    · simp only [Tactic.rf]
      rw [h20]
      apply BitVec.eq_of_toNat_eq
      have := cb5_le hk6
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [el]
      exact xl_chain (hXL1.mono (Nat.le_of_eq (by rw [Nat.add_assoc]))) hOk hlim hS1.base.1.1.2.1 (by rw [h25, hl63])
        (by rw [hl63]; have := (hS1.win (j := l0.toNat + t) (o := 0) hlv (by omega)).2.2.1; omega) hk6
        (by rw [← hvn]; exact ht)
        (by rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cb5_le hk6; omega)])
        (by rw [hlen, show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
            simp only [Tactic.rf]
            rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk])
    · rw [el]; exact ⟨g, bus, evs, tk, hR0, hgo, hbo, hsep, hel, hpush.1, hpush.2⟩
  · have ht1 : t + 1 = vn.toNat := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, e26, e24] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have el : l0 + vn = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have := hS.cl.2.2.1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine gN _ _ ⟨⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, c, q, l0 + vn, ?_, h18, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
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
    · simp only [Tactic.rf]
      rw [h18, el, BitVec.toNat_add, hl63]
      have := wPre5_succ hk6
      simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      rdm
      rw [rdM _ (by tn) (by left; tn), hd0, h18, el]
      have en : (BitVec.ofNat 64 (l0.toNat + t) + 1#64).toNat = l0.toNat + (t + 1) := by
        rw [BitVec.toNat_add, hl63]; simp only [BitVec.toNat_ofNat]; omega
      rw [en]
      exact xl_chain (hXL1.mono (Nat.le_of_eq (by rw [Nat.add_assoc]))) hOk hlim hS1.base.1.1.2.1 (by rw [h25, hl63])
        (by rw [hl63]; have := (hS1.win (j := l0.toNat + t) (o := 0) hlv (by omega)).2.2.1; omega) hk6
        (by rw [← hvn]; exact ht)
        (by rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cb5_le hk6; omega)])
        (by rw [hlen, show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
            simp only [Tactic.rf]
            rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk])
    · refine ⟨g, bus, evs, tk, hR0, hgo, hbo, hsep, hel, hpush.1, ?_⟩
      rdm
      rw [rdM (top + 18446744073709551320#64) (by tn) (by left; tn),
        rdM (top + 18446744073709551328#64) (by tn) (by left; tn), hc8, hd0]
      rw [h18, el, show Model.tableClaimsRust (List.take (k + 1) evs) =
        Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take (t + 1) by
          rw [tableClaims_succ hk6 hke, List.take_of_length_le (l := rowC k evs) (by rw [rowC_len]; omega)]]
      exact hpush.2

/-- **`ilC` as `ILC`**, under `olC`'s facts at the loop's first state. -/
theorem ilcC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hF6 : Runtime.CloneEFP.CloneSpecP env p L.clone.idx needC)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL) :
    ILC env p i Q ret top rest regs m bc pi pf Ms c0 q0 rq rn La :=
  fun _ _ _ _ _ _ gN => ilC p i L hp hL hnC hcl hF6 bc pi pf hstk hal hW hC hCB hH hRS hSB gN

/-- **`S5C` to label 382 with no inner-loop hypothesis**: `s5bC` with `ilcC`. -/
theorem s5bE (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needC : Nat} (hn : 1264 ≤ need) (hnR : 1264 + needR ≤ need) (hnC : 1264 + needC ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    (hF6 : Runtime.CloneEFP.CloneSpecP env p L.clone.idx needC)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf))
    (gC : ∀ (c0 q0 rq rn : Word) (Ms : MachineState) (La : Model.LayoutRust) (bcL : Model.BytecodeRust),
      H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top regs m Ms c0 q0 rq rn La bcL →
      Goes env p i Q ret top rest regs m 764 (I382C Ms c0 q0 rq rn La bc pi pf)) :
    Goes env p i Q ret top rest regs m 570 (I285C bc pi pf) :=
  s5aC p i L hp hn bc pi pf hstk hal hW hC g192 fun c0 q0 rq rn Ms La bcL hH hRS hSB R M h =>
    olC p i L hp hL hnR hdr bc pi pf hstk hal hW hC hCB hH hRS hSB
      (ilcC p i L hp hL hnC hcl hF6 bc pi pf hstk hal hW hC hCB hH hRS hSB)
      (gC c0 q0 rq rn Ms La bcL hH hRS hSB) _ R M ⟨0, rfl, h⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.ilC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.ilC

/-- info: 'Rv64mc.Proof.WalkC.s5bE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s5bE
