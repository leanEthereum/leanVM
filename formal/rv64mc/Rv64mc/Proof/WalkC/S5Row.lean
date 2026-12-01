/-
  Rv64mc.Proof.WalkC.S5Row

  Row `k`'s reserve and the inner loop's setup in `walk`'s combined part `S5C` (template labels 372 to 381 and 338
  to 346), `WalkB.rsB` and `WalkB.piB` re-run with the functional fact carried. The reserve moves the claims into a
  fresh buffer: a claim's words read at its new place as at its old one (`ccAt_reloc`), so the claims, robust to
  the old buffer's spare capacity, are robust to the new one's (`CCsS.grow`). The setup stores only into the frame
  apart from `PW`.

  ## Main results

  * `ccAt_reloc`, `CCsS.grow`, `rsC`, `piC`
-/

import Rv64mc.Proof.WalkC.S5Head

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS RowI IInv sh48)
open Rv64mc.Proof.WalkW (InvW CCs KS)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (CtxB RowIB IInvB SB5 XL5 cb5 cR5 room5 wPre5 wPre5_le wPre5_succ wOf_pos rowsW_words ga_le
  ga_at grown_word)
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A column claim moved**: its six words read at `a'` in `Y` as at `a` in `M`, its point's elements kept. -/
theorem ccAt_reloc {M Y : MachineState} {a a' : Word} {cl : ColumnClaim} (h : ColumnClaimAt env M a cl)
    (hw : ∀ o, o < 48 → o % 8 = 0 → Y.getMem (a' + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o))
    (hp : Keeps M Y (vecPtr M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point)) (16 * cl.point.length))
    (hn : (env.next M).toNat ≤ (env.next Y).toNat) : ColumnClaimAt env Y a' cl := by
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  have a0 : ∀ x : Word, x + BitVec.ofNat 64 Layouts.ColumnClaim.point = x := fun x => BitVec.add_zero x
  rw [a0] at hv h4 hp
  have e0 : Y.getMem a' = M.getMem a := by
    have := hw 0 (by decide) (by decide); rwa [BitVec.add_zero, BitVec.add_zero] at this
  have ep : vecPtr Y a' = vecPtr M a := hw 8 (by decide) (by decide)
  refine ⟨(hw 24 (by decide) (by decide)).trans h1, h2, ⟨cap, ?_⟩, ?_, ?_⟩
  · rw [a0, ep]
    refine ⟨ep, ?_, (hw 16 (by decide) (by decide)).trans hv.len_eq, hv.len_le, hv.cap_lt, ?_⟩
    · have := hv.cap_eq
      unfold vecCap at this ⊢
      rw [show Layouts.Vec.cap = 0 from rfl, BitVec.add_zero] at this ⊢
      rw [e0]; exact this
    · rw [← hv.ptr_eq] at hp ⊢
      exact hv.elems.keep (by rw [List.length_map]; exact hp)
  · rw [a0, ep]; unfold Env.Live at h4 ⊢; omega
  · simp only [EAt, Layouts.ColumnClaim.value, Layouts.E.c0, Layouts.E.c1] at h5 ⊢
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at h5 ⊢
    rw [hw _ (by decide) (by decide), hw _ (by decide) (by decide)]
    exact h5

/-- **The claims robust to a grown buffer's spare capacity**: their words copied into a fresh buffer of capacity `c'`
    at `q'`, the memory below `NEXT`, at and above `top` and on `PW` kept. -/
theorem CCsS.grow {top : Word} {M X : MachineState} {c q l c' q' : Word} {cs : List ColumnClaim}
    (h : CCsS env top M c q l cs) (hl' : l.toNat ≤ c'.toNat) (hfr : env.Fresh M X q' (c'.toNat * 48))
    (hw : ∀ j, j < l.toNat → ∀ o, o < 48 → o % 8 = 0 → X.getMem (q' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o))
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) : CCsS env top X c' q' l cs := by
  intro Y hY
  have hc := h.self
  have hlen := ccs_len hc
  obtain ⟨hn, hb, ht, hp⟩ := hY
  obtain ⟨f1, f2⟩ := hfr
  have hnX := (env.next X).isLt
  refine ⟨⟨hc.1.1, fun k hk => ?_⟩, ?_⟩
  · have hcl := hc.1.2 k hk
    have h4 := hcl.2.2.2.1
    have hkl : k < l.toNat := by omega
    refine ccAt_reloc hcl (fun o ho ho8 => ?_) (fun b hb' => ?_) (by omega)
    · have e : (q' + BitVec.ofNat 64 (Layouts.ColumnClaim.byteSize * k) + BitVec.ofNat 64 o).toNat =
          q'.toNat + 48 * k + o := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by simp only [Layouts.ColumnClaim.byteSize]; omega)]
        simp only [Layouts.ColumnClaim.byteSize]; omega
      rw [hb _ (by rw [e]; omega) (by rw [e]; omega)]
      exact hw k hkl o ho ho8
    · unfold Env.Live at h4
      unfold InRange at hb'
      simp only [Layouts.E.byteSize] at h4
      rw [hb _ (by omega) (by omega)]
      exact hbel b (by omega)
  · unfold Env.Live; simp only [Layouts.ColumnClaim.byteSize]; omega

/-- **`FLw` across the reserve**: the claims moved to a fresh buffer. -/
theorem FLw.grow {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {Ms M X : MachineState}
    {c0 q0 rq rn c q l c' q' : Word} {cs : List (List E × List E) → List ColumnClaim}
    (h : FLw env bc pi pf top Ms c0 q0 rq rn cs c q l M) (hl' : l.toNat ≤ c'.toNat)
    (hfr : env.Fresh M X q' (c'.toNat * 48))
    (hw : ∀ j, j < l.toNat → ∀ o, o < 48 → o % 8 = 0 → X.getMem (q' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o))
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a)
    (hpw : ∀ b, PW top b → X.getMem b = M.getMem b) : FLw env bc pi pf top Ms c0 q0 rq rn cs c' q' l X := by
  obtain ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, hpm, hcc⟩ := h
  exact ⟨g, bus, evs, tk, hR, hgo, hbo, hsep, hel, fun b hb => (hpw b hb).trans (hpm b hb),
    hcc.grow hl' hfr hw hbel⟩

/-- **The column claims' reserve** (labels 372 to 381): `do_reserve_and_handle` for the row's values, to label 338
    with room for them, the claims moved. -/
theorem rsC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL) {k : Nat}
    (gP : Goes env p i Q ret top rest regs m 676
      (RowIC Ms c0 q0 rq rn La k (k + 1) (fun c l v => l.toNat + v.toNat ≤ c.toNat) bc pi pf)) :
    Goes env p i Q ret top rest regs m 744
      (RowIC Ms c0 q0 rq rn La k k (fun c l v => c.toNat < l.toNat + v.toNat) bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8,
    hP⟩, h20, hlb, hXL⟩, hF⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hst : env.Static M := hS.base.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have h48 : (48#64).toNat = 48 := rfl
  have h8' : (8#64).toNat = 8 := rfl
  have hcb := hS.cl.1
  have hc63 := hS.cl.2.2.1
  have hcl := hS.cl.2.1
  have hvn : (R .x24).toNat = Bus.BusBalB.wOf k := by rw [h24]; exact (rowsW_words hSB.rows hk6).2
  rw [hd8] at hlb hXL
  rw [hd0] at hXL
  unfold FL at hF
  rw [hc8, hd0, hd8] at hF
  have hroom : (env.next M).toNat + 1000000 ≤ env.heapEnd.toNat :=
    room5 hXL.nx hSB.nx hCB.fit (by have := wPre5_le (k := k) (by omega); omega) (by omega)
  have hlv : l.toNat + (R .x24).toNat ≤ 157 := by
    rw [hvn]; have := wPre5_succ hk6; have := wPre5_le (k := k + 1) (by omega); omega
  have hP' : c.toNat < l.toNat + (R .x24).toNat := hP
  clear hP
  have hX := PLift.up (And.intro hS (And.intro hXL hF))
  clear hS hXL hF
  rv_introT hR'
  rv_symT hp stop [676] with [hL, hlim] using [hdr]
  all_goals try simp only [rc, rp, hc8, hd0, h48, h8', Layouts.RawVecInner.byteSize]
  all_goals try (first
      | decide
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (right; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | exact hc63)
  · rcases hcb with h | h
    · exact .inl h
    · exact .inr h.2.1
  · exact hcb
  · rw [h18]; omega
  · rw [h18]; have := wOf_pos hk6; omega
  · rw [ga_at rfl rfl rfl rfl, hc8, h18]
    have := ga_le hP' hlv
    unfold cR5 at this
    omega
  have hga := ga_at (M := M) (r := updReg (Tactic.rf (R .x0) L.s19.hi (top + 18446744073709550352#64) (R .x3)
    (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551320#64) (R .x18) (R .x24) 8#64 48#64
    (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
    (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 1516#64)) rfl rfl rfl rfl
  rw [hga, hc8] at hret1_24
  simp only [rc, rp, hc8, hd0, h48] at hret1_16 hret1_17 hret1_18 hret1_21 hret1_22
  rw [h18] at hret1_16
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have e328 : (top + 18446744073709551320#64 + 8#64).toNat = top.toNat - 288 := by
    rw [BitVec.toNat_add, e320, BitVec.toNat_ofNat]; omega
  have ho : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s19.hi (top + 18446744073709550352#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551320#64) (R .x18) (R .x24) 8#64 48#64 (R .x15)
      (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27)
      (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 1516#64)) M a →
      a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288 := fun a ha => by
    rcases WalkT.growOut_at (b := top + 18446744073709551320#64) ha rfl with e | e <;> rw [e]
    · exact .inl e320
    · exact .inr e328
  obtain ⟨hS0, hXL, hF⟩ := hX.down
  obtain ⟨hS', rd⟩ := hS0.grow hC hH hlim htop hret1_14 hret1_25 hret1_15 ho
    (by omega) hret1_17 hret1_18 hret1_21 hret1_22
  have nw : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a.toNat ≠ top.toNat - 296 → a.toNat ≠ top.toNat - 288 →
      m1.getMem a = M.getMem a := fun a h1 h2 h3 => rd a h1 fun h => by rcases ho a h with e | e <;> omega
  have hnM1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hXL' : XL5 env top La (m1.getMem (top + 18446744073709551328#64)) l
      ((env.next Ms).toNat + (WalkB.cC5 * l.toNat + cR5 * (k + 1))) m1 := by
    refine hXL.grow ?_ (nw _ (by tn) (by tn) (by tn)) (fun k' hk' => nw _ ?_ ?_ ?_) fun j hj => ⟨?_, ?_⟩
    · have := hXL.nx
      rw [Nat.mul_succ]
      have : (2 * c.toNat + (R .x18).toNat + (R .x24).toNat + 8) * 48 + 7 ≤ cR5 := by
        rw [h18]; exact ga_le hP' hlv
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · exact grown_word hcb hret1_21 (by omega) hret1_18 (by omega) (by omega) rfl
    · exact grown_word hcb hret1_21 (by omega) hret1_18 (by omega) (by omega) rfl
  have e3d8 : m1.getMem (top + 18446744073709551336#64) = l := by rw [nw _ (by tn) (by tn) (by tn)]; exact hd8
  have hF' : FL env bc pi pf top Ms c0 q0 rq rn (fun evs => Model.tableClaimsRust (evs.take k)) m1 := by
    unfold FL
    rw [e3d8]
    refine hF.grow (by omega) hret1_17 (fun j hj o ho' ho8 => ?_) (fun a ha => ?_) (fun b hb => ?_)
    · exact grown_word hcb hret1_21 (by omega) hret1_18 (by omega) (by omega) ho8
    · refine hret1_14.getMem_below_next hnx ha fun h => ?_
      have hl := hW.top_le
      rcases ho a h with e | e <;> omega
    · unfold PW at hb
      exact nw b (by omega) (by omega) (by omega)
  refine gP _ _ ⟨⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, h24, h26, hv, _, _, l, hS', ?_, rfl, rfl, rfl, ?_,
    ?_⟩, h20, ?_, ?_⟩, hF'⟩
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h88
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h28
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h30
  · exact e3d8
  · exact e3d8
  · exact hret1_16
  · rw [e3d8]; exact hlb
  · rw [e3d8]; exact hXL'

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The inner loop's setup** (labels 338 to 346), to the inner loop's head with no value done. -/
theorem piC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bcL : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bcL) {k : Nat}
    (gI : ∀ c q l, Goes env p i Q ret top rest regs m 694 (IInvC Ms c0 q0 rq rn La k c q l
      (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40))) (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32))) 0
      bc pi pf)) :
    Goes env p i Q ret top rest regs m 676
      (RowIC Ms c0 q0 rq rn La k (k + 1) (fun c l v => l.toNat + v.toNat ≤ c.toNat) bc pi pf) := by
  intro R M ⟨⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8,
    hP⟩, h20, hlb, hXL⟩, hF⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  rw [hd0, hd8] at hXL
  rw [hd8] at hlb
  unfold FL at hF
  rw [hc8, hd0, hd8] at hF
  have hF' := hF.ks (WalkW.KS.st (a := top + 18446744073709550496#64) (v := R .x25) WalkW.KS.refl hnx hlim (by tn)
    (by tn) (by unfold PW; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  clear hF
  have hXL' := WalkB.XL5.frame (a := top + 18446744073709550496#64) (v := R .x25) hXL hS hlim (by tn) (by tn)
    (.inl (by tn))
  have hvn := (rowsW_words hSB.rows hk6).2
  have hX := PLift.up (And.intro hS (And.intro hXL' hF'))
  clear hS hXL hXL' hF'
  rv_introT hR'
  rv_symT hp stop [694] with [hlim]
  obtain ⟨hS, hXL, hF⟩ := hX.down
  obtain ⟨hB1, hB2⟩ := WalkT.rowB hRS hkn
  rw [← h24, ← h26] at hB2
  have hnl := (env.next Ms).isLt
  rcases hB2 with h0 | ⟨v1, v2, v3⟩
  · omega
  unfold Env.Live at v2
  have hsh4 : (R .x24 <<< 4).toNat = 16 * (R .x24).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have el : BitVec.ofNat 64 (l.toNat + 0) = l := by simp
  refine gI c q l _ _ ⟨⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, ?_, ?_, ?_, hB1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, hvn, hlb, ?_⟩, ⟨rfl, rfl⟩, by
      rw [el, show (fun evs : List (List E × List E) => Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take 0) =
        fun evs => Model.tableClaimsRust (evs.take k) from funext fun _ => by simp]
      exact hF⟩
  on_goal 13 => rw [el]; s5f; exact hS
  all_goals try simp (config := { decide := true }) only [← h24, ← h26, Tactic.rf, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
  · exact h88
  · exact h28
  · exact h30
  · exact v1
  · omega
  · exact v3
  · exact hv
  · exact hP
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [h18]
  · rw [sh48, h25, h18, Nat.add_zero]
  · exact hc8
  · exact hd0
  · exact h25
  · rw [Nat.add_zero]; exact h20
  · rw [el, Nat.add_zero]; exact hXL

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.rsC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.rsC

/-- info: 'Rv64mc.Proof.WalkC.piC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.piC
