/-
  Rv64mc.Proof.Bus.BusBalW.Head.C1

  From the claims' closure (instruction 164) of `verify_bus_balance` to the third claim (instruction 182), with values:
  `BusBalT.cl1_ok`'s steps over `try_map`'s and `From`'s functional contracts, from `SF` to `C1F` (`C1Inv`, `B3`, the
  head's values in the frame `VF` with the run from there, the first two claims at `sp + 0x1f8` (`CV`), the head's
  buffers apart from the claims' buffer (`VAp`: allocated before `From`'s fresh buffer), the point's buffer
  allocated). `VF.keepO`: `VF` kept outside a range of the heap.

  ## Main definitions

  * `VF`, `C1F`

  ## Main results

  * `VF.keep`, `VF.keepO`, `SE.take`, `cl1_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Ap

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx SInv C1Inv FSlot TmPre TmPost FrPre FrPost FR slot_al bs_slot next_slot
  bl3_keep copy_vecT)
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **The head's values `v` in the frame**: the weights at `sp + 0x1c8`, `beta`'s limbs at `sp + 0x100`, `sp + 0xf8`,
    the point by its words `sp + 0xf0`, `sp + 0xe8`, the tree values by `sp + 0xe0`, `sp + 0xa0`, `memory` at
    `sp + 0x1e0`, `memory_final`'s limbs at `sp + 0xc8`, `sp + 0xd0`, `bytecode_final`'s at `sp + 0xb8`, `sp + 0xc0`;
    each buffer none or allocated. -/
def VF (env : Env) (top : Word) (M : MachineState) (v : V1) : Prop :=
  VE env M (top + 18446744073709550920#64) v.weights ∧
    M.getMem (top + 18446744073709550720#64) = (Model.limbs v.beta).1 ∧
    M.getMem (top + 18446744073709550712#64) = (Model.limbs v.beta).2 ∧
    SE env M (M.getMem (top + 18446744073709550704#64)) (M.getMem (top + 18446744073709550696#64)) v.point ∧
    SE env M (M.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709550624#64)) v.treeValues ∧
    VE env M (top + 18446744073709550944#64) v.memory ∧
    M.getMem (top + 18446744073709550664#64) = (Model.limbs v.memoryFinal).1 ∧
    M.getMem (top + 18446744073709550672#64) = (Model.limbs v.memoryFinal).2 ∧
    M.getMem (top + 18446744073709550648#64) = (Model.limbs v.bytecodeFinal).1 ∧
    M.getMem (top + 18446744073709550656#64) = (Model.limbs v.bytecodeFinal).2

variable {env : Env} {top : Word} {M X : MachineState} {lo hi : Nat}

/-- **`VF` kept** by a memory agreeing on `[sp + 0xa0, sp + 0x108)` and `[sp + 0x1c8, sp + 0x1f8)` and on the heap
    below `NEXT`, `NEXT` no lower. -/
theorem VF.keep {v : V1} (h : VF env top M v) (hlim : 1152 ≤ top.toNat)
    (k1 : FR (top.toNat - 1152 + 160) (top.toNat - 1152 + 264) M X)
    (k2 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 504) M X) (hh : HB env M X) : VF env top X v := by
  obtain ⟨hw, b1, b2, hp, ht, hm, f1, f2, g1, g2⟩ := h
  have := top.isLt
  have eW : (top + 18446744073709550920#64).toNat = top.toNat - 1152 + 456 := by tn
  have eM : (top + 18446744073709550944#64).toNat = top.toNat - 1152 + 480 := by tn
  refine ⟨hw.keep (by omega) (fun x h1 h2 => k2 x (by omega) (by omega)) hh, by rw [k1 _ (by tn) (by tn)]; exact b1,
    by rw [k1 _ (by tn) (by tn)]; exact b2, ?_, ?_, hm.keep (by omega) (fun x h1 h2 => k2 x (by omega) (by omega)) hh,
    by rw [k1 _ (by tn) (by tn)]; exact f1, by rw [k1 _ (by tn) (by tn)]; exact f2,
    by rw [k1 _ (by tn) (by tn)]; exact g1, by rw [k1 _ (by tn) (by tn)]; exact g2⟩
  · rw [k1 _ (by tn) (by tn), k1 (top + 18446744073709550696#64) (by tn) (by tn)]; exact hp.keep hh
  · rw [k1 _ (by tn) (by tn), k1 (top + 18446744073709550624#64) (by tn) (by tn)]; exact ht.keep hh

/-- **The head's values kept by `HO`**: `VF.keep` with the frame's words read and the buffers `Ap`. -/
theorem VF.keepO {v : V1} {a : Arg} (h : VF env top M v) (hA : VAp a top M v lo hi) (hlim : 1152 ≤ top.toNat)
    (k0 : X.getMem (top + 18446744073709550624#64) = M.getMem (top + 18446744073709550624#64))
    (k1 : FR (top.toNat - 1152 + 184) (top.toNat - 1152 + 264) M X)
    (k2 : FR (top.toNat - 1152 + 456) (top.toNat - 1152 + 504) M X) (hh : HO env lo hi M X) : VF env top X v := by
  obtain ⟨hw, b1, b2, hp, ht, hm, f1, f2, g1, g2⟩ := h
  obtain ⟨a1, a2, a3, a4, -⟩ := hA
  have := top.isLt
  have eW : (top + 18446744073709550920#64).toNat = top.toNat - 1152 + 456 := by tn
  have eM : (top + 18446744073709550944#64).toNat = top.toNat - 1152 + 480 := by tn
  refine ⟨hw.keepO (by omega) (fun x h1 h2 => k2 x (by omega) (by omega)) a1 hh, by rw [k1 _ (by tn) (by tn)]; exact b1,
    by rw [k1 _ (by tn) (by tn)]; exact b2, ?_, ?_,
    hm.keepO (by omega) (fun x h1 h2 => k2 x (by omega) (by omega)) a4 hh,
    by rw [k1 _ (by tn) (by tn)]; exact f1, by rw [k1 _ (by tn) (by tn)]; exact f2,
    by rw [k1 _ (by tn) (by tn)]; exact g1, by rw [k1 _ (by tn) (by tn)]; exact g2⟩
  · rw [k1 _ (by tn) (by tn), k1 (top + 18446744073709550696#64) (by tn) (by tn)]; exact hp.keepO a2 hh
  · rw [k1 _ (by tn) (by tn), k0]; exact ht.keepO a3 hh

/-- **A prefix of a slice.** -/
theorem SE.take {q n : Word} {xs : List E} (h : SE env M q n xs) {k : Nat} (hk : k ≤ xs.length) :
    SE env M q (BitVec.ofNat 64 k) (xs.take k) := by
  obtain ⟨⟨-, hE⟩, hL⟩ := h
  have hl : (xs.take k).length = k := by rw [List.length_take]; omega
  refine ⟨⟨by rw [List.length_map, hl], by rw [List.map_take]; exact Runtime.EBufW.take hE k⟩, ?_⟩
  rw [hl]
  rcases hL with h0 | h0
  · exact .inl (by omega)
  · exact .inr (by unfold Env.Live at h0 ⊢; omega)

/-- A write in `[top + c, top + c + n)` lies in the frame. -/
theorem out_fr {top c x : Word} {n : Nat} (hlim : 1152 ≤ top.toNat) (hc1 : 18446744073709550464 ≤ c.toNat)
    (hc2 : c.toNat + n ≤ 18446744073709551616)
    (h : (top + c).toNat ≤ x.toNat ∧ x.toNat < (top + c).toNat + n) :
    (top + 18446744073709550464#64).toNat ≤ x.toNat ∧ x.toNat < top.toNat := by
  have := top.isLt
  have := c.isLt
  rw [BitVec.toNat_add] at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **At the third claim with values** (instruction 182): `C1Inv`, `B3`, the head's values `VF` and the run from
    there, the first two claims (`memory`'s columns at the point's first `log_memory` coordinates) at `sp + 0x1f8`
    with their points apart from their buffer (`CV`), the head's buffers apart from it (`VAp`), the point's buffer
    allocated. -/
def C1F (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  C1Inv env ret top regs m R M ∧ B3 env a top M ∧ ∃ (v : V1) (tc : Model.TState),
    a.G = (fromShare a.l a.bc v).run tc ∧ TrF env a regs M tc ∧ VF env top M v ∧
    CV env top M (TryMapW.claimsOf (v.point.take a.l.logMemory) v.memory) ∧
    VAp a top M v (vecPtr M (top + 18446744073709550968#64)).toNat
      ((vecPtr M (top + 18446744073709550968#64)).toNat + 48 * (vecCap M (top + 18446744073709550968#64)).toNat) ∧
    env.Live M (M.getMem (top + 18446744073709550704#64)) (16 * v.point.length)

set_option hygiene false in
/-- `HB` across the frame stores, `NEXT` of their base at most the heap's end (`hn`). -/
local macro "hbs" hn:term : tactic => `(tactic| (
  repeat (first | refine HB.slot ?_ hlim (by decide) (by first | exact $hn | (nxf; exact $hn)) | exact HB.refl)))

set_option hygiene false in
/-- `TrK` across the frame stores, `NEXT` of their base at most the heap's end (`hn`). -/
local macro "trks" hn:term : tactic => `(tactic| (
  repeat (first | refine trK_slot ?_ hlim (by decide) (by first | exact $hn | (nxf; exact $hn)) | exact TrK.refl)))

set_option hygiene false in
/-- `BaseM` through the frame stores after `b`. -/
local macro "bss" b:term : tactic => `(tactic| (
  repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
  exact $b))

set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **From the claims' closure to the third claim, with values**: `try_map`, `From`, `C1F`. -/
theorem cl1_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needF : Nat} (hnT : 1152 + needT ≤ need) (hnF : 1152 + needF ≤ need)
    (htm : TryMapW.FnT env p L.tryMapNeverShortCircuitCH2be087e3.idx needT)
    (hfr : ClaimsFromW.FnT env p L.«from».idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, C1F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  rintro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe⟩, hB3, v,
    tc, hG, hTr, hWV, hb1, hb2, hP, hTv, hMm, hf1, hf2, hx12, hx11, hPL⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have h1152 : 1152 ≤ top.toNat := by omega
  have hLa := hA.1.1.2.1
  have hx19 : m.getMem (regs .x11 + 152#64) = BitVec.ofNat 64 a.l.logMemory := by
    have := hLa.logMemory
    simpa only [Layouts.Layout.log_memory] using this
  have hlm : (m.getMem (regs .x11 + 152#64)).toNat = a.l.logMemory := by
    have := hLa.logMemory
    simp only [Layouts.Layout.log_memory] at this
    rw [this, BitVec.toNat_ofNat]; have := hLa.logMemory_lt; omega
  have hpl : a.l.logMemory ≤ v.point.length := by
    have e := hP.1.1
    have h1 := hPt.2.1
    have h2 := hP.1.2.1
    simp only [List.length_map, Layouts.E.byteSize] at h2
    rw [e, BitVec.toNat_ofNat, hlm] at h1
    simp only [List.length_map] at h1
    omega
  have htm' := tm_sealedF (ret := ret) htm hC.tO hlim hW.top_le (v.point.take a.l.logMemory) v.memory
  have hfr' := fr_sealedF (ret := ret) hfr hC.tO hlim hW.top_le ⟨0, v.point.take a.l.logMemory, v.memory.getD 0 0⟩
    ⟨1, v.point.take a.l.logMemory, v.memory.getD 1 0⟩
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hV := PLift.up (And.intro hB3 (And.intro hG (And.intro hTr (And.intro hWV (And.intro hb1 (And.intro hb2
    (And.intro hP (And.intro hTv (And.intro hMm (And.intro hf1 (And.intro hf2 (And.intro hx12
      (And.intro hx11 hPL)))))))))))))
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hB3 hG hTr hWV hb1 hb2 hP hTv hMm
    hf1 hf2 hx12 hx11 hPL hA
  rv_introT hR
  rv_symT hp stop [364] with [hL, hlim] using [htm', hfr']
  · unfold TmPreF
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -, hMe⟩ := hX.down
    obtain ⟨-, -, -, -, -, -, hP, -, hMm, -⟩ := hV.down
    refine ⟨?_, ?_, ?_⟩
    · unfold TmPre FSlot
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_,
        ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_, ?_⟩
      · rw [hY.down.1]
        exact (Runtime.DropSliceT.BufT.of_le hb (by omega)).mono (by nxf; exact Nat.le_refl _)
      · exact (((((((FR.refl (a := top.toNat - 1152 + 480) (b := top.toNat - 1152 + 504)).set (by tn)).set
          (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn) |>.vecT hMe
          (by nxf; exact Nat.le_refl _) (by tn) (by tn)
      · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
        exact hB
    · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      refine (SE.keep (M := M) ?_ (by hbs hnM)).1
      rw [hY.down.1, hx19]
      exact hP.take hpl
    · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      have h := VE.toSE hMm
      simp only [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at h
      exact (SE.keep h (by hbs hnM)).1
  · have t1 := hret1_16
    unfold TmPostF at t1
    unfold FrPreF FrPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at t1 ⊢
    have t2 := t1.1
    unfold TmPost at t2
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, t2.1⟩, t1.2⟩
  · have t1 := hret1_16
    have t2 := hret2_16
    unfold TmPostF at t1
    unfold FrPostF at t2
    obtain ⟨t1, hA1⟩ := t1
    obtain ⟨t2, hCl⟩ := t2
    unfold TmPost at t1
    unfold FrPost at t2
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at t1 t2 hCl
    obtain ⟨hB1, hF1, hK1, hT0, hT1⟩ := t1
    obtain ⟨hB2, hF2, hK2, hV2, hl2, hfr2, hby⟩ := t2
    obtain ⟨hB, hL3, hWv, hWl, ⟨hpv, h19', h18'⟩, ⟨c, hva⟩, hMe⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    obtain ⟨hB3, hG, hTr, hWV, hb1, hb2, hP, hTv, hMm, hf1, hf2, hx12, hx11, hPL⟩ := hV.down
    have hC := hCX.down
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have ns : (env.next M).toNat ≤ (env.next m1).toNat := by
      have e : env.next (((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64)) = env.next M := by nxf
      rw [e] at n1; exact n1
    have nM : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kA : ∀ lo hi : Nat, top.toNat - 1152 + 216 ≤ lo → hi ≤ top.toNat - 1152 + 504 → FR lo hi M m2 :=
      fun lo hi ha hb => ((((((((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set
        (by tn)).set (by tn)).fk hF1 (by omega) (by omega) (.inl (by tn))).fk hF2 (by omega) (by omega)
        (.inl (by tn))
    have kV : m2.getMem (top + 18446744073709550624#64) = R .x9 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have kb1 : m2.getMem (top + 18446744073709550648#64) = R .x12 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have kb2 : m2.getMem (top + 18446744073709550656#64) = R .x11 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have rd : ∀ c : Word, top.toNat - 1152 + 216 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 1152 + 248 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => kA _ _ (Nat.le_refl _) (by omega) _ h1 h2
    have p0 := rd 18446744073709550680#64 (by tn) (by tn)
    have p1 := rd 18446744073709550704#64 (by tn) (by tn)
    have p2 := rd 18446744073709550696#64 (by tn) (by tn)
    have p3 := rd 18446744073709550688#64 (by tn) (by tn)
    have hb2' := Layout.FormReprT.vecT_buf hV2
    rw [hl2] at hb2'
    obtain ⟨hq1, hq2, hq3⟩ := hb2'.1.resolve_left (by decide)
    unfold Env.Live at hq2
    have hbM2 : HB env M m2 := (HB.trans (M := M) (by hbs hnM)
      (hb_call hC (by omega) (by bss hB) hB1 hK1 hret1_14.1)).trans (hb_call hC (by omega) hB1 hB2 hK2 n2)
    have hsp : env.heapEnd.toNat ≤ (top + 18446744073709550464#64).toNat := by have := env.layout; tn
    have hk2 : TrK env top M m2 := by
      refine TrK.trans (TrK.trans (by trks hnM) (trK_call keep1_2 hret1_14.1 (by nxf; exact hnM) hsp (by tn)
        fun x h => ?_)) (trK_call keep2_2 n2 hB1.1.1.2.1 hsp (by tn) fun x h => ?_)
      · simp only [InRange, Layouts.ColumnClaim.byteSize] at h
        exact out_fr h1152 (by decide) (by decide) h
      · simp only [SretVecOut, InRange, Layouts.Vec.byteSize, updReg, Tactic.rf_get_x10, reduceCtorEq,
          ite_false] at h
        exact out_fr h1152 (by decide) (by decide) h
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, p1.symm, hB2,
      bl3_keep hL3 (kA _ _ (by omega) (by omega)) nM hlim,
      (kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).vecT hWv nM (by tn) (by tn),
      by rw [(kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).len
        (Layout.FormReprT.vecT_lt hWv) (by tn) (by tn)]; exact hWl,
      ⟨by rw [p0, p1, p2]; exact hpv.mono nM, by rw [p2]; exact h19', by rw [p2]; exact h18'⟩,
      ⟨c, by rw [p3, kV]; exact hva.mono nM⟩,
      (kA (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (by omega) (by omega)).vecT hMe nM (by tn) (by tn),
      ⟨hV2, fun j hj => ?_⟩, hl2, by have := hfr2.1; omega⟩, ?_, v, tc, hG, ?_, ?_, ?_, ?_, ?_⟩
    · have e2 : (2#64).toNat = 2 := rfl
      rw [hl2, e2] at hj
      rw [e2] at hq2
      have hT : Runtime.VecReprT.VecT env m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) 16 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simpa using hT0
        · exact hT1
      have hlay := env.layout
      have hhe := env.heapEnd.isLt
      have := hfr2.1
      have := hfr2.2
      have := hB2.1.1.2.1
      have := hW.next_ge
      have := hn0
      have e48 : (vecPtr m2 (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat =
          (vecPtr m2 (top + 18446744073709550968#64)).toNat + 48 * j := toNat_add_ofNat (by omega)
      exact copy_vecT hby hq3 (slot_al h16 (by decide)) (by omega) (by omega) (by omega) (by tn) hT
        (.inl ⟨by omega, by omega⟩) n2
    · exact b3_keep hB3 (by omega) (fun x h1 h2 => kA _ _ (by omega) (by omega) x h1 h2) hbM2.1 hbM2.2
    · exact ⟨tr_step hAX.down hx2 hC (by omega) hB hTr.1 hk2, hTr.2⟩
    · have eW : (top + 18446744073709550920#64).toNat = top.toNat - 1152 + 456 := by tn
      have eM : (top + 18446744073709550944#64).toNat = top.toNat - 1152 + 480 := by tn
      have kf1 : m2.getMem (top + 18446744073709550664#64) = M.getMem (top + 18446744073709550664#64) := by
        rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
        simp (disch := decide) only [Transcript.getMem_setMem_off]
      have kf2 : m2.getMem (top + 18446744073709550672#64) = M.getMem (top + 18446744073709550672#64) := by
        rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
        simp (disch := decide) only [Transcript.getMem_setMem_off]
      have kB := kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨hWV.keep (by omega) (fun x h1 h2 => kB x (by omega) (by omega)) hbM2,
        by rw [kB _ (by tn) (by tn)]; exact hb1, by rw [kB _ (by tn) (by tn)]; exact hb2, ?_, ?_,
        hMm.keep (by omega) (fun x h1 h2 => kB x (by omega) (by omega)) hbM2,
        by rw [kf1]; exact hf1, by rw [kf2]; exact hf2, by rw [kb1]; exact hx12, by rw [kb2]; exact hx11⟩
      · rw [p1, p2]; exact hP.keep hbM2
      · rw [p3, kV]; exact hTv.keep hbM2
    · obtain ⟨ptr, cap, hv, -⟩ := hCl
      obtain ⟨hf1', hf3', hc63'⟩ := vecT_full hV2 (by rw [hl2]; decide)
      have hle := hV2.2.2
      rw [hl2] at hle
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hA1
      have hlay := env.layout
      have := hfr2.1
      refine ⟨by rw [hl2]; rfl, hle, by omega, by omega, fun j hj => ⟨?_, ?_⟩⟩
      · rw [← hv.ptr_eq] at hv
        have h1 := hv.elems j hj
        simp only [Layouts.ColumnClaim.byteSize] at h1
        exact h1
      · have e2 : (2#64).toNat = 2 := rfl
        have hj2 : j < 2 := hj
        have hs8 : (top + 18446744073709551176#64).toNat % 8 = 0 := slot_al h16 (by decide)
        have es : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
        have hcp : vecPtr m2 (vecPtr m2 (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)) =
            vecPtr m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) := by
          have hw := ClaimsFromW.word_copy (n := 96) (o := 48 * j + 8) hby hq3 hs8 (by omega) (by omega)
            (by omega) (by omega)
          generalize vecPtr m2 (top + 18446744073709550968#64) = P at hw ⊢
          rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.add_assoc,
            ← BitVec.ofNat_add]
          exact hw
        have hc1 := cc_pt (hA1 j (by simp only [TryMapW.claimsOf, List.length_cons, List.length_nil]; omega))
        unfold ClAp Ap
        rw [hcp]
        simp only [Layouts.ColumnClaim.byteSize] at hc1
        omega
    · have hlo : (env.next M).toNat ≤ (vecPtr m2 (top + 18446744073709550968#64)).toNat := by
        have := hfr2.1; omega
      exact VAp.keep (M := M) ⟨Ap.of_liveE hWV.2 hlo, Ap.of_liveE hP.2 hlo, Ap.of_liveE hTv.2 hlo,
        Ap.of_liveE hMm.2 hlo, fun j hj => ⟨Ap.of_liveE (hB3 j hj).2.2.2.2.1 hlo,
          Ap.of_liveE (hB3 j hj).2.2.2.2.2 hlo⟩⟩ h1152
        (kA _ _ (by omega) (by omega)) (kA _ _ (by omega) (by omega)) (kA _ _ (by omega) (by omega))
    · rw [p1]; unfold Env.Live at hPL ⊢; omega

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.cl1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.cl1_okF
