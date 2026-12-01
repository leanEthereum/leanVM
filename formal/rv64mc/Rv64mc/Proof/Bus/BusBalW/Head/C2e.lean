/-
  Rv64mc.Proof.Bus.BusBalW.Head.C2e

  The two `index_mle`s with values (instructions 253 to 266) of `verify_bus_balance`: `BusBalT.pe_ok`'s steps over
  `index_mle`'s functional contract at the point's prefixes (`imF`), their results stored at `sp + 0x210` and
  `sp + 0x220`; from `PDF` to `C2InvFB` (`C2InvF` and the bus layouts' values, `b3_fb`). With `cl2_okF`, the second
  claims part whole: from `C1F` (instruction 182) to `C2InvFB` (instruction 266).

  ## Main results

  * `v1At_of`, `pe_okF`, `cl2_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C2d

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR C2Inv CMem next_slot cmem_keep claimsC_keep bs_slot base_none)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **`V1At` from `VF`** and the point's buffer allocated. -/
theorem v1At_of {env : Env} {top : Word} {M : MachineState} {v : V1} (h : VF env top M v)
    (hl : env.Live M (M.getMem (top + 18446744073709550704#64)) (16 * v.point.length)) : V1At env top M v :=
  ⟨h.1.1, h.2.1, h.2.2.1, ⟨h.2.2.2.1.1, hl, h.2.2.2.2.1.1⟩, h.2.2.2.2.2.1.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **The two `index_mle`s with values**, from `PDF` at instruction 253 to `C2InvFB` at 266. -/
theorem pe_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI : Nat} (hnI : 1152 + needI ≤ need)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, Mid.C2InvFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PDF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 506, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl⟩,
    v, tc, hXV⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hLa := hA.1.1.2.1
  have hlm : (m.getMem (regs .x11 + 152#64)).toNat = a.l.logMemory := by
    have := hLa.logMemory
    simp only [Layouts.Layout.log_memory] at this
    rw [this, BitVec.toNat_ofNat]; have := hLa.logMemory_lt; omega
  have hlb : (m.getMem (regs .x11 + 160#64)).toNat = a.l.logBytecode := by
    have := hLa.logBytecode
    simp only [Layouts.Layout.log_bytecode] at this
    rw [this, BitVec.toNat_ofNat]; have := hLa.logBytecode_lt; omega
  have hix' := imF hix v.point
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) :=
    ⟨h2, h8, h22, h23, h19, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (show CMem env top m M (regs .x11) from
    ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩) hCl))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hV := PLift.up hXV
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hL3 hWv hWl hPt hVa hMe hCl hXV hA
  rv_introT hR
  have hx19 : m.getMem (regs .x11 + 152#64) = BitVec.ofNat 64 a.l.logMemory := by
    have := hLa.logMemory
    simpa only [Layouts.Layout.log_memory] using this
  have hx18 : m.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 a.l.logBytecode := by
    have := hLa.logBytecode
    simpa only [Layouts.Layout.log_bytecode] using this
  have hP0 := hV.down.2.2.1.2.2.2.1
  have hplm : a.l.logMemory ≤ v.point.length := by
    have e := hP0.1.1
    have h1 := hX.down.2.1.2.2.2.1.2.1
    rw [e, BitVec.toNat_ofNat, hlm] at h1
    simp only [List.length_map] at h1
    omega
  have hplb : a.l.logBytecode ≤ v.point.length := by
    have e := hP0.1.1
    have h1 := hX.down.2.1.2.2.2.1.2.2
    rw [e, BitVec.toNat_ofNat, hlb] at h1
    simp only [List.length_map] at h1
    omega
  rv_symT hp stop [532] with [hL, hlim] using [hix']
  · rw [hlm, hx19]; exact (hP0.take hplm).1.1
  · rw [hlm]; exact (hP0.take hplm).1.2
  · obtain ⟨-, ⟨-, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -⟩, -⟩ := hX.down
    exact Multilinear.OwnSliceT.OwnSlice.of_bufT hb (by simp only [List.length_take]; omega) hnM
  · rw [hlb, hx18]; exact (hP0.take hplb).1.1
  · have hlay := env.layout
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have e1 : (top + 18446744073709550992#64).toNat = top.toNat - 624 := by tn
    have e2 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
    have hn1 := hret1_14.1
    have hh : HB env M ((MachineState.setMem m1 (top + 18446744073709550992#64)
        (Model.limbs (Model.indexMleRust (List.take (m.getMem (regs Reg.x11 + 152#64)).toNat v.point))).1).setMem
        (top + 18446744073709551000#64)
        (Model.limbs (Model.indexMleRust (List.take (m.getMem (regs Reg.x11 + 152#64)).toNat v.point))).2) :=
      ⟨by simp (disch := decide) only [next_slot hlim]; exact hn1, fun b hb => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)), keep1_2 b (.inl hb)]⟩
    rw [hlb]; exact ((hP0.take hplb).keep hh).1.2
  · obtain ⟨-, ⟨-, -, -, ⟨⟨hb, hl, -⟩, -, h18'⟩, -⟩, -⟩ := hX.down
    have hn1 := hret1_14.1
    exact Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono (by simp (disch := decide) only [next_slot hlim]; exact hn1))
      (by simp only [List.length_take]; omega) (by simp (disch := decide) only [next_slot hlim]; exact hret1_14.2.1)
  · obtain ⟨hB, hCm, hCl⟩ := hX.down
    set i1 := Model.limbs (Model.indexMleRust (List.take (m.getMem (regs Reg.x11 + 152#64)).toNat v.point)) with hi1
    set i2 := Model.limbs (Model.indexMleRust (List.take (m.getMem (regs Reg.x11 + 160#64)).toNat v.point)) with hi2
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    have hlay := env.layout
    have hO := hCX.down.tO
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have nh2 := hret2_14.2.1
    simp (disch := decide) only [next_slot hlim] at n2 nh2
    have hB1 := (base_none hO hB hlim hret1_14 hret1_18 hret1_15 keep1_1).1
    have hB1' := bs_slot hO hlim (c := 18446744073709551000#64) (v := i1.2) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709550992#64) (v := i1.1) (by decide) (by decide) hB1)
    have hB2 := (base_none hO hB1' hlim hret2_14 hret2_18 hret2_15 keep2_1).1
    have hB2' := bs_slot hO hlim (c := 18446744073709551016#64) (v := i2.2) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551008#64) (v := i2.1) (by decide) (by decide) hB2)
    have e1 : (top + 18446744073709550992#64).toNat = top.toNat - 624 := by tn
    have e2 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
    have e3 : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    have e4 : (top + 18446744073709551016#64).toNat = top.toNat - 600 := by tn
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have K : ∀ x : Word, (x.toNat < (env.next M).toNat ∨
        (top.toNat - 1152 ≤ x.toNat ∧ (x.toNat < top.toNat - 624 ∨ top.toNat - 592 ≤ x.toNat))) →
        ((MachineState.setMem m2 (top + 18446744073709551008#64) (i2.1)).setMem
          (top + 18446744073709551016#64) (i2.2)).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)),
        keep1_2 x (by rw [es]; omega)]
    have nF : (env.next M).toNat ≤ (env.next ((MachineState.setMem m2 (top + 18446744073709551008#64)
        (i2.1)).setMem (top + 18446744073709551016#64) (i2.2))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have kF : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 624 ∨ top.toNat - 592 ≤ a) → FR a b M _ :=
      fun a b ha hb x h1 h2 => K x (.inr ⟨by omega, by omega⟩)
    obtain ⟨hL3', hWv', hWl', hPt', hVa', hMe'⟩ := cmem_keep hCm hlim (kF _ _ (by omega) (.inl (by omega)))
      (kF _ _ (by omega) (.inl (by omega))) (kF _ _ (by omega) (.inl (by omega))) nF
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have hXV2 := hV.down.keepT hAX.down hx2 hCX.down hlim hB (kF _ _ (by omega) (.inl (by omega)))
      ⟨nF, fun b hb => K b (by rcases hb with hb | hb; exact .inl hb; exact .inr ⟨by omega, .inr (by omega)⟩)⟩
    obtain ⟨hG, hTr, hVF, hB3, hCV, -, hPL⟩ := hXV2
    have w2 : ∀ c : Word, ∀ w : Word, c = top + 18446744073709550992#64 ∨ c = top + 18446744073709551000#64 →
        ((MachineState.setMem m2 (top + 18446744073709551008#64) (i2.1)).setMem
          (top + 18446744073709551016#64) (i2.2)).getMem c =
          ((MachineState.setMem m1 (top + 18446744073709550992#64) (i1.1)).setMem
            (top + 18446744073709551000#64) (i1.2)).getMem c := fun c w hc => by
      rcases hc with rfl | rfl
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4, e1]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3, e1]; omega)),
          keep2_2 _ (by rw [es]; simp (disch := decide) only [next_slot hlim]; right; omega)]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4, e2]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3, e2]; omega)),
          keep2_2 _ (by rw [es]; simp (disch := decide) only [next_slot hlim]; right; omega)]
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, hB2', hL3', hWv', hWl', hPt', hVa', hMe',
      claimsC_keep hCl nF (fun b h3 h4 => K b (.inr ⟨by omega, by omega⟩)) fun b hb => K b (.inl hb)⟩, v, tc, hG,
      hTr, v1At_of hVF hPL, hCV.live,
      by rw [w2 _ 0 (.inl rfl), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2, e1]; omega)),
        MachineState.getMem_setMem_eq, hi1, hlm],
      by rw [w2 _ 0 (.inr rfl), MachineState.getMem_setMem_eq, hi1, hlm],
      by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4, e3]; omega)),
        MachineState.getMem_setMem_eq, hi2, hlb],
      by rw [MachineState.getMem_setMem_eq, hi2, hlb]⟩, b3_fb hB3⟩

/-- **The second claims part with values**, from `C1F` (instruction 182) to `C2InvFB` (instruction 266): the third
    and fourth claims pushed, the two `index_mle`s. -/
theorem cl2_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG needI : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hnI : 1152 + needI ≤ need) (hcc : ColumnClaimW.FnT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, Mid.C2InvFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C1F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩ :=
  pa_okF env a p i L hp hL hnC hnG hcc hgo hcm
    (pb_okF env a p i L hp hcm (by omega)
      (pc_okF env a p i L hp hL hnC hnG hcc hgo hcm
        (pd_okF env a p i L hp hcm (by omega)
          (pe_okF env a p i L hp hL hnI hix hcm hnext))))

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.cl2_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.cl2_okF
