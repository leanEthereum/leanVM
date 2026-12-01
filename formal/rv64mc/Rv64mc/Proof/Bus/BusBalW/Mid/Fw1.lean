/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Fw1

  The framework closures (instructions 364 to 409) of `verify_bus_balance` with values: `BusBalT.fw1_ok`'s run over
  the calls' functional contracts (`gpF_sealed`: both `gpow`s' values; `fcF_sealed`: `frameworkRust` at the weights,
  `memory`, the two `index_mle`s and the share, the push side's at `gpow(0)` and counts `1`, the pull side's at
  `gpow(!(-1 << (log_bytecode & 63)))` and the two finals), from `BInvF` to `F1InvF`: the two fingerprints at
  `sp + 0x2d8`, `sp + 0x328`, the run from there `afterFw`.

  ## Main definitions

  * `AT`, `F1InvF`

  ## Main results

  * `at_set`, `at_call`, `fw1_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.FwCalls

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BInv F1Inv KR HK FR FSlot GpPre FcPre DtPost FcPost S5 S2 kr_mem bs_slot
  heap_keep next_slot slot_al)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  repeat (first | exact KR.refl | refine KR.setT ?_ ht (by decide) (by decide) (by decide)))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  repeat (first | exact fun _ _ => rfl | refine HK.setT ?_ hlim hnM (by decide)))

set_option hygiene false in
/-- `FR` over `[top - a, top - b)` through a chain of stores into the frame outside it. -/
local macro "frs" : tactic => `(tactic|
  repeat (first | exact FR.refl | refine BusBalT.FR.setT ?_ ht (by decide) (by decide)))

variable {env : Env} {a : Arg} {ret top : Word} {regs : Reg → Word} {m M X Y : MachineState}

/-- **The words at or above `top` kept** from `M` to `X`. -/
def AT (top : Word) (M X : MachineState) : Prop := ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b

theorem AT.trans (h1 : AT top M X) (h2 : AT top X Y) : AT top M Y := fun b hb => (h2 b hb).trans (h1 b hb)

/-- `AT` across a store into the frame. -/
theorem at_set (ht : 1152 ≤ top.toNat) {c v : Word} (hc : 18446744073709550464 ≤ c.toNat) :
    AT top X (X.setMem (top + c) v) := fun b hb => by
  have e := top_sub ht (c := c) hc
  refine MachineState.getMem_setMem_ne fun hbe => ?_
  subst hbe
  rw [e] at hb
  have := c.isLt
  omega

/-- `AT` across a call from `sp`, below `top`, writing only below `top`. -/
theorem at_call {sp : Word} {out : Word → Prop} (hf : env.Frame sp out X Y) (hlim : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat ≤ top.toNat) (hout : ∀ b, out b → b.toNat < top.toNat) : AT top X Y := fun b hb =>
  hf.getMem_above hlim (by omega) fun ho => by have := hout b ho; omega

/-- **At `closure#2`'s second return** (instruction 409): `F1Inv`; the run from there `afterFw` at the head's values
    `v`, the bytecode point `bcp` and the two fingerprints `pushF`, `pullF`; the transcript at `tc`; `MidV`; the
    bytecode point at `sp + 0x240`; the fingerprints at `sp + 0x2d8`, `sp + 0x328`. -/
def F1InvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  F1Inv env ret top regs m R M ∧ ∃ v bcp pushF pullF tc,
    a.G = (afterFw a.l v bcp pushF pullF).map (·, tc) ∧ TrF env a regs M tc ∧ MidV env a top M v ∧
    Spec.Bus.EVecAt env M (top + 18446744073709551040#64) bcp ∧
    Spec.Bus.EVecAt env M (top + 18446744073709551192#64) pushF ∧
    Spec.Bus.EVecAt env M (top + 18446744073709551272#64) pullF

/-- A slot `top + c` of `n ≤ 24` bytes at or above `top - 1152` lies below `top`. -/
theorem slot_lt {c b : Word} {n : Nat} (ht : 1152 ≤ top.toNat) (hc : 18446744073709550464 ≤ c.toNat)
    (hc2 : c.toNat ≤ 18446744073709551504) (h : InRange (top + c) n b) (hn : n ≤ 24) : b.toNat < top.toNat := by
  unfold InRange at h
  have e := top_sub ht (c := c) hc
  rw [e] at h
  omega

set_option hygiene false in
/-- What `fw1_okF`'s goals after the second `gpow` share: `KR`, `HK`, the finals' words and `AT` from `M` to `m2`,
    `MidV` at `m2`. -/
local macro "fw1F_chain" : tactic => `(tactic| (
  unfold GpPostF DtPost at hret1_16 hret2_16
  obtain ⟨⟨hB1, hK1, hH1⟩, hg1⟩ := hret1_16
  obtain ⟨⟨hB2, hK2, hH2⟩, hg2⟩ := hret2_16
  obtain ⟨hB, hCm, hCl, hV⟩ := hX.down
  have hCx := hCX.down
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  have k2 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → m2.getMem (top + c) = m1.getMem (top + c) := fun c hc =>
    keep2_1 _ (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have k1 := fun (c : Word) (hc : 18446744073709550464 ≤ c.toNat) =>
    keep1_1 (top + c) (Tactic.le_of_toNat (by rw [hsp]; have := c.isLt; rw [BitVec.toNat_add]; omega))
  have hB5 : BaseM env ret top regs m (S5 top M) := bs_slot hCx.tO hlim (c := 18446744073709551096#64)
    (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551088#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551080#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551072#64) (by decide) (by decide)
    (bs_slot hCx.tO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))
  have hS5 : KR top M (S5 top M) := by unfold S5; krs
  have hH5 : HK env M (S5 top M) := by unfold S5; hks
  have hF5 : FR (top.toNat - 968) (top.toNat - 936) M (S5 top M) := by unfold S5; frs
  have hA5 : AT top M (S5 top M) := by
    unfold S5
    exact (((((at_set ht (by decide)).trans (at_set ht (by decide))).trans (at_set ht (by decide))).trans
      (at_set ht (by decide))).trans (at_set ht (by decide)))
  simp (disch := decide) only [next_slot hlim] at n1
  have hK : KR top M m2 := (hS5.fk hK1 ht (.inr (Nat.zero_le _))).fk hK2 ht (.inr (Nat.zero_le _))
  have hH : HK env M m2 := (hH5.trans (heap_keep hCx (by omega) hB5 hB1 hH1) (by nxf; omega)).trans
    (heap_keep hCx (by omega) hB1 hB2 hH2) (by omega)
  have hF : FR (top.toNat - 968) (top.toNat - 936) M m2 :=
    (hF5.fk hK1 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inr (Nat.zero_le _))).fk hK2
      (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inr (Nat.zero_le _))
  have hAT : AT top M m2 := (hA5.trans (at_call hret1_14 (by rw [hsp]; omega) (by rw [hsp]; omega)
    fun _ h => h.elim)).trans (at_call hret2_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun _ h => h.elim)
  obtain ⟨hG, hT, hpf, hMV, s1, s2, hbcp, hA, hlb⟩ := hVX.down
  have hMV2 := midV_keep hMV (kv_of_kr hK hF hH (by omega)) ht))

set_option hygiene false in
/-- After the first `closure#2`: its post, its fingerprints a vector at `sp + 0x2d8`. -/
local macro "fw1F_c3" : tactic => `(tactic| (
  unfold FcPostF FcPost at hret3_16
  simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15,
    Tactic.rf_get_x16, Tactic.rf_get_x17, reduceCtorEq, ite_false] at hret3_16
  obtain ⟨⟨hB3, hK3, hH3, hV3⟩, hl3, fp3, hfp3, hE3⟩ := hret3_16
  have eS3 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
  rw [eS3] at hK3
  have n3 := hret3_14.1))

set_option rv_sym.heap true in
/-- **The framework closures with values**: from `BInvF` (instruction 364) to `F1InvF` (409). -/
theorem fw1_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needF : Nat} (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hgp : Layout.GpowT.specT env p L.gpow.idx needG) (hfc : FrameworkW.FnT env p L.closure2.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, F1InvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 818, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hV⟩,
    v, share, bcp, tc, hG, ⟨hT, hpf⟩, hMV, s1, s2, hbcp⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hlb : m.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 a.l.logBytecode := hA.1.1.2.1.logBytecode
  have hgp' := gpF_sealed (ret := ret) hgp hC.tO hlim
  have hfc' := fcF_sealed (ret := ret) hfc hC.tO hlim hW.top_le h16 v.weights v.memory
    (Model.indexMleRust (v.point.take a.l.logMemory)) (Model.indexMleRust (v.point.take a.l.logBytecode)) share
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = regs .x11 ∧
      R .x18 = m.getMem (regs .x11 + 160#64) := ⟨h2, h8, h23, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))) (And.intro hCl hV)))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hVX := PLift.up (And.intro hG (And.intro hT (And.intro hpf (And.intro hMV (And.intro s1 (And.intro s2
    (And.intro hbcp (And.intro hA hlb))))))))
  clear hB h2 h8 h22 h23 h18 hC hL3 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hV hG hT hpf hMV s1 s2 hbcp hA
    hlb
  rv_introT hR
  rv_symT hp stop [818] with [hL, hlim] using [hgp', hfc']
  · unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    obtain ⟨hB, -⟩ := hX.down
    have hO := hCX.down.tO
    exact ⟨trivial, bs_slot hO hlim (c := 18446744073709551096#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551088#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551080#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551072#64) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551064#64) (by decide) (by decide) hB))))⟩
  · unfold GpPostF DtPost at hret1_16
    unfold GpPre
    simp only [updReg, Tactic.rf_get_x2, reduceCtorEq, ite_false]
    exact ⟨trivial, hret1_16.1.1⟩
  · fw1F_chain
    obtain ⟨⟨-, hW2, -, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK hH (by omega) hCm hCl hV
    obtain ⟨⟨hw2, -, -, -, hm2, -⟩, -, i1, i2, i3, i4, -⟩ := hMV2
    unfold FcPreF FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, hB2⟩, hw2, hm2,
      i1, i2, i3, i4, ?_, ?_⟩
    rotate_left 5
    · rw [hK.2 _ (by tn) (by tn)]; exact s1
    · rw [hK.2 _ (by tn) (by tn)]; exact s2
    all_goals rw [k2 _ (by decide), k1 _ (by decide)]; rdf
  · fw1F_chain
    fw1F_c3
    have hK' : KR top M (S2 top M m3) := by
      exact KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide) (by decide)
        (by decide)) ht (by decide) (by decide) (by decide)
    have hH' : HK env M (S2 top M m3) :=
      HK.setT (HK.setT (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)) hlim hnM (by decide)) hlim hnM
        (by decide)
    have hF' : FR (top.toNat - 968) (top.toNat - 936) M (S2 top M m3) :=
      BusBalT.FR.setT (BusBalT.FR.setT (hF.fk hK3 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _)
        (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide) (by decide)) ht (by decide) (by decide)
    have n3' : (env.next M).toNat ≤ (env.next (S2 top M m3)).toNat := by nxf; omega
    obtain ⟨⟨-, hW2, -, -, -, hM2⟩, -, -⟩ := kr_mem hlim hK' hH' n3' hCm hCl hV
    obtain ⟨⟨hw2, -, -, -, hm2, -⟩, -, i1, i2, i3, i4, -⟩ := midV_keep hMV (kv_of_kr hK' hF' hH' n3') ht
    have k3 : ∀ c : Word, 18446744073709550464 ≤ c.toNat → c.toNat + 432 ≤ 2 ^ 64 →
        m3.getMem (top + c) = m2.getMem (top + c) := fun c h1 h2 => by
      have := c.isLt
      have e : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
      exact hK3 _ (by rw [e]; omega) (by rw [e]; omega) (.inl (by rw [e]; omega))
    unfold FcPreF FcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_, ?_, ?_, ?_, ?_, hW2, hM2, ?_⟩, hw2, hm2,
      i1, i2, i3, i4, ?_, ?_⟩
    rotate_left 5
    · exact bs_slot hCx.tO hlim (c := 18446744073709550632#64) (by decide) (by decide)
        (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    · rw [hK'.2 _ (by tn) (by tn)]; exact s1
    · rw [hK'.2 _ (by tn) (by tn)]; exact s2
    all_goals
      rdf
      rw [k3 _ (by decide) (by decide), k2 _ (by decide), k1 _ (by decide)]
      rdf
  · fw1F_chain
    fw1F_c3
    unfold FcPostF FcPost at hret4_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15,
      Tactic.rf_get_x16, Tactic.rf_get_x17, reduceCtorEq, ite_false] at hret4_16
    obtain ⟨⟨hB4, hK4, hH4, hV4⟩, hl4, fp4, hfp4, hE4⟩ := hret4_16
    have eS4 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by tn
    rw [eS4] at hK4
    have n4 := hret4_14.1
    simp (disch := decide) only [next_slot hlim] at n4
    simp only [Spec.Layout.Gpow.Post, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hg1 hg2
    have hB3' : BaseM env ret top regs m (S2 top M m3) := bs_slot hCx.tO hlim (c := 18446744073709550632#64)
      (by decide) (by decide)
      (bs_slot hCx.tO hlim (c := 18446744073709550640#64) (by decide) (by decide) hB3)
    have hK' : KR top M m4 := by
      exact (KR.setT (KR.setT (hK.fk hK3 ht (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide)
        (by decide) (by decide)) ht (by decide) (by decide) (by decide)).fk hK4 ht
        (.inl (Nat.sub_le_sub_left (by decide) _))
    have hS3 : HK env m3 (S2 top M m3) := HK.setT (HK.setT (fun _ _ => rfl) hlim hB3.1.1.2.1 (by decide)) hlim
      hB3.1.1.2.1 (by decide)
    have hH34 : HK env m3 m4 := hS3.trans (heap_keep hCx (by omega) hB3' hB4 hH4) (by nxf; omega)
    have hH' : HK env M m4 :=
      (hH.trans (heap_keep hCx (by omega) hB2 hB3 hH3) (by omega)).trans hH34 (by omega)
    obtain ⟨hCm', hCl', hV'⟩ := kr_mem hlim hK' hH' (by omega) hCm hCl hV
    have hFq : FR (top.toNat - 424) (top.toNat - 400) m3 m4 := by
      refine (BusBalT.FR.setT (BusBalT.FR.setT FR.refl ht (by decide) (by decide)) ht (by decide) (by decide)).fk
        hK4 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have hF' : FR (top.toNat - 968) (top.toNat - 936) M m4 :=
      (BusBalT.FR.setT (BusBalT.FR.setT (hF.fk hK3 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _)
        (.inl (Nat.sub_le_sub_left (by decide) _))) ht (by decide) (by decide)) ht (by decide) (by decide)).fk hK4
        (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le _ _) (.inl (Nat.sub_le_sub_left (by decide) _))
    have nM4 : (env.next M).toNat ≤ (env.next m4).toNat := by omega
    have hMV4 := midV_keep hMV (kv_of_kr hK' hF' hH' nM4) ht
    have hAT4 : AT top M m4 := by
      refine (((hAT.trans (at_call hret3_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun b h => ?_)).trans
        (at_set ht (by decide))).trans (at_set ht (by decide))).trans
        (at_call hret4_14 (by rw [hsp]; omega) (by rw [hsp]; omega) fun b h => ?_)
      all_goals
        simp only [FrameworkT.Out, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at h
        exact slot_lt ht (by decide) (by decide) h (by decide)
    have hT4 : TrF env a regs m4 tc := ⟨tr_kv hA hx2 hCx (by omega) hB hT nM4 fun b hb =>
      hb.elim (fun h => hH' b h) (fun h => hAT4 b h), hpf⟩
    have hl3' := frameworkRust_length hfp3
    have hl4' := frameworkRust_length hfp4
    have hev3 : Spec.Bus.EVecAt env m3 (top + 18446744073709551192#64) fp3 :=
      evec_of_vecT hV3 (by rw [hl3, hl3']) hE3 (by rw [hl3']; decide)
    have hev4 : Spec.Bus.EVecAt env m4 (top + 18446744073709551272#64) fp4 :=
      evec_of_vecT hV4 (by rw [hl4, hl4']) hE4 (by rw [hl4']; decide)
    obtain ⟨⟨-, -, -, -, -, hf1, hf2, hc1, hc2⟩, -⟩ := hMV
    rw [hg2.1, hg2.2, FrameworkW.ofLimbsW_pair, FrameworkW.ofLimbsW_one] at hfp3
    rw [hg1.1, hg1.2, FrameworkW.ofLimbsW_pair, hf1, hf2, hc1, hc2, FrameworkW.ofLimbsW_pair,
      FrameworkW.ofLimbsW_pair, hlb, pull_arg _ hA.1.1.2.1.logBytecode_lt] at hfp4
    obtain ⟨y24, y26, y27, y20, y21, y25⟩ := hY.down
    have eV : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, y24, y26, y27, y20, y21, y25, hB4, hCm', hCl', hV',
      hFq.vecT hV3 (by omega) (by rw [eV]) (by rw [eV]; omega), hV4, ?_, ?_⟩, v, bcp, fp3, fp4, tc,
      hG.trans (by rw [fromFw_eq hfp3 hfp4]), hT4, hMV4,
      evec_kv hbcp ⟨nM4, hH'⟩ (hK'.2 _ (by tn) (by tn)) (hK'.2 _ (by tn) (by tn)) (hK'.2 _ (by tn) (by tn)),
      evec_kv hev3 ⟨by omega, hH34⟩ (hFq _ (by tn) (by tn)) (hFq _ (by tn) (by tn)) (hFq _ (by tn) (by tn)), hev4⟩
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf
    · rw [hK4 _ (by tn) (by tn) (.inl (by tn)), (hK'.2 _ (by tn) (by tn))]; rdf

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.fw1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.fw1_okF
