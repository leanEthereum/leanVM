module

public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import NativeRustcVmArm.Whir.VerifyStackedOpening.Powers

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- The first scale is in the multiplication scratch after loading the powers. -/
structure AtB15 [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (cs : Array ColumnClaimW)
    (m0 st : MachineData) : Prop where
  batch : Batch a s layout cs m0 st
  fw : FW st.dmem m0 [(8, m0.regs.X0), (48, m0.regs.X2)]
  first : NativeRustcVm.EWAt st.dmem (loc m0 304) (scaleAt s layout cs 0)
  x22 : st.regs.getXReg .X22 = m0.regs.X6
  x24 : st.regs.getXReg .X24 = m0.regs.X5
  x23 : st.regs.getXReg .X23 = m0.regs.X1
  x29 : st.regs.getXReg .X29 = m0.regs.X3
  x26 : st.regs.getXReg .X26 = (cntOf layout cs).toUInt64
  x20 : (st.regs.getXReg .X20).toBitVec = scaleAddr m0 0
  x27 : (st.regs.getXReg .X27).toBitVec = scaleAddr m0 1
  x28 : (st.regs.getXReg .X28).toBitVec = m0.regs.X5.toBitVec + BitVec.ofNat 64 8
  x19 : st.regs.getXReg .X19 = cs.size.toUInt64
  x25 : st.regs.getXReg .X25 = m0.regs.X4
  x8 : st.regs.X8 = 24

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- A frame plus one read-only scale. -/
theorem Parts.scale_env (h : Parts a s layout target coefficients point slices cs z value m0)
    {st : MachineData} (hf : VFr m0 st) {i : Nat} (hi : i < 162) (r : XReg)
    (hr : (st.regs.getXReg r).toBitVec = scaleAddr m0 i) :
    let env := Env.ofMachine st [(base m0 560, 560), (scaleAddr m0 i, 24)]
    env.WF ∧ Match env (init [(560, true), (24, false)] (.ptr 0 0) [(r, .ptr 1 0)]) st := by
  have hn := h.sc_nw
  have hS := h.hS
  have hscb : scalesBytes = 3896 := rfl
  have hsi : 8 + 24 * i + 24 ≤ scalesBytes := by rw [hscb]; omega
  exact ⟨Env.wf_of ⟨⟨fun j hj ↦ hf.kept _ (frame_mapped h.wt.1 (by rw [stack_eq]; native_decide) j hj),
        base_noWrap (by omega)⟩,
      ⟨NativeRustcVm.Mapped.sub (fun j hj ↦ hf.kept _ (h.so.1.1 j hj)) hsi,
        NativeRustcVm.NoWrap.sub hn hsi⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm (h.sc_frame hsi (by omega)))),
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.wt.1 (by rw [stack_eq]; native_decide) rfl, rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩ (by rw [hf.sp]; simp [Sym.eval])
      ⟨by show (st.regs.getXReg r).toBitVec = _; rw [hr]; simp [Sym.eval], trivial⟩
      trivial trivial trivial⟩

omit [Labels] in
/-- Read the three limbs of the scale in region 1. -/
theorem scale_load {env : Env} {x : BitVec 64} {e : EW} (hx : env.base 1 = x)
    (he : NativeRustcVm.EWAt env.mem0 x e) : env.load 1 0 8 = e.c0.toBitVec ∧
      env.load 1 8 8 = e.c1.toBitVec ∧ env.load 1 16 8 = e.c2.toBitVec :=
  ⟨load_word (by rw [hx, NativeRustcVm.addr_add_zero]; exact he.limb0),
    load_word (hx ▸ he.limb1), load_word (hx ▸ he.limb2)⟩

private theorem scales_head_env (h : Parts a s layout target coefficients point slices cs z value m0)
    {st : MachineData} (hf : VFr m0 st) (hx : st.regs.getXReg .X26 = m0.regs.X7) :
    let env := Env.ofMachine st [(base m0 560, 560), (scA m0, 8)]
    env.WF ∧ Match env scS st := by
  have hn := h.sc_nw
  have hS := h.hS
  have hs : 8 ≤ scalesBytes := by native_decide
  have ha := h.sc_frame (o := 0) (n := 8) hs (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at ha
  exact ⟨Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (frame_mapped h.wt.1 (by rw [stack_eq]; native_decide) i hi),
        base_noWrap (by omega)⟩,
      ⟨fun i hi ↦ hf.kept _ (h.so.1.1 i (by omega)), NativeRustcVm.NoWrap.mono hn hs⟩, trivial⟩
      (List.pairwise_pair.mpr (NativeRustcVm.Apart.symm ha)),
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.wt.1 (by rw [stack_eq]; native_decide) rfl, rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩ (by rw [hf.sp]; simp [Sym.eval])
      ⟨by show (st.regs.getXReg .X26).toBitVec = _; rw [hx]; simp [Sym.eval], trivial⟩
      trivial trivial trivial⟩

end

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

set_option maxHeartbeats 350000 in
/-- Store the powers, read the first one, and stage it for the first product. -/
theorem powers_b11 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hpow : Spec (Labels.label NativeRustcVmArm.Vm.Powers.entryLabel) PowersPre PowersPost)
    {R : MachineState → Prop}
    (cont : ∀ st, AtB15 a s layout cs m0 st →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b15Offset)⟩)
    {st : MachineData} (hb : AtB11 a s layout cs m0 st) :
    Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + b11Offset)⟩ := by
  obtain ⟨hC2, hC⟩ := cnt_bounds (layout := layout) h.cl.len_le
  have hCn : (cntOf layout cs).toUInt64.toNat = cntOf layout cs := natCast_toUInt64_toNat (by omega)
  have hsize : 8 + 24 * cntOf layout cs ≤ scalesBytes := by show _ ≤ 3896; omega
  have hn := h.sc_nw
  have hno : NoWrap (scaleAddr m0 0) (24 * cntOf layout cs) := NativeRustcVm.NoWrap.sub hn hsize
  have hsc8 : (scaleAddr m0 0).toNat = (scA m0).toNat + 8 :=
    NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)
  have hle : 560 + powersStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; native_decide
  obtain ⟨hwf, hm⟩ := scales_head_env h hb.fr hb.x26
  have hk11 := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk11 run_b11 hwf hm fun st1 hm1 hc1 ↦ ?_
  have hf1 : VFr m0 st1.data := Fr.ofBlockW hb.fr hm hm1 hwf rfl rfl
    (fun _ h ↦ absurd h (by simp)) rfl (by rw [stack_eq]; native_decide) h.hN slots_le
    (writeOk_of (F := 560) (slots := slots) (wr := [1]) hm1 (by native_decide) (fun r hr b sz hb' i hi ↦ by
      simp only [List.mem_singleton] at hr
      subst hr
      simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inr (.inl (NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at hn; omega)))))
  have hs1 : SameOutside st.dmem st1.data.dmem (fun q ↦ InRange (base m0 560) 560 q ∨ InRange (scA m0) 8 q) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun _ hh ↦ by
      obtain ⟨w, hw, b, sz, hr, hq⟩ := written_inRange hwf (by
        intro w hw b sz hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> cases hr <;> native_decide) hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> cases hr <;> first | exact .inl hq | exact .inr hq
  have ht1 := hb.ts.frame (hm1.kept hwf) (fun q hq ↦ hq.elim (fun hq ↦ h.frame_not_t hq) (fun hq ↦ by
    have ho := h.so.1
    have hq' := NativeRustcVm.InRange.of_sub (o := 0)
      (by rw [NativeRustcVm.addr_add_zero]; exact hq) hn (by native_decide)
    exact ⟨NativeRustcVm.Apart.not_inRange ho.2.2.1 hn h.ts.footprint.1.2 hq',
      NativeRustcVm.Apart.not_inRange ho.2.2.2.1 hn h.ts.footprint.2.1.2 hq'⟩)) hs1
  have h8 : NativeRustcVm.WordAt st1.data.dmem (loc m0 8) m0.regs.X0 := by
    have hh := fw_write (m0 := m0) hm1 rfl (o := 8) (by native_decide) (v := .reg .X20) (by native_decide)
    exact hb.x20 ▸ hh
  have hsc : NativeRustcVm.WordAt st1.data.dmem (scA m0) (cntOf layout cs).toUInt64 := by
    have hh := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm1 (r := 1) (o := 0) rfl
      (by native_decide) (v := .reg .X27) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hh
    exact hb.x27 ▸ hh
  have hx0 : st1.data.regs.X0.toBitVec = loc m0 56 := (hm1.regs .X0 _ rfl).trans rfl
  have hx1 : st1.data.regs.X1.toBitVec = scaleAddr m0 0 := (hm1.regs .X1 _ rfl).trans rfl
  have hx2 : st1.data.regs.X2 = (cntOf layout cs).toUInt64 :=
    (rv hm1 (r := .X2) (v := .reg .X27) rfl).trans hb.x27
  have hs20 : (st1.data.regs.getXReg .X20).toBitVec = scaleAddr m0 0 := (hm1.regs .X20 _ rfl).trans rfl
  have he1 : NativeRustcVm.EWAt st1.data.dmem (loc m0 56) (sq s).1 :=
    bytes_block hm1 hwf rfl (o := 56) (n := 24) (by native_decide) (by native_decide) (NativeRustcVm.length_ewBytes _) hb.challenge
  have hp1 : PowersPre st1.data := by
    unfold PowersPre SliceOk
    rw [hx0, hx1, hx2, hCn]
    have hloc := h.local_read hf1 hle (o := 56) (by native_decide)
    refine ⟨h.ctx.stackOk hf1 hle, ⟨⟨NativeRustcVm.Mapped.sub (fun j hj ↦ hf1.kept _ (h.so.1.1 j hj)) hsize,
      hno⟩, h.sc_off hf1 hle hsize (by omega)⟩, hloc.1, hloc.2, ?_⟩
    have hS := h.hS
    have hF := base_noWrap (m0 := m0) (F := 560) (by omega)
    have h56 : (loc m0 56).toNat = (base m0 560).toNat + 56 :=
      NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hF; omega)
    exact NativeRustcVm.Apart.mono (NativeRustcVm.Apart.symm (h.sc_frame hsize (by omega)))
      (by rw [h56]; omega) (by rw [h56]; omega) le_rfl le_rfl
  have hout : ∀ q, InRange st1.data.regs.X1.toBitVec (24 * st1.data.regs.X2.toNat) q →
      InRange (scA m0) scalesBytes q := by
    intro q hq; rw [hx1, hx2, hCn] at hq; exact NativeRustcVm.InRange.of_sub hq hn hsize
  refine Fr.leafAt (N' := powersStack) hf1 h.hN hle (fun _ h ↦ by cases h) slots_le h.ctx.frame_outs
    hpow hc1 hp1 (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hh ↦
      hh.elim (fun hh ↦ .inr (.inr (.inl (hout q hh)))) .inl, hq.2.2⟩) fun m2 hf2 hq2 hcs2 ↦ ?_
  obtain ⟨hpows, hchanges, hsv⟩ := hq2
  rw [hx0, hx1, hx2, hCn, NativeRustcVm.ewOf_of_ewAt he1] at hpows
  have hsc2 : NativeRustcVm.WordAt m2.dmem (scA m0) (cntOf layout cs).toUInt64 := by
    have h8n := NativeRustcVm.NoWrap.mono hn (show 8 ≤ scalesBytes by native_decide)
    have hs := h.sc_off hf1 hle (o := 0) (n := 8) (by native_decide) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at hs
    have hN := h.hN
    have hn' : NoWrap (stackBelow st1.data powersStack) powersStack := by
      rw [stackBelow_eq hf1.sp (by omega)]
      exact NativeRustcVm.NoWrap.mono (base_noWrap (m0 := m0) (F := 560 + powersStack) (by omega)) (by omega)
    refine hsc.of_sameOutside hchanges fun i hi hh ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at hi
    rcases hh with hh | hh
    · rw [hx1, hx2, hCn, Sym.inRange_iff hno, hsc8,
        NativeRustcVm.toNat_add_ofNat (by change (scA m0).toNat + 8 ≤ 2 ^ 64 at h8n; omega)] at hh
      omega
    · exact NativeRustcVm.Apart.not_inRange hs h8n hn' (NativeRustcVm.inRange_add hi (by omega)) hh
  have ht2 := h.ts_call hf1 hle ht1 hsv.2.2 (NativeRustcVm.SameOutside.mono hchanges fun q hh ↦
    hh.elim (fun hh ↦ .inr (hout q hh)) .inl)
  have hfw2 := fw_call h hf1 hle (NativeRustcVm.SameOutside.mono hchanges fun q hh ↦
      hh.elim (fun hh ↦ .inr (.inr (.inl (hout q hh)))) .inl)
      (by intro p hp; have he := List.mem_singleton.mp hp; rw [he]; change 8 + 8 ≤ 560; native_decide)
      (FW.cons h8 (FW.nil _ _))
  have k2 : ∀ r, calleeSaved r = true → (after b11 scS).reg r = some (.reg r) →
      m2.regs.getXReg r = st.regs.getXReg r := fun r hr hk ↦
    (hcs2 r hr).trans ((rv hm1 (v := .reg r) (by rw [← after_eq run_b11]; exact hk)).trans rfl)
  have hx26 : st1.data.regs.getXReg .X26 = m0.regs.X7 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X26 _ rfl).trans (by simp [Sym.eval]))
  obtain ⟨hwf2, hm2⟩ := scales_head_env h hf2 ((hcs2 .X26 rfl).trans hx26)
  have hk12 := b12_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk12 run_b12 hwf2 hm2 fun st3 hm3 hc3 ↦ ?_
  have hf3 : VFr m0 st3.data := Fr.ofBlockW hf2 hm2 hm3 hwf2 rfl rfl (by simp) rfl
    (by rw [stack_eq]; native_decide) h.hN slots_le
    (writeOk_of (F := 560) (slots := slots) (wr := []) hm3 (by native_decide) (fun _ h ↦ by cases h))
  have hs3 : SameOutside m2.dmem st3.data.dmem (InRange (base m0 560) 560) :=
    NativeRustcVm.SameOutside.mono (hm3.sameOutside hwf2) fun _ hh ↦ written_r0 hwf2 rfl (by native_decide) hh
  have hb3 := (show Batch a s layout cs m0 m2 from ⟨hf2, ht2, hsc2, hpows⟩).keep h hf3
    (N' := 0) (by rw [stack_eq]; native_decide) (NativeRustcVm.SameOutside.mono hs3 fun _ hh ↦ .inr hh) (hm3.kept hwf2)
  let env2 := Env.ofMachine m2 [(base m0 560, 560), (scA m0, 8)]
  have hl : env2.load 1 0 8 = (cntOf layout cs).toUInt64.toBitVec :=
    load_word (by change NativeRustcVm.WordAt _ (scA m0 + 0#64) _; rw [BitVec.add_zero]; exact hsc2)
  have hult : ((cntOf layout cs).toUInt64.toBitVec).ult 163#64 = true := by
    rw [toBitVec_ult_ofNat (by native_decide), hCn]; exact decide_eq_true (by omega)
  have hnz : ((cntOf layout cs).toUInt64.toBitVec == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro he
    have hnat := congrArg BitVec.toNat he
    rw [UInt64.toNat_toBitVec, hCn] at hnat
    change cntOf layout cs = 0 at hnat
    omega
  have h26 : st3.data.regs.getXReg .X26 = (cntOf layout cs).toUInt64 :=
    (rv hm3 (r := .X26) rfl).trans (by sym_simp; rw [hl, hult]; rfl)
  have h20 : (st3.data.regs.getXReg .X20).toBitVec = scaleAddr m0 0 :=
    (hm3.regs .X20 _ rfl).trans (by sym_simp; rw [hl, hult]; exact congrArg UInt64.toBitVec (hcs2 .X20 rfl) |>.trans hs20)
  have h48 : NativeRustcVm.WordAt st3.data.dmem (loc m0 48) m0.regs.X2 := by
    have hh := fw_write (m0 := m0) hm3 rfl (o := 48) (by native_decide) (v := .reg .X21) (by native_decide)
    exact ((k2 .X21 rfl rfl).trans hb.x21) ▸ hh
  have h8keep : NativeRustcVm.WordAt st3.data.dmem (loc m0 8) m0.regs.X0 :=
    (fw_block' hm3 hwf2 rfl [8] rfl (by native_decide) hfw2).get (by simp)
  have hfw3 := FW.cons h8keep (FW.cons h48 (FW.nil _ _))
  have k3 : ∀ r, calleeSaved r = true → (after b11 scS).reg r = some (.reg r) →
      (after b12 scS).reg r = some (.reg r) → st3.data.regs.getXReg r = st.regs.getXReg r := fun r hr h1 h2 ↦
    (rv hm3 (v := .reg r) (by rw [← after_eq run_b12]; exact h2)).trans (k2 r hr h1)
  simp only [PcOk] at hc3
  sym_simp at hc3
  rw [hl, hult] at hc3
  simp only [↓reduceIte, hnz, Bool.false_eq_true] at hc3
  obtain ⟨hwf3, hm13⟩ := h.scale_env hf3 (i := 0) (by native_decide) .X20 h20
  have hk13 := b13_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk13 run_b13 hwf3 hc3 hm13 fun st4 hm4 hc4 ↦ ?_
  simp only [PcOk] at hc4
  rw [hp.label (j := b15Offset) label_11_at] at hc4
  obtain ⟨d4, pc4⟩ := st4
  simp only at hc4
  subst hc4
  have hf4 : VFr m0 d4 := Fr.ofBlockW hf3 hm13 hm4 hwf3 rfl rfl (by simp) rfl
    (by rw [stack_eq]; native_decide) h.hN slots_le
    (writeOk_of (F := 560) (slots := slots) (wr := []) hm4 (by native_decide) (fun _ h ↦ by cases h))
  have hs4 : SameOutside st3.data.dmem d4.dmem (InRange (base m0 560) 560) :=
    NativeRustcVm.SameOutside.mono (hm4.sameOutside hwf3) fun _ hh ↦ written_r0 hwf3 rfl (by native_decide) hh
  let env13 := Env.ofMachine st3.data [(base m0 560, 560), (scaleAddr m0 0, 24)]
  obtain ⟨he0, he8, he16⟩ := scale_load (env := env13) rfl (hb3.scale (i := 0) (by omega))
  have hfirst : NativeRustcVm.EWAt d4.dmem (loc m0 304) (scaleAt s layout cs 0) := by
    have hh := fw_ew_write (m0 := m0) hm4 rfl (o := 304) (by native_decide)
      (x := .load 1 0 8) (y := .load 1 8 8) (z := .load 1 16 8) (by native_decide) (by native_decide) (by native_decide)
    change NativeRustcVm.EWAt d4.dmem (loc m0 304)
      ⟨UInt64.ofBitVec (env13.load 1 0 8), UInt64.ofBitVec (env13.load 1 8 8),
        UInt64.ofBitVec (env13.load 1 16 8)⟩ at hh
    rw [he0, he8, he16] at hh
    exact hh
  have k4 : ∀ r, (after b13 scaleS).reg r = some (.reg r) → d4.regs.getXReg r = st3.data.regs.getXReg r :=
    fun r hr ↦ (rv hm4 (v := .reg r) (by rw [← after_eq run_b13]; exact hr)).trans rfl
  have k34 : ∀ r, calleeSaved r = true → (after b11 scS).reg r = some (.reg r) →
      (after b12 scS).reg r = some (.reg r) → (after b13 scaleS).reg r = some (.reg r) →
      d4.regs.getXReg r = st.regs.getXReg r := fun r hr h1 h2 h3 ↦ (k4 r h3).trans (k3 r hr h1 h2)
  refine cont d4 ⟨hb3.keep h hf4 (N' := 0) (by rw [stack_eq]; native_decide)
      (NativeRustcVm.SameOutside.mono hs4 fun _ hh ↦ .inr hh) (hm4.kept hwf3),
    fw_block' hm4 hwf3 rfl [8, 48] rfl (by native_decide) hfw3, hfirst,
    (k34 .X22 rfl rfl rfl rfl).trans hb.x22, (k34 .X24 rfl rfl rfl rfl).trans hb.x24,
    (k34 .X23 rfl rfl rfl rfl).trans hb.x23, (k34 .X29 rfl rfl rfl rfl).trans hb.x29,
    (k4 .X26 rfl).trans h26, (hm4.regs .X20 _ rfl).trans (by simp [Sym.eval]),
    (hm4.regs .X27 _ rfl).trans (by
      change scaleAddr m0 0 + 24#64 = scaleAddr m0 1
      exact NativeRustcVm.addr_add_add _ _ _),
    (k34 .X28 rfl rfl rfl rfl) ▸ hb.x28, (k34 .X19 rfl rfl rfl rfl).trans hb.x19,
    (k34 .X25 rfl rfl rfl rfl).trans hb.x25, (k4 .X8 rfl).trans ((rv hm3 (r := .X8) rfl).trans rfl)⟩

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
