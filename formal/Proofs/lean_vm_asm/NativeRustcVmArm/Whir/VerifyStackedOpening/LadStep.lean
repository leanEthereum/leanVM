module

public import Bridge.NativeRustcVmArm.Code.Vm.Ladder.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmArm.Whir.VerifyStackedOpening.Ladder
public import NativeRustcVmArm.Spec.Layout

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening
open LeanVM.Parameters
open NativeRustcVm.Layout (layoutBytes)

@[expose] public section

/-- What the function's contract asks of its exit. -/
abbrev Goal [Host] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (coefficients point : Array EW) (cs : Array ColumnClaimW) (z : Array EW) (value : EW)
    (m0 : MachineData) : MachineState → Prop :=
  fun st ↦ st.pc = retOf m0 ∧
    VerifyStackedOpeningPost a s layout target coefficients point cs z value m0 st.data

end

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

omit [Host] in
theorem size_claims_le [Labels]
    (h : Parts a s layout target coefficients point slices cs z value m0) :
    (stackClaims layout target point coefficients cs z value).size ≤ 512 := by
  rw [size_stackClaims]
  have := (placedOf_le_self (layout := layout) (cs := cs) cs.size).trans h.cl.len_le
  have : NativeRustcVm.Layout.claimCap = 160 := rfl
  omega

/-- **`None`** from the ladder: X0 `0`, the model's run `none`. -/
theorem fail_ladder (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hnone : Whir.ladder layout.stackLog m0.regs.X2.toNat = none) {st : MachineData}
    (hf : VFr m0 st) :
    Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0)
      ⟨st, Host.addrOf (k + NativeRustcVmArm.Vm.VerifyStackedOpening.b37Offset)⟩ := by
  have hrun : (verifyStackedOpening layout.stackLog m0.regs.X2.toNat
      (stackClaims layout target point coefficients cs z value)).run s = none := by
    rw [vso_run _ _ _ (size_claims_le h), hnone]
    rfl
  refine fail_b37 hp h hf fun m' h0 hd hS ↦ ⟨rfl, post_of (by rw [h0, hrun]; rfl)
    (by rw [hrun]; intro _ _ hx; cases hx) ?_ hS⟩
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hf.same fun q hq ↦ hq.elim .inl fun hq ↦ .inr (outs_outsF hq)

omit [Host] in
/-- The ladder's tag, as `tbz w8, #0` reads it. -/
theorem lad_tag [Labels] {st : MachineData} {r : Option (List Whir.Level)}
    (hl : NativeRustcVm.Layout.LadderAt st.dmem (loc m0 328) r) :
    SBool.eval (Env.ofMachine st [(base m0 608, 608)]) (.not (.bit .W32 (.load 0 328 4) 0)) =
      r.isNone := by
  cases r with
  | none =>
    have hl' : (Env.ofMachine st [(base m0 608, 608)]).load 0 328 4 = BitVec.ofNat 64 0 :=
      Transcript.load4_of_tag (w := 0) (.inl rfl) hl
    show (!(low .W32 ((Env.ofMachine st [(base m0 608, 608)]).load 0 328 4)).getLsbD 0) = _
    rw [hl']; rfl
  | some ls =>
    have hl' : (Env.ofMachine st [(base m0 608, 608)]).load 0 328 4 = BitVec.ofNat 64 1 :=
      Transcript.load4_of_tag (w := 1) (.inr rfl) hl.1
    show (!(low .W32 ((Env.ofMachine st [(base m0 608, 608)]).load 0 328 4)).getLsbD 0) = _
    rw [hl']; rfl


/-- Write the exact claim and the basis, then branch on the checked ladder's result. -/
theorem ladder_b31 (hp : Placed code k)
    (h : Parts a s layout target coefficients point slices cs z value m0)
    (hlad : Spec (Labels.label NativeRustcVmArm.Vm.Ladder.entryLabel) LadderPre LadderPost)
    (cont : ∀ st ls, AtB33 a s layout target cs value ls m0 st →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0)
        ⟨st, Host.addrOf (k + b33Offset)⟩)
    {st : MachineData} (hb : AtB31 a s layout target cs value m0 st) :
    Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0)
      ⟨st, Host.addrOf (k + b31Offset)⟩ := by
  have hc := hb.com
  have hS := h.hS
  have hlin := h.in_ok hc.fr mem_lay
  simp only at hlin
  have hlb : NativeRustcVm.Layout.layoutBytes = lit% layoutBytes := rfl
  rw [hlb] at hlin
  have hlay := NativeRustcVm.Tables.LayoutWAt.of_same h.lay (h.same_in hc.fr mem_lay)
  let env := Env.ofMachine st [(base m0 608, 608), (m0.regs.X1.toBitVec, 24)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hc.fr.kept _ (frame_mapped h.wt.1 (by rw [stack_eq]; decide) i hi),
        base_noWrap (by omega)⟩,
      ⟨fun i hi ↦ hlin.1 i (by omega), NativeRustcVm.NoWrap.mono hlin.2.1 (by omega)⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        have := hlin.2.2
        show Apart (base m0 608) 608 m0.regs.X1.toBitVec 24
        unfold Apart at this ⊢
        omega))
  have hm : Match env ladS st :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.wt.1 (by rw [stack_eq]; decide) rfl, rfl,
        fun h ↦ absurd h (by decide), trivial⟩
      (by rw [hc.fr.sp]; simp [Sym.eval])
      ⟨by show (st.regs.getXReg .X23).toBitVec = _; rw [hc.x23]; simp [Sym.eval], trivial⟩
      trivial trivial trivial
  have hl16 : env.load 1 16 8 = layout.stackLog.toUInt64.toBitVec := load_word hlay.stack_log
  have hl16' := fw_load (env := env) rfl hc.fw (by simp [savedArgs] : (16, m0.regs.X3) ∈ savedArgs m0)
  have hl24 := fw_load (env := env) rfl hc.fw (by simp [savedArgs] : (24, m0.regs.X4) ∈ savedArgs m0)
  have hl32 := fw_load (env := env) rfl hc.fw (by simp [savedArgs] : (32, m0.regs.X5) ∈ savedArgs m0)
  obtain ⟨hl0, hl8, hlw⟩ := fw_ew_load (env := env) (o := 160) rfl hb.prod
  have hk31 := b31_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk31 run_b31 hwf hm fun st1 hm1 hc1 ↦ ?_
  have hf1 : VFr m0 st1.data := Fr.ofBlockW hc.fr hm hm1 hwf rfl rfl (by simp) rfl
    (by rw [stack_eq]; decide) h.hN slots_le
    (writeOk_of (F := 608) (slots := slots) (wr := []) hm1 (by decide) (fun _ h ↦ by cases h))
  have hs1 : SameOutside st.dmem st1.data.dmem (InRange (base m0 608) 608) :=
    NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf) fun _ hh ↦ written_r0 hwf rfl (by decide) hh
  have hc1' : Common a s layout cs m0 st1.data := hc.keep
    (hc.toBatch.keep h hf1 (N' := 0) (by rw [stack_eq]; decide)
      (NativeRustcVm.SameOutside.mono hs1 fun _ hh ↦ .inr hh) (hm1.kept hwf))
    (fw_block' hm1 hwf rfl [8, 16, 24, 32, 40, 48] rfl (by decide) hc.fw)
    (fun r hr ↦ by
      simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Match.reg_eq hm hm1 rfl rfl)
  have hwb : FW st1.data.dmem m0 (basisWords layout cs m0) := by
    have w104 := fw_write (m0 := m0) hm1 rfl (o := 104) (by decide) (v := .reg .X20) (by decide)
    have w112 := fw_write (m0 := m0) hm1 rfl (o := 112) (by decide) (v := .reg .X26) (by decide)
    have w120 := fw_write (m0 := m0) hm1 rfl (o := 120) (by decide) (v := .ptr 1 0) (by decide)
    have w128 := fw_write (m0 := m0) hm1 rfl (o := 128) (by decide) (v := .load 0 16 8) (by decide)
    have w136 := fw_write (m0 := m0) hm1 rfl (o := 136) (by decide) (v := .load 0 24 8) (by decide)
    have w144 := fw_write (m0 := m0) hm1 rfl (o := 144) (by decide) (v := .load 0 32 8) (by decide)
    have w152 := fw_write (m0 := m0) hm1 rfl (o := 152) (by decide) (v := .reg .X25) (by decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (st.regs.getXReg .X20).toBitVec) at w104
    change NativeRustcVm.WordAt _ _ (st.regs.getXReg .X26) at w112
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (m0.regs.X1.toBitVec + 0#64)) at w120
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (env.load 0 16 8)) at w128
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (env.load 0 24 8)) at w136
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (env.load 0 32 8)) at w144
    change NativeRustcVm.WordAt _ _ (st.regs.getXReg .X25) at w152
    rw [hc.x20] at w104
    rw [hc.x26] at w112
    rw [BitVec.add_zero] at w120
    rw [hl16'] at w128
    rw [hl24] at w136
    rw [hl32] at w144
    rw [hb.x25] at w152
    exact FW.cons w104 (FW.cons w112 (FW.cons w120 (FW.cons w128 (FW.cons w136 (FW.cons w144
      (FW.cons w152 (FW.nil _ _)))))))
  have hclaim : NativeRustcVm.EWAt st1.data.dmem (loc m0 80) (claimOf s layout target cs value) := by
    have hh := fw_ew_write (m0 := m0) hm1 rfl (o := 80) (by decide)
      (x := .bin .eor .W64 (.load 0 160 8) (.reg .X29))
      (y := .bin .eor .W64 (.load 0 168 8) (.reg .X24))
      (z := .bin .eor .W64 (.load 0 176 8) (.reg .X19)) (by decide) (by decide) (by decide)
    sym_simp at hh
    change NativeRustcVm.EWAt st1.data.dmem (loc m0 80)
      ⟨UInt64.ofBitVec (env.load 0 160 8 ^^^ (st.regs.getXReg .X29).toBitVec),
        UInt64.ofBitVec (env.load 0 168 8 ^^^ (st.regs.getXReg .X24).toBitVec),
        UInt64.ofBitVec (env.load 0 176 8 ^^^ (st.regs.getXReg .X19).toBitVec)⟩ at hh
    rw [hl0, hl8, hlw] at hh
    rw [← hb.claim]
    exact hh
  have hx0 : st1.data.regs.X0.toBitVec = loc m0 328 := (hm1.regs .X0 _ rfl).trans rfl
  have hx19 : (st1.data.regs.getXReg .X19).toBitVec = loc m0 328 := (hm1.regs .X19 _ rfl).trans rfl
  have hx1 : st1.data.regs.X1 = layout.stackLog.toUInt64 :=
    (rv hm1 (r := .X1) rfl).trans (by change UInt64.ofBitVec (env.load 1 16 8) = _; rw [hl16])
  have hx22 : st1.data.regs.getXReg .X22 = layout.stackLog.toUInt64 :=
    (rv hm1 (r := .X22) rfl).trans (by change UInt64.ofBitVec (env.load 1 16 8) = _; rw [hl16])
  have hx2 : st1.data.regs.X2 = m0.regs.X2 := (rv hm1 (r := .X2) (v := .reg .X21) rfl).trans hb.x21
  have hle1 : 608 + ladderStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; decide
  have hp1 : LadderPre st1.data := by
    refine ⟨h.ctx.stackOk hf1 hle1, h.rodataAt (fun _ hq ↦ outs_outsF hq) hf1 hle1, ?_, ?_, ?_⟩
    · rw [hx0]; exact h.loc_readable hf1 (by decide)
    · rw [hx0]; exact (h.ctx.localOk hf1 hle1 (o := 328) (n := 184) (by decide)).2.2.2.2.1
    · rw [hx0]; exact h.loc_rodata (by decide)
  refine Fr.leafIn (N' := ladderStack) (lo := 328) (n := 184) hf1 h.hN hle1
    (by decide) (fun _ h ↦ by cases h) (by decide) h.ctx.frame_outs hlad hc1 hp1
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hh ↦
      hh.elim (fun hh ↦ .inr (.inl (by change InRange (loc m0 328) 184 _; rw [← hx0]; exact hh)))
        .inl, hq.2.2⟩) fun m2 hf2 hq2 hcs2 ↦ ?_
  obtain ⟨hL, hch, hsv⟩ := hq2
  rw [hx0, hx2, show st1.data.regs.X1.toNat = layout.stackLog by
    rw [hx1]; exact natCast_toUInt64_toNat hlay.stack_log_lt] at hL
  have hch' : SameOutside st1.data.dmem m2.dmem fun q ↦
      InRange (stackBelow st1.data ladderStack) ladderStack q ∨ InRange (loc m0 328) 184 q := by
    refine NativeRustcVm.SameOutside.mono hch fun q hh ↦ ?_
    rcases hh with hh | hh
    · rw [hx0] at hh; exact .inr hh
    · exact .inl hh
  have hc2 : Common a s layout cs m0 m2 :=
    hc1'.win h hf2 hle1 (by decide) (by decide) hch' hsv.2.2 fun r hr ↦ hcs2 _ (by
      simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl)
  have hwb2 := fw_win h hf1 (o' := 328) (n' := 184) hle1 (by decide) hch'
    (fun p hp ↦ by
      simp only [basisWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) hwb
  have hclaim2 := claim_win h hf1 hle1 (by decide) (by decide) hch' hclaim
  obtain ⟨hwf2, hm2⟩ := h.frame_env hf2
  have hk32 := b32_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_then hk32 run_b32 hwf2 hm2 fun st3 hm3 hc3 ↦ ?_
  have hf3 : VFr m0 st3.data := Fr.ofBlock hf2 hm2 hm3 hwf2 rfl rfl rfl (by simp)
  have hd3 := hm3.dmem_eq hwf2 rfl
  have k3 : ∀ r, r ≠ .X8 → st3.data.regs.getXReg r = m2.regs.getXReg r :=
    fun r hr ↦ (rv hm3 (v := .reg r) (by cases r <;> first | rfl | exact absurd rfl hr)).trans rfl
  have hc3' := hc2.same hf3 hd3 fun r hr ↦ k3 _ (by
    simp only [commonRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> intro he <;> cases he)
  simp only [PcOk, lad_tag hL] at hc3
  cases hl : Whir.ladder layout.stackLog m0.regs.X2.toNat with
  | none =>
    simp only [hl, Option.isNone_none, ↓reduceIte] at hc3
    rw [hp.label (j := b37Offset) label_27_at] at hc3
    obtain ⟨d3, pc3⟩ := st3
    simp only at hc3
    subst hc3
    exact fail_ladder hp h hl hf3
  | some ls =>
    simp only [hl, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hc3
    obtain ⟨-, hlen, hcnt, hlv⟩ := hl ▸ hL
    obtain ⟨d3, pc3⟩ := st3
    simp only at hc3
    subst hc3
    refine cont d3 ls ⟨hc3', hd3 ▸ hwb2, hl, hlen, ?_, ?_, ?_, ?_, hd3 ▸ hclaim2⟩
    · rw [hd3]
      change LevelsAt m2.dmem (base m0 608 + BitVec.ofNat 64 (328 + 8)) ls
      rw [← NativeRustcVm.addr_add_add]; exact hlv
    · rw [hd3]
      change NativeRustcVm.WordAt m2.dmem (base m0 608 + BitVec.ofNat 64 (328 + 176)) _
      rw [← NativeRustcVm.addr_add_add]; exact hcnt
    · exact congrArg UInt64.toBitVec ((k3 .X19 (by intro he; cases he)).trans (hcs2 .X19 rfl)) |>.trans hx19
    · exact (k3 .X22 (by intro he; cases he)).trans ((hcs2 .X22 rfl).trans hx22)

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
