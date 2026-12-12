module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsState
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names

/-! # Initialising the layer weights loop: `β`'s tables, the loop's registers -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- The frame's words of `weightWords` but the layer weights' address (`56`), which `b69` writes. -/
def entryWords (m0 : MachineData) (c : KeccakClaimW) (b : EW) : List (Nat × UInt64) :=
  [(72, b.c0), (64, b.c1), (48, .ofBitVec (sA m0 + BitVec.ofNat 64 107520)),
    (80, .ofBitVec (sA m0)), (96, c.point.size.toUInt64), (104, .ofBitVec (dA m0)),
    (112, .ofBitVec (cA m0)), (120, .ofBitVec (sA m0 + BitVec.ofNat 64 25600)),
    (216, .ofBitVec (cA m0 + 280#64)), (224, .ofBitVec (cA m0 + 16#64))]

end

public section

variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {ch b : EW} {pt lp t : Array EW} {k : Nat}

theorem weights_entry (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hsf : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    {d : MachineData} (h : C6 m0 a c ch b pt lp t s6 d) {R : MachineState → Prop}
    (cont : ∀ d', WHead m0 a c ch b pt lp t s6 0 d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b74Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b68Offset)⟩ := by
  have g := geo_of hpre
  have hWo := wFront_outs hpre
  have cx := ctx hpre (F := 2000) (by decide)
  have hpt : pt.size ≤ 30 := by rw [h.psz]; exact (claimPt hpre (fun _ h ↦ h) h.body).1
  have hlen : pt.toList.length ≤ 30 := by rw [Array.length_toList]; exact hpt
  -- `b68`: `β` in the frame, `Scaled::fill(scaled, β)`.
  have hwf := wf0 (pre_stack hpre) h.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b68Offset + b68.length)).toBitVec)
  have hm : Match (envB m0 d [] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b68Offset + b68.length)).toBitVec) (fr 24) d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 16) g h.body hwf (blk hp b68_in_code (by simp [b68])) e69
    (fun _ _ ↦ rfl) hm (by decide +kernel) (hex0 (by decide +kernel)) fun st hm1 hpc1 hb1 _ ↦ ?_
  have hfr1 := frSame_blk (o := 1224) (n := 744) hwf hm1 (by decide +kernel)
    (by decide) (by decide +kernel)
  have hts1 := ts_blk0 hpre hwf hm1 (by decide +kernel) (by decide +kernel) h.ts
  have heq1 := scr_blk0E hpre hwf hm1 (by decide +kernel) (by decide +kernel) (by decide)
    (by rw [eqK_len h.lsz]; decide) h.eq
  have hkeep := FWs.blkO (os := [80, 96, 104, 112, 120, 216, 224]) (L :=
      [(80, .ofBitVec (sA m0)), (96, c.point.size.toUInt64), (104, .ofBitVec (dA m0)),
       (112, .ofBitVec (cA m0)), (120, .ofBitVec (sA m0 + 25600#64)),
       (216, .ofBitVec (cA m0 + 280#64)), (224, .ofBitVec (cA m0 + 16#64))])
      rfl hwf hm1 (by decide +kernel) (by decide +kernel)
      (h.fw.set (fun q hq ↦ by
        left
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fw_mem))
  have htw := FWs.blkO (os := [40, 88, 176, 184, 192, 200]) rfl hwf hm1
    (by decide +kernel) (by decide +kernel) h.tw
  have hw48 := (frSame_blk (o := 48) (n := 8) hwf hm1 (by decide +kernel)
    (by decide) (by decide +kernel)).word h.w48 (by decide)
  have hw72 : NativeRustcVm.WordAt st.data.dmem (off (stackBelow m0 2016) 72) b.c0 :=
    fwW hm1 (o := 72) (v := .reg .rax) rfl rfl (by decide) (by decide +kernel) h.rax
  have hw64 : NativeRustcVm.WordAt st.data.dmem (off (stackBelow m0 2016) 64) b.c1 :=
    fwW hm1 (o := 64) (v := .reg .rdx) rfl rfl (by decide) (by decide +kernel) h.rdx
  have hL1 : FWs m0 st.data.dmem (entryWords m0 c b ++ twl t) := by
    apply FWs.append
    · intro q hq
      simp only [entryWords, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hw72
      · exact hw64
      · exact hw48
      all_goals exact hkeep _ (by fw_mem)
    · exact htw
  have hw104 := h.fw (104, .ofBitVec (dA m0)) (by unfold backWords; fw_mem)
  have hdi : reg st.data .rdi = dA m0 := (hm1.regs .rdi _ rfl).trans (fload8 hw104)
  have hsi : reg st.data .rsi = b.c0.toBitVec := (hm1.regs .rsi _ rfl).trans h.rax
  have hdx : reg st.data .rdx = b.c1.toBitVec := (hm1.regs .rdx _ rfl).trans h.rdx
  have hr15 : reg st.data .r15 = BitVec.ofNat 64 288230376151711742 :=
    (hm1.regs .r15 _ rfl).trans h.r15
  have hD := scaledArea hpre hWo hb1 (Sk := scaledFillStack) (by decide)
  refine call_then hpc1 hsf ⟨cx.stackOk (hb1.at_ hpre hWo (by decide)) (by decide),
    by rw [hdi, scaled_eq]; exact ⟨hD.1, hD.2.1⟩, by rw [hdi, scaled_eq]; exact hD.2.2⟩
    fun st2 hpc2 hrsp2 hq2 ↦ ?_
  obtain ⟨hsc, hch, hsv⟩ := hq2
  rw [hdi, hsi, hdx, ewArg_ew] at hsc
  rw [hdi, scaled_eq] at hch
  have hso : SameOutside st.data.dmem st2.data.dmem (fun q ↦
      InRange (stackBelow st.data scaledFillStack) scaledFillStack q ∨ InRange (dA m0) 22528 q) :=
    NativeRustcVm.SameOutside.mono hch fun _ hq ↦ hq.symm
  have hb2 : Body m0 (wFront m0) 24 st2.data :=
    Body.callX hpre hWo hb1 hsv hrsp2 (by decide) hso fun _ hq ↦ .inl (.inr (.inr hq))
  have hts2 := ts_callX hpre hWo hb1 hsv.2 (by decide) hso
    (fun _ hq ↦ ⟨(d_apart hpre hq).2.1, (d_apart hpre hq).2.2.1⟩) hts1
  have hfr2 : FrSame m0 st.data.dmem st2.data.dmem 24 2000 :=
    frSame_call g hb1 (by decide) hso (by decide) (by decide) fun _ hq ↦
      (d_apart hpre hq).1 _ _ (by decide)
  have heq2 := scr_call hpre hWo hb1 (by decide) hso (by decide)
    (by rw [eqK_len h.lsz]; decide) (fun _ hq ↦ (d_apart hpre hq).2.2.2 _ _ (by rw [eqK_len h.lsz]; decide)) heq1
  have hL2 := FWs.keepR (os := [72, 64, 48, 80, 96, 104, 112, 120, 216, 224, 40, 88, 176, 184,
    192, 200]) rfl hfr2 (by decide +kernel) hL1
  have hr15_2 := (hsv.1 .r15 rfl).trans hr15
  have hmu2 := (hfr1.sub (o' := 1704) (n' := 264) (by decide) (by decide)).buf h.mu
  have hmu2 := (hfr2.sub (o' := 1704) (n' := 264) (by decide) (by decide)).buf hmu2
  have hpt2 := (hfr1.sub (o' := 1224) (n' := 480) (by decide) (by decide)).ews h.hpt (by omega)
  have hpt2 := (hfr2.sub (o' := 1224) (n' := 480) (by decide) (by decide)).ews hpt2 (by omega)
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2 hb2 hts2 hL2 hr15_2 hmu2 hpt2 heq2 hsc
  subst hpc2
  -- `b69`: the loop's registers, the layer weights' address.
  rw [show k + NativeRustcVmX64.Vm.VerifyLayer.b68Offset + b68.length =
      k + NativeRustcVmX64.Vm.VerifyLayer.b69Offset from by
    rw [Nat.add_assoc, NativeRustcVmX64.Vm.VerifyLayer.b68_next]]
  have hwf3 := wf0 (pre_stack hpre) hb2 (vars := fun _ ↦ 0) (ret := 0)
  have hm3 : Match (envB m0 d2 [] (fun _ ↦ 0) 0) (fr 24) d2 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb2.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 24) g hb2 hwf3 (blk hp b69_in_code (by simp [b69])) e70 nofun hm3
    (by decide +kernel) (hex0 (by decide +kernel)) fun st3 hm4 hpc4 hb4 _ ↦ ?_
  have hw80 := hL2 (80, .ofBitVec (sA m0))
    (by apply List.mem_append_left; unfold entryWords; fw_mem)
  have hl80 : (envB m0 d2 [] (fun _ ↦ 0) 0).load 0 80 8 = sA m0 := fload8 hw80
  have hE : BinOp.apply .add .W64 ((envB m0 d2 [] (fun _ ↦ 0) 0).load 0 80 8)
      (BitVec.ofNat 64 51200) = sA m0 + BitVec.ofNat 64 51200 := by rw [add64, hl80]
  have hw56 : NativeRustcVm.WordAt st3.data.dmem (off (stackBelow m0 2016) 56)
      (.ofBitVec (sA m0 + BitVec.ofNat 64 51200)) :=
    fwW hm4 rfl rfl (by decide) (by decide +kernel) (by exact hE)
  have hfr3 := frSame_blk (o := 1224) (n := 744) hwf3 hm4 (by decide +kernel)
    (by decide) (by decide +kernel)
  have hL3 := FWs.blkO (os := [72, 64, 48, 80, 96, 104, 112, 120, 216, 224, 40, 88, 176, 184,
    192, 200]) rfl hwf3 hm4 (by decide +kernel) (by decide +kernel) hL2
  have hfw : FWs m0 st3.data.dmem (weightWords m0 c t b) := by
    apply FWs.append
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 3 exact hL3 _ (by apply List.mem_append_left; unfold entryWords; fw_mem)
      · exact hw56
      all_goals exact hL3 _ (by apply List.mem_append_left; unfold entryWords; fw_mem)
    · exact fun q hq ↦ hL3 q (List.mem_append_right _ hq)
  have hmem : WMem m0 a c ch b pt lp t s6 0 st3.data.dmem :=
    ⟨ts_blk0 hpre hwf3 hm4 (by decide +kernel) (by decide +kernel) hts2, hfw,
      (hfr3.sub (o' := 1704) (n' := 264) (by decide) (by decide)).buf hmu2,
      (hfr3.sub (o' := 1224) (n' := 480) (by decide) (by decide)).ews hpt2 (by omega),
      scr_blk0E hpre hwf3 hm4 (by decide +kernel) (by decide +kernel) (by decide)
        (by rw [eqK_len h.lsz]; decide) heq2,
      fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      hsc.keep g.hd (hm4.sameOutside hwf3) fun q hq hw ↦
        (d_apart hpre (q := q) hq).1 0 2016 (by decide)
          (by rw [NativeRustcVm.Transcript.off_zero]
              exact written0 g (by decide +kernel) (by decide +kernel) hw)⟩
  have hh : WHead m0 a c ch b pt lp t s6 0 st3.data :=
    ⟨hb4, hmem, by decide, hm4.regs .r14 _ rfl, hm4.regs .rbp _ rfl,
      (hm4.regs .r8 _ rfl).trans hl80, (hm4.regs .r15 _ rfl).trans hr15_2⟩
  simp only [PcOk] at hpc4
  rw [lbl hp b74_in_code rfl] at hpc4
  exact at_pc hpc4 (cont st3.data hh)

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
