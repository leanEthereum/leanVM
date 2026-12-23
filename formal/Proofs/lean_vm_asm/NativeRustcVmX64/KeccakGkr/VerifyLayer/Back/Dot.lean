module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Factors
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! `b54` initializes the three cubic accumulator limbs. The loop (`b55`–`b57`) calls
`dot` on each 64-element lane, scales by the lane's factor, and XORs the three limbs. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt tstateBytes off off_off)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

abbrev laneSlice (c : KeccakClaimW) (i : Nat) : Array EW := c.weights.extract (64 * i) (64 * i + 64)

def laneAcc (lp : Array EW) (c : KeccakClaimW) (n : Nat) : EW :=
  Nat.fold n (fun i _ acc ↦ acc + (laneEq lp).getD i 0 * dot (sliceEq lp) (laneSlice c i)) 0

structure DotHead (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (v : EW) (s : TState) (j : Nat) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : CheckLive m c ch pt lp t v d.dmem
  cur : reg d .rbx = off (oldWeights m) (1536 * j)
  idx : reg d .r15 = BitVec.ofNat 64 (24 * j)
  acc0 : reg d .r12 = (laneAcc lp c j).c0.toBitVec
  acc1 : reg d .r14 = (laneAcc lp c j).c1.toBitVec
  acc2 : reg d .r13 = (laneAcc lp c j).c2.toBitVec

end

private theorem fold_range (f : Nat → EW) (n : Nat) :
    Nat.fold n (fun i _ acc ↦ acc + f i) 0 = (List.range n).foldl (fun acc i ↦ acc + f i) 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ih, List.range_succ, List.foldl_append]; rfl

private theorem dot_lane (xs : Array EW) (c : KeccakClaimW) (hx : xs.size = 64)
    {j : Nat} (hj : j < 25) (hw : c.weights.size = 1600) :
    dot xs (laneSlice c j) = Nat.fold 64 (fun z _ acc ↦
      acc + xs.getD z 0 * c.weights.getD (64 * j + z) 0) 0 := by
  have hy : (laneSlice c j).size = 64 := by simp [Array.size_extract, hw]; omega
  have h : (Array.zipWith (· * ·) xs (laneSlice c j)).toList =
      (List.range 64).map (fun z ↦ xs.getD z 0 * c.weights.getD (64 * j + z) 0) := by
    apply List.ext_getElem (by simp [hx, hw]; omega)
    intro i hi hj'
    have hi' : i < 64 := by simpa only [List.length_map, List.length_range] using hj'
    simp [laneSlice, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show i < xs.size by omega),
      Array.getElem?_eq_getElem (show 64 * j + i < c.weights.size by omega)]
  rw [dot, ← Array.foldl_toList, h, List.foldl_map, fold_range]

private theorem laneAcc_all (lp : Array EW) (c : KeccakClaimW)
    (hs : (sliceEq lp).size = 64) (hw : c.weights.size = 1600) :
    laneAcc lp c 25 = keccakLocalDot (laneEq lp) (sliceEq lp) c.weights := by
  unfold laneAcc keccakLocalDot
  congr 1
  funext i hi acc
  rw [dot_lane _ _ hs hi hw]

public section

variable [Labels] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

/-- The selected old-weight lane is always a slice of the unchanged scratch input. -/
theorem old_lane (hpre : VerifyLayerPre a s c m) {d : MachineData} (hb : Body m (wFront m) 0 d)
    {j : Nat} (hj : j < 25) : EWsAt d.dmem (off (oldWeights m) (1536 * j)) (laneSlice c j).toList := by
  have h := hb.oldWeights hpre
  have hw : c.weights.size = 1600 := h.1
  have hx := ews_extract h.2 (o := 64 * j) (n := 64) (by rw [hw]; omega)
  rwa [show 24 * (64 * j) = 1536 * j by omega] at hx

private theorem old_lane_ok (hpre : VerifyLayerPre a s c m) {d : MachineData} (hb : Body m (wFront m) 0 d)
    {j : Nat} (hj : j < 25) : SliceOk d (off (oldWeights m) (1536 * j)) 64#64 dotStack := by
  unfold oldWeights SliceOk
  rw [off_off]
  have hbase : (if reg m .rdx = 0 then NativeRustcVm.KeccakGkr.firstWeightsOff
      else NativeRustcVm.KeccakGkr.weightsOff) ≤ 38400 := by split <;> native_decide
  exact scratch_slice_ok hpre (front_outs hpre) hb (n := 1536) (by native_decide) (by omega) (by omega)

private theorem dot_apart (hpre : VerifyLayerPre a s c m) {o : Nat} (ho : o + 1536 ≤ 167400) :
    Apart (backLoc m 16) 24 (off (sA m) o) 1536 := by
  have g := geo_of hpre
  have := g.hss
  have := g.hN
  unfold Apart
  rw [g.fa (by native_decide), g.sa (by omega)]
  omega

private theorem dot_body_block (hpre : VerifyLayerPre a s c m) {d d' : MachineData}
    {ret : BitVec 64} {S : SState} (hwf : (envB m d [] (fun _ ↦ 0) ret).WF)
    (hm : Match (envB m d [] (fun _ ↦ 0) ret) S d')
    (hbr : belowRet frameBytes S = true) (hmem : S.mem.all (fun w ↦ w.r == 0) = true)
    (hin : writesIn S = true) (hlo : missB 40 32 S = true) (hhi : missB 96 2648 S = true)
    {pt lp t : Array EW} {ch v : EW} (h : CheckLive m c ch pt lp t v d.dmem)
    (hl : (laneEq lp).size = 32) (hz : (sliceEq lp).size = 64) : CheckLive m c ch pt lp t v d'.dmem := by
  refine h.keep (frSame_blk hwf hm hin (by native_decide) hlo) (frSame_blk hwf hm hin (by native_decide) hhi) ?_ hl
  refine keep_scratch hpre (fun _ hw ↦ (written_chg (W := fun _ ↦ False) (geo_of hpre)
    hbr (hex0 hmem) hw).elim id False.elim) (hm.sameOutside hwf) (o := 161280) (by rw [hz]; native_decide) h.slices

end

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {k : Nat} {pt lp t : Array EW} {ch v : EW} {ss : TState}

/-- The lane loop, with an explicit decreasing number of actual block iterations. -/
theorem dot_loop (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hlsz : lp.size = 11) (hl : (laneEq lp).size = 32) (hz : (sliceEq lp).size = 64)
    (cont : ∀ d', DotDone m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b58Offset)⟩) :
    ∀ r j d, j + r = 25 → 0 < r → DotHead m a c ch pt lp t v ss j d →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b55Offset)⟩ := by
  intro r
  induction r with
  | zero => intro j d _ hr; omega
  | succ r ih =>
    intro j d hj _ h
    have g := geo_of hpre
    have hW := front_outs hpre
    have hS := pre_stack hpre
    have cx := ctx hpre (F := 3920) (by native_decide)
    have hNd : 3920 + dotStack ≤ verifyLayerStack := by native_decide
    have hNm : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
    have hj0 : j < 25 := by omega
    have hlen : c.weights.size = 1600 := (pre_w hpre).1
    refine back_block (o := 0) g hS h.body (blk hp b55_in_code (by simp [b55])) e55
      (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
    have hwf := wf0 hS h.body (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b55Offset + b55.length)).toBitVec)
    have hv := dot_body_block hpre hwf hm (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) h.live hl hz
    have ht := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.tape
    have e0 : reg st.data .rdi = backLoc m 16 := (hm.regs .rdi (.ptr 0 16) rfl).trans rfl
    have e1 : reg st.data .rsi = sliceAddr m := (hm.regs .rsi (.load 0 64 8) rfl).trans (back_load h.live.slicePtr)
    have e2 : reg st.data .rdx = 64#64 := hm.regs .rdx (.lit 64) rfl
    have e3 : reg st.data .rcx = off (oldWeights m) (1536 * j) := (hm.regs .rcx _ rfl).trans h.cur
    have e4 : reg st.data .r8 = 64#64 := hm.regs .r8 (.lit 64) rfl
    have hrbp : reg st.data .rbp = backLoc m 16 := (hm.regs .rbp (.ptr 0 16) rfl).trans rfl
    have hOut := back_out hpre hW hb hNd (o := 16) (n := 24) (by native_decide) (by native_decide)
    have hdpre : DotPre st.data := by
      unfold DotPre EWResultOk EWResultApart
      rw [e0, e1, e2, e3, e4]
      refine ⟨cx.stackOk (hb.at_ hpre hW (by native_decide)) hNd, ?_, old_lane_ok hpre hb hj0,
        ⟨⟨hOut.1, hOut.2.1⟩, hOut.2.2.2.2.1⟩, dot_apart hpre (by native_decide), ?_, by decide⟩
      · exact scratch_slice_ok hpre hW hb hNd (o := 161280) (n := 1536) (by native_decide) (by native_decide)
      · unfold oldWeights
        rw [off_off]
        have hbase : (if reg m .rdx = 0 then NativeRustcVm.KeccakGkr.firstWeightsOff
            else NativeRustcVm.KeccakGkr.weightsOff) ≤ 38400 := by split <;> native_decide
        exact dot_apart hpre (by omega)
    refine call_then hpc hdot hdpre fun st1 hpc1 hsp1 ⟨hv_dot, hx, hsv⟩ ↦ ?_
    rw [e0, e1, e2, e3, e4, back_slice hv.slices (by simpa using hz.symm),
      back_slice (old_lane hpre hb hj0) (by simp [laneSlice, Array.size_extract, hlen]; omega)] at hv_dot
    rw [e0] at hx
    obtain ⟨hb1, ht1, hf1, hs1⟩ := local_call_frame hpre hW hb hNd (by native_decide) (by native_decide) hx hsv hsp1
    have hvs1 := keep_scratch hpre hs1 hx (o := 161280) (by rw [hz]; native_decide) hv.slices
    have hv1 := hv.keep (hf1 40 32 (by native_decide) (by native_decide) (by native_decide))
      (hf1 96 2648 (by native_decide) (by native_decide) (by native_decide)) hvs1 hl
    have ht1' := ht1 _ ht
    have hrbp1 := (hsv.1 .rbp rfl).trans hrbp
    have r15 := (hsv.1 .r15 rfl).trans ((hm.regs .r15 _ rfl).trans h.idx)
    change st1.pc = Host.addrOf (k + b56Offset) at hpc1
    refine back_at_pc hpc1 (back_block (o := 0) g hS hb1 (blk hp b56_in_code (by simp [b56])) e56
      (by native_decide) (by native_decide) fun st2 hm2 hpc2 hb2 ↦ ?_)
    have hwf2 := wf0 hS hb1 (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b56Offset + b56.length)).toBitVec)
    have hv2 := dot_body_block hpre hwf2 hm2 (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) (by native_decide) hv1 hl hz
    have hf2 : FrSame m st1.data.dmem st2.data.dmem 16 24 :=
      frSame_blk hwf2 hm2 (by native_decide) (by native_decide) (by native_decide)
    have ht2 := back_tape_blk hpre hwf2 hm2 (by native_decide) (by native_decide) ht1'
    have m0' : reg st2.data .rdi = backLoc m 72 := (hm2.regs .rdi (.ptr 0 72) rfl).trans rfl
    have m1' : reg st2.data .rsi = backLoc m (576 + 24 * j) := by
      rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, r15, BinOp.apply, low_W64, ext_W64]
      change 568#64 + ((stackBelow m frameBytes + 8#64) + BitVec.ofNat 64 (24 * j)) = _
      unfold backLoc off
      rw [BitVec.ofNat_add]
      bv_omega
    have m2' : reg st2.data .rdx = backLoc m 16 := (hm2.regs .rdx _ rfl).trans hrbp1
    have hew : EWAt st2.data.dmem (backLoc m (576 + 24 * j)) ((laneEq lp).getD j 0) := by
      have hlt : j < (laneEq lp).size := by omega
      have he := NativeRustcVm.ewsAt_getElem hv2.lanes (i := j) (by simpa using hlt)
      rw [show backLoc m 576 + BitVec.ofNat 64 (24 * j) = backLoc m (576 + 24 * j) from off_off _ _ _] at he
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] using he
    have hm_pre : EWMulPre st2.data := by
      unfold EWMulPre
      rw [m0', m1', m2']
      exact ⟨cx.stackOk (hb2.at_ hpre hW (by native_decide)) hNm,
        localEWArg hpre hW hb2 hNm (by native_decide) (by native_decide), localEWArg hpre hW hb2 hNm (by omega) (by omega),
        localEWArg hpre hW hb2 hNm (by native_decide) (by native_decide)⟩
    refine call_then hpc2 hmul hm_pre fun st3 hpc3 hsp3 ⟨hmul', hm_so, hm_sv⟩ ↦ ?_
    rw [m0', m1', m2', NativeRustcVm.ewOf_of_ewAt hew, NativeRustcVm.ewOf_of_ewAt (hf2.ew hv_dot)] at hmul'
    rw [m0'] at hm_so
    obtain ⟨hb3, ht3, hf3, hs3⟩ := local_call_frame hpre hW hb2 hNm (o := 72) (n := 24)
      (by native_decide) (by native_decide) hm_so hm_sv hsp3
    have hv3 := hv2.keep (hf3 40 32 (by native_decide) (by native_decide) (by native_decide))
      (hf3 96 2648 (by native_decide) (by native_decide) (by native_decide))
      (keep_scratch hpre hs3 hm_so (o := 161280) (by rw [hz]; native_decide) hv2.slices) hl
    have ht3' := ht3 _ ht2
    have hold (r : Reg64) (hr : calleeSaved r = true)
        (h2 : reg st2.data r = reg st1.data r) (h1 : reg st.data r = reg d r) :
        reg st3.data r = reg d r := (hm_sv.1 r hr).trans (h2.trans ((hsv.1 r hr).trans h1))
    have h15 := hold .r15 rfl (hm2.regs .r15 _ rfl) (hm.regs .r15 _ rfl)
    have hbx := hold .rbx rfl (hm2.regs .rbx _ rfl) (hm.regs .rbx _ rfl)
    have h12 := hold .r12 rfl (hm2.regs .r12 _ rfl) (hm.regs .r12 _ rfl)
    have h14 := hold .r14 rfl (hm2.regs .r14 _ rfl) (hm.regs .r14 _ rfl)
    have h13 := hold .r13 rfl (hm2.regs .r13 _ rfl) (hm.regs .r13 _ rfl)
    change st3.pc = Host.addrOf (k + b57Offset) at hpc3
    refine back_at_pc hpc3 (back_block (o := 8) g hS hb3 (blk hp b57_in_code (by simp [b57])) e57
      (by native_decide) (by native_decide) fun st4 hm4 hpc4 hb4 ↦ ?_)
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (wf0 hS hb3) rfl
    obtain ⟨hw0, hw1, hw2⟩ := NativeRustcVm.ewAt_iff.mp hmul'
    change WordAt st3.data.dmem (off (backLoc m 72) 8) _ at hw1
    change WordAt st3.data.dmem (off (backLoc m 72) 16) _ at hw2
    rw [off_off] at hw1 hw2
    have hp0 : reg st4.data .r12 = (laneAcc lp c (j + 1)).c0.toBitVec := by
      rw [show reg st4.data .r12 = _ from hm4.regs .r12 _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, h12, h.acc0, back_load hw0, laneAcc, Nat.fold_succ]
      rfl
    have hp1 : reg st4.data .r14 = (laneAcc lp c (j + 1)).c1.toBitVec := by
      rw [show reg st4.data .r14 = _ from hm4.regs .r14 _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, h14, h.acc1, back_load hw1, laneAcc, Nat.fold_succ]
      rfl
    have hp2 : reg st4.data .r13 = (laneAcc lp c (j + 1)).c2.toBitVec := by
      rw [show reg st4.data .r13 = _ from hm4.regs .r13 _ rfl]
      simp only [Sym.eval, Env.ofMachine_regs, h13, h.acc2, back_load hw2, laneAcc, Nat.fold_succ]
      rfl
    have eidx : BinOp.apply .add .W64 24#64 (reg st3.data .r15) = BitVec.ofNat 64 (24 * (j + 1)) := by
      rw [h15, h.idx]
      change 24#64 + BitVec.ofNat 64 (24 * j) = _
      rw [BitVec.add_comm, ← BitVec.ofNat_add]
      congr 1

    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eidx] at hpc4
    by_cases hz0 : r = 0
    · have hJ : j + 1 = 25 := by omega
      rw [hJ, laneAcc_all lp c hz hlen] at hp0 hp1 hp2
      simp only [hJ] at hpc4
      change st4.pc = Host.addrOf (k + b58Offset) at hpc4
      exact back_at_pc hpc4 (cont st4.data ⟨hb4, by rwa [hd4], by rwa [hd4], hlsz, hp0, hp1, hp2⟩)
    · have hne : (BitVec.ofNat 64 (24 * (j + 1)) == 600#64) = false := by
        apply beq_eq_false_iff_ne.mpr
        intro he
        have he' := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat] at he'
        change (24 * (j + 1)) % 2 ^ 64 = 600 at he'
        omega
      simp only [CmpOp.apply, low_W64, hne, Bool.not_false, ↓reduceIte] at hpc4
      have hcur : reg st4.data .rbx = off (oldWeights m) (1536 * (j + 1)) := by
        rw [show reg st4.data .rbx = _ from hm4.regs .rbx _ rfl]
        simp only [Sym.eval, Env.ofMachine_regs, hbx, h.cur]
        change 1536#64 + off (oldWeights m) (1536 * j) = _
        rw [BitVec.add_comm]
        change off (off (oldWeights m) (1536 * j)) 1536 = _
        rw [off_off]
        congr 1

      have hidx : reg st4.data .r15 = BitVec.ofNat 64 (24 * (j + 1)) :=
        (hm4.regs .r15 (.bin .add .W64 (.lit 24) (.reg .r15)) rfl).trans eidx
      exact back_at_pc (hpc4.trans (hp.label label_29_at)) (ih (j + 1) st4.data (by omega) (by omega)
        ⟨hb4, by rwa [hd4], by rwa [hd4], hcur, hidx, hp0, hp1, hp2⟩)

/-- Spill the old comparison value and initialize the lane traversal without changing a factor. -/
theorem dot_run (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d : MachineData} (h : Factors m a c ch pt lp t v ss d)
    (cont : ∀ d', DotDone m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b58Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b54Offset)⟩ := by
  have g := geo_of hpre
  have hS := pre_stack hpre
  have hs : (sliceEq lp).size = 64 := by simp [sliceEq, NativeRustcVm.size_eqKernel, h.plain.lsz]
  have hl : (laneEq lp).size = 32 := by simp [laneEq, NativeRustcVm.size_eqKernel, h.plain.lsz]
  refine back_block (o := 8) g hS h.plain.body (blk hp b54_in_code (by simp [b54])) e54
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.plain.body (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b54Offset + b54.length)).toBitVec)
  have hf {o n : Nat} (ho : o + n ≤ 3928) (hs : missB o n _ = true) :=
    frSame_blk hwf hm (by native_decide) ho hs
  have hhi := hf (o := 104) (n := 2640) (by native_decide) (by native_decide)
  have hlow := hf (o := 48) (n := 8) (by native_decide) (by native_decide)
  have hh {o : Nat} {w : UInt64} (h1 : 104 ≤ o) (h2 : o + 8 ≤ 2744)
      (hw : WordAt d.dmem (backLoc m o) w) : WordAt st.data.dmem (backLoc m o) w :=
    (hhi.sub (n' := 8) h1 h2).word hw (by native_decide)
  have hB := h.plain.live
  have hargs : BackArgs m st.data.dmem := ⟨hlow.word hB.args.oldWeights (by native_decide),
    hh (by native_decide) (by native_decide) hB.args.tape, hh (by native_decide) (by native_decide) hB.args.scratch,
    hh (by native_decide) (by native_decide) hB.args.claim, hh (by native_decide) (by native_decide) hB.args.weights,
    hh (by native_decide) (by native_decide) hB.args.point, hh (by native_decide) (by native_decide) hB.args.mu⟩
  have hlive : BackLive m c ch pt st.data.dmem := ⟨hargs,
    (hhi.sub (o' := 2352) (n' := 392) (by native_decide) (by native_decide)).buf hB.mu,
    (hhi.sub (o' := 288) (n' := 24) (by native_decide) (by native_decide)).ew hB.kappa,
    (hhi.sub (o' := 1368) (n' := 720) (by native_decide) (by native_decide)).ews hB.point (by
      simpa using Nat.mul_le_mul_left 24 hB.cap), hB.psz, hB.cap,
    hh (by native_decide) (by native_decide) hB.pointCount⟩
  have hslice := keep_scratch hpre
    (fun _ hw ↦ (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hw).elim id False.elim)
    (hm.sameOutside hwf) (o := 161280) (by rw [hs]; native_decide) h.slices
  have hsptr := back_store hm (o := 64) (v := .reg .rbx) (by native_decide) (by native_decide)
  have hv0 := back_store hm (o := 56) (v := .reg .r12) (by native_decide) (by native_decide)
  have hv1 := back_store hm (o := 40) (v := .reg .r15) (by native_decide) (by native_decide)
  have hv2 := back_store hm (o := 96) (v := .reg .r14) (by native_decide) (by native_decide)
  simp only [Sym.eval, Env.ofMachine_regs, h.sliceReg] at hsptr
  simp only [Sym.eval, Env.ofMachine_regs, h.plain.v0, UInt64.ofBitVec_toBitVec] at hv0
  simp only [Sym.eval, Env.ofMachine_regs, h.plain.v1, UInt64.ofBitVec_toBitVec] at hv1
  simp only [Sym.eval, Env.ofMachine_regs, h.plain.v2, UInt64.ofBitVec_toBitVec] at hv2
  have hmem : CheckLive m c ch pt lp t v st.data.dmem := ⟨hlive,
    (hhi.sub (o' := 216) (n' := 72) (by native_decide) (by native_decide)).ews h.plain.values (by simp [h.plain.tsz]), h.plain.tsz,
    (hhi.sub (o' := 576) (n' := 768) (by native_decide) (by native_decide)).ews h.lanes (by simp [hl]),
    hslice, hsptr, hv0, hv1, hv2⟩
  have ht := back_tape_blk hpre hwf hm (by native_decide) (by native_decide) h.plain.tape
  have hbx : reg st.data .rbx = off (oldWeights m) (1536 * 0) := by
    rw [show reg st.data .rbx = _ from hm.regs .rbx (.load 0 48 8) rfl]
    simp only [Sym.eval, back_load hB.args.oldWeights, Nat.mul_zero, NativeRustcVm.Transcript.off_zero]
  change st.pc = Host.addrOf (k + b55Offset) at hpc
  have hzero : laneAcc lp c 0 = 0 := by simp [laneAcc]
  refine back_at_pc hpc (dot_loop hp hpre hdot hmul h.plain.lsz hl hs cont 25 0 st.data (by native_decide) (by native_decide)
    ⟨hb, ht, hmem, hbx, hm.regs .r15 (.lit 0) rfl, ?_, ?_, ?_⟩)
  · rw [hzero]; exact hm.regs .r12 (.lit 0) rfl
  · rw [hzero]; exact hm.regs .r14 (.lit 0) rfl
  · rw [hzero]; exact hm.regs .r13 (.lit 0) rfl

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
