module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.DotState
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVm.Arrays.EqKernel

/-! The second check factors the equality table into its 64 bit positions and 32 lanes.
Only the first 25 lane factors enter the check and the next claim. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt tstateBytes off off_off)
open NativeRustcVm (EWAt EWsAt)
open NativeRustcVm.KeccakGkr (scratchBytes)

@[expose] public section



structure Factors (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (v : EW) (s : TState) (d : MachineData) : Prop where
  plain : C4 m a c ch pt lp t v s d
  lanes : EWsAt d.dmem (backLoc m 576) (laneEq lp).toList
  slices : EWsAt d.dmem (sliceAddr m) (sliceEq lp).toList
  sliceReg : reg d .rbx = sliceAddr m

end

public section

variable {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

/-- The selected subarray begins at its cubic element's byte offset. -/
theorem ews_extract {d : DataMem} {b : BitVec 64} {xs : Array EW} (h : EWsAt d b xs.toList)
    {o n : Nat} (hn : o + n ≤ xs.size) :
    EWsAt d (off b (24 * o)) (xs.extract o (o + n)).toList := by
  apply NativeRustcVm.ewsAt_iff.mpr
  intro i hi
  have hlen : (xs.extract o (o + n)).size = n := by simp [Array.size_extract]; omega
  have hi₀ : i < n := by simpa only [Array.length_toList, hlen] using hi
  have hi' : o + i < xs.toList.length := by simpa using (show o + i < xs.size by omega)
  have he := NativeRustcVm.ewsAt_getElem h hi'
  rw [off, NativeRustcVm.addr_add_add, show 24 * o + 24 * i = 24 * (o + i) by omega]
  simpa only [Array.toList_extract, List.getElem_take, List.getElem_drop] using he

/-- The model slice of a represented array is the array itself. -/
theorem back_slice {d : MachineData} {b n : BitVec 64} {xs : Array EW}
    (h : EWsAt d.dmem b xs.toList) (hn : n.toNat = xs.size) : slice d b n = xs := by
  unfold slice
  rw [hn, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt h]


/-- The scratch area and the stack do not alias. -/
theorem scratch_slice_ok [Labels] (hpre : VerifyLayerPre a s c m) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m q) {d : MachineData} (hb : Body m W 0 d)
    {N o n : Nat} (hN : 3920 + N ≤ verifyLayerStack) (ho : o < 167400) (hn : o + n ≤ 167400) :
    Readable d (off (sA m) o) n ∧ OffStack d (off (sA m) o) n N := by
  have g := geo_of hpre
  have hx := areas_ok (pre_areas hpre) (r := ⟨sA m, scratchBytes⟩) (.inl (by simp))
  have hc := (ctx hpre (F := 3920) (by native_decide))
  have hsc := g.hss
  have hn0 := g.hN
  have hs := g.hs
  refine ⟨⟨fun i hi ↦ ?_, by change _ ≤ _; rw [g.sa ho]; omega⟩, ?_⟩
  · change (d.dmem.get? (off (off (sA m) o) i)).isSome = true
    rw [off_off]
    exact hb.fr.kept _ (hx.1 _ (by change o + i < 167400; omega))
  · refine hc.apart (hb.at_ hpre hW (by native_decide)) hN ?_
    unfold NativeRustcVm.Apart

    rw [g.sa ho, g.sbN, stack_eq]
    omega

private theorem scratch_not_stack [Labels] (hpre : VerifyLayerPre a s c m) {q : BitVec 64}
    (hq : InRange (sA m) 167400 q) : ¬InRange (stackBelow m verifyLayerStack) verifyLayerStack q := by
  have g := geo_of hpre
  have hs := g.hss
  have hn := g.hN
  have ht := g.top
  have hq' := (Sym.inRange_iff g.hs).mp hq
  rw [Sym.inRange_iff (by rw [g.sbN, stack_eq]; omega), g.sbN, stack_eq]
  omega

/-- A write restricted to this function's stack preserves any represented scratch subarray. -/
theorem keep_scratch [Labels] (hpre : VerifyLayerPre a s c m) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hR : ∀ q, R q → InRange (stackBelow m verifyLayerStack) verifyLayerStack q)
    (hs : SameOutside d d' R) {o : Nat} {xs : Array EW} (hn : o + 24 * xs.size ≤ 167400)
    (hx : EWsAt d (off (sA m) o) xs.toList) : EWsAt d' (off (sA m) o) xs.toList := by
  refine NativeRustcVm.BytesAt.of_sameOutside hx hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi
  exact scratch_not_stack hpre
    (inRange_of_off (geo_of hpre).hs hn (NativeRustcVm.inRange_add hi (by omega))) (hR _ hq)

/-- The slice kernel writes neither the transcript sponge nor any proof byte. -/
theorem scratch_not_t [Labels] (hpre : VerifyLayerPre a s c m) {q : BitVec 64}
    (hq : InRange (sA m) 167400 q) : ¬InRange (tA m) tstateBytes q ∧ ¬InRange a.addr a.size q := by
  have g := geo_of hpre
  have hta := pre_apart hpre (w := ⟨sA m, scratchBytes⟩) (by simp) (r := a) (by simp)
  have ha := (pre_ts hpre).footprint.2.1.2
  refine ⟨?_, NativeRustcVm.Apart.not_inRange hta g.hs ha hq⟩
  have hh := g.htsc
  have hq' := (Sym.inRange_iff g.hs).mp hq
  change ¬InRange (tA m) 728 q
  rw [Sym.inRange_iff g.ht]
  omega

/-- `Changes` from a local call, with the callee stack and its output both in our stack. -/
theorem local_call_frame [Labels] (hpre : VerifyLayerPre a s c m) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m q) {mc d : MachineData} (hb : Body m W 0 mc)
    {N o n : Nat} (hN : 3920 + N ≤ verifyLayerStack) (ho : 8 ≤ o) (hn : o + n ≤ 3872)
    (hso : Changes mc d N (backLoc m o) n) (hsv : Saved mc d) (hsp : rspOf d = rspOf mc + 8#64) :
    Body m W 8 d ∧ (∀ t, TStateAt mc.dmem (tA m) a t → TStateAt d.dmem (tA m) a t) ∧
      (∀ j l, 8 ≤ j → j + l ≤ 3920 → (j + l ≤ o ∨ o + n ≤ j) → FrSame m mc.dmem d.dmem j l) ∧
      ∀ q, (Local m o n q ∨ InRange (stackBelow mc N) N q) →
        InRange (stackBelow m verifyLayerStack) verifyLayerStack q := by
  have g := geo_of hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hat := hb.at_ hpre hW (by native_decide)
  have hs : SameOutside mc.dmem d.dmem (fun q ↦ InRange (stackBelow mc N) N q ∨ Local m o n q) :=
    NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.elim .inr .inl
  have hc : ∀ q, Local m o n q ∨ InRange (stackBelow mc N) N q →
      InRange (stackBelow m verifyLayerStack) verifyLayerStack q := fun _ hq ↦
    hq.elim (back_stack hpre (by omega)) (fun hq ↦ (cx.inRange_callee hat hN hq).1)
  refine ⟨hb.backCall hpre hW hN hsv hsp hs (fun _ hq ↦ .inr (back_sub g (by omega) (by native_decide)
      ho (by omega) (by native_decide) hq)), fun _ ht ↦ ht.frame hsv.2 (fun q hq ↦ cx.stack_not_t (hc q hq)) hso,
    fun j l hj hjl hap ↦ frSame_call g hb (by rw [← stack_eq]; omega) hs hj (by omega)
      fun _ hq hq' ↦ back_miss g (by omega) (by omega) hap hq' hq, hc⟩

variable {pt lp t : Array EW} {ch v : EW} {ss : TState}

/-- The values needed for both factors are outside the kernel destinations. -/
theorem C4.keep {d d' : MachineData} (h : C4 m a c ch pt lp t v ss d) (hb : Body m (wFront m) 8 d')
    (ht : TStateAt d'.dmem (tA m) a ss) (hlo : FrSame m d.dmem d'.dmem 48 264)
    (hhi : FrSame m d.dmem d'.dmem 1368 1376)
    (hr : ∀ r ∈ [Reg64.r12, .r15, .r14], reg d' r = reg d r) : C4 m a c ch pt lp t v ss d' :=
  ⟨hb, ht, h.live.keep (hlo.sub (by native_decide) (by native_decide)) (hlo.sub (by native_decide) (by native_decide))
    (hhi.sub (by native_decide) (by native_decide)) (hhi.sub (by native_decide) (by native_decide)),
    (hhi.sub (o' := 2088) (n' := 264) (by native_decide) (by native_decide)).ews h.locals (by simp [h.lsz]), h.lsz,
    (hlo.sub (o' := 216) (n' := 72) (by native_decide) (by native_decide)).ews h.values (by simp [h.tsz]), h.tsz,
    (hr .r12 (by simp)).trans h.v0, (hr .r15 (by simp)).trans h.v1, (hr .r14 (by simp)).trans h.v2⟩

end

/-- The arithmetic blocks in this phase leave the three claim registers untouched. -/
public theorem keep_value_regs [Labels] {m d d' : MachineData} {ex : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (envB m d ex vars ret) S d')
    (h12 : S.reg .r12 = some (.reg .r12)) (h15 : S.reg .r15 = some (.reg .r15))
    (h14 : S.reg .r14 = some (.reg .r14)) :
    ∀ r ∈ [Reg64.r12, .r15, .r14], reg d' r = reg d r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hm.regs .r12 _ h12
  · exact hm.regs .r15 _ h15
  · exact hm.regs .r14 _ h14

public section

variable [Host] {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}
  {k : Nat} {pt lp t : Array EW} {ch v : EW} {ss : TState} {d : MachineData}

/-- The lane factors use the five high coordinates of the cubic point. -/
private theorem lane_kernel (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (h4 : C4 m a c ch pt lp t v ss d) (hbx4 : reg d .rbx = sliceAddr m)
    (hs4 : EWsAt d.dmem (sliceAddr m) (sliceEq lp).toList)
    (cont : ∀ d', Factors m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b54Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b52Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have hS := pre_stack hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hN : 3920 + eqKernelStack ≤ verifyLayerStack := by native_decide
  have h5 : (lp.extract 6 lp.size).size = 5 := by simp [Array.size_extract, h4.lsz]
  have hslen : (sliceEq lp).size = 64 := by simp [sliceEq, NativeRustcVm.size_eqKernel, h4.lsz]
  refine back_block (o := 0) g hS h4.body (blk hp b52_in_code (by simp [b52])) e52
    (by native_decide) (by native_decide) fun st5 hm5 hpc5 hb5 ↦ ?_
  have hwf5 := wf0 hS h4.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b52Offset + b52.length)).toBitVec)
  have hf5 {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3928) : FrSame m d.dmem st5.data.dmem o n := by
    refine frSame_blk hwf5 hm5 (by native_decide) hn ?_
    simp [missB, ho]
  have ht5 := back_tape_blk hpre hwf5 hm5 (by native_decide) (by native_decide) h4.tape
  have hpt5 := (hf5 (o := 2088) (n := 264) (by native_decide) (by native_decide)).ews h4.locals (by simp [h4.lsz])
  have ei5 : reg st5.data .rdi = backLoc m 2232 := (hm5.regs .rdi (.ptr 0 2232) rfl).trans rfl
  have eni5 : reg st5.data .rsi = 5#64 := hm5.regs .rsi (.lit 5) rfl
  have eo5 : reg st5.data .rdx = backLoc m 576 := (hm5.regs .rdx (.ptr 0 576) rfl).trans rfl
  have eno5 : reg st5.data .rcx = 32#64 := hm5.regs .rcx (.lit 32) rfl
  have hi5 := back_out hpre hW hb5 hN (o := 2232) (n := 120) (by native_decide) (by native_decide)
  have ho5 := back_out hpre hW hb5 hN (o := 576) (n := 768) (by native_decide) (by native_decide)
  have hp5 : EqKernelPre st5.data := by
    unfold EqKernelPre SliceOk
    rw [ei5, eni5, eo5, eno5]
    exact ⟨cx.stackOk (hb5.at_ hpre hW (by native_decide)) hN, by native_decide,
      ⟨⟨hi5.1, hi5.2.1⟩, hi5.2.2.2.2.1⟩, ⟨⟨ho5.1, ho5.2.1⟩, ho5.2.2.2.2.1⟩,
      back_apart g (by native_decide) (by native_decide) (by native_decide)⟩
  refine call_then hpc5 heq hp5 fun st6 hpc6 hsp6 ⟨hv6, hx6, hsv6⟩ ↦ ?_
  rw [ei5, eni5, eo5, eno5] at hv6
  rw [eo5, eno5] at hx6
  change reg st6.data .rax = 1#64 ∧ _ ∧ EWsAt st6.data.dmem (backLoc m 576)
    (eqKernel (slice st5.data (backLoc m 2232) 5#64)).toList at hv6
  have he5 : EWsAt st5.data.dmem (backLoc m 2232) (lp.extract 6 lp.size).toList := by
    have he := ews_extract hpt5 (o := 6) (n := 5) (by rw [h4.lsz])
    rw [off_off] at he
    rwa [h4.lsz]
  have hvp6 := back_slice (n := 5#64) he5 h5.symm
  rw [hvp6] at hv6
  obtain ⟨hb6, ht6, hf6, _⟩ := local_call_frame hpre hW hb5 hN (by native_decide) (by native_decide) hx6 hsv6 hsp6
  have h6c := h4.keep hb6 (ht6 _ ht5)
    ((hf5 (by native_decide) (by native_decide)).trans (hf6 _ _ (by native_decide) (by native_decide) (by native_decide)))
    ((hf5 (by native_decide) (by native_decide)).trans (hf6 _ _ (by native_decide) (by native_decide) (by native_decide))) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact (hsv6.1 r (by rcases hr with rfl | rfl | rfl <;> rfl)).trans
        (keep_value_regs hm5 rfl rfl rfl r (by simpa using hr)))
  have hbx6 := (hsv6.1 .rbx rfl).trans ((hm5.regs .rbx _ rfl).trans hbx4)
  have hs5 := keep_scratch hpre
    (fun _ hw ↦ (written_chg (W := fun _ ↦ False) g (by native_decide) (hex0 (by native_decide)) hw).elim id False.elim)
    (hm5.sameOutside hwf5) (o := 161280) (by rw [hslen]; native_decide) hs4
  have hs6 := keep_scratch hpre (fun _ hq ↦ hq.elim (back_stack hpre (by native_decide))
    (fun hq ↦ (cx.inRange_callee (hb5.at_ hpre hW (by native_decide)) hN hq).1))
    hx6 (o := 161280) (by rw [hslen]; native_decide) hs5
  change st6.pc = Host.addrOf (k + b53Offset) at hpc6
  refine back_at_pc hpc6 (back_block (o := 8) g hS h6c.body (blk hp b53_in_code (by simp [b53])) e53
    (by native_decide) (by native_decide) fun st7 hm7 hpc7 hb7 ↦ ?_)
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq (wf0 hS h6c.body) rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hv6.1] at hpc7
  change st7.pc = Host.addrOf (k + b54Offset) at hpc7
  exact back_at_pc hpc7 (cont st7.data ⟨h6c.keep hb7 (by rw [hd7]; exact h6c.tape)
    (by rw [hd7]; exact FrSame.refl _ _ _) (by rw [hd7]; exact FrSame.refl _ _ _) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact keep_value_regs hm7 rfl rfl rfl r (by simpa using hr)),
    by rw [hd7]; exact hv6.2.2, by rwa [hd7], (hm7.regs .rbx _ rfl).trans hbx6⟩)

/-- The bit positions use the six low coordinates of the cubic point. -/
theorem slice_kernel (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (h1 : C4 m a c ch pt lp t v ss d) (hbx1 : reg d .rbx = sliceAddr m)
    (cont : ∀ d', Factors m a c ch pt lp t v ss d' →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b54Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b50Offset)⟩ := by
  have g := geo_of hpre
  have hW := front_outs hpre
  have hS := pre_stack hpre
  have cx := ctx hpre (F := 3920) (by native_decide)
  have hN : 3920 + eqKernelStack ≤ verifyLayerStack := by native_decide
  have h6 : (lp.extract 0 6).size = 6 := by simp [Array.size_extract, h1.lsz]
  refine back_block (o := 0) g hS h1.body (blk hp b50_in_code (by simp [b50])) e50
    (by native_decide) (by native_decide) fun st2 hm2 hpc2 hb2 ↦ ?_
  have hwf2 := wf0 hS h1.body (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b50Offset + b50.length)).toBitVec)
  have hf2 {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3928) : FrSame m d.dmem st2.data.dmem o n := by
    refine frSame_blk hwf2 hm2 (by native_decide) hn ?_
    simp [missB, ho]
  have hpt2 := (hf2 (o := 2088) (n := 264) (by native_decide) (by native_decide)).ews h1.locals (by simp [h1.lsz])
  have ht2 := back_tape_blk hpre hwf2 hm2 (by native_decide) (by native_decide) h1.tape
  have ei : reg st2.data .rdi = backLoc m 2088 := (hm2.regs .rdi (.ptr 0 2088) rfl).trans rfl
  have eni : reg st2.data .rsi = 6#64 := hm2.regs .rsi (.lit 6) rfl
  have eo : reg st2.data .rdx = sliceAddr m := (hm2.regs .rdx _ rfl).trans hbx1
  have eno : reg st2.data .rcx = 64#64 := hm2.regs .rcx (.lit 64) rfl
  have ho2 := scratch_slice_ok hpre hW hb2 hN (o := 161280) (n := 1536) (by native_decide) (by native_decide)
  have hi2 := back_out hpre hW hb2 hN (o := 2088) (n := 144) (by native_decide) (by native_decide)
  have ha2 := hb2.at_ hpre hW (by native_decide)
  have hp2 : EqKernelPre st2.data := by
    unfold EqKernelPre SliceOk
    rw [ei, eni, eo, eno]
    refine ⟨cx.stackOk ha2 hN, by native_decide, ⟨⟨hi2.1, hi2.2.1⟩, hi2.2.2.2.2.1⟩, ho2, ?_⟩
    unfold Apart
    change (backLoc m 2088).toNat + 144 ≤ (sliceAddr m).toNat ∨
      (sliceAddr m).toNat + 1536 ≤ (backLoc m 2088).toNat
    rw [g.fa (by native_decide), g.sa (by native_decide)]
    have := g.hss
    have := g.hN
    omega
  refine call_then hpc2 heq hp2 fun st3 hpc3 hsp3 ⟨hv, hx, hsv⟩ ↦ ?_
  rw [ei, eni, eo, eno] at hv
  rw [eo, eno] at hx
  change reg st3.data .rax = 1#64 ∧ _ ∧ EWsAt st3.data.dmem (sliceAddr m)
    (eqKernel (slice st2.data (backLoc m 2088) 6#64)).toList at hv
  have he2 := ews_extract hpt2 (o := 0) (n := 6) (by rw [h1.lsz]; native_decide)
  rw [NativeRustcVm.Transcript.off_zero] at he2
  have hvp : slice st2.data (backLoc m 2088) 6#64 = lp.extract 0 6 := back_slice he2 h6.symm
  rw [hvp] at hv
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (fun q ↦
      InRange (stackBelow st2.data eqKernelStack) eqKernelStack q ∨ InRange (sliceAddr m) 1536 q) :=
    NativeRustcVm.SameOutside.mono hx fun _ hq ↦ hq.elim .inr .inl
  have hscr : ∀ q, InRange (sliceAddr m) 1536 q → InRange (sA m) 167400 q :=
    fun _ hq ↦ inRange_of_off g.hs (by decide : 161280 + 1536 ≤ 167400) hq
  have hb3 := hb2.backCall hpre hW hN hsv hsp3 hs3 fun _ hq ↦ .inl (.inr hq)
  have hts3 := ht2.frame hsv.2 (fun q hq ↦ hq.elim
    (fun hq ↦ cx.stack_not_t (cx.inRange_callee ha2 hN hq).1)
    (fun hq ↦ scratch_not_t hpre (hscr q hq))) hs3
  have hf3 {o n : Nat} (ho : 8 ≤ o) (hn : o + n ≤ 3920) :=
    frSame_call g hb2 (by native_decide) hs3 ho (by omega) fun q hq hq' ↦
      scratch_not_stack hpre (hscr q hq) (back_stack hpre hn hq')
  have h3 := h1.keep hb3 hts3 ((hf2 (by native_decide) (by native_decide)).trans (hf3 (by native_decide) (by native_decide)))
    ((hf2 (by native_decide) (by native_decide)).trans (hf3 (by native_decide) (by native_decide))) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact (hsv.1 r (by rcases hr with rfl | rfl | rfl <;> rfl)).trans
        (keep_value_regs hm2 rfl rfl rfl r (by simpa using hr)))
  have hbx3 := (hsv.1 .rbx rfl).trans ((hm2.regs .rbx _ rfl).trans hbx1)
  change st3.pc = Host.addrOf (k + b51Offset) at hpc3
  refine back_at_pc hpc3 (back_block (o := 8) g hS h3.body (blk hp b51_in_code (by simp [b51])) e51
    (by native_decide) (by native_decide) fun st4 hm4 hpc4 hb4 ↦ ?_)
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (wf0 hS h3.body) rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hv.1] at hpc4
  change st4.pc = Host.addrOf (k + b52Offset) at hpc4
  have h4 := h3.keep hb4 (by rwa [hd4]) (by rw [hd4]; exact FrSame.refl _ _ _)
    (by rw [hd4]; exact FrSame.refl _ _ _) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      exact keep_value_regs hm4 rfl rfl rfl r (by simpa using hr))
  have hbx4 := (hm4.regs .rbx _ rfl).trans hbx3
  exact back_at_pc hpc4 (lane_kernel hp hpre heq h4 hbx4 (by rw [hd4]; exact hv.2.2) cont)



end


end NativeRustcVmX64.KeccakGkr.VerifyLayer
