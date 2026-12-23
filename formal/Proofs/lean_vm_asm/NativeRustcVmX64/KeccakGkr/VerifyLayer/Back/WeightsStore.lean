module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsMul

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (EWAt ewOf)
open NativeRustcVm.Transcript (off)
open NativeRustcVm.KeccakGkr (scratchBytes)

public section

variable [Host] {m : MachineData} {k : Nat} {lp : Array EW} {b : EW} {before : DataMem}
  {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW}

private theorem scratch24 (hpre : VerifyLayerPre a s c m) (g : Geo m) {o : Nat}
    (ho : o + 24 ≤ 167400) : Readable m (off (sA m) o) 24 ∧
      OffStack m (off (sA m) o) 24 verifyLayerStack := by
  have ha := areas_ok (pre_areas hpre) (r := ⟨sA m, scratchBytes⟩) (by simp)
  have ho' : (off (sA m) o).toNat = (sA m).toNat + o := g.sa (by omega)
  have hns := g.hs
  have hs := g.hss
  have ht := g.top
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
  · change (m.dmem.get? (sA m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome
    rw [NativeRustcVm.addr_add_add]
    exact ha.1 (o + i) (show o + i < 167400 by omega)
  · change (off (sA m) o).toNat + 24 ≤ 2 ^ 64
    omega
  · unfold OffStack Apart
    rw [ho', g.sbN, stack_eq]
    have hn := g.hN
    change (sA m).toNat + 167400 ≤ (rspOf m).toNat - 5240 ∨
      (rspOf m).toNat + 8 ≤ (sA m).toNat at hs
    omega

private theorem slice_store (hp : Placed code k) (hpre : VerifyLayerPre a s c m) (g : Geo m)
    {d : MachineData} {i z : Nat} (hi : i < 25) (hz : z < 64)
    (h : WRun m before lp b (64 * i + z) d) (hHd : SliceHead m d i z (laneFactor lp b i))
    (hv : EWAt d.dmem (off (wBase m) 72) ((layerWeights lp b).getD (64 * i + z) 0))
    {R : MachineState → Prop}
    (more : ∀ d', z + 1 < 64 → WRun m before lp b (64 * i + (z + 1)) d' →
      SliceHead m d' i (z + 1) (laneFactor lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b69Offset)⟩)
    (done : ∀ d', z + 1 = 64 → WRun m before lp b (64 * (i + 1)) d' →
      SliceHead m d' i (z + 1) (laneFactor lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b71Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b70Offset)⟩ := by
  let j := 64 * i + z
  let p := off (wScratch m) (24 * j)
  let e := envB m d [(p, 24)] (fun _ ↦ 0) 0
  have hj : j < 1600 := by dsimp [j]; omega
  have hbound : 76800 + 24 * j + 24 ≤ 167400 := by omega
  have ps : p = off (sA m) (76800 + 24 * j) := by
    change sA m + BitVec.ofNat 64 76800 + BitVec.ofNat 64 (24 * j) = _
    rw [NativeRustcVm.addr_add_add]
  have hr := scratch24 hpre g hbound
  have hA := NativeRustcVmX64.Arrays.offStack_apart_frame (pre_stack hpre) (F := frameBytes)
    (by native_decide) hr.2
  have hr' : Readable m p 24 := ps.symm ▸ hr.1
  have hap : Apart (wBase m) (frameBytes + 8) p 24 := ps.symm ▸ hA
  have hwf : e.WF := wf1 (pre_stack hpre) h.body (x := (p,24))
    (fun z hz ↦ h.body.fr.kept _ (hr'.1 z hz)) hr'.2 hap
  have haddr : reg d .r13 + reg d .rbp = p := by
    rw [hHd.dst, hHd.idx]
    change wScratch m + BitVec.ofNat 64 (1536 * i) + BitVec.ofNat 64 (24 * z) = _
    rw [NativeRustcVm.addr_add_add]
    congr 2
    dsimp [j]
    omega
  have hm : Match e scratchStoreS d := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.body.rsp, trivial⟩
    trivial trivial ⟨by change reg d .r13 + reg d .rbp = p + 0#64; rw [BitVec.add_zero]; exact haddr, trivial⟩
  have hwr (S : SState) (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) {q : BitVec 64}
      (hq : Written e S q) : InRange p 24 q := by
    obtain ⟨w, hw', q', n', hh, h1, h2⟩ := hq
    obtain ⟨hr, hl⟩ := hw _ hw'
    rw [hr] at hh
    change some (p,24) = some (q',n') at hh
    cases hh
    rw [Sym.inRange_iff (hwf.noWrap 1 p 24 rfl)]
    omega
  refine Body.blk (o' := 8) g h.body hwf (blk hp b70_in_code (by simp [b70])) e70 (by intro l h; cases h)
    hm (by native_decide) ?_ fun st hst hpc hb hsame ↦ ?_
  · intro w hw hr q n hh r h1 h2
    exact Or.inr (weight_range g (o := 24 * j) (n := 24) (by omega) (by native_decide)
      (hwr _ (by native_decide) ⟨w, hw, q, n, hh, h1, h2⟩))
  have hs : SameOutside d.dmem st.data.dmem (InRange p 24) :=
    NativeRustcVm.SameOutside.mono hsame (fun _ hq ↦ hwr _ (by native_decide) hq)
  have h64 := frSame_blk hwf hst (by native_decide) (o := 64) (n := 8) (by native_decide) (by native_decide)
  obtain ⟨v0,v1,v2⟩ := wReadEW (m := m) (ret := 0) hv
  have hwr : EWAt st.data.dmem p ((layerWeights lp b).getD j 0) := by
    have hval := NativeRustcVmX64.Arrays.ewAt_of_writes hst (r := 1) (o := 0) rfl (by native_decide)
      (by native_decide : wWrite _ 1 0 (wLoad 72))
      (by native_decide : wWrite _ 1 8 (wLoad 80))
      (by native_decide : wWrite _ 1 16 (wLoad 88))
    simp only [BitVec.add_zero] at hval
    change EWAt st.data.dmem p (ewArg ((wLoad 72).eval (wEnv m d))
      ((wLoad 80).eval (wEnv m d)) ((wLoad 88).eval (wEnv m d))) at hval
    rw [v0, v1, v2] at hval
    exact hval
  have hpN := g.sa (o := 76800 + 24 * j) (by omega)
  have hpN' : p.toNat = (sA m).toNat + (76800 + 24 * j) := by rw [ps]; exact hpN
  have hk : WRun m before lp b (j + 1) st.data := by
    refine ⟨hb, fun q hq ↦ hst.kept hwf _ (h.mapped _ hq), fun q hq ↦ ?_, ?_,
      h64.word h.zptr (by native_decide), ?_⟩
    · exact (hs _ (fun hq' ↦ hq (Or.inl (Or.inr (weight_range g (o := 24 * j) (n := 24)
        (by omega) (by native_decide) hq'))))).trans (h.kept q hq)
    · exact (frSame_blk hwf hst (by native_decide) (o := 136) (n := 8) (by native_decide) (by native_decide)).word
        h.base (by native_decide)
    · intro l hl
      by_cases hl' : l = j
      · subst l; exact hwr
      apply NativeRustcVm.BytesAt.of_sameOutside (h.filled l (by omega)) hs
      intro y hy hq
      rw [NativeRustcVm.length_ewBytes] at hy
      have ha' : (off (wScratch m) (24 * l) + BitVec.ofNat 64 y).toNat =
          (sA m).toNat + (76800 + 24 * l + y) := by
        rw [off, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, g.sa (by omega)]
        omega
      have hn := g.hs
      rw [Sym.inRange_iff (by rw [hpN']; omega), hpN', ha'] at hq
      omega
  have hinc : 24#64 + reg d .rbp = BitVec.ofNat 64 (24 * (z + 1)) := by
    rw [hHd.idx, ← BitVec.ofNat_add]
    congr 1
    omega
  have hcmp : (24#64 + reg d .rbp == 1536#64) = decide (z + 1 = 64) := by
    rw [hinc, NativeRustcX64.Sym.ofNat_beq (X := 24 * (z + 1)) (k := 1536) (by omega) (by native_decide)]
    have hh : 24 * (z + 1) = 1536 ↔ z + 1 = 64 := by omega
    simp only [hh]
  have hd' : SliceHead m st.data i (z + 1) (laneFactor lp b i) := by
    refine ⟨(hst.regs .r13 (.reg .r13) rfl).trans hHd.dst, (hst.regs .rbx (.reg .rbx) rfl).trans hHd.src,
      (hst.regs .rbp (wAdd (.lit 24) (.reg .rbp)) rfl).trans hinc, ?_, ?_, ?_⟩
    · change ewArg (st.data.regs.get64 .r15) (st.data.regs.get64 .r12) (st.data.regs.get64 .r14) = _
      rw [hst.regs .r15 (.reg .r15) rfl, hst.regs .r12 (.reg .r12) rfl, hst.regs .r14 (.reg .r14) rfl]
      exact hHd.lane
    · exact (frSame_blk hwf hst (by native_decide) (o := 48) (n := 8) (by native_decide) (by native_decide)).word
        hHd.laneIdx (by native_decide)
    · exact (frSame_blk hwf hst (by native_decide) (o := 56) (n := 8) (by native_decide) (by native_decide)).word
        hHd.count (by native_decide)
  change st.pc = (if !(24#64 + reg d .rbp == 1536#64) then Labels.label label_35
    else Host.addrOf (k + b71Offset)) at hpc
  rw [hcmp] at hpc
  by_cases hn : z + 1 = 64
  · have hh := done st.data hn (show WRun m before lp b (64 * (i + 1)) st.data from
        (show j + 1 = 64 * (i + 1) by dsimp [j]; omega) ▸ hk) hd'
    have hp' : st.pc = Host.addrOf (k + b71Offset) := by simpa [hn] using hpc
    simpa only [← hp'] using hh
  · have hh := more st.data (by omega) (show WRun m before lp b (64 * i + (z + 1)) st.data from hk) hd'
    have hp' : st.pc = Host.addrOf (k + b69Offset) := by
      simpa [hn, hp.label label_35_at, show label_35Offset = b69Offset from rfl] using hpc
    simpa only [← hp'] using hh

theorem weights_slice (hp : Placed code k) (hpre : VerifyLayerPre a s c m) (g : Geo m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hIn : WInputs m lp b before) {i z : Nat} (hi : i < 25) (hz : z < 64)
    {d : MachineData} (h : WRun m before lp b (64 * i + z) d) (hHd : SliceHead m d i z (laneFactor lp b i))
    {R : MachineState → Prop}
    (more : ∀ d', z + 1 < 64 → WRun m before lp b (64 * i + (z + 1)) d' →
      SliceHead m d' i (z + 1) (laneFactor lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b69Offset)⟩)
    (done : ∀ d', z + 1 = 64 → WRun m before lp b (64 * (i + 1)) d' →
      SliceHead m d' i (z + 1) (laneFactor lp b i) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b71Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b69Offset)⟩ := by
  let ret := (Host.addrOf (k + b69Offset + b69.length)).toBitVec
  have hm : Match (wEnv m d ret) bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.body.rsp, trivial⟩ trivial trivial trivial
  refine weights_local_block g (pre_stack hpre) h.body (o := 0) (blk hp b69_in_code (by simp [b69])) e69 (fun _ _ ↦ rfl)
    hm (by native_decide) (by native_decide) fun st hs hpc hb hloc hmap hfr ↦ ?_
  have hd : reg st.data .rdi = off (wBase m) 72 := hs.regs .rdi (.ptr 0 72) rfl
  have hx : reg st.data .rsi = off (wBase m) 16 := hs.regs .rsi (.ptr 0 16) rfl
  have hy : reg st.data .rdx = off (zScratch m) (24 * z) := by
    have hh := hs.regs .rdx (wAdd (.reg .rbx) (.reg .rbp)) rfl
    change reg st.data .rdx = reg d .rbx + reg d .rbp at hh
    rwa [hHd.src, hHd.idx] at hh
  have ha : EWAt st.data.dmem (off (wBase m) 16) (laneFactor lp b i) := by
    rw [← hHd.lane]
    exact NativeRustcVmX64.Arrays.ewAt_of_writes hs (r := 0) (o := 16)
      (u := .reg .r15) (v := .reg .r12) (w := .reg .r14) rfl (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
  have hz' : EWAt st.data.dmem (off (zScratch m) (24 * z)) ((sliceEq lp).getD z 0) := by
    apply NativeRustcVm.BytesAt.of_sameOutside (h.slice g hIn hz) hloc
    intro j hj
    rw [NativeRustcVm.length_ewBytes] at hj
    change ¬wLocal m (sA m + BitVec.ofNat 64 161280 + BitVec.ofNat 64 (24 * z) + BitVec.ofNat 64 j)
    rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    exact wLocal_scratch g (by omega)
  have hyA : wOperand m (reg st.data .rdx) := by
    rw [hy]
    change wOperand m (sA m + BitVec.ofNat 64 161280 + BitVec.ofNat 64 (24 * z))
    rw [NativeRustcVm.addr_add_add]
    exact Or.inr (scratch24 hpre g (by omega))
  refine weights_call_mul g (pre_stack hpre) hmul hb hpc hd (.inr rfl)
    (hx ▸ local_operand (by native_decide) (by native_decide)) hyA fun st' hpc' hb' hv hsv hloc' hfr' ↦ ?_
  rw [hx, hy, NativeRustcVm.ewOf_of_ewAt ha, NativeRustcVm.ewOf_of_ewAt hz'] at hv
  change EWAt _ _ (laneFactor lp b i * (sliceEq lp).getD z 0) at hv
  rw [← weight_value lp b hi hz] at hv
  have h64 := (hfr 64 8 (by native_decide) (by native_decide)).trans (hfr' 64 8 (by native_decide) (by native_decide) (.inl (by native_decide)))
  have h' := h.localStep g hb' (fun p hp ↦ (hloc' _ hp).trans (hloc _ hp))
    (fun p hp ↦ hsv.2 _ (hmap _ hp)) h64 (by omega)
  have hd' : SliceHead m st'.data i z (laneFactor lp b i) := by
    refine ⟨(hsv.1 .r13 rfl).trans ((hs.regs .r13 (.reg .r13) rfl).trans hHd.dst),
      (hsv.1 .rbx rfl).trans ((hs.regs .rbx (.reg .rbx) rfl).trans hHd.src),
      (hsv.1 .rbp rfl).trans ((hs.regs .rbp (.reg .rbp) rfl).trans hHd.idx), ?_, ?_, ?_⟩
    · change ewArg (st'.data.regs.get64 .r15) (st'.data.regs.get64 .r12) (st'.data.regs.get64 .r14) = _
      rw [hsv.1 .r15 rfl, hsv.1 .r12 rfl, hsv.1 .r14 rfl, hs.regs .r15 (.reg .r15) rfl,
        hs.regs .r12 (.reg .r12) rfl, hs.regs .r14 (.reg .r14) rfl]
      exact hHd.lane
    · exact ((hfr 48 8 (by native_decide) (by native_decide)).trans
        (hfr' 48 8 (by native_decide) (by native_decide) (.inl (by native_decide)))).word hHd.laneIdx (by native_decide)
    · exact ((hfr 56 8 (by native_decide) (by native_decide)).trans
        (hfr' 56 8 (by native_decide) (by native_decide) (.inl (by native_decide)))).word hHd.count (by native_decide)
  have hp' : st'.pc = Host.addrOf (k + b70Offset) := by
    simpa only [Nat.add_assoc, show b69Offset + b69.length = b70Offset from rfl] using hpc'
  have hh := slice_store hp hpre g hi hz h' hd' hv more done
  simpa only [← hp'] using hh

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
