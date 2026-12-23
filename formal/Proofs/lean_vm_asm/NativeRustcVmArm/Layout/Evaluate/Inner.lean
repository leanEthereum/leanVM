module

public import NativeRustcVmArm.Layout.Evaluate.Common
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names

/-! Each inner iteration copies the accumulator, selects one row element (or zero),
and invokes cubic multiplication with three disjoint frame slots. -/
namespace NativeRustcVmArm.Layout.Evaluate

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Evaluate
open NativeVm.Model NativeRustcVm.Layout
open NativeRustcVm (EWAt addr_add_add)
open NativeRustcVmArm.Arrays (after_eq regs_eq_of pc_cond)

public section

private theorem keepOuter {s t : MachineData} {rs : List XReg}
    (h : ∀ r ∈ rs ++ outer, t.regs.getXReg r = s.regs.getXReg r) :
    ∀ r ∈ outer, t.regs.getXReg r = s.regs.getXReg r :=
  fun r hr ↦ h r (List.mem_append_right _ hr)

private theorem rowAddr [Labels] {m : MachineData} {env : Env} {c : Nat} (hc : c < 2 ^ 16)
    (hx : env.regs .X8 = BitVec.ofNat 64 c) (hrow : env.regs .X21 = m.regs.X3.toBitVec)
    (h24 : env.regs .X29 = 24#64) :
    (Sym.bin .add .W64 (.bin .mul .W64 (.un .trunc .W32 (.reg .X8)) (.un .trunc .W32 (.reg .X29)))
      (.reg .X21)).eval env = m.regs.X3.toBitVec + BitVec.ofNat 64 (24 * c) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W32, ext_W32, low_W64, ext_W64, hx, hrow, h24]
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [MemWidth.bits, Nat.reducePow, Nat.reduceMod]
  have h64 : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  have h32 : c % 4294967296 = c := Nat.mod_eq_of_lt (by omega)
  rw [h64, h32, h64, Nat.mul_comm c 24]

private theorem count_sub {degree j : Nat} (hj : j < degree) :
    BitVec.ofNat 64 (degree - j) - 1#64 = BitVec.ofNat 64 (degree - (j + 1)) := by
  rw [show degree - j = degree - (j + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem count_last {degree j : Nat} (hj : j < degree) (hd : degree ≤ 2) :
    BitVec.ofNat 64 (degree - j) = 1#64 ↔ j + 1 = degree := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
    change degree - j = 1 at e
    omega
  · intro h
    rw [show degree - j = 1 by omega]

private theorem ofNat_ult {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem ofNat_beq {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

variable [Host] {k : Nat}

private theorem b5_parts (hp : Placed code k) :
    b5a.IsInfixAt Host.prog (k + b5Offset) ∧ b5b.IsInfixAt Host.prog (k + b5Offset + 2) := by
  have h := b5_in_code.trans hp.1 (by simp [b5])
  rw [← List.take_append_drop 2 b5] at h
  exact h.append

private theorem finish_at_add (hp : Placed code k) {f : FormW} {m0 : MachineData} {i : Nat}
    (hF : Facts f m0) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hR : Regs f m0 i st.data)
    (hprod : EWAt st.data.dmem (loc m0 16) (prodT (rw0 m0) (f[i]'hR.lt))) :
    Eventually (step1 Host.exe) (AtAdd k f m0 i) st := by
  obtain ⟨hwf, hm⟩ := frame_match hF.stack hR.ctx
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hwf hpc hm fun st' hm' hpc' ↦ ?_
  have hctx := hR.ctx.step hF.stack hm hm' hwf rfl (after_eq run_b10 ▸ b10_ok.1)
  have hr := regs_eq_of hm hm' inner (after_eq run_b10 ▸ b10_ok.2)
  have hR' := hR.mono hctx (keepOuter (rs := [.X19, .X28]) hr)
  have hmem : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf rfl
  exact .done _ ⟨hpc'.trans (hp.label label_2_at), hR', hmem ▸ hprod⟩

private abbrev Advance (k : Nat) (f : FormW) (m : MachineData) (i j : Nat) (st : MachineState) :=
  AtAdd k f m i st ∨ AtInner k f m i (j + 1) st

/-- The nonzero countdown is decremented; the branch either starts the next column or
leaves the completed product for the outer loop. -/
private theorem decrement (hp : Placed code k) {f : FormW} {m0 : MachineData} {i j kb : Nat}
    (hF : Facts f m0) {st : MachineState} {ds : List Directive} {S : SState} {x : Exit}
    (hk : ds.IsInfixAt Host.prog kb) (hex : exec ds frameS = some (S, x))
    (hlocal : localOK frameS S) (hkeep : keepR frameS S (.X28 :: outer) = true)
    (hmem : S.mem = []) (hcnt : S.reg .X19 = some (.bin .sub .W64 (.reg .X19) (.lit 1)))
    (hpc : st.pc = Host.addrOf kb) (hM : Mid f m0 i (j + 1) st.data)
    (hj : j < (f[i]'hM.lt).cols.size) (hd : (f[i]'hM.lt).cols.size ≤ 2)
    (hleft : st.data.regs.X19.toBitVec = BitVec.ofNat 64 ((f[i]'hM.lt).cols.size - j))
    (hnext : st.data.regs.X28.toBitVec = colAddr m0 i (j + 1))
    (hbranch : ∀ s, PcOk (Env.ofMachine st.data [(fb m0, 192)]) x (Host.addrOf (kb + ds.length)) s →
      (st.data.regs.X19.toBitVec = 1#64 →
        s.pc = Host.addrOf (k + b2Offset) ∨ s.pc = Host.addrOf (k + b10Offset)) ∧
      (st.data.regs.X19.toBitVec ≠ 1#64 → s.pc = Host.addrOf (k + b7Offset))) :
    Eventually (step1 Host.exe) (Advance k f m0 i j) st := by
  obtain ⟨hwf, hm⟩ := frame_match hF.stack hM.ctx
  refine exec_at hk hex hwf hpc hm fun st' hm' hpc' ↦ ?_
  have hctx := hM.ctx.step hF.stack hm hm' hwf rfl hlocal
  have hr := regs_eq_of hm hm' _ hkeep
  have hR := hM.toRegs.mono hctx (keepOuter (rs := [.X28]) hr)
  have hdmem : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hacc : EWAt st'.data.dmem (loc m0 16) (part (rw0 m0) (f[i]'hR.lt) (j + 1)) := by
    rw [hdmem]; exact hM.acc
  have el : st.data.regs.X19.toBitVec = 1#64 ↔ j + 1 = (f[i]'hM.lt).cols.size := by
    rw [hleft]; exact count_last hj hd
  obtain ⟨last, more⟩ := hbranch st' hpc'
  by_cases done : j + 1 = (f[i]'hM.lt).cols.size
  · have hprod : EWAt st'.data.dmem (loc m0 16) (prodT (rw0 m0) (f[i]'hR.lt)) := by
      rw [← part_size, ← done]; exact hacc
    rcases last (el.mpr done) with hp' | hp'
    · exact .done _ (.inl ⟨hp', hR, hprod⟩)
    · exact Eventually.mono (finish_at_add hp hF hp' hR hprod) fun _ h ↦ .inl h
  · have hc := hm'.regs .X19 _ hcnt
    sym_simp at hc
    have hcount : st'.data.regs.X19.toBitVec = BitVec.ofNat 64 ((f[i]'hR.lt).cols.size - (j + 1)) :=
      hc.trans ((congrArg (· - 1#64) hleft).trans (count_sub hj))
    exact .done _ (.inr ⟨more (fun h ↦ done (el.mp h)), ⟨hR, hacc⟩,
      by omega, hcount, (congrArg UInt64.toBitVec (hr .X28 (by simp))).trans hnext⟩)


private theorem keepCopy {m0 st st' : MachineData} {rest : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (Env.ofMachine st ((fb m0, 192) :: rest)) S st')
    (hmiss : ∀ i : Fin 24, findWrite 0 (40 + i.val) S.mem = none)
    {v : EW} (hv : EWAt st.dmem (loc m0 40) v) : EWAt st'.dmem (loc m0 40) v := by
  refine NativeRustcVm.Transcript.bytesAt_congr hv fun i hi ↦ ?_
  have hi24 : i < 24 := by simpa [NativeRustcVm.length_ewBytes] using hi
  change st'.dmem.get? (fb m0 + BitVec.ofNat 64 40 + BitVec.ofNat 64 i) = _
  rw [addr_add_add, hm.mem 0 (fb m0) 192 rfl _ (by omega), memByte, hmiss ⟨i, hi24⟩]
  rfl

private theorem call_product
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} {i j : Nat} (hF : Facts f m0) {st : MachineState}
    {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    (hR : Regs f m0 i st.data)
    (hj : j < (f[i]'hR.lt).cols.size)
    (hleft : st.data.regs.X19.toBitVec = BitVec.ofNat 64 ((f[i]'hR.lt).cols.size - j))
    (hnext : st.data.regs.X28.toBitVec = colAddr m0 i (j + 1))
    (h0 : st.data.regs.X0.toBitVec = loc m0 16) (h1 : st.data.regs.X1.toBitVec = loc m0 40)
    (h2 : st.data.regs.X2.toBitVec = loc m0 72)
    (hacc : EWAt st.data.dmem (loc m0 40) (part (rw0 m0) (f[i]'hR.lt) j))
    (hval : EWAt st.data.dmem (loc m0 72) ((rw0 m0).getD (f[i]'hR.lt).cols[j] 0))
    (cont : ∀ s, s.pc = next → ∀ h : Mid f m0 i (j + 1) s.data,
      s.data.regs.X19.toBitVec = BitVec.ofNat 64 ((f[i]'h.lt).cols.size - j) →
      s.data.regs.X28.toBitVec = colAddr m0 i (j + 1) →
      Eventually (step1 Host.exe) (Advance k f m0 i j) s) :
    Eventually (step1 Host.exe) (Advance k f m0 i j) st := by
  refine call_then hpc hmul
    (hR.ctx.fr.ewMulPre hF.stack (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) h0 h1 h2)
    fun st' hpc' ⟨hprod, hchanges, hsv⟩ ↦ ?_
  have hchange : Changes st.data st'.data ewMulStack (loc m0 16) 24 := by
    rw [← h0]; exact hchanges
  have hctx := Ctx.callMul hF.stack hR.ctx hchange hsv
  have hr : ∀ r ∈ outer, calleeSaved r = true := by native_decide
  have hR' := hR.mono hctx fun r h ↦ hsv.1 r (hr r h)
  rw [h0, h1, h2] at hprod
  have hprod' : EWAt st'.data.dmem (loc m0 16) (part (rw0 m0) (f[i]'hR.lt) (j + 1)) := by
    rw [part_succ _ _ hj]
    exact hprod _ _ hacc hval
  exact cont st' hpc' ⟨hR', hprod'⟩
    ((congrArg UInt64.toBitVec (hsv.1 .X19 rfl)).trans hleft)
    ((congrArg UInt64.toBitVec (hsv.1 .X28 rfl)).trans hnext)

theorem inner_step (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {f : FormW} {m0 : MachineData} {i j : Nat} {st : MachineState}
    (hF : Facts f m0) (hI : AtInner k f m0 i j st) :
    Eventually (step1 Host.exe) (fun s ↦ AtAdd k f m0 i s ∨ AtInner k f m0 i (j + 1) s) st := by
  obtain ⟨hpc, hI⟩ := hI
  have hi := hI.lt
  have hj := hI.more
  have hT := hF.term hI.ctx hi
  have hd := hT.degree_le
  let c := (f[i]'hi).cols[j]
  have hc : c < 2 ^ 16 := hT.cols_lt j hj
  obtain ⟨hcr, hco⟩ := hF.termInfo hI.ctx hi (o := 2 + 2 * j) (n := 2) (by omega) (by native_decide)
  let env := Env.ofMachine st.data [(fb m0, 192), (colAddr m0 i j, 2)]
  have hwf : env.WF := suffix_wf hF.stack hI.ctx hcr hco
  have hm : Match env colS st.data := by
    refine match_ofMachine (regions := [(fb m0, 192), (colAddr m0 i j, 2)])
      (sregions := [(192, true), (2, false)]) (known := [(.X28, .ptr 1 0)])
      ⟨rfl, fun _ ↦ Arrays.frame_aligned hF.stack frame_le rfl, rfl, nofun, trivial⟩
      ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · rw [hI.ctx.fr.sp, ptr0]; rfl
    · exact hI.next.trans (BitVec.add_zero _).symm
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_b7 hwf hpc hm fun st' hm' hpc' ↦ ?_
  obtain ⟨hok, hkeeps, ha, hb, hz⟩ := b7_ok
  have hctx := hI.ctx.step hF.stack hm hm' hwf rfl (after_eq run_b7 ▸ hok)
  have hr := regs_eq_of hm hm' (.X19 :: outer) (after_eq run_b7 ▸ hkeeps)
  have hR := hI.toMid.toRegs.mono hctx (keepOuter (rs := [.X19]) hr)
  have hcount := (congrArg UInt64.toBitVec (hr .X19 (by simp))).trans hI.left
  have hnext : st'.data.regs.X28.toBitVec = colAddr m0 i (j + 1) := by
    have h := hm'.regs .X28 _ rfl
    change st'.data.regs.X28.toBitVec = colAddr m0 i j + 2#64 at h
    rw [h]
    unfold colAddr
    rw [addr_add_add, show 32 * i + (2 + 2 * j) + 2 = 32 * i + (2 + 2 * (j + 1)) by omega]
  have hload : env.load 1 0 2 = BitVec.ofNat 64 c := by
    refine load_short hc ?_
    change NativeRustcVm.BytesAt st.data.dmem (colAddr m0 i j + 0#64) (NativeRustcVm.shortBytes c)
    rw [BitVec.add_zero]
    exact hF.colAt hI.ctx hi hj
  have hx8 : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 c :=
    (hm'.regs .X8 _ rfl).trans hload
  have hcopy : EWAt st'.data.dmem (loc m0 40) (part (rw0 m0) (f[i]'hi) j) := by
    obtain ⟨h0, h1, h2⟩ := readEW (rs := [(fb m0, 192), (colAddr m0 i j, 2)])
      (r := 0) (o := 16) (n := 192) rfl hI.acc
    exact storeEW hm' (r := 0) rfl (by native_decide)
      (after_eq run_b7 ▸ ha) (after_eq run_b7 ▸ hb) (after_eq run_b7 ▸ hz) h0 h1 h2
  have hlen : env.regs .X20 = BitVec.ofNat 64 m0.regs.X4.toNat := by
    change st.data.regs.X20.toBitVec = _
    rw [hI.x20]
    simp
  simp only [PcOk] at hpc'
  sym_simp at hpc'
  rw [hload, hlen, ofNat_ult m0.regs.X4.toNat_lt (by omega),
    ofNat_beq m0.regs.X4.toNat_lt (by omega)] at hpc'
  obtain ⟨yes, no⟩ := pc_cond hpc'
  by_cases hin : c < m0.regs.X4.toNat
  · have hpc5 := (yes (by simp; omega)).trans (hp.label label_4_at)
    obtain ⟨hwf1, hm1⟩ := frame_match hF.stack hctx
    refine exec_at (b5_parts hp).1 run_b5a hwf1 hpc5 hm1 fun st1 hm1' hpc1 ↦ ?_
    have hctx1 := hctx.step hF.stack hm1 hm1' hwf1 rfl (after_eq run_b5a ▸ b5a_ok.1)
    have hr1 := regs_eq_of hm1 hm1' inner (after_eq run_b5a ▸ b5a_ok.2)
    have hdmem : st1.data.dmem = st'.data.dmem := hm1'.dmem_eq hwf1 rfl
    have hR1 := hR.mono hctx1 (keepOuter (rs := [.X19, .X28]) hr1)
    let addr := rp m0 + BitVec.ofNat 64 (24 * c)
    let env1 := Env.ofMachine st1.data [(fb m0, 192), (addr, 24)]
    have hx : st1.data.regs.X8.toBitVec = addr := by
      exact (hm1'.regs .X8 _ rfl).trans (rowAddr hc hx8 (congrArg UInt64.toBitVec hR.x21)
        (congrArg UInt64.toBitVec hR.x29))
    obtain ⟨her, heo⟩ := hF.rowInfo hctx1 hin
    have hwf1' : env1.WF := suffix_wf hF.stack hctx1 her heo
    have hm1a : Match env1 elemS st1.data := by
      refine match_ofMachine (regions := [(fb m0, 192), (addr, 24)])
        (sregions := [(192, true), (24, false)]) (known := [(.X8, .ptr 1 0)])
        ⟨rfl, fun _ ↦ Arrays.frame_aligned hF.stack frame_le rfl, rfl, nofun, trivial⟩
        ?_ ⟨?_, trivial⟩ trivial trivial trivial
      · rw [hctx1.fr.sp, ptr0]; rfl
      · exact hx.trans (BitVec.add_zero _).symm
    have hpc1' : st1.pc = Host.addrOf (k + b5Offset + 2) := hpc1
    refine exec_at (b5_parts hp).2 run_b5b hwf1' hpc1' hm1a fun st2 hm2 hpc2 ↦ ?_
    obtain ⟨hl, hrs, ⟨h0, h1, h2⟩, hmiss⟩ := b5b_ok
    have hctx2 := hctx1.step hF.stack hm1a hm2 hwf1' rfl (after_eq run_b5b ▸ hl)
    have hr2 := regs_eq_of hm1a hm2 inner (after_eq run_b5b ▸ hrs)
    have hR2 := hR1.mono hctx2 (keepOuter (rs := [.X19, .X28]) hr2)
    have hregs : ∀ r ∈ inner, st2.data.regs.getXReg r = st'.data.regs.getXReg r :=
      fun r h ↦ (hr2 r h).trans (hr1 r h)
    have hcopy' := keepCopy hm2 (after_eq run_b5b ▸ hmiss) (hdmem ▸ hcopy)
    have hv : EWAt st2.data.dmem (loc m0 72) ((rw0 m0).getD c 0) := by
      have hrow := hF.rowAt hctx1 hin
      have hw : EWAt st1.data.dmem (addr + 0#64) ((rw0 m0).getD c 0) := by
        rw [BitVec.add_zero]; exact hrow
      obtain ⟨e0, e1, e2⟩ := readEW (rs := [(fb m0, 192), (addr, 24)]) (r := 1) (o := 0) (n := 24) rfl hw
      exact storeEW hm2 (r := 0) rfl (by native_decide)
        (after_eq run_b5b ▸ h0) (after_eq run_b5b ▸ h1) (after_eq run_b5b ▸ h2) e0 e1 e2
    refine call_product hmul hF hpc2 hR2 hj
      ((congrArg UInt64.toBitVec (hregs .X19 (by simp [inner]))).trans hcount)
      ((congrArg UInt64.toBitVec (hregs .X28 (by simp [inner]))).trans hnext)
      (hm2.regs .X0 _ rfl) (hm2.regs .X1 _ rfl) (hm2.regs .X2 _ rfl) hcopy' hv
      fun st3 hpc3 hM hcnt hptr ↦ ?_
    refine decrement hp hF (infix_of b6_in_code (by simp [b6]) hp) run_b6
      (after_eq run_b6 ▸ b6_ok.1) (after_eq run_b6 ▸ b6_ok.2) rfl rfl hpc3 hM hj hd hcnt hptr
      fun st4 hpc4 ↦ ?_
    simp only [PcOk] at hpc4
    sym_simp at hpc4
    obtain ⟨done, more⟩ := pc_cond hpc4
    exact ⟨fun h ↦ .inl ((done (beq_iff_eq.mpr h)).trans (hp.label label_2_at)),
      fun h ↦ more (fun e ↦ h (beq_iff_eq.mp e))⟩
  · have hpc8 : st'.pc = Host.addrOf (k + b8Offset) := no (by simp; omega)
    obtain ⟨hwf1, hm1⟩ := frame_match hF.stack hctx
    refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_b8 hwf1 hpc8 hm1 fun st1 hm1' hpc1 ↦ ?_
    obtain ⟨hl, hrs, ⟨h0, h1, h2⟩, hmiss⟩ := b8_ok
    have hctx1 := hctx.step hF.stack hm1 hm1' hwf1 rfl (after_eq run_b8 ▸ hl)
    have hr1 := regs_eq_of hm1 hm1' inner (after_eq run_b8 ▸ hrs)
    have hR1 := hR.mono hctx1 (keepOuter (rs := [.X19, .X28]) hr1)
    have hcopy' := keepCopy hm1' (after_eq run_b8 ▸ hmiss) hcopy
    have hv : EWAt st1.data.dmem (loc m0 72) ((rw0 m0).getD c 0) := by
      rw [getD_of_ge (by rwa [size_rw0])]
      exact storeEW hm1' (r := 0) rfl (by native_decide)
        (after_eq run_b8 ▸ h0) (after_eq run_b8 ▸ h1) (after_eq run_b8 ▸ h2) rfl rfl rfl
    refine call_product hmul hF hpc1 hR1 hj
      ((congrArg UInt64.toBitVec (hr1 .X19 (by simp [inner]))).trans hcount)
      ((congrArg UInt64.toBitVec (hr1 .X28 (by simp [inner]))).trans hnext)
      (hm1'.regs .X0 _ rfl) (hm1'.regs .X1 _ rfl) (hm1'.regs .X2 _ rfl) hcopy' hv
      fun st2 hpc2 hM hcnt hptr ↦ ?_
    refine decrement hp hF (infix_of b9_in_code (by simp [b9]) hp) run_b9
      (after_eq run_b9 ▸ b9_ok.1) (after_eq run_b9 ▸ b9_ok.2) rfl rfl hpc2 hM hj hd hcnt hptr
      fun st3 hpc3 ↦ ?_
    simp only [PcOk] at hpc3
    sym_simp at hpc3
    obtain ⟨more, done⟩ := pc_cond hpc3
    exact ⟨fun h ↦ .inr (done (by
      simpa using (show (st2.data.regs.getXReg .X19).toBitVec = 1#64 from h))),
      fun h ↦ (more (by
        simpa using (show (st2.data.regs.getXReg .X19).toBitVec ≠ 1#64 from h))).trans
          (hp.label label_5_at)⟩

end
end NativeRustcVmArm.Layout.Evaluate
