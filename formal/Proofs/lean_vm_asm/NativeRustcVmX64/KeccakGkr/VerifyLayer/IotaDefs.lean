module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.ProjLoop
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeVm.Math.Keccak.Facts

/-! Before ι, the native code builds the two segment factors from the tail of the claim point. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm (EWsAt EWAt)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev packN (m : MachineData) : Nat := (reg m .rsi).toNat - 4
abbrev stepN (m : MachineData) : Nat := (reg m .rdx).toNat
abbrev segPoint (m : MachineData) (c : KeccakClaimW) : Array EW := c.point.extract (packN m) c.point.size
abbrev segK (m : MachineData) (c : KeccakClaimW) : Array EW := eqKernel (segPoint m c)
abbrev rcW (r : Nat) : UInt64 := keccakRCW.getD r 0

/-- The state after the segment kernel, before the first round-constant scan. -/
structure IotaStart (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (d : MachineData) : Prop where
  core : ProjData m a c p s1 8 d
  seg : EWsAt d.dmem (localAddr m 456) (segK m c).toList
  point : reg d .r15 = cA m
  pointPtr : reg d .r13 = off (cA m) 424
  pointLen : reg d .r12 = BitVec.ofNat 64 c.point.size
  accHi : ∃ w, NativeRustcVm.WordAt d.dmem (localAddr m 64) w ∧
    ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState}

omit [Host] in
/-- The exact segment slice is inside the claim's point region. -/
theorem ewsExtract {d : DataMem} {b : BitVec 64} {xs : Array EW}
    (h : EWsAt d b xs.toList) (i j : Nat) : EWsAt d (off b (24 * i)) (xs.extract i j).toList := by
  rw [Array.toList_extract]
  simpa only [List.extract] using (h.drop i).take (j - i)

omit [Host] in
/-- A contiguous list representation determines the array read by a callee. -/
theorem exactSlice {m : MachineData} {b n : BitVec 64} {xs : Array EW}
    (h : EWsAt m.dmem b xs.toList) (hn : n.toNat = xs.size) : slice m b n = xs := by
  unfold slice
  rw [hn, ← Array.length_toList (xs := xs), NativeRustcVm.ewsOf_of_ewsAt h]

omit [Host] in
/-- The native `bt` reads precisely the model bit of the selected constant. -/
theorem rcBit : ∀ r < 24, ∀ j < 64,
    CmpOp.apply .bit .W64 (rcW r).toBitVec (BitVec.ofNat 64 j) = testBitW (rcW r) j := by
  unfold rcW
  rw [NativeVm.Math.Keccak.keccakRCW_eq]
  native_decide

/-- `b14` passes the claim point's segment coordinates to `eq_kernel`; the length is one or two. -/
theorem segmentStart (hp : Placed code k)
    (hek : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hpre : VerifyLayerPre a s c m0) {d : MachineData} (h : PEnd m0 a c p s1 d)
    {R : MachineState → Prop}
    (cont : ∀ d', IotaStart m0 a c p s1 d' → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b16Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b14Offset)⟩ := by
  let E := envB m0 d [(cA m0, 1144)] (fun _ ↦ 0) (Host.addrOf (k + b14Offset + b14.length)).toBitVec
  have hwf : E.WF := wfSub hpre h.core.body (Nat.le_refl _) (Nat.le_refl _)
  have hcp : E.load 0 128 8 = cA m0 := fload8 h.core.claim
  have hm : Match E (claimS (.load 0 128 8)) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.core.body.rsp, trivial⟩ trivial trivial
      ⟨by change E.load 0 128 8 = cA m0 + 0#64; rw [BitVec.add_zero, hcp], trivial⟩
  have g := geo_of hpre
  have hW := wFront_outs g
  obtain ⟨hfit, hfit2, _⟩ := pre_seg hpre
  change packN m0 < c.point.size at hfit
  change c.point.size - packN m0 ≤ 2 at hfit2
  have hd0 := (h.core.body.claim_first hpre).2.2
  have hcap : c.point.size ≤ 30 := by simpa [NativeRustcVm.KeccakGkr.claimPointCap] using hd0.1
  have hload : E.load 1 416 8 = BitVec.ofNat 64 c.point.size := load_of_wordAt (env := E) hd0.2.1
  have htrue : CmpOp.apply .ult .W64 (E.load 1 416 8) 31#64 = true := by
    rw [hload]
    change decide ((BitVec.ofNat 64 c.point.size).toNat < (31#64).toNat) = true
    rw [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.lt_succ_of_le hcap
  have hfalse : CmpOp.apply .ult .W64 (E.load 1 416 8) (reg d .rcx) = false := by
    rw [hload, h.packReg]
    change decide ((BitVec.ofNat 64 c.point.size).toNat < (BitVec.ofNat 64 (packN m0)).toNat) = false
    rw [decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  let len := c.point.size - packN m0
  let ptr := off (cA m0) (424 + 24 * packN m0)
  have hlen : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [len]; omega)]
  have hsize : (segPoint m0 c).size = len := by rw [Array.size_extract, Nat.min_self]
  obtain ⟨w, hw, hacc⟩ := h.accHi
  refine Body.blk (o' := 0) g h.core.body hwf (blk hp b14_in_code (by native_decide)) e14
    (fun _ _ ↦ rfl) hm (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm' hpc hb _
  let valid := CmpOp.apply .ult .W64 (E.load 1 416 8) 31#64
  let npt := if !valid then 0#64 else E.load 1 416 8
  let ppt := if !valid then 8#64 else E.load 0 128 8 + 424#64
  have hv : valid = true := htrue
  have hnpt : npt = BitVec.ofNat 64 c.point.size := by
    simp only [npt, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload]
  have hppt : ppt = off (cA m0) 424 := by
    simp only [ppt, hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcp]
  have hgood : CmpOp.apply .ult .W64 npt (reg d .rcx) = false := by rw [hnpt, ← hload, hfalse]
  have hdi : reg st.data .rdi = ptr := by
    have e : reg st.data .rdi = (if CmpOp.apply .ult .W64 npt (reg d .rcx) then 8#64 else
      ppt + (reg d .rcx + reg d .rcx * 2#64) * 8#64) := hm'.regs .rdi _ rfl
    rw [e, hgood, hppt, h.packReg]
    change (cA m0 + 424#64) + (BitVec.ofNat 64 (packN m0) + BitVec.ofNat 64 (packN m0) * 2#64) * 8#64 = ptr
    dsimp [ptr, off, packN]
    bv_omega
  have hsi : reg st.data .rsi = BitVec.ofNat 64 len := by
    have e : reg st.data .rsi = (if CmpOp.apply .ult .W64 npt (reg d .rcx) then 0#64 else npt - reg d .rcx) := hm'.regs .rsi _ rfl
    rw [e, hgood, hnpt, h.packReg]
    change BitVec.ofNat 64 c.point.size - BitVec.ofNat 64 (packN m0) = _
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcVm.toNat_sub_ofNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdx : reg st.data .rdx = localAddr m0 456 := (hm'.regs .rdx _ rfl).trans (eval_ptr0 456)
  have hcx : reg st.data .rcx = 4#64 := hm'.regs .rcx _ rfl
  have hbudget : 3920 + eqKernelStack ≤ verifyLayerStack := by native_decide
  have hLen : len ≤ 2 := hfit2
  have hpN := g.ca (o := 424 + 24 * packN m0) (by omega)
  have hOutN := g.fa (o := 456) (by native_decide)
  have hOut := (ctx hpre (F := 3920) (by native_decide)).outOk_frame (hb.at_ hpre hW (by native_decide)) hbudget
    (o := 456) (n := 96) (by native_decide) (by native_decide)
  have hpre' : EqKernelPre st.data := by
    rw [EqKernelPre, hdi, hsi, hdx, hcx]
    simp only [SliceOk, Readable, OffStack, hlen]
    refine ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hbudget,
      by omega, ?_, ⟨⟨hOut.1, hOut.2.1⟩, hOut.2.2.2.2.1⟩, ?_⟩
    · have hslice := claimSlice hpre hW hb hbudget (o := 424 + 24 * packN m0) (n := 24 * len)
        (by omega) (by dsimp only [len]; omega)
      exact ⟨⟨hslice.1, hslice.2.1⟩, hslice.2.2⟩
    · change NativeRustcVm.Apart ptr (24 * len) (localAddr m0 456) 96
      unfold NativeRustcVm.Apart
      rw [show ptr.toNat = _ from hpN, show (localAddr m0 456).toNat = _ from hOutN]
      have := g.hN; have := g.hcs
      dsimp only [len]
      omega
  have hpt := (hb.claim_first hpre).2.2.2.2
  change EWsAt _ (off (off (cA m0) 416) 8) _ at hpt
  rw [NativeRustcVm.Transcript.off_off] at hpt
  have hslice : EWsAt st.data.dmem ptr (segPoint m0 c).toList := by
    simpa only [NativeRustcVm.Transcript.off_off] using ewsExtract hpt (packN m0) c.point.size
  refine call_then hpc hek hpre' fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hr, hso, hsv⟩ := hpost
  have hpow : 2 ^ len ≤ 4 := Nat.pow_le_pow_right (by native_decide) hLen
  simp only [hsi, hcx, hlen, hdx, hdi, exactSlice hslice (hlen.trans hsize.symm)] at hr hso
  simp only [show 2 ^ len ≤ (4#64).toNat from hpow, ↓reduceIte] at hr
  obtain ⟨hb', hfr', ht'⟩ := localCallX hpre hb hbudget (o := 456) (len := 96) (by native_decide) (by native_decide) hsv hsp'
    (NativeRustcVm.SameOutside.mono hso fun _ hq ↦ hq.symm)
  have hfr := frSame_blk hwf hm' (by native_decide) (o := 40) (n := 176) (by native_decide) (by native_decide)
  have hC := h.core.keep hb (tape_blk hpre hwf hm' (by native_decide) (by native_decide) h.core.ts)
    (hfr.sub (by native_decide) (by native_decide)) (hfr.sub (by native_decide) (by native_decide))
    (frSame_blk hwf hm' (by native_decide) (by native_decide) (by native_decide))
  have hC' := hC.keep hb' (ht' _ hC.ts) (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide)))
    (hfr' _ _ (by native_decide) (by native_decide) (.inl (by native_decide))) (hfr' _ _ (by native_decide) (by native_decide) (.inr (by native_decide)))
  have hw' := ((hfr.sub (o' := 64) (n' := 8) (by native_decide) (by native_decide)).trans
    (hfr' 64 8 (by native_decide) (by native_decide) (.inl (by native_decide)))).word hw (by native_decide)
  have h15 : reg st'.data .r15 = cA m0 := (hsv.1 .r15 rfl).trans ((hm'.regs .r15 _ rfl).trans hcp)
  have h13 : reg st'.data .r13 = off (cA m0) 424 := (hsv.1 .r13 rfl).trans ((hm'.regs .r13 _ rfl).trans hppt)
  have h12 : reg st'.data .r12 = BitVec.ofNat 64 c.point.size := (hsv.1 .r12 rfl).trans ((hm'.regs .r12 _ rfl).trans hnpt)
  have hbp : reg st'.data .rbp = reg d .rbp := (hsv.1 .rbp rfl).trans (hm'.regs .rbp _ rfl)
  have h14 : reg st'.data .r14 = reg d .r14 := (hsv.1 .r14 rfl).trans (hm'.regs .r14 _ rfl)
  have he : st'.pc = Host.addrOf (k + b15Offset) := hpc'.trans (by rw [Nat.add_assoc]; rfl)
  obtain ⟨d', pc⟩ := st'
  dsimp only at he
  subst pc
  let E' := envB m0 d' [] (fun _ ↦ 0) 0
  have hwf' : E'.WF := wf0 (pre_stack hpre) hC'.body
  have hm₂ : Match E' bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨hC'.body.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 8) g hC'.body hwf' (blk hp b15_in_code (by native_decide)) e15
    (fun _ e ↦ nomatch e) hm₂ (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm₃ hpc₃ hb₃ _
  have hmEq := hm₃.dmem_eq hwf' rfl
  change st.pc = (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d' .rax) 1#64) 0#64
    then Labels.label ".LVerifyLayer_40" else Host.addrOf (k + b15Offset + b15.length)) at hpc₃
  rw [show reg d' .rax = 1#64 from hr.1] at hpc₃
  have e : st.pc = Host.addrOf (k + b16Offset) := hpc₃.trans (by rw [Nat.add_assoc]; rfl)
  obtain ⟨d'', pc⟩ := st
  dsimp only at e
  subst pc
  refine cont d'' ⟨hC'.keep hb₃ (hmEq ▸ hC'.ts) (by rw [hmEq]; exact FrSame.refl _ _ _)
    (by rw [hmEq]; exact FrSame.refl _ _ _) (by rw [hmEq]; exact FrSame.refl _ _ _), hmEq ▸ hr.2.2,
    (hm₃.regs .r15 _ rfl).trans h15, (hm₃.regs .r13 _ rfl).trans h13, (hm₃.regs .r12 _ rfl).trans h12,
    ⟨w, hmEq ▸ hw', ?_⟩⟩
  rw [show reg d'' .rbp = reg d' .rbp from hm₃.regs .rbp _ rfl,
    show reg d'' .r14 = reg d' .r14 from hm₃.regs .r14 _ rfl, hbp, h14]
  exact hacc

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
