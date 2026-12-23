module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.DotState
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Factors
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Challenge
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
import NativeVm.Math.Tables.Rows

/-! Check the factored local dot against the plain sumcheck's claim. Each multiplication takes
three pointers; the six words of the first two transcript values stay in nonvolatile registers. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (TStateAt off off_off)
open NativeRustcVm (EWAt EWsAt WordAt)

@[expose] public section

structure ValueRegs (t : Array EW) (d : MachineData) : Prop where
  t00 : reg d .rbx = (t.getD 0 0).c0.toBitVec
  t01 : reg d .r14 = (t.getD 0 0).c1.toBitVec
  t02 : reg d .r15 = (t.getD 0 0).c2.toBitVec
  t10 : reg d .r12 = (t.getD 1 0).c0.toBitVec
  t11 : reg d .r13 = (t.getD 1 0).c1.toBitVec
  t12 : reg d .rbp = (t.getD 1 0).c2.toBitVec

/-- The state just after all three limbs have matched, before sampling beta. -/
structure C5 (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW) (ch : EW)
    (pt lp t : Array EW) (s : TState) (d : MachineData) : Prop where
  body : Body m (wFront m) 8 d
  tape : TStateAt d.dmem (tA m) a s
  live : BackLive m c ch pt d.dmem
  lsz : lp.size = 11
  lanes : EWsAt d.dmem (backLoc m 576) (laneEq lp).toList
  slices : EWsAt d.dmem (sliceAddr m) (sliceEq lp).toList
  slicePtr : WordAt d.dmem (backLoc m 64) (.ofBitVec (sliceAddr m))
  t2 : EWAt d.dmem (backLoc m 264) (t.getD 2 0)
  vals : ValueRegs t d

end

public section

variable {m : MachineData} {a : NativeRustcVm.Region} {c : KeccakClaimW} {s ss : TState}
  {pt lp t : Array EW} {ch v : EW}

private def valueRegs : List Reg64 := [.rbx, .r14, .r15, .r12, .r13, .rbp]

private theorem ValueRegs.keep {d d' : MachineData} (h : ValueRegs t d)
    (hk : ∀ r ∈ valueRegs, reg d' r = reg d r) : ValueRegs t d' :=
  ⟨(hk _ (by simp [valueRegs])).trans h.t00, (hk _ (by simp [valueRegs])).trans h.t01,
    (hk _ (by simp [valueRegs])).trans h.t02, (hk _ (by simp [valueRegs])).trans h.t10,
    (hk _ (by simp [valueRegs])).trans h.t11, (hk _ (by simp [valueRegs])).trans h.t12⟩

private theorem ValueRegs.saved {d d' : MachineData} (h : ValueRegs t d) (hs : Saved d d') : ValueRegs t d' :=
  h.keep fun r hr ↦ hs.1 r (List.all_eq_true.mp (show valueRegs.all calleeSaved = true by native_decide) r hr)

private abbrev keepsValues (S : SState) :=
  valueRegs.all fun r ↦ S.reg r == some (.reg r)

private theorem ValueRegs.block [Labels] {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (h : ValueRegs t d) (hm : Match (envB m d [] (fun _ ↦ 0) ret) S d')
    (hk : keepsValues S = true) : ValueRegs t d' :=
  h.keep fun r hr ↦ hm.regs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp hk r hr))

private abbrev Stable (m : MachineData) (d d' : DataMem) :=
  FrSame m d d' 40 32 ∧ FrSame m d d' 96 264 ∧ FrSame m d d' 576 2168

/-- The slots in the second product's result are dead except when consumed by the third call. -/
private theorem slice_fit (h : lp.size = 11) : 161280 + 24 * (sliceEq lp).size ≤ 167400 := by
  simp [sliceEq, NativeVm.Math.Keccak.eqKernel_size, h]

private theorem CheckLive.stable {d d' : DataMem} (h : CheckLive m c ch pt lp t v d)
    (hk : Stable m d d') (hs : EWsAt d' (sliceAddr m) (sliceEq lp).toList) (hlsz : lp.size = 11) :
    CheckLive m c ch pt lp t v d' := by
  have hw {o : Nat} {w : UInt64} (hlo : 96 ≤ o) (hhi : o + 8 ≤ 360)
      (hp : WordAt d (backLoc m o) w) : WordAt d' (backLoc m o) w :=
    (hk.2.1.sub hlo hhi).word hp (by native_decide)
  have args := h.back.args
  have back : BackLive m c ch pt d' :=
    ⟨⟨(hk.1.sub (n' := 8) (by native_decide) (by native_decide)).word args.oldWeights (by native_decide),
      hw (by native_decide) (by native_decide) args.tape, hw (by native_decide) (by native_decide) args.scratch,
      hw (by native_decide) (by native_decide) args.claim, hw (by native_decide) (by native_decide) args.weights,
      hw (by native_decide) (by native_decide) args.point, hw (by native_decide) (by native_decide) args.mu⟩,
      (hk.2.2.sub (by native_decide) (by native_decide)).buf h.back.mu,
      (hk.2.1.sub (by native_decide) (by native_decide)).ew h.back.kappa,
      (hk.2.2.sub (o' := 1368) (n' := 720) (by native_decide) (by native_decide)).ews h.back.point
        (by simpa only [Array.length_toList] using Nat.mul_le_mul_left 24 h.back.cap),
      h.back.psz, h.back.cap, hw (by native_decide) (by native_decide) h.back.pointCount⟩
  exact ⟨back, (hk.2.1.sub (o' := 216) (n' := 72) (by native_decide) (by native_decide)).ews h.values (by simp [h.tsz]),
    h.tsz, (hk.2.2.sub (n' := 768) (by native_decide) (by native_decide)).ews h.lanes (by
      simp [Array.length_toList, laneEq, NativeVm.Math.Keccak.eqKernel_size, hlsz]),
    hs, (hk.1.sub (n' := 8) (by native_decide) (by native_decide)).word h.slicePtr (by native_decide),
    (hk.1.sub (n' := 8) (by native_decide) (by native_decide)).word h.v0 (by native_decide), hk.1.word h.v1 (by native_decide),
    hw (by native_decide) (by native_decide) h.v2⟩

private theorem keep_block [Labels] (hpre : VerifyLayerPre a s c m) {d d' : MachineData}
    {envRet : BitVec 64} {S : SState} (hm : Match (envB m d [] (fun _ ↦ 0) envRet) S d')
    (hwf : (envB m d [] (fun _ ↦ 0) envRet).WF) (hin : writesIn S = true)
    (hb : belowRet frameBytes S = true) (h0 : S.mem.all (fun w ↦ w.r == 0) = true)
    (hlo : missB 40 32 S = true) (hmid : missB 96 264 S = true) (hhi : missB 576 2168 S = true)
    (h : CheckLive m c ch pt lp t v d.dmem) (ht : TStateAt d.dmem (tA m) a ss) (hlsz : lp.size = 11) :
    CheckLive m c ch pt lp t v d'.dmem ∧ TStateAt d'.dmem (tA m) a ss :=
  ⟨h.stable ⟨frSame_blk hwf hm hin (by native_decide) hlo, frSame_blk hwf hm hin (by native_decide) hmid,
      frSame_blk hwf hm hin (by native_decide) hhi⟩
    (keep_scratch hpre (fun _ hq ↦ (written_chg (W := fun _ ↦ False) (geo_of hpre) hb (hex0 h0) hq).elim
      id False.elim) (hm.sameOutside hwf) (slice_fit hlsz) h.slices) hlsz,
    back_tape_blk hpre hwf hm hb h0 ht⟩

private theorem check_mul [Host] (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.EWMul.entryLabel) next st) (hb : Body m (wFront m) 0 st.data)
    {o l r : Nat} (hlo : 8 ≤ o) (hhi : o + 24 ≤ 3872)
    (hl₀ : 8 ≤ l) (hl₁ : l + 24 ≤ 3872) (hr₀ : 8 ≤ r) (hr₁ : r + 24 ≤ 3872)
    (hd : reg st.data .rdi = backLoc m o) (hl : reg st.data .rsi = backLoc m l)
    (hr : reg st.data .rdx = backLoc m r) {x y : EW}
    (hx : EWAt st.data.dmem (backLoc m l) x) (hy : EWAt st.data.dmem (backLoc m r) y)
    (cont : ∀ d', Body m (wFront m) 8 d' → EWAt d'.dmem (backLoc m o) (x * y) → Saved st.data d' →
      (∀ t, TStateAt st.data.dmem (tA m) a t → TStateAt d'.dmem (tA m) a t) →
      (∀ j n, 8 ≤ j → j + n ≤ 3920 → (j + n ≤ o ∨ o + 24 ≤ j) → FrSame m st.data.dmem d'.dmem j n) →
      (∀ p : Array EW, EWsAt st.data.dmem (sliceAddr m) p.toList → 161280 + 24 * p.size ≤ 167400 →
        EWsAt d'.dmem (sliceAddr m) p.toList) → Eventually (step1 Host.exe) (Goal a s c m) ⟨d', next⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) st := by
  have hn : 3920 + ewMulStack ≤ verifyLayerStack := by native_decide
  have hW := front_outs hpre
  have hpre' : EWMulPre st.data := by
    rw [EWMulPre, hd, hl, hr]
    exact ⟨(ctx hpre (F := 3920) (by native_decide)).stackOk (hb.at_ hpre hW (by native_decide)) hn,
      localEWArg hpre hW hb hn hlo (by omega), localEWArg hpre hW hb hn hl₀ (by omega),
      localEWArg hpre hW hb hn hr₀ (by omega)⟩
  refine call_then hpc hmul hpre' fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hout, hs, hsv⟩ := hpost
  rw [hd, hl, hr, NativeRustcVm.ewOf_of_ewAt hx, NativeRustcVm.ewOf_of_ewAt hy] at hout
  rw [hd] at hs
  obtain ⟨hb', ht, hfr, hstack⟩ := local_call_frame hpre hW hb hn hlo hhi hs hsv hsp'
  exact back_at_pc hpc' (cont _ hb' hout hsv ht hfr (fun _ hp hfit ↦ keep_scratch hpre hstack hs hfit hp))

private theorem words {d : DataMem} {o : Nat} {x : EW} (h : EWAt d (backLoc m o) x) :
    WordAt d (backLoc m o) x.c0 ∧ WordAt d (backLoc m (o + 8)) x.c1 ∧ WordAt d (backLoc m (o + 16)) x.c2 := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  change WordAt d (off (backLoc m o) 8) x.c1 at h1
  change WordAt d (off (backLoc m o) 16) x.c2 at h2
  rw [off_off] at h1 h2
  exact ⟨h0, h1, h2⟩

private theorem values {d : DataMem} (h : EWsAt d (backLoc m 216) t.toList) (hs : t.size = 3) :
    EWAt d (backLoc m 216) (t.getD 0 0) ∧ EWAt d (backLoc m 240) (t.getD 1 0) ∧
      EWAt d (backLoc m 264) (t.getD 2 0) := by
  have at_i (i : Nat) (hi : i < 3) : EWAt d (backLoc m (216 + 24 * i)) (t.getD i 0) := by
    have hl : i < t.toList.length := by simpa only [Array.length_toList, hs] using hi
    have he := NativeRustcVm.ewsAt_getElem h hl
    rw [NativeVm.Math.Tables.getD_eq_getElem' t 0 (show i < t.size from hs ▸ hi)]
    simpa only [off_off, Array.getElem_toList] using he
  exact ⟨at_i 0 (by native_decide), at_i 1 (by native_decide), at_i 2 (by native_decide)⟩

private theorem beq_cubic (x y : EW) : (x == y) = ((x.c0 == y.c0) && (x.c1 == y.c1) && (x.c2 == y.c2)) := by
  cases x; cases y; simp [BEq.beq, instBEqEW.beq, Bool.and_assoc]

private theorem cmp_word [Labels] {env : Env} {x y : UInt64} {l r : Nat}
    (hl : env.load 0 l 8 = x.toBitVec) (hr : env.load 0 r 8 = y.toBitVec) :
    (SBool.not (.cmp .eq .W64 (.load 0 l 8) (.load 0 r 8))).eval env = !(x == y) := by
  simp only [SBool.eval, Sym.eval, hl, hr, CmpOp.apply, low_W64]
  congr 1

variable [Host] {k : Nat}

private abbrev ModelCheck (s : TState) (c : KeccakClaimW) (m : MachineData) (ch v : EW)
    (pt lp t : Array EW) (ss : TState) :=
  runL s c m = (if checkB c (sumE (keccakInstanceWeights ch)) lp t v then rest6 ch pt lp t ss else none)

private abbrev CheckCont (k : Nat) (m : MachineData) (a : NativeRustcVm.Region) (s ss : TState)
    (c : KeccakClaimW) (ch : EW) (pt lp t : Array EW) :=
  ∀ d', C5 m a c ch pt lp t ss d' → runL s c m = rest6 ch pt lp t ss →
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b64Offset)⟩

private theorem compare_limb (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    {d : MachineData} {b : List Directive} {i j : Nat} (hb : Body m (wFront m) 8 d) (hv : ValueRegs t d)
    (hi : b.IsInfixAt code i) (hne : b ≠ []) (hn : i + b.length = j)
    {S : SState} {l r : Nat} (he : exec b bodyS = some (S,
      .cond (.not (.cmp .eq .W64 (.load 0 l 8) (.load 0 r 8))) ".LVerifyLayer_39"))
    (hmid : MidOk frameBytes 8 slots S = true) (hem : S.mem = [])
    (hreg : keepsValues S = true) {x y : UInt64}
    (hl : WordAt d.dmem (backLoc m l) x) (hr : WordAt d.dmem (backLoc m r) y)
    (bad : (x == y) = false → runL s c m = none)
    (good : ∀ d', Body m (wFront m) 8 d' → ValueRegs t d' → d'.dmem = d.dmem → (x == y) = true →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + j)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + i)⟩ := by
  have hs := pre_stack hpre
  refine back_block (geo_of hpre) hs hb (blk hp hi hne) he hmid (by rw [hem]; rfl)
    fun st hm hpc hb' ↦ ?_
  have hd : st.data.dmem = d.dmem := hm.dmem_eq (wf0 hs hb) hem
  have hv' := hv.block hm hreg
  simp only [PcOk] at hpc
  rw [cmp_word (back_load hl) (back_load hr)] at hpc
  cases hxy : x == y with
  | false =>
    simp only [hxy, Bool.not_false, ↓reduceIte] at hpc
    exact back_at_pc (hpc.trans (lbl hp b79_in_code rfl)) (exit39 hp hpre (front_outs hpre) hb' (bad hxy))
  | true =>
    simp only [hxy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, hn] at hpc
    exact back_at_pc hpc (good st.data hb' hv' hd hxy)

private theorem compare_final (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    {d : MachineData} (hb : Body m (wFront m) 8 d) (ht : TStateAt d.dmem (tA m) a ss)
    (h : CheckLive m c ch pt lp t v d.dmem) (hlsz : lp.size = 11) (hv : ValueRegs t d)
    (hout : EWAt d.dmem (backLoc m 384) (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights *
      (sumE (keccakInstanceWeights ch) * t.getD 0 0 +
        (sumE (keccakInstanceWeights ch) + t.getD 1 0) * t.getD 2 0)))
    (hrun : ModelCheck s c m ch v pt lp t ss) (cont : CheckCont k m a s ss c ch pt lp t) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b61Offset)⟩ := by
  let z := keccakLocalDot (laneEq lp) (sliceEq lp) c.weights *
    (sumE (keccakInstanceWeights ch) * t.getD 0 0 + (sumE (keccakInstanceWeights ch) + t.getD 1 0) * t.getD 2 0)
  have he := words (show EWAt d.dmem (backLoc m 384) z from hout)
  have hfin : checkB c (sumE (keccakInstanceWeights ch)) lp t v =
      ((z.c0 == v.c0) && (z.c1 == v.c1) && (z.c2 == v.c2)) := beq_cubic z v
  refine compare_limb hp hpre hb hv b61_in_code (by simp [b61]) b61_next e61
    (by native_decide) rfl (by native_decide) he.1 h.v0
    (fun h0 ↦ by rw [hrun, hfin, h0]; rfl) fun d1 hb1 hv1 hm1 h0 ↦ ?_
  refine compare_limb hp hpre hb1 hv1 b62_in_code (by simp [b62]) b62_next e62
    (by native_decide) rfl (by native_decide) (hm1.symm ▸ he.2.1) (hm1.symm ▸ h.v1)
    (fun h1 ↦ by rw [hrun, hfin, h0, h1]; rfl) fun d2 hb2 hv2 hm2 h1 ↦ ?_
  have hd2 := hm2.trans hm1
  refine compare_limb hp hpre hb2 hv2 b63_in_code (by simp [b63]) b63_next e63
    (by native_decide) rfl (by native_decide) (hd2.symm ▸ he.2.2) (hd2.symm ▸ h.v2)
    (fun h2 ↦ by rw [hrun, hfin, h0, h1, h2]; rfl) fun d3 hb3 hv3 hm3 h2 ↦ ?_
  have hd3 := hm3.trans hd2
  exact cont d3 ⟨hb3, hd3.symm ▸ ht, hd3.symm ▸ h.back, hlsz, hd3.symm ▸ h.lanes,
    hd3.symm ▸ h.slices, hd3.symm ▸ h.slicePtr, hd3.symm ▸ (values h.values h.tsz).2.2, hv3⟩
    (by rw [hrun, hfin, h0, h1, h2]; rfl)

private theorem last_product (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d : MachineData} (hb : Body m (wFront m) 8 d) (ht : TStateAt d.dmem (tA m) a ss)
    (h : CheckLive m c ch pt lp t v d.dmem) (hlsz : lp.size = 11) (hv : ValueRegs t d)
    (dotAt : EWAt d.dmem (backLoc m 360) (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights))
    (one : EWAt d.dmem (backLoc m 408) (sumE (keccakInstanceWeights ch) * t.getD 0 0))
    (two : EWAt d.dmem (backLoc m 72) ((sumE (keccakInstanceWeights ch) + t.getD 1 0) * t.getD 2 0))
    (hrun : ModelCheck s c m ch v pt lp t ss) (cont : CheckCont k m a s ss c ch pt lp t) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b60Offset)⟩ := by
  have ho := words one
  have ht' := words two
  have hS := pre_stack hpre
  refine back_block (o := 0) (geo_of hpre) hS hb (blk hp b60_in_code (by simp [b60])) e60
    (by native_decide) (by native_decide) fun st hm hpc hb' ↦ ?_
  have hwf := wf0 hS hb (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b60Offset + b60.length)).toBitVec)
  obtain ⟨h', tape⟩ := keep_block hpre hm hwf (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) h ht hlsz
  have hf := frSame_blk (o := 360) (n := 24) hwf hm (by native_decide) (by native_decide) (by native_decide)
  have arg : EWAt st.data.dmem (backLoc m 16) (sumE (keccakInstanceWeights ch) * t.getD 0 0 +
      (sumE (keccakInstanceWeights ch) + t.getD 1 0) * t.getD 2 0) := by
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (sz := 3928) (o := 16)
      (v0 := .bin .xor .W64 (.load 0 72 8) (.load 0 408 8))
      (v1 := .bin .xor .W64 (.load 0 80 8) (.load 0 416 8))
      (v2 := .bin .xor .W64 (.load 0 88 8) (.load 0 424 8))
      hm rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    all_goals
      simp only [Sym.eval, NativeRustcVmX64.Arrays.xor_eval]
    · rw [back_load ht'.1, back_load ho.1]
      exact BitVec.xor_comm _ _
    · rw [back_load ht'.2.1, back_load ho.2.1]
      exact BitVec.xor_comm _ _
    · rw [back_load ht'.2.2, back_load ho.2.2]
      exact BitVec.xor_comm _ _
  have hv' := hv.block hm (by native_decide)
  refine check_mul hpre hmul hpc hb' (o := 384) (l := 360) (r := 16)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    ((hm.regs .rdi _ rfl).trans (eval_ptr0 384)) ((hm.regs .rsi _ rfl).trans (eval_ptr0 360))
    ((hm.regs .rdx _ rfl).trans (eval_ptr0 16)) (hf.ew dotAt) arg fun d' hb'' hres hsv ht'' hf' hs ↦ ?_
  have hm' := h'.stable ⟨hf' 40 32 (by native_decide) (by native_decide) (.inl (by native_decide)),
    hf' 96 264 (by native_decide) (by native_decide) (.inl (by native_decide)), hf' 576 2168 (by native_decide) (by native_decide) (.inr (by native_decide))⟩
    (hs _ h'.slices (slice_fit hlsz)) hlsz
  simpa only [Nat.add_assoc, b60_next] using
    (compare_final hp hpre hb'' (ht'' _ tape) hm' hlsz (hv'.saved hsv) hres hrun cont)

private theorem second_product (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d : MachineData} (hb : Body m (wFront m) 8 d) (ht : TStateAt d.dmem (tA m) a ss)
    (h : CheckLive m c ch pt lp t v d.dmem) (hlsz : lp.size = 11) (hv : ValueRegs t d)
    (dotAt : EWAt d.dmem (backLoc m 360) (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights))
    (one : EWAt d.dmem (backLoc m 408) (sumE (keccakInstanceWeights ch) * t.getD 0 0))
    (hrun : ModelCheck s c m ch v pt lp t ss) (cont : CheckCont k m a s ss c ch pt lp t) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b59Offset)⟩ := by
  have hk := words h.back.kappa
  have hS := pre_stack hpre
  refine back_block (o := 0) (geo_of hpre) hS hb (blk hp b59_in_code (by simp [b59])) e59
    (by native_decide) (by native_decide) fun st hm hpc hb' ↦ ?_
  have hwf := wf0 hS hb (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b59Offset + b59.length)).toBitVec)
  obtain ⟨h', tape⟩ := keep_block hpre hm hwf (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) h ht hlsz
  have hf := frSame_blk (o := 360) (n := 72) hwf hm (by native_decide) (by native_decide) (by native_decide)
  have arg : EWAt st.data.dmem (backLoc m 16) (sumE (keccakInstanceWeights ch) + t.getD 1 0) := by
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (sz := 3928) (o := 16)
      (v0 := .bin .xor .W64 (.load 0 288 8) (.reg .r12))
      (v1 := .bin .xor .W64 (.load 0 296 8) (.reg .r13))
      (v2 := .bin .xor .W64 (.load 0 304 8) (.reg .rbp))
      hm rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    all_goals simp only [Sym.eval, NativeRustcVmX64.Arrays.xor_eval, Env.ofMachine_regs]
    · rw [back_load hk.1, show d.regs.get64 .r12 = _ from hv.t10]; rfl
    · rw [back_load hk.2.1, show d.regs.get64 .r13 = _ from hv.t11]; rfl
    · rw [back_load hk.2.2, show d.regs.get64 .rbp = _ from hv.t12]; rfl
  have hv' := hv.block hm (by native_decide)
  refine check_mul hpre hmul hpc hb' (o := 72) (l := 16) (r := 264)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    ((hm.regs .rdi _ rfl).trans (eval_ptr0 72)) ((hm.regs .rsi _ rfl).trans (eval_ptr0 16))
    ((hm.regs .rdx _ rfl).trans (eval_ptr0 264)) arg (values h'.values h'.tsz).2.2
    fun d' hb'' hres hsv ht'' hf' hs ↦ ?_
  have hm' := h'.stable ⟨hf' 40 32 (by native_decide) (by native_decide) (.inl (by native_decide)),
    hf' 96 264 (by native_decide) (by native_decide) (.inr (by native_decide)), hf' 576 2168 (by native_decide) (by native_decide) (.inr (by native_decide))⟩
    (hs _ h'.slices (slice_fit hlsz)) hlsz
  have kept := hf.trans (hf' 360 72 (by native_decide) (by native_decide) (.inr (by native_decide)))
  simpa only [Nat.add_assoc, b59_next] using last_product hp hpre hmul hb'' (ht'' _ tape) hm' hlsz (hv'.saved hsv)
    ((kept.sub (by native_decide) (by native_decide)).ew dotAt) ((kept.sub (by native_decide) (by native_decide)).ew one) hres hrun cont

/-- Multiply the factored dot by the sumcheck's two-term expression, then compare every limb. -/
theorem check (hp : Placed code k) (hpre : VerifyLayerPre a s c m)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {d : MachineData} (h : DotDone m a c ch pt lp t v ss d)
    (hrun : runL s c m = (if checkB c (sumE (keccakInstanceWeights ch)) lp t v then rest6 ch pt lp t ss else none))
    (cont : ∀ d', C5 m a c ch pt lp t ss d' → runL s c m = rest6 ch pt lp t ss →
      Eventually (step1 Host.exe) (Goal a s c m) ⟨d', Host.addrOf (k + b64Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m) ⟨d, Host.addrOf (k + b58Offset)⟩ := by
  have he := values h.live.values h.live.tsz
  have h0 := words he.1
  have h1 := words he.2.1
  have hS := pre_stack hpre
  refine back_block (o := 0) (geo_of hpre) hS h.body (blk hp b58_in_code (by simp [b58])) e58
    (by native_decide) (by native_decide) fun st hm hpc hb ↦ ?_
  have hwf := wf0 hS h.body (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b58Offset + b58.length)).toBitVec)
  obtain ⟨h', tape⟩ := keep_block hpre hm hwf (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) h.live h.tape h.lsz
  have arg : EWAt st.data.dmem (backLoc m 16) (t.getD 0 0) := by
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (sz := 3928) (o := 16)
      (v0 := .load 0 216 8) (v1 := .load 0 224 8) (v2 := .load 0 232 8)
      hm rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    exacts [back_load h0.1, back_load h0.2.1, back_load h0.2.2]
  have dotAt : EWAt st.data.dmem (backLoc m 360) (keccakLocalDot (laneEq lp) (sliceEq lp) c.weights) := by
    apply NativeRustcVmX64.Sumcheck.ewAt_written (r := 0) (sz := 3928) (o := 360)
      (v0 := .reg .r12) (v1 := .reg .r14) (v2 := .reg .r13)
      hm rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    exacts [h.acc0, h.acc1, h.acc2]
  have hv : ValueRegs t st.data :=
    ⟨(hm.regs .rbx _ rfl).trans (back_load h0.1), (hm.regs .r14 _ rfl).trans (back_load h0.2.1),
      (hm.regs .r15 _ rfl).trans (back_load h0.2.2), (hm.regs .r12 _ rfl).trans (back_load h1.1),
      (hm.regs .r13 _ rfl).trans (back_load h1.2.1), (hm.regs .rbp _ rfl).trans (back_load h1.2.2)⟩
  refine check_mul hpre hmul hpc hb (o := 408) (l := 288) (r := 16)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    ((hm.regs .rdi _ rfl).trans (eval_ptr0 408)) ((hm.regs .rsi _ rfl).trans (eval_ptr0 288))
    ((hm.regs .rdx _ rfl).trans (eval_ptr0 16)) h'.back.kappa arg fun d' hb' hres hsv ht' hf' hs ↦ ?_
  have hm' := h'.stable ⟨hf' 40 32 (by native_decide) (by native_decide) (.inl (by native_decide)),
    hf' 96 264 (by native_decide) (by native_decide) (.inl (by native_decide)), hf' 576 2168 (by native_decide) (by native_decide) (.inr (by native_decide))⟩
    (hs _ h'.slices (slice_fit h.lsz)) h.lsz
  simpa only [Nat.add_assoc, b58_next] using second_product hp hpre hmul hb' (ht' _ tape) hm' h.lsz (hv.saved hsv)
    ((hf' 360 24 (by native_decide) (by native_decide) (.inl (by native_decide))).ew dotAt) hres hrun cont

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
