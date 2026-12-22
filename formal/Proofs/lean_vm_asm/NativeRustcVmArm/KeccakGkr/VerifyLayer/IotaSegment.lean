module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Calls
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVm.Arrays.EqKernel
import NativeRustcVm.Sumcheck.RoundPoly

/-! Before the ι masks, `verify_layer` clears its four-entry local buffer and builds the equality
kernel of the segment coordinates, the one or two point coordinates past the pack's. -/

namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region EWAt EWsAt WordAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (off claimBytes claimPointCap pointOff)
open NativeRustcVmArm.Bus.Gkr (reg_of)

public section

/-- The completed projection and the saved input arguments at block 16. -/
structure AtIota (m0 : MachineData) (a : Region) (c : KeccakClaimW) (p : Array EW)
    (s₁ : TState) (m : MachineData) : Prop where
  frame : Body m0 m
  inputs : BeforeLocal m0 m0.dmem m.dmem
  ts : TStateAt m.dmem (tA m0) a s₁
  product : EWsAt m.dmem (loc m0 104) p.toList
  proj0 : m.regs.getXReg .X20 = (projectedOf c.mu p).c0
  proj1 : m.regs.getXReg .X21 = (projectedOf c.mu p).c1
  proj2 : m.regs.getXReg .X24 = (projectedOf c.mu p).c2
  muSize : (m.regs.getXReg .X26).toNat = c.mu.size
  t : WordAt m.dmem (loc m0 56) m0.regs.X0
  step : WordAt m.dmem (loc m0 64) m0.regs.X2
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  log : WordAt m.dmem (loc m0 80) (UInt64.ofNat (m0.regs.X1.toNat - 4))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  mu : WordAt m.dmem (loc m0 96) (UInt64.ofBitVec (off (cA m0) 32))
  muDest : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24))

variable {m0 : MachineData} {a : Region} {s s₁ : TState} {c : KeccakClaimW} {p : Array EW}

private abbrev pack (m : MachineData) := m.regs.X1.toNat - 4
private abbrev pointEnd (m : MachineData) := off (cA m) 424
private abbrev segmentBase (m : MachineData) := off (cA m) (424 + 24 * pack m)
private abbrev segmentPoint (m : MachineData) (c : KeccakClaimW) := c.point.extract (pack m) c.point.size
private abbrev segmentKernel (m : MachineData) (c : KeccakClaimW) := eqKernel (segmentPoint m c)
private abbrev carryRegs : List XReg := [.X20, .X21, .X24, .X26]

private theorem AtIota.preserve {m m' : MachineData} (h : AtIota m0 a c p s₁ m) (hlen : p.size = 47)
    (hf : Body m0 m') (ht : TStateAt m'.dmem (tA m0) a s₁)
    (hi : BeforeLocal m0 m.dmem m'.dmem) (hr : Bus.KeepRegs carryRegs m m')
    (hs : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 48) 1184) : AtIota m0 a c p s₁ m' := by
  have hw {o : Nat} {w : UInt64} (hlo : 48 ≤ o) (hhi : o + 8 ≤ 1232) (hw : WordAt m.dmem (loc m0 o) w) :
      WordAt m'.dmem (loc m0 o) w := by
    have he := hs.sub (o := o - 48) (k := 8) (by omega)
    rw [loc, NativeRustcVm.addr_add_add, Nat.add_sub_of_le hlo] at he
    exact NativeRustcVm.Layout.WordAt.of_same hw he le_rfl
  have hprod := hs.sub (o := 56) (k := 1128) (by native_decide)
  change NativeRustcVm.Layout.Same m.dmem m'.dmem
    (base m0 frameBytes + BitVec.ofNat 64 48 + BitVec.ofNat 64 56) 1128 at hprod
  rw [NativeRustcVm.addr_add_add] at hprod
  refine ⟨hf, h.inputs.trans hi, ht, NativeRustcVm.Layout.BytesAt.of_same h.product hprod ?_,
    (hr .X20 (by simp)).trans h.proj0, (hr .X21 (by simp)).trans h.proj1, (hr .X24 (by simp)).trans h.proj2,
    (congrArg UInt64.toNat (hr .X26 (by simp))).trans h.muSize,
    hw (by native_decide) (by native_decide) h.t, hw (by native_decide) (by native_decide) h.step, hw (by native_decide) (by native_decide) h.scratch,
    hw (by native_decide) (by native_decide) h.log, hw (by native_decide) (by native_decide) h.claim, hw (by native_decide) (by native_decide) h.mu,
    hw (by native_decide) (by native_decide) h.muDest⟩
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hlen]

private theorem AtIota.read {m m' : MachineData} (h : AtIota m0 a c p s₁ m) (hf : Body m0 m')
    (hd : m'.dmem = m.dmem) (hr : Bus.KeepRegs carryRegs m m') : AtIota m0 a c p s₁ m' :=
  ⟨hf, hd.symm ▸ h.inputs, hd.symm ▸ h.ts, hd.symm ▸ h.product, (hr .X20 (by simp)).trans h.proj0,
    (hr .X21 (by simp)).trans h.proj1, (hr .X24 (by simp)).trans h.proj2,
    (congrArg UInt64.toNat (hr .X26 (by simp))).trans h.muSize, hd.symm ▸ h.t, hd.symm ▸ h.step,
    hd.symm ▸ h.scratch, hd.symm ▸ h.log, hd.symm ▸ h.claim, hd.symm ▸ h.mu, hd.symm ▸ h.muDest⟩

private theorem AtIota.call [Host] (hpre : VerifyLayerPre a s c m0) {m m' : MachineData}
    (h : AtIota m0 a c p s₁ m) (hlen : p.size = 47) (hf : Body m0 m') {N : Nat}
    (hn : frameBytes + N ≤ verifyLayerStack) (hc : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 1232) 96 q)) :
    AtIota m0 a c p s₁ m' := by
  have hs' : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨
      InRange (loc m0 1232) 96 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hs fun _ hh ↦ hh.elim Or.inl (Or.inr ∘ Or.inl)
  exact h.preserve hlen hf (keep_ts_local hpre h.frame hn (by native_decide) hk hs h.ts)
    (before_call hpre h.frame hn (by native_decide) hs') (Bus.KeepRegs.of_call hc rfl)
    (local_same hpre h.frame hn (by native_decide) (by native_decide) (.inl (by native_decide)) hs')

private theorem claim_ts [Labels] (h : VerifyLayerPre a s c m0) : Apart (cA m0) claimBytes (tA m0) tstateBytes := by
  have hd := (pre_areas h).2.1
  rw [NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_cons_iff] at hd
  exact NativeRustcVm.Apart.symm (hd.2.1 ⟨cA m0, claimBytes⟩ (by simp))

private theorem claim_bytes [Labels] (hpre : VerifyLayerPre a s c m0) {m : MachineData}
    (hs : BeforeLocal m0 m0.dmem m.dmem) {o : Nat} {bs : List UInt8} (hn : o + bs.length ≤ claimBytes)
    (hw : NativeRustcVm.BytesAt m0.dmem (off (cA m0) o) bs) : NativeRustcVm.BytesAt m.dmem (off (cA m0) o) bs := by
  have hC := ws_ok hpre (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hA := ws_stack hpre (w := ⟨cA m0, claimBytes⟩) (by simp)
  refine hw.of_sameOutside hs fun i hi hh ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hh
  have hb : o + i < claimBytes := by omega
  exact hh.elim (NativeRustcVm.Apart.not_inRange_add hA hC.2 (Bus.stack_noWrap hpre.1) hb)
    (NativeRustcVm.Apart.not_inRange_add (claim_ts hpre) hC.2 (pre_ts hpre).footprint.1.2 hb)

private theorem claim_env [Labels] (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    (hx : (m.regs.getXReg .X22).toBitVec = cA m0) :
    (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, claimBytes)]).WF ∧
      Match (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, claimBytes)]) claim22S m := by
  have hC := ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hA := ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hF := Bus.frame_mapped h.1 bounds_frame
  have hfr := (ctx h).apart_of_stack (o := 0) (k := frameBytes) (by omega) hA
  have hfa : Apart (base m0 frameBytes) frameBytes (cA m0) claimBytes := by
    change Apart (base m0 frameBytes + BitVec.ofNat 64 0) frameBytes (cA m0) claimBytes at hfr
    simpa only [NativeRustcVm.addr_add_zero] using hfr
  have hf : (base m0 frameBytes).toNat % 16 = 0 := by
    have hsp := h.1.1
    rw [base_toNat (bounds_frame.trans h.1.2.1)]
    change ((m0.regs.SP.toNat - 3904) % 16) = 0
    omega
  refine ⟨Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (hF.1 i hi), hF.2⟩,
    ⟨⟨fun i hi ↦ hb.kept _ (hC.1 i hi), hC.2⟩, trivial⟩⟩ ?_, ?_⟩
  · exact .cons (fun _ hm ↦ (List.mem_singleton.mp hm).symm ▸ hfa) (List.pairwise_singleton _ _)
  refine match_init (fun _ _ ↦ rfl) ?_ (hb.sp.trans (NativeRustcVm.addr_add_zero _).symm) rfl ?_
    (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl
  · intro r v hr
    simp only [List.lookup_cons] at hr
    split at hr
    · rename_i he
      obtain rfl := XReg.eq_of_beq he
      cases hr
      change _ = cA m0 + BitVec.ofNat 64 0
      rwa [NativeRustcVm.addr_add_zero]
    · cases hr
  · intro j n w hj
    rcases j with _ | _ | j
    · cases hj; exact ⟨_, rfl, fun _ ↦ hf⟩
    · cases hj; exact ⟨_, rfl, fun hz ↦ Bool.noConfusion hz⟩
    · simp at hj

private theorem ofNat_word (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl

private theorem getD_at {xs : Array EW} (i : Nat) (h : i < xs.size) : xs.getD i 0 = xs[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

variable [Host] {k : Nat}

private abbrev SegmentCont (k : Nat) (a : Region) (s s₁ : TState) (m0 : MachineData) (c : KeccakClaimW) (p : Array EW) :=
  ∀ st' : MachineState, st'.pc = Host.addrOf (k + b19Offset) → AtIota m0 a c p s₁ st'.data →
    (st'.data.regs.getXReg .X27).toNat = c.point.size → (st'.data.regs.getXReg .X29).toBitVec = pointEnd m0 →
    EWAt st'.data.dmem (loc m0 1232) ((segmentKernel m0 c).getD 0 0) →
    EWAt st'.data.dmem (loc m0 1256) ((segmentKernel m0 c).getD 1 0) →
    Eventually (step1 Host.exe) (Goal a s c m0) st'

private theorem segment_ready (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    {m : MachineData} (hi : AtIota m0 a c p s₁ m) (hok : m.regs.X0 = 1)
    (h27 : (m.regs.getXReg .X27).toNat = c.point.size) (h29 : (m.regs.getXReg .X29).toBitVec = pointEnd m0)
    (he : EWsAt m.dmem (loc m0 1232) (segmentKernel m0 c).toList) (cont : SegmentCont k a s s₁ m0 c p) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m, Host.addrOf (k + b18Offset)⟩ := by
  have hseg := pre_seg hpre
  have hlen : (segmentPoint m0 c).size = c.point.size - pack m0 := by simp [Array.size_extract]
  have hcap : 1 ≤ (segmentPoint m0 c).size := by rw [hlen]; exact Nat.succ_le_of_lt (Nat.sub_pos_of_lt hseg.1)
  have hsize : 2 ≤ (segmentKernel m0 c).size := by
    rw [NativeRustcVm.size_eqKernel]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hcap
  have ele (i : Nat) (hi : i < 2) : EWAt m.dmem (loc m0 (1232 + 24 * i)) ((segmentKernel m0 c).getD i 0) := by
    have il := hi.trans_le hsize
    have he' := he.getElem (i := i) (by simpa only [Array.length_toList] using il)
    rw [getD_at i il]
    simpa only [loc, NativeRustcVm.addr_add_add, Array.getElem_toList] using he'
  refine block hpre hi.frame (blk hp b18_in_code (by simp [b18])) e18 rfl rfl (by native_decide)
    fun st hf hm hc ↦ ?_
  have hd : st.data.dmem = m.dmem := hm.dmem_eq (wf_fr hpre hi.frame) rfl
  have hs : (SBool.not (.cmp .eq .W64 (.reg .X0) (.lit 1))).eval
      (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) = false := by
    change (!(CmpOp.eq.apply .W64 m.regs.X0.toBitVec 1#64)) = false
    rw [hok]; native_decide
  have hn := (branch_at hc).2 hs
  refine cont st (by simpa only [Nat.add_assoc, b18_next] using hn)
    (hi.read hf hd (Bus.KeepRegs.of_block hm rfl)) ?_ ?_ (hd.symm ▸ ele 0 (by native_decide)) (hd.symm ▸ ele 1 (by native_decide))
  · exact (congrArg UInt64.toNat (reg_of hm (r := .X27) (r' := .X27) rfl)).trans h27
  · exact (hm.regs .X29 (.reg .X29) rfl).trans h29

private theorem segment_call (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {m : MachineData} (hi : AtIota m0 a c p s₁ m) (hlen : p.size = 47)
    (h22 : (m.regs.getXReg .X22).toBitVec = cA m0) (h19 : (m.regs.getXReg .X19).toBitVec = pointEnd m0)
    (cont : SegmentCont k a s s₁ m0 c p) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m, Host.addrOf (k + b17Offset)⟩ := by
  have hS := pre_seg hpre
  have hc := (pre_claim hpre).2.2
  have hb : c.point.size ≤ 30 := by simpa only [Array.length_toList, claimPointCap] using hc.1
  obtain ⟨hwf, hm⟩ := claim_env hpre hi.frame h22
  refine exec_at (blk hp b17_in_code (by simp [b17])) e17 hwf rfl hm fun st hm' hpc ↦ ?_
  let env := Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, claimBytes)]
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf rfl
  have hsp : st.data.regs.SP.toBitVec = base m0 frameBytes := by
    have hh : st.data.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 := hm'.sp
    rwa [NativeRustcVm.addr_add_zero] at hh
  have hf : Body m0 st.data :=
    ⟨hsp, (fun _ hr ↦ by cases hr), (fun j hj ↦ hd.symm ▸ hi.frame.slots j hj),
      hd.symm ▸ hi.frame.same, hd.symm ▸ hi.frame.kept⟩
  have hi' := hi.read hf hd (Bus.KeepRegs.of_block hm' rfl)
  have wlen : WordAt m.dmem (off (cA m0) 416) (UInt64.ofNat c.point.size) :=
    claim_bytes hpre hi.inputs (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (by rw [← Array.length_toList]; exact hc.2.1)
  have hL : env.load 1 416 8 = BitVec.ofNat 64 c.point.size := (load_word wlen).trans (ofNat_word _)
  have hP : env.load 0 80 8 = BitVec.ofNat 64 (pack m0) := (load_word hi.log).trans (ofNat_word _)
  let n : Sym := .load 1 416 8
  let valid : SBool := .cmp .ult .W64 n (.lit 31)
  let pt : Sym := .ite valid (.reg .X19) (.lit 8)
  let len : Sym := .ite valid n (.lit 0)
  let lo : Sym := .load 0 80 8
  let under : SBool := .cmp .ult .W64 len lo
  have hv : valid.eval env = true := by
    change CmpOp.ult.apply .W64 (env.load 1 416 8) 31#64 = true
    simp only [CmpOp.apply, low_W64]
    change decide ((env.load 1 416 8).toNat < 31) = true
    rw [hL, NativeRustcVm.toNat_ofNat_of_lt (by omega)]
    exact decide_eq_true (by omega)
  have hpt : pt.eval env = pointEnd m0 := by
    change (if valid.eval env then (m.regs.getXReg .X19).toBitVec else 8#64) = _
    simp only [hv, ↓reduceIte, h19]
  have hlenVal : len.eval env = BitVec.ofNat 64 c.point.size := by
    change (if valid.eval env then env.load 1 416 8 else 0#64) = _
    simp only [hv, ↓reduceIte, hL]
  have hlo : lo.eval env = BitVec.ofNat 64 (pack m0) := hP
  have hle : pack m0 ≤ c.point.size := Nat.le_of_lt hS.1
  have hn₀ := NativeRustcVm.toNat_ofNat_of_lt (n := pack m0) (by omega)
  have hn₁ := NativeRustcVm.toNat_ofNat_of_lt (n := c.point.size) (by omega)
  have hUnder : under.eval env = false := by
    change CmpOp.ult.apply .W64 (len.eval env) (lo.eval env) = false
    simp only [CmpOp.apply, low_W64]
    change decide ((len.eval env).toNat < (lo.eval env).toNat) = false
    rw [hlenVal, hlo, hn₀, hn₁]
    exact decide_eq_false (by omega)
  have x0 : st.data.regs.X0.toBitVec = segmentBase m0 := by
    rw [show st.data.regs.X0.toBitVec = _ from hm'.regs .X0
      (.ite under (.lit 8) (.bin .add .W64 (.bin .mul .W64 lo (.lit 24)) pt)) rfl]
    change (if under.eval env then 8#64 else BinOp.add.apply .W64 (BinOp.mul.apply .W64 (lo.eval env) 24#64) (pt.eval env)) = _
    simp only [hUnder, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
    rw [hlo, hpt, BitVec.add_comm,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_mul,
      Nat.mul_comm (pack m0) 24]
    exact NativeRustcVm.addr_add_add _ _ _
  have x1 : st.data.regs.X1.toNat = c.point.size - pack m0 := by
    change st.data.regs.X1.toBitVec.toNat = _
    rw [show st.data.regs.X1.toBitVec = _ from hm'.regs .X1
      (.ite under (.lit 0) (.bin .sub .W64 len lo)) rfl]
    change (if under.eval env then 0#64 else BinOp.sub.apply .W64 (len.eval env) (lo.eval env)).toNat = _
    simp only [hUnder, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64]
    have hbits : BitVec.ofNat 64 (pack m0) ≤ BitVec.ofNat 64 c.point.size := by
      change (BitVec.ofNat 64 (pack m0)).toNat ≤ (BitVec.ofNat 64 c.point.size).toNat
      rwa [hn₀, hn₁]
    rw [hlenVal, hlo, BitVec.toNat_sub_of_le hbits, hn₀, hn₁]
  have x2 : st.data.regs.X2.toBitVec = loc m0 1232 := hm'.regs .X2 (.ptr 0 1232) rfl
  have x3 : st.data.regs.X3.toNat = 4 := congrArg BitVec.toNat (hm'.regs .X3 (.lit 4) rfl)
  have x27 : (st.data.regs.getXReg .X27).toNat = c.point.size :=
    (congrArg BitVec.toNat ((hm'.regs .X27 len rfl).trans hlenVal)).trans hn₁
  have x29 : (st.data.regs.getXReg .X29).toBitVec = pointEnd m0 := (hm'.regs .X29 pt rfl).trans hpt
  have hK : 2 ^ (c.point.size - pack m0) ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hS.2.1
  have hN : frameBytes + eqKernelStack ≤ verifyLayerStack := by native_decide
  have hC := ws_ok hpre (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hA := ws_stack hpre (w := ⟨cA m0, claimBytes⟩) (by simp)
  change Apart (cA m0) claimBytes (stackBelow m0 verifyLayerStack) verifyLayerStack at hA
  have hBound : 424 + 24 * pack m0 + 24 * (c.point.size - pack m0) ≤ claimBytes := by unfold claimBytes; omega
  have hOff : (segmentBase m0).toNat = (cA m0).toNat + (424 + 24 * pack m0) := by
    have hn : (cA m0).toNat + 1144 ≤ 2 ^ 64 := hC.2
    have hp30 : pack m0 < 30 := hS.1.trans_le hb
    exact NativeRustcVm.toNat_add_ofNat (by omega)
  have hSegApart : Apart (segmentBase m0) (24 * (c.point.size - pack m0)) (stackBelow m0 verifyLayerStack) verifyLayerStack :=
    NativeRustcVm.Apart.mono hA (by rw [hOff]; omega) (by rw [hOff]; omega) le_rfl le_rfl
  have hB := (ctx hpre).outOk (hf.at_ hpre) hN (show 1232 + 96 ≤ frameBytes by native_decide)
  have hSource : SliceOk st.data st.data.regs.X0 st.data.regs.X1 eqKernelStack := by
    unfold SliceOk
    rw [x0, x1]
    refine ⟨⟨?_, NativeRustcVm.NoWrap.sub hC.2 hBound⟩, (ctx hpre).apart (hf.at_ hpre) hN hSegApart⟩
    exact fun i hi ↦ hf.kept _ (NativeRustcVm.Mapped.sub hC.1 hBound i hi)
  have hpre' : EqKernelPre st.data := by
    refine ⟨(ctx hpre).stackOk (hf.at_ hpre) hN, x1 ▸ (show c.point.size - pack m0 < 64 by omega), hSource, ?_, ?_⟩
    · unfold SliceOk; rw [x2, x3]; exact ⟨⟨hB.1, hB.2.1⟩, hB.2.2.2.2.1⟩
    · rw [x0, x1, x2, x3]
      exact ((ctx hpre).apart_of_stack (o := 1232) (k := 96) (by native_decide) hSegApart).symm
  have hptAt : EWsAt st.data.dmem (pointEnd m0) c.point.toList :=
    claim_bytes hpre hi'.inputs (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; unfold claimBytes; omega)
      (by
        have hh : EWsAt m0.dmem ((cA m0 + BitVec.ofNat 64 416) + BitVec.ofNat 64 8) c.point.toList := hc.2.2
        rwa [NativeRustcVm.addr_add_add] at hh)
  have hsegAt : EWsAt st.data.dmem (segmentBase m0) (segmentPoint m0 c).toList := by
    have hh := hptAt.drop (pack m0)
    change EWsAt st.data.dmem
      (cA m0 + BitVec.ofNat 64 424 + BitVec.ofNat 64 (24 * pack m0)) _ at hh
    rw [NativeRustcVm.addr_add_add] at hh
    have ht : (segmentPoint m0 c).toList = c.point.toList.drop (pack m0) := by
      rw [Array.toList_extract, ← Array.length_toList (xs := c.point)]
      unfold List.extract
      exact List.take_of_length_le (by rw [List.length_drop])
    rw [ht]
    exact hh
  have heArg : slice st.data st.data.regs.X0 st.data.regs.X1 = segmentPoint m0 c := by
    unfold slice
    rw [x0, x1, ← show (segmentPoint m0 c).toList.length = c.point.size - pack m0 by simp,
      NativeRustcVm.ewsOf_of_ewsAt hsegAt, Array.toArray_toList]
  have hcpc : st.pc = Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel ∧ retOf st.data = Host.addrOf (k + b18Offset) :=
    by simpa only [PcOk, Nat.add_assoc, b17_next] using hpc
  refine call_foot hpre hf hN (o := 1232) (n := 96) (by native_decide) (fun _ hq ↦ .inr hq) heq hcpc hpre'
    (fun m' hq ↦ ⟨?_, hq.2.2⟩) fun m' hf' hq hr ht ↦ ?_
  · have hs := hq.2.1
    rw [Changes, x2, x3] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hh ↦ hh.symm
  · have hout := hq.1
    rw [x1, x3, ite_eq_left hK, x2, heArg] at hout
    exact segment_ready hp hpre (hi'.call hpre hlen hf' hN hr hq.2.2.2.2 ht) hout.1
      ((congrArg UInt64.toNat (hr .X27 rfl)).trans x27)
      ((congrArg UInt64.toBitVec (hr .X29 rfl)).trans x29) hout.2.2 cont

/-- Execute the actual b16–18 calls with the segment suffix and keep the projection live at b19. -/
theorem iota_segment (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset)) (hi : AtIota m0 a c p s₁ st.data)
    (hread : (readScalars 47).run s = some (p, s₁))
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b19Offset) → AtIota m0 a c p s₁ st'.data →
      (st'.data.regs.getXReg .X27).toNat = c.point.size → (st'.data.regs.getXReg .X29).toBitVec = off (cA m0) 424 →
      EWAt st'.data.dmem (loc m0 1232) ((eqKernel (c.point.extract (m0.regs.X1.toNat - 4) c.point.size)).getD 0 0) →
      EWAt st'.data.dmem (loc m0 1256) ((eqKernel (c.point.extract (m0.regs.X1.toNat - 4) c.point.size)).getD 1 0) →
      Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hn := NativeRustcVm.Sumcheck.readScalars_size hread
  refine block hpre hi.frame (blk hp b16_in_code (by simp [b16])) e16 hpc rfl (by native_decide)
    fun st1 hf hm hpc1 ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := hm.dmem_eq (wf_fr hpre hi.frame) rfl
  have h' := hi.read hf hd (Bus.KeepRegs.of_block hm rfl)
  have x19 : (st1.data.regs.getXReg .X19).toBitVec = pointEnd m0 := by
    rw [hm.regs .X19 (.bin .add .W64 (.load 0 88 8) (.lit 424)) rfl]
    have load : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 88 8 = cA m0 := load_word hi.claim
    simp only [Sym.eval, load, BinOp.apply, low_W64, ext_W64]
  have x22 : (st1.data.regs.getXReg .X22).toBitVec = cA m0 := (hm.regs .X22 (.load 0 88 8) rfl).trans (load_word hi.claim)
  have hcpc : st1.pc = Labels.label NativeRustcVmArm.Vm.Memset.entryLabel ∧ retOf st1.data = Host.addrOf (k + b17Offset) :=
    by simpa only [PcOk, Nat.add_assoc, b16_next] using hpc1
  refine zero_call hpre hf hz (o := 1232) (n := 96) (by native_decide) hcpc (hm.regs .X0 (.ptr 0 1232) rfl)
    (congrArg BitVec.toNat (hm.regs .X2 (.lit 96) rfl)) fun m' hf' hr hk hs ↦ ?_
  exact segment_call hp hpre heq (h'.call hpre hn hf' (N := 0) (by native_decide) hr hk
    (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ .inr hq)) hn
    ((congrArg UInt64.toBitVec (hr .X22 rfl)).trans x22) ((congrArg UInt64.toBitVec (hr .X19 rfl)).trans x19) cont

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
