module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Projection
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Prepare
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Checks
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import NativeRustcVmArm.KeccakGkr.VerifyLayer.IotaSegment
public import NativeRustcVmArm.Transcript.Arith
public meta import NativeRustcVmArm.KeccakGkr.VerifyLayer.Exec

/-! The segment weights, two round-constant masks and the first layer check. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVmArm.Vm.VerifyLayer
open NativeRustcVm (Region EWAt EWsAt WordAt)
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt off weightsOff weightsBytes claimBytes)
open NativeRustcVmArm.Bus.Gkr (reg_of reg_lit)

public section

/-- The successful first check leaves the transcript and product untouched. -/
structure AfterIota [Labels] (m0 : MachineData) (a : Region) (c : KeccakClaimW) (p : Array EW)
    (s₁ : TState) (m : MachineData) : Prop where
  frame : Body m0 m
  inputs : BeforeLocal m0 m0.dmem m.dmem
  ts : TStateAt m.dmem (tA m0) a s₁
  product : EWsAt m.dmem (loc m0 104) p.toList
  weights : (m.regs.getXReg .X25).toBitVec = layerInputWeights m0
  pointSize : (m.regs.getXReg .X27).toNat = c.point.size
  point : (m.regs.getXReg .X29).toBitVec = off (cA m0) 424
  t : WordAt m.dmem (loc m0 56) m0.regs.X0
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  running : WordAt m.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  muDest : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24))

private def laneSum (ws : Array EW) (rc : UInt64) (e n : Nat) : EW :=
  xs (fun i ↦ bitSel ws rc (2 * i + e)) n

private theorem bits_pair_sum (ws : Array EW) (rc : UInt64) : ∀ n,
    xs (bitSel ws rc) (2 * n) = laneSum ws rc 0 n + laneSum ws rc 1 n
  | 0 => (ew_add_zero' 0).symm
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, xs_succ, xs_succ, bits_pair_sum ws rc n]
    simp only [laneSum, xs_succ, Nat.add_zero]
    exact (pair_acc _ _ _ _).symm

private theorem shift_mask {x y : BitVec 64} {e s : Nat} (hx : x.toNat = 2 ^ e) (hy : y.toNat = s)
    (h : s + e < 64) : (BinOp.apply .lslv .W64 x y).toNat = 2 ^ (s + e) := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  have hw : RegWidth.W64.bits = 64 := rfl
  rw [BitVec.toNat_shiftLeft, hy, hx, Nat.shiftLeft_eq, hw,
    Nat.mod_eq_of_lt (show s < 64 by omega), ← Nat.pow_add, Nat.add_comm e s]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) h)

private theorem bit_limb (b : Bool) (x : EW) (limb : EW → UInt64) (h : limb 0 = 0) :
    (if (!b) = true then BitVec.ofNat 64 0 else (limb x).toBitVec) = (limb (sel b x)).toBitVec := by
  cases b
  · simp only [↓reduceIte, sel, Bool.false_eq_true, h]; rfl
  · rfl

private structure BitAcc (m : MachineData) (u v : EW) : Prop where
  even0 : m.regs.getXReg .X8 = u.c0
  even1 : m.regs.getXReg .X10 = u.c1
  even2 : m.regs.getXReg .X11 = u.c2
  odd0 : m.regs.getXReg .X9 = v.c0
  odd1 : m.regs.getXReg .X12 = v.c1
  odd2 : m.regs.getXReg .X13 = v.c2

private def BitHead (m : MachineData) (wb : BitVec 64) (rc : UInt64) (i : Nat) : Prop :=
  (m.regs.getXReg .X16).toBitVec = wb + BitVec.ofNat 64 24 ∧
  (m.regs.getXReg .X14).toNat = 2 * i ∧ m.regs.getXReg .X15 = rc ∧
  m.regs.getXReg .X17 = 1 ∧ m.regs.getXReg .X18 = 2

private def preserved : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

private theorem pair_match [Labels] {m : MachineData} {wb : BitVec 64} {rc : UInt64} {i : Nat}
    (hh : BitHead m wb rc i) : Match (Env.ofMachine m [(wb, 48)]) bitsS m := by
  unfold bitsS
  refine match_init (fun _ _ ↦ rfl) ?_ rfl rfl ?_ (fun _ _ h ↦ by cases h)
    (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl
  · intro r v h
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hreg
      have he := XReg.eq_of_beq hreg
      subst r
      cases h
      exact hh.1
    · cases h
  · intro j n w h
    cases j with
    | zero => cases h; exact ⟨wb, rfl, fun hn ↦ Bool.noConfusion hn⟩
    | succ j => simp at h

private theorem load_ew {env : Env} {r o : Nat} {x : EW}
    (h : EWAt env.mem0 (env.base r + BitVec.ofNat 64 o) x) :
    env.load r o 8 = x.c0.toBitVec ∧ env.load r (o + 8) 8 = x.c1.toBitVec ∧
      env.load r (o + 16) 8 = x.c2.toBitVec := by
  rw [NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add] at h
  exact ⟨load_word h.1, load_word h.2.1, load_word h.2.2⟩

private def bitEnd : SState := ((exec b20 bitsS).getD (bitsS, .fall)).1

private def bitCond : SBool :=
  (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .X14) (.lit 2)) (.lit 64)).not

private theorem eor64 (x y : BitVec 64) : BinOp.eor.apply .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, Sym.low_W64]; rfl

private theorem and64 (x y : BitVec 64) : BinOp.and.apply .W64 x y = x &&& y := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]

private theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, Sym.low_W64]
  by_cases h : x = y <;> simp [h]

section
variable [Host] {k : Nat} {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

private def bitTerm (r mask : XReg) (o : Nat) : Sym :=
  .bin .eor .W64 (.reg r) (.ite
    (.cmp .eq .W64 (.bin .and .W64 (.bin .lslv .W64 (.reg mask) (.reg .X14)) (.reg .X15)) (.lit 0))
    (.lit 0) (.load 0 o 8))

private theorem bits_step {d : List Directive} {j next : Nat} {l : Label}
    (placed : d.IsInfixAt Host.prog (k + j)) (he : exec d bitsS = some (bitEnd, .cond bitCond l))
    (hnext : j + d.length = next) (hl : Labels.label l = Host.addrOf (k + j))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) {wb : BitVec 64}
    (hwf : (Env.ofMachine st.data [(wb, 48)]).WF)
    {rc : UInt64} {i : Nat} (hi : i < 32) (hh : BitHead st.data wb rc i)
    {x y u v : EW} (hx : EWAt st.data.dmem wb x) (hy : EWAt st.data.dmem (wb + 24) y)
    (ha : BitAcc st.data u v) {R : MachineState → Prop}
    (cont : ∀ st', st'.data.dmem = st.data.dmem → st'.data.regs.SP = st.data.regs.SP →
      BitHead st'.data (wb + 48) rc (i + 1) →
      BitAcc st'.data (u + sel (testBitW rc (2 * i)) x) (v + sel (testBitW rc (2 * i + 1)) y) →
      Bus.KeepRegs preserved st.data st'.data →
      st'.pc = Host.addrOf (k + if i + 1 = 32 then next else j) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ⟨_, hc, hrc, hone, htwo⟩ := hh
  refine exec_at placed he hwf hpc (pair_match hh) fun st' hm hp ↦ ?_
  let env := Env.ofMachine st.data [(wb, 48)]
  have hx' := load_ew (env := env) (r := 0) (o := 0) (by
    change EWAt st.data.dmem (wb + BitVec.ofNat 64 0) x
    simpa only [NativeRustcVm.addr_add_zero] using hx)
  have hy' := load_ew (env := env) (r := 0) (o := 24) hy
  have hc' : (env.regs .X14).toNat = 2 * i := hc
  have hs0 : (BinOp.lslv.apply .W64 (env.regs .X17) (env.regs .X14)).toNat = 2 ^ (2 * i) := by
    simpa only [Nat.add_zero] using shift_mask (e := 0) (s := 2 * i)
      (by change ((st.data.regs.getXReg .X17).toBitVec).toNat = _; rw [hone]; rfl) hc' (by omega)
  have hs1 : (BinOp.lslv.apply .W64 (env.regs .X18) (env.regs .X14)).toNat = 2 ^ (2 * i + 1) :=
    shift_mask (e := 1) (s := 2 * i)
      (by change ((st.data.regs.getXReg .X18).toBitVec).toNat = _; rw [htwo]; rfl) hc' (by omega)
  have rrc : env.regs .X15 = rc.toBitVec := congrArg UInt64.toBitVec hrc
  have tz0 := mask_test rc (j := 2 * i) (by omega) hs0
  have tz1 := mask_test rc (j := 2 * i + 1) (by omega) hs1
  rw [and64, BitVec.and_comm, ← and64] at tz0 tz1
  have hh14 := hm.regs .X14 (.bin .add .W64 (.reg .X14) (.lit 2)) rfl
  have hadd (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
    simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  simp only [Sym.eval, hadd] at hh14
  have hn : (env.regs .X14 + BitVec.ofNat 64 2).toNat = 2 * (i + 1) := by
    have h : (env.regs .X14).toNat = 2 * i := hc
    rw [NativeRustcVm.toNat_add_ofNat (by omega), h]
    omega
  refine cont st' (hm.dmem_eq hwf rfl) (UInt64.toBitVec_inj.mp hm.sp) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    (Bus.KeepRegs.of_block hm rfl) ?_
  · exact hm.regs .X16 (.ptr 0 72) rfl |>.trans (NativeRustcVm.addr_add_add wb 48 24).symm
  · exact (congrArg BitVec.toNat hh14).trans hn
  · exact (reg_of hm (r' := .X15) rfl).trans hrc
  · exact (reg_of hm (r' := .X17) rfl).trans hone
  · exact (reg_of hm (r' := .X18) rfl).trans htwo
  · have q0 := hm.regs .X8 (bitTerm .X8 .X17 0) rfl
    have q1 := hm.regs .X10 (bitTerm .X10 .X17 8) rfl
    have q2 := hm.regs .X11 (bitTerm .X11 .X17 16) rfl
    have q3 := hm.regs .X9 (bitTerm .X9 .X18 24) rfl
    have q4 := hm.regs .X12 (bitTerm .X12 .X18 32) rfl
    have q5 := hm.regs .X13 (bitTerm .X13 .X18 40) rfl
    change env.load 0 0 8 = x.c0.toBitVec ∧ env.load 0 8 8 = x.c1.toBitVec ∧
      env.load 0 16 8 = x.c2.toBitVec at hx'
    change env.load 0 24 8 = y.c0.toBitVec ∧ env.load 0 32 8 = y.c1.toBitVec ∧
      env.load 0 40 8 = y.c2.toBitVec at hy'
    have reg (r : XReg) : env.regs r = (st.data.regs.getXReg r).toBitVec := rfl
    dsimp only [env] at rrc tz0 tz1 hx' hy' reg
    simp only [bitTerm, Sym.eval, SBool.eval, rrc, tz0, tz1, hx'.1, hx'.2.1, hx'.2.2, hy'.1, hy'.2.1, hy'.2.2,
      eor64, bit_limb _ _ EW.c0 rfl, bit_limb _ _ EW.c1 rfl, bit_limb _ _ EW.c2 rfl] at q0 q1 q2 q3 q4 q5
    simp only [reg, ha.even0, ha.even1, ha.even2, ha.odd0, ha.odd1, ha.odd2] at q0 q1 q2 q3 q4 q5
    exact ⟨UInt64.toBitVec_inj.mp q0, UInt64.toBitVec_inj.mp q1, UInt64.toBitVec_inj.mp q2,
      UInt64.toBitVec_inj.mp q3, UInt64.toBitVec_inj.mp q4, UInt64.toBitVec_inj.mp q5⟩
  · have hb : bitCond.eval env = !decide (i + 1 = 32) := by
      simp only [bitCond, SBool.eval, Sym.eval, hadd]
      rw [eq64]
      by_cases h : i + 1 = 32
      · have heq : env.regs .X14 + BitVec.ofNat 64 2 = BitVec.ofNat 64 64 :=
          BitVec.eq_of_toNat_eq (hn.trans (by rw [h]; rfl))
        rw [decide_eq_true h, decide_eq_true heq]
      · have hne : env.regs .X14 + BitVec.ofNat 64 2 ≠ BitVec.ofNat 64 64 := fun e ↦ by
          rw [e] at hn
          change 64 = 2 * (i + 1) at hn
          omega
        rw [decide_eq_false h, decide_eq_false hne]
    have hb' := branch_at hp
    by_cases h : i + 1 = 32
    · have hfall := hb'.2 (by rw [hb, decide_eq_true h]; rfl)
      simpa only [Nat.add_assoc, hnext, ite_eq_left h] using hfall
    · exact (hb'.1 (by rw [hb, decide_eq_false h]; rfl)).trans (by rw [ite_eq_right h]; exact hl)

private theorem bits_loop {d : List Directive} {j next : Nat} {l : Label}
    (placed : d.IsInfixAt Host.prog (k + j)) (he : exec d bitsS = some (bitEnd, .cond bitCond l))
    (hnext : j + d.length = next) (hl : Labels.label l = Host.addrOf (k + j))
    {m : MachineData} {wb : BitVec 64} {ws : Array EW} (hsize : 64 ≤ ws.size)
    (nw : NoWrap wb (24 * ws.size)) (hw : EWsAt m.dmem wb ws.toList) (rc : UInt64)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + next) →
      st'.data.dmem = m.dmem → st'.data.regs.SP = m.regs.SP →
      Bus.KeepRegs preserved m st'.data →
      BitAcc st'.data (laneSum ws rc 0 32) (laneSum ws rc 1 32) →
      Eventually (step1 Host.exe) R st') :
    ∀ n i (st : MachineState), n + i = 32 → i < 32 → st.pc = Host.addrOf (k + j) →
      st.data.dmem = m.dmem → st.data.regs.SP = m.regs.SP → Bus.KeepRegs preserved m st.data →
      BitHead st.data (wb + BitVec.ofNat 64 (48 * i)) rc i →
      BitAcc st.data (laneSum ws rc 0 i) (laneSum ws rc 1 i) →
      Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i st hn hi; omega
  | succ n ih =>
    intro i st hn hi hp hd hsp hk hh ha
    have allMapped : Mapped st.data.dmem wb (24 * ws.size) := by
      rw [hd]
      simpa only [Mapped, NativeRustcVm.Mapped, NativeRustcVm.length_ewsBytes, Array.length_toList] using hw.mapped
    have hwf : (Env.ofMachine st.data [(wb + BitVec.ofNat 64 (48 * i), 48)]).WF :=
      Env.wf_of ⟨⟨NativeRustcVm.Mapped.sub allMapped (by omega), NativeRustcVm.NoWrap.sub nw (by omega)⟩,
        trivial⟩ (List.pairwise_singleton _ _)
    have at' : EWsAt st.data.dmem wb ws.toList := hd.symm ▸ hw
    have at0 : EWAt st.data.dmem (wb + BitVec.ofNat 64 (48 * i)) (ws.getD (2 * i) 0) := by
      rw [show 48 * i = 24 * (2 * i) by omega]
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
        List.getElem?_eq_getElem (by rw [Array.length_toList]; omega), Option.getD_some]
      exact at'.getElem (by rw [Array.length_toList]; omega)
    have at1 : EWAt st.data.dmem (wb + BitVec.ofNat 64 (48 * i) + 24) (ws.getD (2 * i + 1) 0) := by
      rw [show (24 : BitVec 64) = BitVec.ofNat 64 24 from rfl, NativeRustcVm.addr_add_add,
        show 48 * i + 24 = 24 * (2 * i + 1) by omega]
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
        List.getElem?_eq_getElem (by rw [Array.length_toList]; omega), Option.getD_some]
      exact at'.getElem (by rw [Array.length_toList]; omega)
    refine bits_step placed he hnext hl hp hwf hi hh at0 at1 ha fun st' hd' hsp' hh' ha' hk' hp' ↦ ?_
    have acc : BitAcc st'.data (laneSum ws rc 0 (i + 1)) (laneSum ws rc 1 (i + 1)) := by
      simpa only [laneSum, xs_succ, bitSel, Nat.add_zero] using ha'
    by_cases h : i + 1 = 32
    · rw [h] at acc
      exact cont st' (by simpa only [ite_eq_left h] using hp') (hd'.trans hd) (hsp'.trans hsp)
        (hk.trans hk') acc
    · refine ih (i + 1) st' (by omega) (by omega) (by simpa only [ite_eq_right h] using hp')
        (hd'.trans hd) (hsp'.trans hsp) (hk.trans hk') ?_ acc
      rwa [show 48 * (i + 1) = 48 * i + 48 by omega, ← NativeRustcVm.addr_add_add]

omit [Host] in
private theorem Body.of_read {m m' : MachineData} (hb : Body m0 m)
    (hd : m'.dmem = m.dmem) (hsp : m'.regs.SP = m.regs.SP) : Body m0 m' :=
  ⟨(congrArg UInt64.toBitVec hsp).trans hb.sp, (fun _ hr ↦ by cases hr),
    (fun p hp ↦ hd.symm ▸ hb.slots p hp), hd.symm ▸ hb.same, hd.symm ▸ hb.kept⟩

private theorem block_keep {m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    {o : Nat} {bs : List UInt8}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hwb : ∀ i < bs.length, findWrite 0 (o + i) S.mem = none)
    (hon : o + bs.length ≤ frameBytes) (hw : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  intro i hi
  rw [loc, NativeRustcVm.addr_add_add]
  have hr := hm.mem 0 (base m0 frameBytes) frameBytes rfl (o + i) (by omega)
  rw [memByte, hwb i hi] at hr
  rw [hr]
  simpa only [loc, Env.ofMachine, NativeRustcVm.addr_add_add] using hw i hi

private theorem call_keep (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o p n : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (hp : p + n ≤ frameBytes)
    (hm : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 p) n q))
    {bs : List UInt8} (ho : o + bs.length ≤ frameBytes)
    (ha : o + bs.length ≤ p ∨ p + n ≤ o) (hw : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs := by
  have he := local_same h hb hN ho hp ha (NativeRustcVm.SameOutside.mono hm (fun _ hw ↦
    hw.elim Or.inl (fun hw ↦ Or.inr (Or.inl hw))))
  intro i hi
  exact (he i hi).trans (hw i hi)

private theorem call_before (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o n : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (ho : o + n ≤ frameBytes)
    (hm : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q)) : BeforeLocal m0 m.dmem m'.dmem :=
  before_call h hb hN ho (NativeRustcVm.SameOutside.mono hm (fun _ hw ↦
    hw.elim Or.inl (fun hw ↦ Or.inr (Or.inl hw))))

private theorem wf_external (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    {b : BitVec 64} {n : Nat} (ho : Region.Ok m0.dmem ⟨b, n⟩)
    (ha : Apart b n (stackBelow m0 verifyLayerStack) verifyLayerStack) :
    (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)]).WF := by
  have hf := Bus.frame_mapped h.1 bounds_frame
  have map (b : BitVec 64) (n : Nat) (hm : NativeRustcVm.Mapped m0.dmem b n) : Mapped m.dmem b n :=
    fun i hi ↦ hb.kept _ (hm i hi)
  refine Env.wf_of ⟨⟨map _ _ hf.1, hf.2⟩, ⟨⟨map _ _ ho.1, ho.2⟩, trivial⟩⟩ ?_
  refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
  intro _ hm
  rcases List.mem_singleton.mp hm with rfl
  have hframe := (ctx h).apart_of_stack (o := 0) (k := frameBytes) (by omega) ha
  change Apart (base m0 frameBytes + BitVec.ofNat 64 0) frameBytes b n at hframe
  change Apart (base m0 frameBytes) frameBytes b n
  simpa only [NativeRustcVm.addr_add_zero] using hframe

private theorem external_keep (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : BeforeLocal m0 m0.dmem m.dmem)
    {b : BitVec 64} {n : Nat} (hn : NoWrap b n)
    (hs : Apart b n (stackBelow m0 verifyLayerStack) verifyLayerStack)
    (ht : Apart b n (tA m0) tstateBytes)
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ n)
    (hw : NativeRustcVm.BytesAt m0.dmem (off b o) bs) :
    NativeRustcVm.BytesAt m.dmem (off b o) bs := by
  refine hw.of_sameOutside hb fun i hi hz ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hz
  rcases hz with hz | hz
  · exact NativeRustcVm.Apart.not_inRange_add hs hn (Bus.stack_noWrap h.1) (by omega) hz
  · exact NativeRustcVm.Apart.not_inRange_add ht hn (pre_ts h).footprint.1.2 (by omega) hz

private theorem claim_not_ts (h : VerifyLayerPre a s c m0) : Apart (cA m0) claimBytes (tA m0) tstateBytes := by
  have hd := (pre_areas h).2.1
  rw [NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_cons_iff] at hd
  exact NativeRustcVm.Apart.symm (hd.2.1 ⟨cA m0, claimBytes⟩ (by simp))

private theorem claim_keep (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hb : BeforeLocal m0 m0.dmem m.dmem) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ claimBytes) (hw : NativeRustcVm.BytesAt m0.dmem (off (cA m0) o) bs) :
    NativeRustcVm.BytesAt m.dmem (off (cA m0) o) bs :=
  external_keep h hb (ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)).2
    (ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp)) (claim_not_ts h) ho hw

private theorem frame_align (h : VerifyLayerPre a s c m0) : (base m0 frameBytes).toNat % 16 = 0 := by
  have hs := h.1.1
  rw [base_toNat (bounds_frame.trans h.1.2.1)]
  have hf : frameBytes = 3904 := rfl
  omega

private theorem match_external {m : MachineData} {b : BitVec 64} {n : Nat} {w : Bool}
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {known : List (XReg × Sym)} {ls : List (Label × Nat)}
    {bounds : List (Sym × Nat)} {as' : List (Sym × Nat × Int)}
    (hr : ∀ r v, known.lookup r = some v →
      (m.regs.getXReg r).toBitVec = v.eval (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)]))
    (ht : w = true → b.toNat % 16 = 0)
    (hl : ∀ l r, ls.lookup l = some r →
      (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)]).base r = (Labels.label l).toBitVec)
    (hd : ∀ x t, (x,t) ∈ bounds →
      (x.eval (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)])).toNat < t)
    (ha : ∀ x r o, as'.lookup x = some (r, o) →
      x.eval (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)]) =
        (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)]).base r + BitVec.ofInt 64 o) :
    Match (Env.ofMachine m [(base m0 frameBytes, frameBytes), (b, n)])
      (init [(frameBytes, true), (n, w)] (.ptr 0 0) known ls bounds as') m := by
  refine match_init (fun _ _ ↦ rfl) hr ?_ rfl ?_ hl hd ha rfl
  · exact hb.sp.trans (NativeRustcVm.addr_add_zero _).symm
  · intro j sz a' hj
    rcases j with _ | _ | j
    · cases hj; exact ⟨_, rfl, fun _ ↦ frame_align h⟩
    · cases hj; exact ⟨_, rfl, ht⟩
    · simp at hj

omit [Host] in
private theorem word_load {m : MachineData} {rs : List (BitVec 64 × Nat)} {o : Nat} {w : UInt64}
    (hw : WordAt m.dmem (loc m0 o) w) :
    (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)).load 0 o 8 = w.toBitVec :=
  load_word hw

private theorem compare_limb {m : MachineData} {sz o p : Nat} {r : XReg}
    {u v w : UInt64} (h1 : WordAt m.dmem (loc m0 o) u)
    (h2 : WordAt m.dmem (off (cA m0) p) v) (hr : m.regs.getXReg r = w) :
    ((SBool.cmp .eq .W64 (.bin .eor .W64 (.load 0 o 8) (.reg r)) (.load 1 p 8)).not).eval
      (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, sz)]) =
      !decide (w ^^^ u = v) := by
  have hl := word_load (rs := [(cA m0, sz)]) h1
  have hl' : (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, sz)]).load 1 p 8 = v.toBitVec :=
    load_word h2
  have hw : (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, sz)]).regs r = w.toBitVec :=
    congrArg UInt64.toBitVec hr
  simp only [SBool.eval, Sym.eval, hl, hl', hw, eor64, eq64, ← UInt64.toBitVec_xor, UInt64.toBitVec_inj,
    UInt64.xor_comm u w]

private theorem AfterIota.of_read {p : Array EW} {s₁ : TState} {m m' : MachineData}
    (ha : AfterIota m0 a c p s₁ m) (hd : m'.dmem = m.dmem) (hsp : m'.regs.SP = m.regs.SP)
    (hk : Bus.KeepRegs [.X25, .X27, .X29] m m') : AfterIota m0 a c p s₁ m' :=
  ⟨ha.frame.of_read hd hsp, hd.symm ▸ ha.inputs, hd.symm ▸ ha.ts, hd.symm ▸ ha.product,
    (congrArg UInt64.toBitVec (hk .X25 (by simp))).trans ha.weights,
    (congrArg UInt64.toNat (hk .X27 (by simp))).trans ha.pointSize,
    (congrArg UInt64.toBitVec (hk .X29 (by simp))).trans ha.point, hd.symm ▸ ha.t,
    hd.symm ▸ ha.scratch, hd.symm ▸ ha.running, hd.symm ▸ ha.claim, hd.symm ▸ ha.muDest⟩

private theorem first_check (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    {p : Array EW} {s₁ : TState} (hread : (readScalars 47).run s = some (p,s₁))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b27Offset))
    (ha : AfterIota m0 a c p s₁ st.data)
    (hproj0 : st.data.regs.getXReg .X20 = (projectedOf c.mu p).c0)
    (hproj1 : st.data.regs.getXReg .X21 = (projectedOf c.mu p).c1)
    (hproj2 : st.data.regs.getXReg .X24 = (projectedOf c.mu p).c2)
    (hmul : EWAt st.data.dmem (loc m0 1744) (iotaOf m0.regs.X1.toNat m0.regs.X2.toNat c * sumE c.mu))
    (cont : ∀ st', st'.pc = Host.addrOf (k + b30Offset) → AfterIota m0 a c p s₁ st'.data →
      runL s c m0 = rest2 c p s₁ → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  let term := iotaOf m0.regs.X1.toNat m0.regs.X2.toNat c * sumE c.mu
  let x := projectedOf c.mu p + term
  have run : runL s c m0 = if x == c.value then rest2 c p s₁ else none := by
    show (verifyKeccakLayer m0.regs.X1.toNat m0.regs.X2.toNat c).run s = _
    rw [run_rest, show LeanVM.Protocol.Verifier.productBits = 47 by native_decide, hread]
    rfl
  have bad (hn : x ≠ c.value) : runL s c m0 = none := by rw [run]; simp [hn]
  have good (he : x = c.value) : runL s c m0 = rest2 c p s₁ := by rw [run, he]; simp
  have hC := ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hA := ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp)
  have hV : Region.Ok m0.dmem ⟨cA m0, 24⟩ :=
    ⟨fun i hi ↦ hC.1 i (by have : i < 24 := hi; show i < 1144; omega), by
      have hn : (cA m0).toNat + 1144 ≤ 2 ^ 64 := hC.2
      change (cA m0).toNat + 24 ≤ 2 ^ 64
      omega⟩
  have hVA : Apart (cA m0) 24 (stackBelow m0 verifyLayerStack) verifyLayerStack := by
    have h' : Apart (cA m0) 1144 (stackBelow m0 verifyLayerStack) verifyLayerStack := hA
    unfold Apart at h' ⊢
    omega
  have value {m : MachineData} (hb : BeforeLocal m0 m0.dmem m.dmem) : EWAt m.dmem (cA m0) c.value := by
    have hv : NativeRustcVm.BytesAt m0.dmem (off (cA m0) 0) (NativeRustcVm.ewBytes c.value) := by
      change NativeRustcVm.BytesAt m0.dmem (cA m0 + BitVec.ofNat 64 0) (NativeRustcVm.ewBytes c.value)
      rw [NativeRustcVm.addr_add_zero]
      exact (pre_claim h).1
    have hw := claim_keep h hb (o := 0) (by rw [NativeRustcVm.length_ewBytes]; native_decide) hv
    change NativeRustcVm.BytesAt m.dmem (cA m0 + BitVec.ofNat 64 0) (NativeRustcVm.ewBytes c.value) at hw
    rw [NativeRustcVm.addr_add_zero] at hw
    exact hw
  have match_value {m : MachineData} (hb : Body m0 m) (hx : (m.regs.getXReg .X10).toBitVec = cA m0) :
      Match (Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, 24)]) valueS m := by
    refine match_external h hb ?_ (fun h ↦ Bool.noConfusion h) (by simp) (by simp) (by simp)
    intro r v hr
    simp only [List.lookup_cons] at hr
    split at hr
    · rename_i hreg
      obtain rfl := XReg.eq_of_beq hreg
      cases hr
      change (m.regs.getXReg .X10).toBitVec = cA m0 + BitVec.ofNat 64 0
      simpa only [NativeRustcVm.addr_add_zero] using hx
    · cases hr
  have hmC : Match (Env.ofMachine st.data [(base m0 frameBytes, frameBytes), (cA m0, claimBytes)]) claimS st.data := by
    refine match_external h ha.frame (by simp) (fun h ↦ Bool.noConfusion h) (by simp) (by simp) ?_
    intro v r o he
    simp only [List.lookup_cons] at he
    split at he
    · rename_i hv
      have he' : v = .load 0 88 8 := beq_iff_eq.mp hv
      subst v
      cases he
      rw [Sym.eval, word_load ha.claim]
      change cA m0 = cA m0 + BitVec.ofNat 64 0
      exact (NativeRustcVm.addr_add_zero _).symm
    · cases he
  have hwC := wf_external h ha.frame hC hA
  refine exec_at (blk hp b27_in_code (by simp [b27])) e27 hwC hpc hmC fun st1 hm1 hc1 ↦ ?_
  have hd1 := hm1.dmem_eq hwC rfl
  have hsp1 : st1.data.regs.SP.toBitVec = base m0 frameBytes := by
    have hsp : st1.data.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 := hm1.sp
    simpa only [NativeRustcVm.addr_add_zero] using hsp
  have h1 := ha.of_read hd1 (UInt64.toBitVec_inj.mp (hsp1.trans ha.frame.sp.symm))
    (Bus.KeepRegs.of_block hm1 rfl)
  have hmW := NativeRustcVm.ewAt_iff.mp hmul
  have hv := NativeRustcVm.ewAt_iff.mp (value ha.inputs)
  have hv0 : WordAt st.data.dmem (off (cA m0) 0) c.value.c0 := by
    simpa only [NativeRustcVm.addr_add_zero] using hv.1
  have c0 := compare_limb (sz := claimBytes) hmW.1 hv0 hproj0
  have z0 := branch_at hc1
  by_cases he0 : x.c0 = c.value.c0
  · have pc1 := z0.2 (by rw [c0]; change (!decide (x.c0 = c.value.c0)) = false; simp [he0])
    have x10 : (st1.data.regs.getXReg .X10).toBitVec = cA m0 :=
      (hm1.regs .X10 (.load 0 88 8) rfl).trans (word_load ha.claim)
    have w1 := wf_external h h1.frame hV hVA
    refine exec_at (blk hp b28_in_code (by simp [b28])) e28 w1 (by simpa only [Nat.add_assoc, b27_next] using pc1)
      (match_value h1.frame x10) fun st2 hm2 hc2 ↦ ?_
    have hd2 := hm2.dmem_eq w1 rfl
    have hsp2 : st2.data.regs.SP.toBitVec = base m0 frameBytes := by
      have hsp : st2.data.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 := hm2.sp
      simpa only [NativeRustcVm.addr_add_zero] using hsp
    have h2 := h1.of_read hd2 (UInt64.toBitVec_inj.mp (hsp2.trans h1.frame.sp.symm))
      (Bus.KeepRegs.of_block hm2 rfl)
    have t1 : WordAt st1.data.dmem (loc m0 1752) term.c1 := by
      rw [hd1]
      show WordAt st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 (1744 + 8)) term.c1
      rw [← NativeRustcVm.addr_add_add]
      exact hmW.2.1
    have c1 := compare_limb (sz := 24) t1 (NativeRustcVm.ewAt_iff.mp (value h1.inputs)).2.1
      ((reg_of hm1 (r := .X21) (r' := .X21) rfl).trans hproj1)
    have z1 := branch_at hc2
    have rejoin {u : MachineState} (pc : u.pc = Labels.label label_37) (hb : Body m0 u.data)
        (hz : u.data.regs.X0 = 0) (hn : x ≠ c.value) : Eventually (step1 Host.exe) (Goal a s c m0) u := by
      refine exit hp h (pc.trans (hp.label label_37_at)) hb ?_ fun _ _ he ↦ by rw [bad hn] at he; cases he
      rw [bad hn]; exact hz
    by_cases he1 : x.c1 = c.value.c1
    · have pc2 := z1.2 (by rw [c1]; change (!decide (x.c1 = c.value.c1)) = false; simp [he1])
      have w2 := wf_external h h2.frame hV hVA
      have h10 : (st2.data.regs.getXReg .X10).toBitVec = cA m0 := by
        have hh : (st2.data.regs.getXReg .X10).toBitVec = cA m0 + BitVec.ofNat 64 0 :=
          hm2.regs .X10 (.ptr 1 0) rfl
        simpa only [NativeRustcVm.addr_add_zero] using hh
      refine exec_at (blk hp b29_in_code (by simp [b29])) e29 w2
        (by simpa only [Nat.add_assoc, b28_next] using pc2) (match_value h2.frame h10)
        fun st3 hm3 hc3 ↦ ?_
      have hd3 := hm3.dmem_eq w2 rfl
      have hsp3 : st3.data.regs.SP.toBitVec = base m0 frameBytes := by
        have hsp : st3.data.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 := hm3.sp
        simpa only [NativeRustcVm.addr_add_zero] using hsp
      have h3 := h2.of_read hd3 (UInt64.toBitVec_inj.mp (hsp3.trans h2.frame.sp.symm))
        (Bus.KeepRegs.of_block hm3 rfl)
      have t2 : WordAt st2.data.dmem (loc m0 1760) term.c2 := by
        rw [show st2.data.dmem = st.data.dmem from hd2.trans hd1]
        show WordAt st.data.dmem (base m0 frameBytes + BitVec.ofNat 64 (1744 + 16)) term.c2
        rw [← NativeRustcVm.addr_add_add]
        exact hmW.2.2
      have c2 := compare_limb (sz := 24) t2 (NativeRustcVm.ewAt_iff.mp (value h2.inputs)).2.2
        ((reg_of hm2 (r := .X24) (r' := .X24) rfl).trans ((reg_of hm1 (r := .X24) (r' := .X24) rfl).trans hproj2))
      have z2 := branch_at hc3
      by_cases he2 : x.c2 = c.value.c2
      · have pc3 := z2.2 (by rw [c2]; change (!decide (x.c2 = c.value.c2)) = false; simp [he2])
        exact cont st3 (by simpa only [Nat.add_assoc, b29_next] using pc3) h3
          (good (by
            cases hx : x
            cases hv : c.value
            rw [hx, hv] at he0 he1 he2
            exact EW.mk.injEq .. |>.mpr ⟨he0, he1, he2⟩))
      · exact rejoin (z2.1 (by rw [c2]; change (!decide (x.c2 = c.value.c2)) = true; simp [he2]))
          h3.frame ((reg_of hm3 (r := .X0) (r' := .X0) rfl).trans
            (UInt64.toBitVec_inj.mp (hm2.regs .X0 (.lit 0) rfl)))
          (fun e ↦ he2 (congrArg EW.c2 e))
    · exact rejoin (z1.1 (by rw [c1]; change (!decide (x.c1 = c.value.c1)) = true; simp [he1]))
        h2.frame (UInt64.toBitVec_inj.mp (hm2.regs .X0 (.lit 0) rfl)) (fun e ↦ he1 (congrArg EW.c1 e))
  · exact reject hp h ((z0.1 (by rw [c0]; change (!decide (x.c0 = c.value.c0)) = true; simp [he0])).trans
      (hp.label label_36_at)) h1.frame (bad (fun e ↦ he0 (congrArg EW.c0 e)))

private structure IotaLive (m0 : MachineData) (a : Region) (c : KeccakClaimW)
    (p : Array EW) (s₁ : TState) (m : MachineData) : Prop where
  after : AfterIota m0 a c p s₁ m
  proj0 : m.regs.getXReg .X20 = (projectedOf c.mu p).c0
  proj1 : m.regs.getXReg .X21 = (projectedOf c.mu p).c1
  proj2 : m.regs.getXReg .X24 = (projectedOf c.mu p).c2
  muSize : (m.regs.getXReg .X26).toNat = c.mu.size
  mu : WordAt m.dmem (loc m0 96) (UInt64.ofBitVec (off (cA m0) 32))

private theorem IotaLive.preserve {p : Array EW} {s₁ : TState} {m m' : MachineData}
    (hi : IotaLive m0 a c p s₁ m) (hp : p.size = 47) (hb : Body m0 m')
    (hinputs : BeforeLocal m0 m.dmem m'.dmem) (ht : TStateAt m'.dmem (tA m0) a s₁)
    (hg : Bus.KeepRegs [.X20, .X21, .X24, .X25, .X26, .X27, .X29] m m')
    (hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1232 →
      NativeRustcVm.BytesAt m.dmem (loc m0 o) bs → NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs) :
    IotaLive m0 a c p s₁ m' :=
  ⟨⟨hb, hi.after.inputs.trans hinputs, ht,
    hk (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hp]) hi.after.product,
    (congrArg UInt64.toBitVec (hg .X25 (by simp))).trans hi.after.weights,
    (congrArg UInt64.toNat (hg .X27 (by simp))).trans hi.after.pointSize,
    (congrArg UInt64.toBitVec (hg .X29 (by simp))).trans hi.after.point,
    hk (o := 56) (by simp [NativeRustcVm.length_wordBytes]) hi.after.t,
    hk (o := 72) (by simp [NativeRustcVm.length_wordBytes]) hi.after.scratch,
    hk (o := 80) (by simp [NativeRustcVm.length_wordBytes]) hi.after.running,
    hk (o := 88) (by simp [NativeRustcVm.length_wordBytes]) hi.after.claim,
    hk (o := 48) (by simp [NativeRustcVm.length_wordBytes]) hi.after.muDest⟩,
    (hg .X20 (by simp)).trans hi.proj0, (hg .X21 (by simp)).trans hi.proj1,
    (hg .X24 (by simp)).trans hi.proj2, (congrArg UInt64.toNat (hg .X26 (by simp))).trans hi.muSize,
    hk (o := 96) (by simp [NativeRustcVm.length_wordBytes]) hi.mu⟩

private theorem block_ts (h : VerifyLayerPre a s c m0) {m m' : MachineData} {S : SState}
    {rs : List (BitVec 64 × Nat)} {s₁ : TState}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes)
    (ht : TStateAt m.dmem (tA m0) a s₁) : TStateAt m'.dmem (tA m0) a s₁ := by
  exact ht.frame (hm.kept hwf) (fun _ hw' ↦ Bus.Gkr.frame_not_tstate (ctx h)
    (Bus.Written.inRange (r := 0) rfl (ctx h).noWrap_fr hw hw'))
    (hm.sameOutside hwf)

private theorem local_mul (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {o p q : Nat} (ho : o + 24 ≤ localBytes) (hp : p + 24 ≤ frameBytes) (hq : q + 24 ≤ frameBytes)
    {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    (h0 : st.data.regs.X0.toBitVec = loc m0 o)
    (h1 : st.data.regs.X1.toBitVec = loc m0 p) (h2 : st.data.regs.X2.toBitVec = loc m0 q)
    {x y : EW} (hx : EWAt st.data.dmem (loc m0 p) x) (hy : EWAt st.data.dmem (loc m0 q) y)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) (x * y) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨ InRange (loc m0 o) 24 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have cp := (ctx h).outOk (hb.at_ h) hN hp
  have cq := (ctx h).outOk (hb.at_ h) hN hq
  exact mul_call h hb hs ho hpc h0 (h1.symm ▸ hx) (h2.symm ▸ hy)
    (h1.symm ▸ cp.2.1) (h1.symm ▸ cp.2.2.2.2.1)
    (h2.symm ▸ cq.2.1) (h2.symm ▸ cq.2.2.2.2.1) cont

omit [Host] in
private theorem find_none_below {ws : List Write} {i lo : Nat} (hi : i < lo)
    (hw : ∀ w ∈ ws, w.r = 0 → lo ≤ w.off) : findWrite 0 i ws = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [findWrite_cons, ite_eq_right (by
      intro ⟨hr, hlo, _⟩
      have := hw w List.mem_cons_self hr
      omega)]
    exact ih fun w hm ↦ hw w (List.mem_cons_of_mem _ hm)

private theorem IotaLive.block {p : Array EW} {s₁ : TState} {m m' : MachineData} {S : SState}
    (h : VerifyLayerPre a s c m0) (hi : IotaLive m0 a c p s₁ m) (hp : p.size = 47)
    (hb : Body m0 m') (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes)
    (hl : ∀ w ∈ S.mem, w.r = 0 → 1232 ≤ w.off)
    (hg : Bus.KeepRegs [.X20, .X21, .X24, .X25, .X26, .X27, .X29] m m') :
    IotaLive m0 a c p s₁ m' := by
  have hwf := wf_fr h hi.after.frame
  refine hi.preserve hp hb (before_block h hm hwf hw) (block_ts h hm hwf hw hi.after.ts) hg ?_
  intro o bs hon hbs
  exact block_keep hm (fun i h ↦ find_none_below (by omega) hl) (by unfold frameBytes; omega) hbs

private theorem IotaLive.call {p : Array EW} {s₁ : TState} {m m' : MachineData}
    (h : VerifyLayerPre a s c m0) (hi : IotaLive m0 a c p s₁ m) (hp : p.size = 47) (hb : Body m0 m')
    {N o n : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (ho : o + n ≤ frameBytes) (hl : 1232 ≤ o)
    (hg : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r)
    (hk : Kept m.dmem m'.dmem)
    (hm : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q)) : IotaLive m0 a c p s₁ m' := by
  refine hi.preserve hp hb (call_before h hi.after.frame hN ho hm)
    (keep_ts_local h hi.after.frame hN ho hk hm hi.after.ts) (Bus.KeepRegs.of_call hg rfl) ?_
  intro o bs hon hbs
  exact call_keep h hi.after.frame hN ho hm (by unfold frameBytes; omega) (Or.inl (by omega)) hbs

private theorem IotaLive.read {p : Array EW} {s₁ : TState} {m m' : MachineData}
    (hi : IotaLive m0 a c p s₁ m) (hd : m'.dmem = m.dmem) (hsp : m'.regs.SP = m.regs.SP)
    (hg : Bus.KeepRegs [.X20, .X21, .X24, .X25, .X26, .X27, .X29] m m') :
    IotaLive m0 a c p s₁ m' :=
  ⟨hi.after.of_read hd hsp (fun r hr ↦ hg r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)),
    (hg .X20 (by simp)).trans hi.proj0, (hg .X21 (by simp)).trans hi.proj1,
    (hg .X24 (by simp)).trans hi.proj2, (congrArg UInt64.toNat (hg .X26 (by simp))).trans hi.muSize,
    hd.symm ▸ hi.mu⟩

private theorem write_word {m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    {o : Nat} {v : Sym}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (ho : o + 8 ≤ frameBytes) (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v,i)) :
    WordAt m'.dmem (loc m0 o) (UInt64.ofBitVec (v.eval (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)))) :=
  Sumcheck.Match.wordAt_write hm rfl ho hw

sym_block e26Fr := exec b26 frS

private theorem iota_finish (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hSum : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    {p : Array EW} {s₁ : TState} (hread : (readScalars 47).run s = some (p,s₁))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b25Offset))
    (hi : IotaLive m0 a c p s₁ st.data)
    {x y : EW} (hX : st.data.regs.getXReg .X22 = x.c0 ∧ st.data.regs.getXReg .X23 = x.c1 ∧
      st.data.regs.getXReg .X28 = x.c2) (hY : EWAt st.data.dmem (loc m0 2824) y)
    (hAdd : y + x = iotaOf m0.regs.X1.toNat m0.regs.X2.toNat c)
    (cont : ∀ st', st'.pc = Host.addrOf (k + b30Offset) → AfterIota m0 a c p s₁ st'.data →
      runL s c m0 = rest2 c p s₁ → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hsize := NativeRustcVm.Sumcheck.readScalars_size hread
  refine block h hi.after.frame (blk hp b25_in_code (by simp [b25])) e25 hpc rfl (by native_decide)
    fun st1 hb1 hm1 hc1 ↦ ?_
  have hi1 := hi.block h hsize hb1 hm1 (by native_decide) (by native_decide) (Bus.KeepRegs.of_block hm1 rfl)
  have hW := load_ew (env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) (r := 0) (o := 2824) hY
  have hI : EWAt st1.data.dmem (loc m0 1328) (y + x) := by
    rw [NativeRustcVm.ewAt_iff]
    have v0 := write_word hm1 (o := 1328) (by native_decide)
      (v := .bin .eor .W64 (.load 0 2824 8) (.reg .X22)) (by native_decide)
    have v1 := write_word hm1 (o := 1336) (by native_decide)
      (v := .bin .eor .W64 (.load 0 2832 8) (.reg .X23)) (by native_decide)
    have v2 := write_word hm1 (o := 1344) (by native_decide)
      (v := .bin .eor .W64 (.load 0 2840 8) (.reg .X28)) (by native_decide)
    change (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2824 8 = y.c0.toBitVec ∧
      (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2832 8 = y.c1.toBitVec ∧
      (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).load 0 2840 8 = y.c2.toBitVec at hW
    have rg (r : XReg) : (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]).regs r =
        (st.data.regs.getXReg r).toBitVec := rfl
    simp only [Sym.eval, hW.1, hW.2.1, hW.2.2, eor64, rg, hX.1, hX.2.1, hX.2.2,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at v0 v1 v2
    refine ⟨v0, ?_, ?_⟩
    · show WordAt st1.data.dmem (base m0 frameBytes + BitVec.ofNat 64 1328 + BitVec.ofNat 64 8) _
      rw [NativeRustcVm.addr_add_add]; exact v1
    · show WordAt st1.data.dmem (base m0 frameBytes + BitVec.ofNat 64 1328 + BitVec.ofNat 64 16) _
      rw [NativeRustcVm.addr_add_add]; exact v2
  have hMu := (pre_claim h).2.1
  have hMuSize : c.mu.size ≤ 16 := by
    simpa only [Array.length_toList, NativeRustcVm.KeccakGkr.muCap] using hMu.1
  have hM : EWsAt st1.data.dmem (off (cA m0) 32) c.mu.toList :=
    claim_keep h hi1.after.inputs (o := 32)
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; unfold claimBytes; omega)
      (by
        have bytes : NativeRustcVm.BytesAt m0.dmem
            ((cA m0 + BitVec.ofNat 64 24) + BitVec.ofNat 64 8) (c.mu.toList.flatMap NativeRustcVm.ewBytes) := hMu.2.2
        rw [NativeRustcVm.addr_add_add] at bytes
        exact bytes)
  have h1 : st1.data.regs.X1.toBitVec = off (cA m0) 32 :=
    (hm1.regs .X1 (.load 0 96 8) rfl).trans (word_load hi.mu)
  have hn : st1.data.regs.X2.toNat = c.mu.size :=
    (congrArg UInt64.toNat (reg_of hm1 (r := .X2) (r' := .X26) rfl)).trans hi.muSize
  have hs : SliceOk st1.data st1.data.regs.X1 st1.data.regs.X2 sumEStack := by
    unfold SliceOk
    rw [h1, hn]
    have hC := ws_ok h (w := ⟨cA m0, claimBytes⟩) (by simp)
    have hA := ws_stack h (w := ⟨cA m0, claimBytes⟩) (by simp)
    have hN : frameBytes + sumEStack ≤ verifyLayerStack := by native_decide
    have hn' : 32 + 24 * c.mu.size ≤ claimBytes := by unfold claimBytes; omega
    have hn := NativeRustcVm.NoWrap.sub hC.2 hn'
    have ha := (ctx h).apart (hb1.at_ h) hN hA
    refine ⟨⟨?_, hn⟩, ?_⟩
    · simpa only [Mapped, NativeRustcVm.Mapped, NativeRustcVm.length_ewsBytes, Array.length_toList] using hM.mapped
    · have hC' : (cA m0).toNat + claimBytes ≤ 2 ^ 64 := hC.2
      unfold OffStack Apart at *
      rw [show (off (cA m0) 32).toNat = (cA m0).toNat + 32 from NativeRustcVm.toNat_add_ofNat (by unfold claimBytes at *; omega)]
      change (cA m0).toNat + claimBytes ≤ (stackBelow st1.data sumEStack).toNat ∨
        (stackBelow st1.data sumEStack).toNat + sumEStack ≤ (cA m0).toNat at ha
      omega
  have hcall : st1.pc = Labels.label NativeRustcVmArm.Vm.SumE.entryLabel ∧
      retOf st1.data = Host.addrOf (k + b26Offset) := by simpa only [PcOk, Nat.add_assoc, b25_next] using hc1
  refine sum_call h hb1 hSum (o := 2824) (by native_decide) hcall (hm1.regs .X0 (.ptr 0 2824) rfl)
    hn hMuSize (h1.symm ▸ hM) hs fun m2 hb2 hsum hg2 hk2 hm2 ↦ ?_
  have hi2 := hi1.call h hsize hb2 (by native_decide) (by native_decide) (by native_decide) hg2 hk2 hm2
  have hI2 : EWAt m2.dmem (loc m0 1328) (y + x) := call_keep h hb1 (by native_decide) (by native_decide)
    hm2 (by rw [NativeRustcVm.length_ewBytes]; native_decide)
    (.inl (by rw [NativeRustcVm.length_ewBytes]; native_decide)) hI
  refine block h hb2 (blk hp b26_in_code (by simp [b26])) e26Fr rfl rfl (by native_decide)
    fun st3 hb3 hm3 hc3 ↦ ?_
  have hd3 := hm3.dmem_eq (wf_fr h hb2) rfl
  change st3.data.dmem = m2.dmem at hd3
  have hi3 := hi2.read hd3 (UInt64.toBitVec_inj.mp (by
    have hsp : st3.data.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 := hm3.sp
    rw [NativeRustcVm.addr_add_zero] at hsp; exact hsp.trans hb2.sp.symm))
    (Bus.KeepRegs.of_block hm3 rfl)
  have hc : st3.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st3.data = Host.addrOf (k + b27Offset) :=
    by simpa only [PcOk, Nat.add_assoc, b26_next] using hc3
  refine local_mul h hb3 hMul (o := 1744) (p := 1328) (q := 2824) (by native_decide) (by native_decide) (by native_decide)
    hc (hm3.regs .X0 (.ptr 0 1744) rfl) (hm3.regs .X1 (.ptr 0 1328) rfl) (hm3.regs .X2 (.ptr 0 2824) rfl)
    (hd3.symm ▸ hI2) (hd3.symm ▸ hsum) fun m4 hb4 hv hg4 hk4 hm4 ↦ ?_
  have hi4 := hi3.call h hsize hb4 (by native_decide) (by native_decide) (by native_decide) hg4 hk4 hm4
  rw [hAdd] at hv
  exact first_check hp h hread rfl hi4.after hi4.proj0 hi4.proj1 hi4.proj2 hv cont

private theorem block_sp {m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    (hb : Body m0 m)
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hsp : S.sp = .ptr 0 0) : m'.regs.SP = m.regs.SP := by
  have hr := hm.sp
  rw [hsp] at hr
  change m'.regs.SP.toBitVec = base m0 frameBytes + BitVec.ofNat 64 0 at hr
  rw [NativeRustcVm.addr_add_zero] at hr
  exact UInt64.toBitVec_inj.mp (hr.trans hb.sp.symm)

private theorem Body.block_ext (h : VerifyLayerPre a s c m0) {m m' : MachineData} {S : SState}
    {rs : List (BitVec 64 × Nat)} (hb : Body m0 m)
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)).WF) (hsp : S.sp = .ptr 0 0)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes)
    (hslots : ∀ o ∈ slots, ∀ i < 8, findWrite 0 (o.1 + i) S.mem = none) :
    Body m0 m' := by
  refine ⟨(congrArg UInt64.toBitVec (block_sp hb hm hsp)).trans hb.sp, (fun _ hr ↦ by cases hr),
    (fun p hp ↦ block_keep hm (by simpa only [NativeRustcVm.length_wordBytes] using hslots p hp)
      (by rw [NativeRustcVm.length_wordBytes]; exact slots_hi p hp) (hb.slots p hp)), ?_, ?_⟩
  · have hs := before_block h hm hwf hw
    exact fun q hn ↦ (hs _ (fun hq ↦ hn (hq.elim Or.inl (fun hq ↦ Or.inr (Or.inl hq))))).trans (hb.same q hn)
  · exact fun q hq ↦ hm.kept hwf q (hb.kept q hq)

private theorem weights_of_live (h : VerifyLayerPre a s c m0) {m : MachineData}
    (hi : BeforeLocal m0 m0.dmem m.dmem) :
    64 ≤ c.weights.size ∧ NoWrap (layerInputWeights m0) (24 * c.weights.size) ∧
      EWsAt m.dmem (layerInputWeights m0) c.weights.toList := by
  have hw := pre_weights h
  have hsize : c.weights.size = 1600 := hw.1
  have hC := ws_ok h (w := ⟨sA m0, NativeRustcVm.KeccakGkr.scratchBytes⟩) (by simp)
  have hA := ws_stack h (w := ⟨sA m0, NativeRustcVm.KeccakGkr.scratchBytes⟩) (by simp)
  have ht : Apart (sA m0) NativeRustcVm.KeccakGkr.scratchBytes (tA m0) tstateBytes := by
    have hd := (pre_areas h).2.1
    rw [NativeRustcVm.disjoint_cons_iff, NativeRustcVm.disjoint_cons_iff] at hd
    exact NativeRustcVm.Apart.symm (hd.2.1 ⟨sA m0, NativeRustcVm.KeccakGkr.scratchBytes⟩ (by simp))
  let o := if m0.regs.X2.toNat = 0 then 0 else weightsOff
  have hAddr : layerInputWeights m0 = off (sA m0) o := by
    unfold layerInputWeights o
    split
    · exact (NativeRustcVm.addr_add_zero _).symm
    · rfl
  have hbound : o + 24 * c.weights.size ≤ NativeRustcVm.KeccakGkr.scratchBytes := by
    rw [hsize]; unfold o; split <;> native_decide
  have hw' : EWsAt m0.dmem (off (sA m0) o) c.weights.toList := hAddr ▸ hw.2
  rw [hAddr]
  exact ⟨by omega, NativeRustcVm.NoWrap.sub hC.2 hbound,
    external_keep h hi hC.2 hA ht
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; exact hbound) hw'⟩

private def rcIndex (n : Nat) (x : Sym) : Sym := .bin .sub .W64 (.lit n) x

omit [Host] in
private theorem rc_index [Labels] {env : Env} {x : Sym} {n i : Nat}
    (hx : (x.eval env).toNat = i) (hi : i ≤ n) (hn : n < 2 ^ 64) :
    ((rcIndex n x).eval env).toNat = n - i := by
  have hN : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  simp only [rcIndex, Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [NativeRustcArm.Sym.toNat_sub_of_le _ _ (by rw [hN,hx]; exact hi), hN, hx]

private theorem rc_word (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    {i : Nat} (hi : i < 24) : WordAt m.dmem (off rcAddr (8 * i)) (keccakRCW.getD i 0) := by
  have hrc := (ctx h).rcAt (Nc := 0) (hb.at_ h) (by native_decide)
  have hi' : i < LeanVM.Parameters.keccakRC.length := by
    have hl : LeanVM.Parameters.keccakRC.length = 24 := by native_decide
    rwa [hl]
  have hw := hrc.1.getElem hi'
  have he : keccakRCW.getD i 0 = LeanVM.Parameters.keccakRC[i] := by
    simp [keccakRCW, Array.getD_eq_getD_getElem?, hi']
  rw [he]; exact hw

private theorem rc_load (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    {x : Sym} {i : Nat} (hi : i < 24)
    (hx : (x.eval (Env.ofMachine m [(base m0 frameBytes, frameBytes), (rcAddr, 192)])).toNat = i) :
    ((Sym.loadx 1 0 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 x) 8).eval
      (Env.ofMachine m [(base m0 frameBytes, frameBytes), (rcAddr, 192)])) = (keccakRCW.getD i 0).toBitVec := by
  simp only [Sym.eval, Nat.zero_add]
  have hs := NativeRustcVmArm.Transcript.memExtend3_toNat
    (x.eval (Env.ofMachine m [(base m0 frameBytes, frameBytes), (rcAddr, 192)]))
  change (UnOp.apply (.memExtend ⟨.UXTX, .E3⟩) .W64 _).toNat = _ at hs
  rw [hs, hx, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  exact load_word (rc_word h hb hi)

private theorem mask_product (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {p : Array EW} {s₁ : TState} (hp : p.size = 47)
    {d : List Directive} {j next o : Nat} {S : SState}
    (placed : d.IsInfixAt Host.prog (k + j))
    (he : exec d frS = some (S, .call NativeRustcVmArm.Vm.EWMul.entryLabel))
    (hn : j + d.length = next) (hsp : S.sp = .ptr 0 0)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ localBytes)
    (hlo : ∀ w ∈ S.mem, w.r = 0 → 1744 ≤ w.off)
    (hkeep : [XReg.X20, .X21, .X24, .X25, .X26, .X27, .X29].all
      (fun r ↦ S.reg r == some (.reg r)) = true)
    (hg : [XReg.X19, .X22, .X23, .X28].all (fun r ↦ S.reg r == some (.reg r)) = true)
    (ho : o + 24 ≤ 1280)
    (hx0 : S.reg .X0 = some (.ptr 0 2824))
    (hx1 : S.reg .X1 = some (.ptr 0 (Int.ofNat o)))
    (hx2 : S.reg .X2 = some (.ptr 0 1744))
    (hw0 : ∀ i < 8, findWrite 0 (1744 + i) S.mem = some (.bin .eor .W64 (.reg .X9) (.reg .X8), i))
    (hw1 : ∀ i < 8, findWrite 0 (1752 + i) S.mem = some (.bin .eor .W64 (.reg .X12) (.reg .X10), i))
    (hw2 : ∀ i < 8, findWrite 0 (1760 + i) S.mem = some (.bin .eor .W64 (.reg .X13) (.reg .X11), i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j))
    (hi : IotaLive m0 a c p s₁ st.data)
    {x : EW} (hX : EWAt st.data.dmem (loc m0 o) x) {rc : UInt64}
    (hAcc : BitAcc st.data (laneSum c.weights rc 0 32) (laneSum c.weights rc 1 32))
    {R : MachineState → Prop}
    (cont : ∀ m', IotaLive m0 a c p s₁ m' → EWAt m'.dmem (loc m0 2824) (x * bitsOf c.weights rc) →
      Bus.KeepRegs [.X19, .X22, .X23, .X28] st.data m' →
      (∀ {p : Nat} {bs : List UInt8}, p + bs.length ≤ 1280 →
        NativeRustcVm.BytesAt st.data.dmem (loc m0 p) bs → NativeRustcVm.BytesAt m'.dmem (loc m0 p) bs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + next)⟩) :
    Eventually (step1 Host.exe) R st := by
  have ho' : o + 24 ≤ frameBytes := by unfold frameBytes; omega
  refine block h hi.after.frame placed he hpc (hsp.trans rfl) hw fun st1 hb1 hm1 hc1 ↦ ?_
  have hi1 := hi.block h hp hb1 hm1 (fun w hw' ↦
    ⟨(hw w hw').1, (hw w hw').2.trans (by native_decide)⟩) (fun w hmem hr ↦ (hlo w hmem hr).trans' (by native_decide))
    (Bus.KeepRegs.of_block hm1 hkeep)
  have hL : EWAt st1.data.dmem (loc m0 1744) (bitsOf c.weights rc) := by
    rw [bits_eq, show 64 = 2 * 32 by native_decide, bits_pair_sum, ew_add_comm', NativeRustcVm.ewAt_iff]
    have v0 := write_word hm1 (o := 1744) (by native_decide) hw0
    have v1 := write_word hm1 (o := 1752) (by native_decide) hw1
    have v2 := write_word hm1 (o := 1760) (by native_decide) hw2
    simp only [Sym.eval, Env.ofMachine, eor64, hAcc.even0, hAcc.even1, hAcc.even2,
      hAcc.odd0, hAcc.odd1, hAcc.odd2, ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at v0 v1 v2
    refine ⟨v0, ?_, ?_⟩
    · show WordAt st1.data.dmem (base m0 frameBytes + BitVec.ofNat 64 1744 + BitVec.ofNat 64 8) _
      rw [NativeRustcVm.addr_add_add]; exact v1
    · show WordAt st1.data.dmem (base m0 frameBytes + BitVec.ofNat 64 1744 + BitVec.ofNat 64 16) _
      rw [NativeRustcVm.addr_add_add]; exact v2
  have keep1 {p : Nat} {bs : List UInt8} (hn : p + bs.length ≤ 1280)
      (hb : NativeRustcVm.BytesAt st.data.dmem (loc m0 p) bs) :
      NativeRustcVm.BytesAt st1.data.dmem (loc m0 p) bs :=
    block_keep hm1 (fun i hi ↦ find_none_below (by omega) hlo) (by unfold frameBytes; omega) hb
  have hX1 : EWAt st1.data.dmem (loc m0 o) x :=
    keep1 (by rw [NativeRustcVm.length_ewBytes]; exact ho) hX
  have hc : st1.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
      retOf st1.data = Host.addrOf (k + next) := by simpa only [PcOk, Nat.add_assoc, hn] using hc1
  have h1 : st1.data.regs.X1.toBitVec = loc m0 o := by
    have h := hm1.regs .X1 (.ptr 0 (Int.ofNat o)) hx1
    change st1.data.regs.X1.toBitVec = base m0 frameBytes + BitVec.ofInt 64 (Int.ofNat o) at h
    have hc : BitVec.ofInt 64 (Int.ofNat o) = BitVec.ofNat 64 o := BitVec.ofInt_natCast 64 o
    rw [hc] at h
    exact h
  refine local_mul h hb1 hMul (o := 2824) (p := o) (q := 1744) (by native_decide) ho' (by native_decide) hc
    (hm1.regs .X0 (.ptr 0 2824) hx0) h1 (hm1.regs .X2 (.ptr 0 1744) hx2) hX1 hL
    fun m2 hb2 hV hg2 hk2 hm2 ↦ ?_
  exact cont m2 (hi1.call h hp hb2 (by native_decide) (by native_decide) (by native_decide) hg2 hk2 hm2) hV
    ((Bus.KeepRegs.of_block hm1 hg).trans (Bus.KeepRegs.of_call hg2 rfl))
    (fun hs hb ↦ call_keep h hb1 (by native_decide) (by native_decide) hm2 (by unfold frameBytes; omega)
      (.inl (by omega)) (keep1 hs hb))

private theorem bits_zero {m m' : MachineData} {S : SState} {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m rs) S m')
    (h8 : S.reg .X8 = some (.lit 0)) (h9 : S.reg .X9 = some (.lit 0))
    (h10 : S.reg .X10 = some (.lit 0)) (h11 : S.reg .X11 = some (.lit 0))
    (h12 : S.reg .X12 = some (.lit 0)) (h13 : S.reg .X13 = some (.lit 0))
    {ws : Array EW} {rc : UInt64} : BitAcc m' (laneSum ws rc 0 0) (laneSum ws rc 1 0) :=
  ⟨UInt64.toBitVec_inj.mp (reg_lit hm h8), UInt64.toBitVec_inj.mp (reg_lit hm h10),
    UInt64.toBitVec_inj.mp (reg_lit hm h11), UInt64.toBitVec_inj.mp (reg_lit hm h9),
    UInt64.toBitVec_inj.mp (reg_lit hm h12), UInt64.toBitVec_inj.mp (reg_lit hm h13)⟩

private def segs (m0 : MachineData) (c : KeccakClaimW) : Array EW :=
  eqKernel (c.point.extract (m0.regs.X1.toNat - 4) c.point.size)

private def term0 (m0 : MachineData) (c : KeccakClaimW) : EW :=
  (segs m0 c).getD 0 0 * bitsOf c.weights (keccakRCW.getD (11 - m0.regs.X2.toNat) 0)

omit [Host] in
private theorem live_preserved {r : XReg}
    (h : r ∈ ([.X20, .X21, .X24, .X25, .X26, .X27, .X29] : List XReg)) :
    r ∈ preserved := by
  simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

private theorem iota_rc2 (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hSum : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    {p : Array EW} {s₁ : TState} (hread : (readScalars 47).run s = some (p,s₁))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b22Offset))
    (hi : IotaLive m0 a c p s₁ st.data)
    (h19 : (st.data.regs.getXReg .X19).toBitVec = rcAddr)
    (h22 : st.data.regs.getXReg .X22 = m0.regs.X2)
    (hterm0 : EWAt st.data.dmem (loc m0 2824) (term0 m0 c))
    (hseg : EWAt st.data.dmem (loc m0 1256) ((segs m0 c).getD 1 0))
    (cont : ∀ st', st'.pc = Host.addrOf (k + b30Offset) → AfterIota m0 a c p s₁ st'.data →
      runL s c m0 = rest2 c p s₁ → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hs := pre_step h
  have hsize := NativeRustcVm.Sumcheck.readScalars_size hread
  let env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes), (rcAddr, 192)]
  let idx := rcIndex 23 (.reg .X22)
  let rc := keccakRCW.getD (23 - m0.regs.X2.toNat) 0
  have he : (idx.eval env).toNat = 23 - m0.regs.X2.toNat :=
    rc_index (x := .reg .X22) (n := 23) (by change (st.data.regs.getXReg .X22).toNat = _; rw [h22])
      (by omega) (by native_decide)
  have hmatch : Match env rc2S st.data := by
    refine match_external h hi.after.frame ?_ (fun h ↦ Bool.noConfusion h) (by simp) ?_ (by simp)
    · intro r v hr
      simp only [List.lookup_cons] at hr
      split at hr
      · rename_i hreg
        obtain rfl := XReg.eq_of_beq hreg
        cases hr
        change (st.data.regs.getXReg .X19).toBitVec = rcAddr + BitVec.ofNat 64 0
        simpa only [NativeRustcVm.addr_add_zero] using h19
      · cases hr
    · intro x n hh
      have hh' : x = idx ∧ n = 24 := by simpa [idx, rcIndex] using hh
      obtain ⟨rfl,rfl⟩ := hh'
      rw [he]; omega
  have hwf : env.WF := wf_external h hi.after.frame (ro_ok h (r := rcRegion) (by simp))
    (ro_stack h (r := rcRegion) (by simp))
  refine exec_at (blk hp b22_in_code (by simp [b22])) e22 hwf hpc hmatch fun st1 hm1 hc1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf rfl
  have hi1 := hi.read hd1 (block_sp hi.after.frame hm1 rfl) (Bus.KeepRegs.of_block hm1 rfl)
  have h15 : st1.data.regs.getXReg .X15 = rc := UInt64.toBitVec_inj.mp
    ((hm1.regs .X15 (Sym.loadx 1 0 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 idx) 8) rfl).trans
      (rc_load h hi.after.frame (by omega) he))
  have hrw : env.regs .X25 = layerInputWeights m0 := hi.after.weights
  have h16 : (st1.data.regs.getXReg .X16).toBitVec = off (layerInputWeights m0) 24 := by
    have he := hm1.regs .X16 (.bin .add .W64 (.reg .X25) (.lit 24)) rfl
    simp only [Sym.eval, hrw, BinOp.apply, Sym.low_W64, Sym.ext_W64] at he
    exact he
  have hhead : BitHead st1.data (off (layerInputWeights m0) 0) rc 0 := by
    rw [show off (layerInputWeights m0) 0 = layerInputWeights m0 from NativeRustcVm.addr_add_zero _]
    exact ⟨h16, congrArg BitVec.toNat (reg_lit hm1 (r := .X14) rfl), h15,
      UInt64.toBitVec_inj.mp (reg_lit hm1 (r := .X17) rfl), UInt64.toBitVec_inj.mp (reg_lit hm1 (r := .X18) rfl)⟩
  have hterm : st1.data.regs.getXReg .X22 = (term0 m0 c).c0 ∧
      st1.data.regs.getXReg .X23 = (term0 m0 c).c1 ∧ st1.data.regs.getXReg .X28 = (term0 m0 c).c2 := by
    have hl := load_ew (env := env) (r := 0) (o := 2824) hterm0
    exact ⟨UInt64.toBitVec_inj.mp ((hm1.regs .X22 (.load 0 2824 8) rfl).trans hl.1),
      UInt64.toBitVec_inj.mp ((hm1.regs .X23 (.load 0 2832 8) rfl).trans hl.2.1),
      UInt64.toBitVec_inj.mp ((hm1.regs .X28 (.load 0 2840 8) rfl).trans hl.2.2)⟩
  obtain ⟨hn, hw, hws⟩ := weights_of_live h hi1.after.inputs
  have ht : st1.pc = Host.addrOf (k + b23Offset) := by simpa only [PcOk, Nat.add_assoc, b22_next] using hc1
  refine bits_loop (j := b23Offset) (next := b24Offset) (blk hp b23_in_code (by simp [b23])) e23
    b23_next (hp.label label_16_at) hn hw hws rc (m := st1.data) ?_
    32 0 st1 rfl (by native_decide) ht rfl rfl (fun _ _ ↦ rfl) hhead
    (bits_zero hm1 rfl rfl rfl rfl rfl rfl)
  intro st2 hp2 hd2 hsp2 hg2 ha2
  have hi2 := hi1.read hd2 hsp2 (fun r hr ↦ hg2 r (live_preserved hr))
  have hseg2 : EWAt st2.data.dmem (loc m0 1256) ((segs m0 c).getD 1 0) :=
    (hd2.trans hd1).symm ▸ hseg
  refine mask_product (k := k) h hMul hsize (o := 1256) (next := b25Offset)
    (blk hp b24_in_code (by simp [b24])) e24 b24_next rfl (by native_decide) (by native_decide) rfl rfl (by native_decide)
    rfl rfl rfl (by native_decide) (by native_decide) (by native_decide) hp2 hi2 hseg2 ha2 ?_
  intro m3 hi3 hterm1 hg3 _
  have hregs : m3.regs.getXReg .X22 = (term0 m0 c).c0 ∧
      m3.regs.getXReg .X23 = (term0 m0 c).c1 ∧ m3.regs.getXReg .X28 = (term0 m0 c).c2 :=
    ⟨(hg3 .X22 (by simp)).trans ((hg2 .X22 (by simp [preserved])).trans hterm.1),
      (hg3 .X23 (by simp)).trans ((hg2 .X23 (by simp [preserved])).trans hterm.2.1),
      (hg3 .X28 (by simp)).trans ((hg2 .X28 (by simp [preserved])).trans hterm.2.2)⟩
  refine iota_finish hp h hMul hSum hread rfl hi3 hregs hterm1 ?_ cont
  rw [ew_add_comm', iota_eq]
  rfl

private theorem iota_rc1 (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hMul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hSum : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    {p : Array EW} {s₁ : TState} (hread : (readScalars 47).run s = some (p,s₁))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b19Offset))
    (hi : AtIota m0 a c p s₁ st.data)
    (h27 : (st.data.regs.getXReg .X27).toNat = c.point.size)
    (h29 : (st.data.regs.getXReg .X29).toBitVec = off (cA m0) 424)
    (hseg0 : EWAt st.data.dmem (loc m0 1232) ((segs m0 c).getD 0 0))
    (hseg1 : EWAt st.data.dmem (loc m0 1256) ((segs m0 c).getD 1 0))
    (cont : ∀ st', st'.pc = Host.addrOf (k + b30Offset) → AfterIota m0 a c p s₁ st'.data →
      runL s c m0 = rest2 c p s₁ → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st := by
  have hs := pre_step h
  have hsize := NativeRustcVm.Sumcheck.readScalars_size hread
  let env := Env.ofMachine st.data [(base m0 frameBytes, frameBytes), (rcAddr, 192)]
  let idx := rcIndex 11 (.load 0 64 8)
  let rc := keccakRCW.getD (11 - m0.regs.X2.toNat) 0
  have hstep : env.load 0 64 8 = m0.regs.X2.toBitVec := word_load hi.step
  have hscratch : env.load 0 72 8 = m0.regs.X4.toBitVec := word_load hi.scratch
  have he : (idx.eval env).toNat = 11 - m0.regs.X2.toNat :=
    rc_index (x := .load 0 64 8) (n := 11)
      (by rw [Sym.eval, hstep]; rfl) (by omega) (by native_decide)
  have hmatch : Match env rc1S st.data := by
    refine match_external h hi.frame (by simp) (fun h ↦ Bool.noConfusion h) ?_ ?_ (by simp)
    · intro l r hl
      simp only [List.lookup_cons] at hl
      split at hl
      · rename_i hreg
        have he' : l = rcL := beq_iff_eq.mp hreg
        subst l
        cases hl
        rfl
      · cases hl
    · intro x n hh
      have hh' : x = idx ∧ n = 12 := by simpa [idx, rcIndex] using hh
      obtain ⟨rfl,rfl⟩ := hh'
      rw [he]; omega
  have hwf : env.WF := wf_external h hi.frame (ro_ok h (r := rcRegion) (by simp))
    (ro_stack h (r := rcRegion) (by simp))
  refine exec_at (blk hp b19_in_code (by simp [b19])) e19 hwf hpc hmatch fun st1 hm1 hc1 ↦ ?_
  have hb1 := hi.frame.block_ext h hm1 hwf rfl (by native_decide) (by native_decide)
  have ht1 := block_ts h hm1 hwf (by native_decide) hi.ts
  have hin := hi.inputs.trans (before_block h hm1 hwf (by native_decide))
  let running : Sym := .bin .add .W64 (.load 0 72 8) (.lit 38400)
  let isFirst : SBool := .cmp .eq .W64 (.load 0 64 8) (.lit 0)
  have hrunning : running.eval env = off (sA m0) weightsOff := by
    simp only [running, Sym.eval, hscratch, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    rfl
  have hfirst : isFirst.eval env = decide (m0.regs.X2.toNat = 0) := by
    simp only [isFirst, SBool.eval, Sym.eval, hstep, eq64]
    by_cases hz : m0.regs.X2.toNat = 0
    · have hEq : m0.regs.X2.toBitVec = BitVec.ofNat 64 0 := BitVec.eq_of_toNat_eq hz
      rw [decide_eq_true hz, decide_eq_true hEq]
    · have hNe : m0.regs.X2.toBitVec ≠ BitVec.ofNat 64 0 := fun h ↦ hz (congrArg BitVec.toNat h)
      rw [decide_eq_false hz, decide_eq_false hNe]
  have htr : WordAt st1.data.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff)) := by
    have hh := write_word hm1 (o := 80) (by native_decide) (v := running) (by native_decide)
    rw [hrunning] at hh
    exact hh
  have h25 : (st1.data.regs.getXReg .X25).toBitVec = layerInputWeights m0 := by
    have hh := hm1.regs .X25 (.ite isFirst (.load 0 72 8) running) rfl
    rw [Sym.eval, hfirst, Sym.eval, hscratch, hrunning] at hh
    unfold layerInputWeights
    by_cases h0 : m0.regs.X2.toNat = 0 <;> simpa [h0] using hh
  have h16 : (st1.data.regs.getXReg .X16).toBitVec = off (layerInputWeights m0) 24 := by
    have hh := hm1.regs .X16 (.ite isFirst (.bin .add .W64 (.load 0 72 8) (.lit 24))
      (.bin .add .W64 running (.lit 24))) rfl
    have hA : ((Sym.bin .add .W64 (.load 0 72 8) (.lit 24)).eval env) = off (sA m0) 24 := by
      simp only [Sym.eval, hscratch, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    have hB : ((Sym.bin .add .W64 running (.lit 24)).eval env) =
        off (off (sA m0) weightsOff) 24 := by
      rw [Sym.eval, hrunning]
      simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    rw [Sym.eval, hfirst, hA, hB] at hh
    unfold layerInputWeights
    by_cases h0 : m0.regs.X2.toNat = 0 <;> simpa [h0] using hh
  have h15 : st1.data.regs.getXReg .X15 = rc := UInt64.toBitVec_inj.mp
    ((hm1.regs .X15 (Sym.loadx 1 0 (.un (.memExtend ⟨.UXTX, .E3⟩) .W64 idx) 8) rfl).trans
      (rc_load h hi.frame (by omega) he))
  have hhead : BitHead st1.data (off (layerInputWeights m0) 0) rc 0 := by
    rw [show off (layerInputWeights m0) 0 = layerInputWeights m0 from NativeRustcVm.addr_add_zero _]
    exact ⟨h16, congrArg BitVec.toNat (reg_lit hm1 (r := .X14) rfl), h15,
      UInt64.toBitVec_inj.mp (reg_lit hm1 (r := .X17) rfl), UInt64.toBitVec_inj.mp (reg_lit hm1 (r := .X18) rfl)⟩
  have keep {o : Nat} {bs : List UInt8} (hn : o + bs.length ≤ frameBytes)
      (ha : o + bs.length ≤ 80 ∨ 88 ≤ o) (hb : NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs) :
      NativeRustcVm.BytesAt st1.data.dmem (loc m0 o) bs := by
    refine block_keep hm1 (fun i hi ↦ ?_) hn hb
    change findWrite 0 (o+i) [⟨0,80,8,running⟩] = none
    rw [findWrite_cons, ite_eq_right (by simp; omega)]
    rfl
  have kp {o : Nat} {w : UInt64} (hn : o + 8 ≤ frameBytes)
      (ha : o + 8 ≤ 80 ∨ 88 ≤ o) (hb : WordAt st.data.dmem (loc m0 o) w) :
      WordAt st1.data.dmem (loc m0 o) w :=
    keep (by rw [NativeRustcVm.length_wordBytes]; exact hn) (by rw [NativeRustcVm.length_wordBytes]; exact ha) hb
  have hi1 : IotaLive m0 a c p s₁ st1.data :=
    ⟨⟨hb1, hin, ht1, keep (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsize]; native_decide)
      (.inr (by native_decide)) hi.product, h25,
      (congrArg UInt64.toNat (reg_of hm1 (r := .X27) (r' := .X27) rfl)).trans h27,
      (congrArg UInt64.toBitVec (reg_of hm1 (r := .X29) (r' := .X29) rfl)).trans h29,
      kp (o := 56) (by native_decide) (by native_decide) hi.t, kp (o := 72) (by native_decide) (by native_decide) hi.scratch, htr,
      kp (o := 88) (by native_decide) (by native_decide) hi.claim, kp (o := 48) (by native_decide) (by native_decide) hi.muDest⟩,
      (reg_of hm1 (r := .X20) (r' := .X20) rfl).trans hi.proj0,
      (reg_of hm1 (r := .X21) (r' := .X21) rfl).trans hi.proj1,
      (reg_of hm1 (r := .X24) (r' := .X24) rfl).trans hi.proj2,
      (congrArg UInt64.toNat (reg_of hm1 (r := .X26) (r' := .X26) rfl)).trans hi.muSize,
      kp (o := 96) (by native_decide) (by native_decide) hi.mu⟩
  have he19 : (st1.data.regs.getXReg .X19).toBitVec = rcAddr := hm1.regs .X19 (.label rcL) rfl
  have he22 : st1.data.regs.getXReg .X22 = m0.regs.X2 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X22 (.load 0 64 8) rfl).trans hstep)
  obtain ⟨hn, hw, hws⟩ := weights_of_live h hi1.after.inputs
  have ht : st1.pc = Host.addrOf (k + b20Offset) := by simpa only [PcOk, Nat.add_assoc, b19_next] using hc1
  refine bits_loop (j := b20Offset) (next := b21Offset) (blk hp b20_in_code (by simp [b20])) e20
    b20_next (hp.label label_14_at) hn hw hws rc (m := st1.data) ?_
    32 0 st1 rfl (by native_decide) ht rfl rfl (fun _ _ ↦ rfl) hhead
    (bits_zero hm1 rfl rfl rfl rfl rfl rfl)
  intro st2 hp2 hd2 hsp2 hg2 ha2
  have hi2 := hi1.read hd2 hsp2 (fun r hr ↦ hg2 r (live_preserved hr))
  have hs0 : EWAt st2.data.dmem (loc m0 1232) ((segs m0 c).getD 0 0) := hd2.symm ▸
    keep (o := 1232) (by rw [NativeRustcVm.length_ewBytes]; native_decide) (Or.inr (by native_decide)) hseg0
  have hs1 : EWAt st2.data.dmem (loc m0 1256) ((segs m0 c).getD 1 0) := hd2.symm ▸
    keep (o := 1256) (by rw [NativeRustcVm.length_ewBytes]; native_decide) (Or.inr (by native_decide)) hseg1
  refine mask_product (k := k) h hMul hsize (o := 1232) (next := b22Offset)
    (blk hp b21_in_code (by simp [b21])) e21 b21_next rfl (by native_decide) (by native_decide) rfl rfl (by native_decide)
    rfl rfl rfl (by native_decide) (by native_decide) (by native_decide) hp2 hi2 hs0 ha2 ?_
  intro m3 hi3 hterm hg3 hk3
  refine iota_rc2 hp h hMul hSum hread rfl hi3 ?_ ?_ hterm ?_ cont
  · exact (congrArg UInt64.toBitVec ((hg3 .X19 (by simp)).trans (hg2 .X19 (by simp [preserved])))).trans he19
  · exact (hg3 .X22 (by simp)).trans ((hg2 .X22 (by simp [preserved])).trans he22)
  · exact hk3 (p := 1256) (by rw [NativeRustcVm.length_ewBytes]) hs1

/-- Run the segment kernel, the two masked round-constant products and the first check. -/
theorem iota_run (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hz : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hm : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsum : Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost)
    {p : Array EW} {s₁ : TState} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b16Offset))
    (hi : AtIota m0 a c p s₁ st.data) (hread : (readScalars 47).run s = some (p,s₁))
    (cont : ∀ st', st'.pc = Host.addrOf (k + b30Offset) → AfterIota m0 a c p s₁ st'.data →
      runL s c m0 = rest2 c p s₁ → Eventually (step1 Host.exe) (Goal a s c m0) st') :
    Eventually (step1 Host.exe) (Goal a s c m0) st :=
  iota_segment hp h hz he hpc hi hread fun _ pc19 hi' hx27 hx29 he0 he1 ↦
    iota_rc1 hp h hm hsum hread pc19 hi' hx27 hx29 he0 he1 cont

end
end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
