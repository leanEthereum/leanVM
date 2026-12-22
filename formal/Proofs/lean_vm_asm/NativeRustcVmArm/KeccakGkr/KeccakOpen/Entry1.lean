module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.EntryFrame
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.ReadData

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVm (Region InAny EWAt WordAt)
open NativeRustcVm.Transcript (TStateAt)

@[expose] public section

abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

/-- The nonvolatile operands kept across both products of the batched claim. -/
structure BatchRegs (m0 : MachineData) (c : KeccakClaimW) (st : MachineData) : Prop where
  x19 : st.regs.X19 = c.value.c0
  x20 : st.regs.X20 = c.value.c1
  x21 : st.regs.X21 = c.value.c2
  x22 : st.regs.X22 = m0.regs.X2
  x23 : st.regs.X23.toBitVec = oA m0
  x24 : st.regs.X24 = m0.regs.X0
  x25 : st.regs.X25 = (committed m0).c2
  x27 : st.regs.X27 = (committed m0).c0
  x28 : st.regs.X28 = (committed m0).c1
  x29 : st.regs.X29 = m0.regs.X7

/-- A product has written its three limbs at `sp + 176`. -/
structure ProductAt (a : Region) (m0 : MachineData) (s : TState) (c : KeccakClaimW)
    (product : EW) (st : MachineData) : Prop where
  body : Body m0 st
  regs : BatchRegs m0 c st
  ts : TStateAt st.dmem (tA m0) a (squeezed s)
  prodAt : EWAt st.dmem (loc m0 176) product
  words : BatchWords m0 (challenge s) st

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 : MachineData}

/-- `EW::mul` writes its 24-byte destination and keeps the remaining opening locals. -/
theorem mul_call (h : KeccakOpenPre a s inst first claim iw m0) (hmul : MulSpec)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hb : Body m0 st.data)
    {env : Env} (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next st)
    {dst : Nat} (hdst : dst + 24 ≤ 352) (x0 : st.data.regs.X0.toBitVec = loc m0 dst)
    {u v : EW} (hu : EWAt st.data.dmem st.data.regs.X1.toBitVec u)
    (hv : EWAt st.data.dmem st.data.regs.X2.toBitVec v)
    (ok1 : Region.Ok st.data.dmem ⟨st.data.regs.X1.toBitVec, 24⟩)
    (ok2 : Region.Ok st.data.dmem ⟨st.data.regs.X2.toBitVec, 24⟩)
    (off1 : OffStack st.data st.data.regs.X1.toBitVec 24 ewMulStack)
    (off2 : OffStack st.data st.data.regs.X2.toBitVec 24 ewMulStack)
    (cont : ∀ z, z.pc = next → Body m0 z.data → EWAt z.data.dmem (loc m0 dst) (u * v) →
      SameOutside st.data.dmem z.data.dmem
        (fun p ↦ InRange (loc m0 dst) 24 p ∨ InRange (stackBelow st.data ewMulStack) ewMulStack p) →
      Saved st.data z.data → Eventually (step1 Host.exe) R z) : Eventually (step1 Host.exe) R st := by
  have hle : 448 + ewMulStack ≤ keccakOpenStack := by native_decide
  have hc := ctx h
  have ha := atBody h hb
  have hf := hc.outOk ha hle (show dst + 24 ≤ 448 by omega)
  have hap : EWMulPre st.data := by
    unfold EWMulPre
    rw [x0]
    exact ⟨hc.stackOk ha hle, ⟨hf.1, hf.2.1⟩, hf.2.2.2.2.1, ok1, off1, ok2, off2⟩
  refine call_then hpc hmul hap fun z hpc' hpost ↦ ?_
  obtain ⟨hm, hs, hsv⟩ := hpost
  have he := hm u v hu hv
  unfold Changes at hs
  rw [x0] at he hs
  have hb' := hb.call_local h.1 hle slots_le (by native_decide) (wsOff_of_areas (pre_areas h) h.1) hs
    (fun p (hp : InRange (loc m0 dst) 24 p ∨ _) ↦ hp.elim
      (fun hp ↦ .inr (.inr (inRange_mono hp hdst))) Or.inl) hsv
  exact cont z hpc' hb' he hs hsv

/-- Keep the transcript across a multiplication that only changes stack bytes. -/
theorem ts_mul (h : KeccakOpenPre a s inst first claim iw m0) {st z : MachineData}
    (hb : Body m0 st) {dst : Nat} (hdst : dst + 24 ≤ 448) {t : TState}
    (ht : TStateAt st.dmem (tA m0) a t) (hk : Kept st.dmem z.dmem)
    (hs : SameOutside st.dmem z.dmem
      (fun p ↦ InRange (loc m0 dst) 24 p ∨ InRange (stackBelow st ewMulStack) ewMulStack p)) :
    TStateAt z.dmem (tA m0) a t :=
  ts_stack h ht hk (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim
    (fun hq ↦ (ctx h).inRange_frame (inRange_mono hq hdst))
    (hb.stack_in h.1 (by decide : 448 + ewMulStack ≤ keccakOpenStack)))

private theorem limbEnv (h : KeccakOpenPre a s inst first claim iw m0) {st : MachineData}
    (hb : Body m0 st) {p : BitVec 64} {r : XReg}
    (hok : Region.Ok m0.dmem ⟨p, 24⟩) (hap : Apart p 24 (stackBelow m0 keccakOpenStack) keccakOpenStack)
    (hr : (st.regs.getXReg r).toBitVec = p) :
    let env := Env.ofMachine st [(fbA m0, 448), (p, 24)]
    env.WF ∧ Match env (limbS r) st := by
  exact ⟨wf_frame_extra h hb hok hap, match_ofMachine
    ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
    (by rw [hb.sp]; simp [Sym.eval]) ⟨by
      change (st.regs.getXReg r).toBitVec = p + 0#64
      rw [hr, BitVec.add_zero], trivial⟩ trivial trivial trivial⟩

omit [Host] in
private theorem keepWordsMul {st z : MachineData} {dst : Nat} (hb : Body m0 st)
    (hdst : dst + 24 ≤ 328) (hlo : 152 ≤ dst) {g : EW} (hw : BatchWords m0 g st)
    (hs : SameOutside st.dmem z.dmem
      (fun p ↦ InRange (loc m0 dst) 24 p ∨ InRange (stackBelow st ewMulStack) ewMulStack p)) :
    BatchWords m0 g z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact local_mul_keep hb hw.instPtr (NativeRustcVm.length_wordBytes _) (by native_decide) (by omega) (.inl (by omega)) hs
  · exact local_mul_keep hb hw.claimPtr (NativeRustcVm.length_wordBytes _) (by native_decide) (by omega) (.inl (by omega)) hs
  · exact local_mul_keep hb hw.firstPtr (NativeRustcVm.length_wordBytes _) (by native_decide) (by omega) (.inl (by omega)) hs
  · exact local_mul_keep hb hw.gammaAt (NativeRustcVm.length_ewBytes _) (by native_decide) (by omega) (.inr hdst) hs

/-- Load the claim and committed limbs in separate read environments (the arguments may alias). -/
theorem input_product (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0) (hmul : MulSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (B : SqueezedAt a m0 s st.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b2Offset) ∧
      ProductAt a m0 s claim (challenge s * openInputValue m0) z.data) st := by
  have ar := pre_areas h
  let cp := m0.regs.X4.toBitVec
  let mp := m0.regs.X5.toBitVec
  let ip := m0.regs.X6.toBitVec
  have hc : (⟨cp, NativeRustcVm.KeccakGkr.claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp [cp]
  have hm : ewsRegion mp 1 ∈ rsOf a inst.size m0 := by simp [mp]
  have hi : ewsRegion ip 1 ∈ rsOf a inst.size m0 := by simp [ip]
  have hcv : EWAt m0.dmem cp claim.value := h.2.2.2.2.2.2.2.2.2.1.1
  have hmv : EWAt m0.dmem mp (committed m0) := NativeRustcVm.ewAt_of_mapped (Areas.ok ar (.inr hm)).1
  have hiv : EWAt m0.dmem ip (openInputValue m0) := NativeRustcVm.ewAt_of_mapped (Areas.ok ar (.inr hi)).1
  have okc : Region.Ok m0.dmem ⟨cp, 24⟩ :=
    ⟨NativeRustcVm.Mapped.mono (Areas.ok ar (.inr hc)).1 (by decide : 24 ≤ 1144),
      NativeRustcVm.NoWrap.mono (Areas.ok ar (.inr hc)).2 (by decide : 24 ≤ 1144)⟩
  have apc : Apart cp 24 (stackBelow m0 keccakOpenStack) keccakOpenStack :=
    NativeRustcVm.Apart.mono (Areas.stack_rs ar hc).symm le_rfl
      (Nat.add_le_add_left (by decide : 24 ≤ 1144) _) le_rfl le_rfl
  have getC {u : MachineData} (hb : Body m0 u) : EWAt u.dmem cp claim.value := by
    have hw := hb.bytesAt ar h.1 hc (o := 0) (bs := NativeRustcVm.ewBytes claim.value)
      (by rw [NativeRustcVm.length_ewBytes]; exact (by decide : 0 + 24 ≤ 1144))
    rw [NativeRustcVm.addr_add_zero] at hw
    exact hw hcv
  have getM {u : MachineData} (hb : Body m0 u) : EWAt u.dmem mp (committed m0) := by
    have hw := hb.bytesAt ar h.1 hm (o := 0) (bs := NativeRustcVm.ewBytes (committed m0))
      (by rw [NativeRustcVm.length_ewBytes]; exact (by decide : 0 + 24 ≤ 24))
    rw [NativeRustcVm.addr_add_zero] at hw
    exact hw hmv
  have getI {u : MachineData} (hb : Body m0 u) : EWAt u.dmem ip (openInputValue m0) := by
    have hw := hb.bytesAt ar h.1 hi (o := 0) (bs := NativeRustcVm.ewBytes (openInputValue m0))
      (by rw [NativeRustcVm.length_ewBytes]; exact (by decide : 0 + 24 ≤ 24))
    rw [NativeRustcVm.addr_add_zero] at hw
    exact hw hiv
  obtain ⟨wf0, m0'⟩ := limbEnv h B.body okc apc (r := .X21) (congrArg UInt64.toBitVec B.regs.x21)
  have in0 : loadClaimPair.IsInfixAt b1 0 := ⟨b1.drop 2, rfl⟩
  refine exec_at ((in0.trans b1_in_code (by native_decide)).trans hp.1 (by native_decide)) e1c wf0 hpc m0'
    fun z0 hz0 pc0 ↦ ?_
  have hb0 := B.body.of_block m0' hz0 wf0 rfl all_slots (by native_decide)
  have dm0 := hz0.dmem_eq wf0 rfl
  have c0 := load_ew (env := Env.ofMachine st.data [(fbA m0, 448), (cp, 24)]) (r := 1) (o := 0)
    (by change EWAt _ (cp + BitVec.ofNat 64 0) _; rw [NativeRustcVm.addr_add_zero]; exact getC B.body)
  have hx19 : z0.data.regs.X19 = claim.value.c0 := valueReg hz0 .X19 rfl c0.1
  have hx20 : z0.data.regs.X20 = claim.value.c1 := valueReg hz0 .X20 rfl c0.2.1
  have hm0 : z0.data.regs.X25.toBitVec = mp := congrArg UInt64.toBitVec ((copyReg hz0 .X25 .X25 rfl).trans B.regs.x25)
  obtain ⟨wf1, m1⟩ := limbEnv h hb0 (Areas.ok ar (.inr hm)) (Areas.stack_rs ar hm).symm (r := .X25) hm0
  have in1 : loadCommittedPair.IsInfixAt b1 2 := ⟨b1.drop 3, rfl⟩
  refine exec_at ((in1.trans b1_in_code (by native_decide)).trans hp.1 (by native_decide)) e1m wf1 pc0 m1
    fun z1 hz1 pc1 ↦ ?_
  have hb1 := hb0.of_block m1 hz1 wf1 rfl all_slots (by native_decide)
  have dm1 := hz1.dmem_eq wf1 rfl
  have c1 := load_ew (env := Env.ofMachine z0.data [(fbA m0, 448), (mp, 24)]) (r := 1) (o := 0)
    (by change EWAt _ (mp + BitVec.ofNat 64 0) _; rw [NativeRustcVm.addr_add_zero]; exact getM hb0)
  have hx27 : z1.data.regs.X27 = (committed m0).c0 := valueReg hz1 .X27 rfl c1.1
  have hx28 : z1.data.regs.X28 = (committed m0).c1 := valueReg hz1 .X28 rfl c1.2.1
  have hc1 : z1.data.regs.X21 = m0.regs.X4 :=
    (copyReg hz1 .X21 .X21 rfl).trans (UInt64.toBitVec_inj.mp (by
      have hv := hz0.regs .X21 (.ptr 1 0) rfl
      change z0.data.regs.X21.toBitVec = cp + 0#64 at hv
      exact hv.trans (BitVec.add_zero _)))
  obtain ⟨wf2, m2⟩ := limbEnv h hb1 okc apc (r := .X21) (congrArg UInt64.toBitVec hc1)
  have in2 : loadClaimLast.IsInfixAt b1 3 := ⟨b1.drop 7, rfl⟩
  refine exec_at ((in2.trans b1_in_code (by native_decide)).trans hp.1 (by native_decide)) e1c' wf2 pc1 m2
    fun z2 hz2 pc2 ↦ ?_
  have hn := (ctx h).noWrap_fr
  have hs2 := local_change hz2 wf2 hn (lo := 136) (hi := 144) (by native_decide) (by native_decide)
  have hb2 := hb1.write_local (lo := 352) h.1 frame_le slots_le (by native_decide) (wsOff_of_areas ar h.1)
    m2 hz2 wf2 rfl all_slots (by native_decide) fun p hw ↦ .inr
      (Written.inRange_le (r := 0) rfl hn (by native_decide) (by native_decide) hw)
  have w136 : WordAt z2.data.dmem (loc m0 136) m0.regs.X4 := by
    have hw := Sumcheck.Match.wordAt_write hz2 (r := 0) (o := 136) (v := .ptr 1 0) rfl (by native_decide) (by native_decide)
    simpa only [Sym.eval, show (Env.ofMachine z1.data [(fbA m0, 448), (cp, 24)]).base 1 = cp from rfl,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, UInt64.ofBitVec_toBitVec] using hw
  have c2 := load_ew (env := Env.ofMachine z1.data [(fbA m0, 448), (cp, 24)]) (r := 1) (o := 0)
    (by change EWAt _ (cp + BitVec.ofNat 64 0) _; rw [NativeRustcVm.addr_add_zero]; exact getC hb1)
  have hx21 : z2.data.regs.X21 = claim.value.c2 := valueReg hz2 .X21 rfl c2.2.2
  have hm2 : z2.data.regs.X25.toBitVec = mp := by
    rw [show z2.data.regs.X25 = _ from copyReg hz2 .X25 .X25 rfl]
    have hv := hz1.regs .X25 (.ptr 1 0) rfl
    change z1.data.regs.X25.toBitVec = mp + 0#64 at hv
    exact hv.trans (BitVec.add_zero _)
  obtain ⟨wf3, m3⟩ := limbEnv h hb2 (Areas.ok ar (.inr hm)) (Areas.stack_rs ar hm).symm (r := .X25) hm2
  have in3 : loadCommittedLast.IsInfixAt b1 7 := ⟨[], by simp [loadCommittedLast]⟩
  refine exec_at ((in3.trans b1_in_code (by native_decide)).trans hp.1 (by native_decide)) e1m' wf3 pc2 m3
    fun z3 hz3 pc3 ↦ ?_
  have hb3 := hb2.of_block m3 hz3 wf3 rfl all_slots (by native_decide)
  have dm3 := hz3.dmem_eq wf3 rfl
  have c3 := load_ew (env := Env.ofMachine z2.data [(fbA m0, 448), (mp, 24)]) (r := 1) (o := 0)
    (by change EWAt _ (mp + BitVec.ofNat 64 0) _; rw [NativeRustcVm.addr_add_zero]; exact getM hb2)
  have hx25 : z3.data.regs.X25 = (committed m0).c2 := valueReg hz3 .X25 rfl c3.2.2
  have x0 : z3.data.regs.X0.toBitVec = loc m0 176 :=
    (hz3.regs .X0 _ rfl).trans ((hz2.regs .X0 _ rfl).trans ((hz1.regs .X0 _ rfl).trans (hz0.regs .X0 _ rfl)))
  have x1 : z3.data.regs.X1.toBitVec = loc m0 328 := (hz3.regs .X1 _ rfl).trans (hz2.regs .X1 _ rfl)
  have x2 : z3.data.regs.X2.toBitVec = ip := by
    change (z3.data.regs.getXReg .X2).toBitVec = ip
    rw [copyReg hz3 .X2 .X2 rfl, copyReg hz2 .X2 .X26 rfl, copyReg hz1 .X26 .X26 rfl,
      copyReg hz0 .X26 .X26 rfl, show st.data.regs.getXReg .X26 = _ from B.regs.x26]
  have ds1 : z1.data.dmem = st.data.dmem := dm1.trans dm0
  have lk {o : Nat} {bs : List UInt8} (hw : NativeRustcVm.BytesAt st.data.dmem (loc m0 o) bs)
      (ho : o + bs.length ≤ 448) (hap : o + bs.length ≤ 136 ∨ 144 ≤ o) :
      NativeRustcVm.BytesAt z3.data.dmem (loc m0 o) bs := by
    rw [dm3]
    exact local_block_keep_bytes (ds1.symm ▸ hw) hs2 ho (by native_decide) hap
  have hg : EWAt z3.data.dmem (loc m0 328) (challenge s) :=
    lk B.gamma (by rw [NativeRustcVm.length_ewBytes]; native_decide) (.inr (by native_decide))
  have hw : BatchWords m0 (challenge s) z3.data :=
    ⟨lk B.instPtr (by rw [NativeRustcVm.length_wordBytes]; native_decide)
      (.inl (by rw [NativeRustcVm.length_wordBytes])), by rw [dm3]; exact w136,
      lk B.firstPtr (by rw [NativeRustcVm.length_wordBytes]; native_decide) (.inr (by native_decide)), hg⟩
  have ht : TStateAt z3.data.dmem (tA m0) a (squeezed s) := by
    rw [dm3]
    have ht1 : TStateAt z1.data.dmem (tA m0) a (squeezed s) := ds1.symm ▸ B.ts
    exact ts_frame h (by decide : 136 + 8 ≤ 448) ht1 (hz2.kept wf2) hs2
  have hle : 448 + ewMulStack ≤ keccakOpenStack := by native_decide
  have hat := atBody h hb3
  have o1 := (ctx h).outOk hat hle (by decide : 328 + 24 ≤ 448)
  have pc3' : PcOk (Env.ofMachine z2.data [(fbA m0, 448), (mp, 24)])
      (.call NativeRustcVmArm.Vm.EWMul.entryLabel) (Host.addrOf (k + b2Offset)) z3 := by
    convert pc3 using 2
    rw [Nat.add_assoc]
    rfl
  refine mul_call h hmul hb3 pc3' (by native_decide) x0 (x1 ▸ hg) (x2 ▸ getI hb3)
    (x1 ▸ ⟨o1.1, o1.2.1⟩) (x2 ▸ ⟨Mapped.kept' (Areas.ok ar (.inr hi)).1 hb3.kept, (Areas.ok ar (.inr hi)).2⟩)
    (x1 ▸ o1.2.2.2.2.1) (x2 ▸ (ctx h).apart hat hle (Areas.stack_rs ar hi).symm)
    fun z pc hb he hs hsv ↦ ?_
  have reg (r : XReg) (hr : calleeSaved r = true) {v : UInt64} (hv : z3.data.regs.getXReg r = v) :
      z.data.regs.getXReg r = v := (hsv.1 r hr).trans hv
  refine .done _ ⟨pc, hb, ?_, ts_mul h hb3 (by native_decide) ht hsv.2.2 hs, he,
    keepWordsMul hb3 (by native_decide) (by native_decide) hw hs⟩
  refine ⟨reg .X19 rfl ?_, reg .X20 rfl ?_, reg .X21 rfl ?_, reg .X22 rfl ?_, ?_, reg .X24 rfl ?_,
    reg .X25 rfl hx25, reg .X27 rfl ?_, reg .X28 rfl ?_, reg .X29 rfl ?_⟩
  · rw [copyReg hz3 .X19 .X19 rfl, copyReg hz2 .X19 .X19 rfl, copyReg hz1 .X19 .X19 rfl]
    exact hx19
  · rw [copyReg hz3 .X20 .X20 rfl, copyReg hz2 .X20 .X20 rfl, copyReg hz1 .X20 .X20 rfl]
    exact hx20
  · rw [copyReg hz3 .X21 .X21 rfl]
    exact hx21
  · rw [copyReg hz3 .X22 .X22 rfl, copyReg hz2 .X22 .X22 rfl, copyReg hz1 .X22 .X22 rfl,
      copyReg hz0 .X22 .X22 rfl]
    exact B.regs.x22
  · exact (congrArg UInt64.toBitVec (hsv.1 .X23 rfl)).trans (by
      rw [copyReg hz3 .X23 .X23 rfl, copyReg hz2 .X23 .X23 rfl, copyReg hz1 .X23 .X23 rfl,
        copyReg hz0 .X23 .X23 rfl]
      exact B.regs.x23)
  · rw [copyReg hz3 .X24 .X24 rfl, copyReg hz2 .X24 .X24 rfl, copyReg hz1 .X24 .X24 rfl,
      copyReg hz0 .X24 .X24 rfl]
    exact B.regs.x24
  · rw [copyReg hz3 .X27 .X27 rfl, copyReg hz2 .X27 .X27 rfl]
    exact hx27
  · rw [copyReg hz3 .X28 .X28 rfl, copyReg hz2 .X28 .X28 rfl]
    exact hx28
  · rw [copyReg hz3 .X29 .X29 rfl, copyReg hz2 .X29 .X29 rfl, copyReg hz1 .X29 .X29 rfl,
      copyReg hz0 .X29 .X29 rfl]
    exact B.regs.x29

/-- Multiply the challenge by the sum of the committed claim and the first product. -/
theorem batch_run (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0) (hmul : MulSpec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b2Offset))
    (B : ProductAt a m0 s claim (challenge s * openInputValue m0) st.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b3Offset) ∧
      ProductAt a m0 s claim (challenge s * (committed m0 + challenge s * openInputValue m0)) z.data) st := by
  obtain ⟨hwf, hm⟩ := match_body h B.body
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) e2 hwf hpc hm fun z hz pc ↦ ?_
  have hc := ctx h
  have hn := hc.noWrap_fr
  have hs := local_change hz hwf hn (lo := 304) (hi := 328) (by native_decide) (by native_decide)
  have hb := B.body.write_local (lo := 352) h.1 frame_le slots_le (by native_decide)
    (wsOff_of_areas (pre_areas h) h.1) hm hz hwf rfl all_slots (by native_decide) fun p hw ↦ .inr
      (Written.inRange_le (r := 0) rfl hn (by native_decide) (by native_decide) hw)
  have ht := ts_frame h (by decide : 304 + 24 ≤ 448) B.ts (hz.kept hwf) hs
  have w : BatchWords m0 (challenge s) z.data := by
    refine ⟨local_block_keep B.words.instPtr hs (by native_decide) (by native_decide) (.inl (by native_decide)),
      local_block_keep B.words.claimPtr hs (by native_decide) (by native_decide) (.inl (by native_decide)),
      local_block_keep B.words.firstPtr hs (by native_decide) (by native_decide) (.inl (by native_decide)), ?_⟩
    exact local_block_keep_bytes (o := 328) (lo := 304) (n := 24) B.words.gammaAt hs
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) (by native_decide) (.inr (by native_decide))
  have ev := load_ew (env := Env.ofMachine st.data [(fbA m0, 448)]) (r := 0) (o := 176) B.prodAt
  have hb' : EWAt z.data.dmem (loc m0 304) (committed m0 + challenge s * openInputValue m0) := by
    have he := KeccakGkr.Match.ewAt_write hz (r := 0) (o := 304) rfl (by native_decide)
      (v0 := .bin .eor .W64 (.load 0 176 8) (.reg .X27))
      (v1 := .bin .eor .W64 (.load 0 184 8) (.reg .X28))
      (v2 := .bin .eor .W64 (.load 0 192 8) (.reg .X25))
      (by native_decide) (by native_decide) (by native_decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext] at he
    let env := Env.ofMachine st.data [(fbA m0, 448)]
    change EWAt _ _ ⟨UInt64.ofBitVec (env.load 0 176 8 ^^^ (st.data.regs.X27).toBitVec),
      UInt64.ofBitVec (env.load 0 184 8 ^^^ (st.data.regs.X28).toBitVec),
      UInt64.ofBitVec (env.load 0 192 8 ^^^ (st.data.regs.X25).toBitVec)⟩ at he
    rw [ev.1, ev.2.1, ev.2.2, B.regs.x27, B.regs.x28, B.regs.x25,
      ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor, ← UInt64.toBitVec_xor,
      UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec,
      UInt64.xor_comm _ (committed m0).c0, UInt64.xor_comm _ (committed m0).c1,
      UInt64.xor_comm _ (committed m0).c2] at he
    exact he
  have x0 : z.data.regs.X0.toBitVec = loc m0 176 := hz.regs .X0 _ rfl
  have x1 : z.data.regs.X1.toBitVec = loc m0 328 := hz.regs .X1 _ rfl
  have x2 : z.data.regs.X2.toBitVec = loc m0 304 := hz.regs .X2 _ rfl
  have hle : 448 + ewMulStack ≤ keccakOpenStack := by native_decide
  have a1 := hc.outOk (atBody h hb) hle (by decide : 328 + 24 ≤ 448)
  have a2 := hc.outOk (atBody h hb) hle (by decide : 304 + 24 ≤ 448)
  refine mul_call h hmul hb pc (by native_decide) x0 (x1 ▸ w.gammaAt) (x2 ▸ hb')
    (x1 ▸ ⟨a1.1, a1.2.1⟩) (x2 ▸ ⟨a2.1, a2.2.1⟩) (x1 ▸ a1.2.2.2.2.1) (x2 ▸ a2.2.2.2.2.1)
    fun y pcy hy hp' hsy hsv ↦ ?_
  refine .done _ ⟨pcy.trans (by rw [Nat.add_assoc, b2_next]), hy, ?_,
    ts_mul h hb (by native_decide) ht hsv.2.2 hsy, hp', keepWordsMul hb (by native_decide) (by native_decide) w hsy⟩
  have cp (r : XReg) (hcal : calleeSaved r = true) (hr : _ = some (Sym.reg r)) :
      y.data.regs.getXReg r = st.data.regs.getXReg r := (hsv.1 r hcal).trans (copyReg hz r r hr)
  exact ⟨(cp .X19 rfl rfl).trans B.regs.x19, (cp .X20 rfl rfl).trans B.regs.x20,
    (cp .X21 rfl rfl).trans B.regs.x21, (cp .X22 rfl rfl).trans B.regs.x22,
    (congrArg UInt64.toBitVec (cp .X23 rfl rfl)).trans B.regs.x23,
    (cp .X24 rfl rfl).trans B.regs.x24, (cp .X25 rfl rfl).trans B.regs.x25,
    (cp .X27 rfl rfl).trans B.regs.x27,
    (cp .X28 rfl rfl).trans B.regs.x28, (cp .X29 rfl rfl).trans B.regs.x29⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
