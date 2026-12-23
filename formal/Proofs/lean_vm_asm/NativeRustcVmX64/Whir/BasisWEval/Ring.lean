module

public import NativeRustcVmX64.Whir.BasisWEval.Entry
import Elf.X64.Got
import NativeRustcVm.Arrays.ReadLemmas

/-! The ring-claim call passes the Keccak point and the coefficients, with the evaluation point
spilled as two words immediately above the callee's return address. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Ring
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open LeanVM.Protocol.Verifier (qkeccak)
open NativeRustcVm.KeccakGkr (outBytes)
open NativeRustcVm.Transcript (off off_zero OptEWAt not_inRange_of_apart inRange_off_self)

@[expose] public section

structure A5 (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (d : MachineData) : Prop where
  base : Base m0 ba 8 d
  rbx : reg d .rbx = ba.scales
  rbp : reg d .rbp = sA ba (min 1 ba.count)
  r12 : reg d .r12 = reg m0 .rdi
  r13 : reg d .r13 = reg m0 .rsi
  r15 : reg d .r15 = ba.count.toUInt64.toBitVec
  scale : FE m0 d 128 (sAt b.scales 0)
  out : OptEWAt d.dmem (off (fb m0) 200) (some (ringW v (xpt m0)))

end

public section

variable {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

private theorem In.kpLen [Labels] (h : In m0 ba b v) : v.kp.toList.length ≤ 36 := h.keccak.1.1

private theorem In.ringGot [Labels] (h : In m0 ba b v) {d : MachineData} (hf : Fb m0 0 d) :
    GotAt d ringClaimWeightStack [(off (fb m0) 200, 32), (off ba.keccak 8, 24 * v.kp.toList.length),
      (off ba.ring 24, 24 * coeffCount), (reg m0 .rdx, 24 * (reg m0 .rcx).toNat),
      (rspOf d + 8#64, 16)] ["memset"] := by
  have hg := h.pre.2.2.2.2.2.2.2
  have hle : 336 + ringClaimWeightStack ≤ basisWEvalStack := stack_le.2.1
  have hsp : rspOf d = fb m0 := h.rsp_eq hf (by native_decide)
  refine hg.transport ?_ ?_ ?_
  · intro l hl i hi
    have g := hg.1 l hl
    exact hf.same _ (fun hq ↦ hq.elim (fun hq ↦ not_inRange_of_apart g.2.2.1 g.2.1
      (NativeRustcVmX64.Transcript.frame_noWrap h.stackOk (Nat.le_refl _)) (inRange_off_self hi (by native_decide))
      (inRange_mono hq (by omega))) False.elim)
  · intro l hl
    exact apart_callee (hg.1 l hl).2.2.1 hsp h.hN hle
  · intro l hl a ha
    have g := hg.1 l hl
    have f := apart_frame g.2.2.1 h.hN N_ge
    have ek : NativeRustcVm.Apart (gotAddr l) 8 ba.keccak outBytes := g.2.2.2 (ba.keccak, outBytes) (by simp [basisRingAreas])
    have er : NativeRustcVm.Apart (gotAddr l) 8 ba.ring ringWBytes := g.2.2.2 (ba.ring, ringWBytes) (by simp [basisRingAreas])
    have ex := g.2.2.2 _ (by
      exact List.mem_cons_self (a := (reg m0 .rdx, 24 * (reg m0 .rcx).toNat)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · change NativeRustcVm.Apart (gotAddr l) 8 (off (fb m0) 200) 32
      simpa only [off_zero] using apart_sub f g.2.1 h.frame_noWrap
        (by decide : 0 + 8 ≤ 8) (by decide : 200 + 32 ≤ 344)
    · change NativeRustcVm.Apart (gotAddr l) 8 (off ba.keccak 8) (24 * v.kp.toList.length)
      have hkp := h.kpLen
      simpa only [off_zero] using apart_sub ek g.2.1 h.keccakIn.1.2
        (by decide : 0 + 8 ≤ 8) (show 8 + 24 * v.kp.toList.length ≤ outBytes by unfold outBytes; omega)
    · change NativeRustcVm.Apart (gotAddr l) 8 (off ba.ring 24) (24 * coeffCount)
      simpa only [off_zero] using apart_sub er g.2.1 h.ringIn.1.2
        (by decide : 0 + 8 ≤ 8) (by decide : 24 + 24 * coeffCount ≤ ringWBytes)
    · exact ex
    · rw [hsp]
      change NativeRustcVm.Apart (gotAddr l) 8 (off (fb m0) 8) 16
      simpa only [off_zero] using apart_sub f g.2.1 h.frame_noWrap
        (by decide : 0 + 8 ≤ 8) (by decide : 8 + 16 ≤ 344)

private theorem rcx4_eval [Labels] {env : Env} {c K : BitVec 64}
    (hc : c.toNat < 37) (h1 : env.load 2 0 8 = c) (h2 : env.load 1 32 8 = K) :
    rcx4.eval env = off K 8 := by
  have hb : CmpOp.apply .ult .W64 c 37#64 = true := by
    simp only [CmpOp.apply, low_W64, ult_ofNat (by decide : 37 < 2 ^ 64), decide_eq_true hc]
  simp only [rcx4, Sym.eval, SBool.eval, h1, h2, hb, Bool.not_true, Bool.false_eq_true, ite_false,
    BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

/-- The ring-switched claim's contribution before scaling. -/
theorem ring_call [Host] (hp : Placed code k) (h : In m0 ba b v)
    (hrcw : Spec (Labels.label NativeRustcVmX64.Vm.RingClaimWeight.entryLabel) RingClaimWeightPre RingClaimWeightPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (ha : A4 m0 ba b v st.data)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b5Offset) → A5 m0 ba b v st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hf := ha.base.fr
  let rest := [(reg m0 .rsi, 56), (ba.keccak, 8)]
  let ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  let env := envB m0 st.data rest ret
  have hk8 : WhirIn m0 ba.keccak 8 basisWEvalStack := WhirIn.mono' h.keccakIn (by native_decide)
  have hap : NativeRustcVm.Apart (reg m0 .rsi) 56 ba.keccak 8 :=
    NativeRustcVm.Apart.mono h.aparts.1 (Nat.le_refl _) (by unfold basisBytes; omega) (Nat.le_refl _) (by unfold outBytes; omega)
  have hwf : env.WF := h.wf2 hf.frame.kept h.basis hk8 hap
  have l32 : env.load 1 32 8 = ba.keccak := load_ofMachine (r := 1) rfl (h.word hf 4 (by native_decide))
  have l24 : env.load 1 24 8 = ba.ring := load_ofMachine (r := 1) rfl (h.word hf 3 (by native_decide))
  have hkbuf := NativeRustcVm.Layout.BufEWAt.of_same h.keccak.1 (h.same_of hf h.keccakIn) (by native_decide)
  have l20 : env.load 2 0 8 = v.kp.toList.length.toUInt64.toBitVec :=
    load_ofMachine (r := 2) (o := 0) rfl (by rw [off_zero]; exact hkbuf.2.1)
  have hm : Match env ringS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, known_ptr rfl ha.r13, trivial⟩
      trivial trivial ⟨l32.trans (eval_ptr (i := 2) rfl).symm, trivial⟩
  obtain ⟨hmid, hws, hmiss, hr13, hrdi, hrdx, hrsi, hrcx, hr8, hr9, hkeep, w8, w16⟩ := ok_b4
  refine at_pc hpc (h.block hf hwf (inf hp b4_in_code (by simp [b4])) exit_b4 (fun _ _ ↦ rfl) hm
    hmid (fun w hw ↦ (hws w hw).1) fun st1 hm1 hpc1 hf1 ↦ ?_)
  have hlen := h.kpLen
  have hlt : (v.kp.toList.length.toUInt64.toBitVec).toNat < 37 := by
    rw [toNat_bv_toUInt64 (by omega)]; omega
  have hb : CmpOp.apply .ult .W64 (v.kp.toList.length.toUInt64.toBitVec) 37#64 = true := by
    simp only [CmpOp.apply, low_W64, ult_ofNat (by decide : 37 < 2 ^ 64), decide_eq_true hlt]
  have e8 : reg st1.data .r8 = v.kp.toList.length.toUInt64.toBitVec := by
    rw [reg_eval hm1 hr8]
    change r84.eval env = _
    simp only [r84, Sym.eval, SBool.eval, l20, hb, ite_true]
  have ercx : reg st1.data .rcx = off ba.keccak 8 :=
    (reg_eval hm1 hrcx).trans (rcx4_eval hlt l20 l32)
  have er9 : reg st1.data .r9 = off ba.ring 24 := by
    rw [reg_eval hm1 hr9]
    change (Sym.bin .add .W64 (.lit 24) (.load 1 24 8)).eval env = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l24, off]
    exact BitVec.add_comm _ _
  have ersi := (reg_eval hm1 hrsi).trans ha.rax
  have erdx := (reg_eval hm1 hrdx).trans ha.rdx
  have erdi : reg st1.data .rdi = off (fb m0) 200 := (reg_eval hm1 hrdi).trans (eval_ptr0 200)
  have b1 : Base m0 ba 0 st1.data := ha.base.block hf1 hwf hm1 hmid hmiss (by simp) (by simp) (by simp)
  have s1 := ha.scale.block hwf hm1 hmid (by native_decide) hmiss (by simp) (by simp) (by simp)
  have ha0 : stackArg st1.data 0 = reg m0 .rdx :=
    stackArg_of hf1 (FW.wrote hm1 (by omega) w8 ha.base.w40.load)
  have ha1 : stackArg st1.data 1 = reg m0 .rcx :=
    stackArg_of hf1 (FW.wrote hm1 (by omega) w16 ha.base.w48.load)
  have hle : 336 - 0 + ringClaimWeightStack ≤ basisWEvalStack := stack_le.2.1
  have hpre : RingClaimWeightPre st1.data := by
    refine ⟨h.stackOk_at hf1 (by omega) hle, h.argsOk hf1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e8]; exact Nat.le_of_lt_succ hlt
    · rw [ha1]; exact h.pre.2.2.2.1
    · unfold SliceOk
      rw [ercx, e8, toNat_bv_toUInt64 (by omega)]
      exact h.argIn hf1 (by omega) hle (WhirIn.sub h.keccakIn (by unfold outBytes; omega))
    · rw [er9]; exact h.argIn hf1 (by omega) hle (WhirIn.sub h.ringIn (by native_decide))
    · rw [ha0, ha1]; exact h.argIn hf1 (by omega) hle h.point
    · rw [erdi]; exact h.optOut hf1 hle
    · rw [erdi, ercx, e8, er9, ha0, ha1, toNat_bv_toUInt64 (by omega)]
      exact h.ringGot hf1
  refine Fr.call (c := 0) (Nc := ringClaimWeightStack) (lo := 200) (len := 32)
    (X := NativeRustcVm.InRange (off (fb m0) 200) 32) h.stackOk N_ge (by omega) hle slots_c0 (by omega)
    (fun _ hx ↦ hx.elim) (fun _ hx ↦ .inr hx) hrcw hf1 hpc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hq ↦ by
      rw [erdi] at hq; exact hq.elim Or.inr Or.inl), hq.2.2⟩) fun m2 hf2 hq2 hk2 hcs2 ↦ ?_
  have epl := placementArg_eq (placement_lt h.layout qkeccak) ersi erdx
  have ekp : slice st1.data (reg st1.data .rcx) (reg st1.data .r8) = v.kp := by
    unfold slice
    rw [ercx, e8, toNat_bv_toUInt64 (by omega),
      h.ewsOf_eq hf1 (WhirIn.sub h.keccakIn (o := 8) (by unfold outBytes; omega)) le_rfl,
      NativeRustcVm.ewsOf_of_ewsAt h.keccak.1.2.2, Array.toArray_toList]
  have ecf : arr st1.data (reg st1.data .r9) coeffCount = v.coeffs := by
    unfold arr
    have hcl : v.coeffs.toList.length = coeffCount := h.ring.2.1
    rw [er9, ← hcl, h.ewsOf_eq hf1 (WhirIn.sub h.ringIn (o := 24) (by rw [hcl]; native_decide)) le_rfl,
      NativeRustcVm.ewsOf_of_ewsAt h.ring.2.2, Array.toArray_toList]
  have ex := h.xpt_eq hf1 ha0 ha1
  have hout := hq2.1
  rw [epl, ekp, ecf, ex, erdi] at hout
  rw [show k + b4Offset + b4.length = k + b5Offset from by rw [Nat.add_assoc, b4_next]]
  refine cont _ rfl ⟨b1.call hf2 hk2 (by omega) (.inl (by omega)),
    (hcs2 .rbx rfl).trans ((keeps_reg hm1 hkeep (by simp)).trans ha.rbx),
    (hcs2 .rbp rfl).trans ((keeps_reg hm1 hkeep (by simp)).trans ha.rbp),
    (hcs2 .r12 rfl).trans ((keeps_reg hm1 hkeep (by simp)).trans ha.r12),
    (hcs2 .r13 rfl).trans ((reg_eval hm1 hr13).trans (eval_ptr rfl)),
    (hcs2 .r15 rfl).trans ((keeps_reg hm1 hkeep (by simp)).trans ha.r15),
    s1.call hk2 (by omega) (by omega) (.inl (by omega)), hout⟩

end

end NativeRustcVmX64.Whir.BasisWEval
