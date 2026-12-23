module

public import NativeRustcVmArm.Tables.PublicInputPhase.Limb0

/-! Append the two interpolated limbs and the read-only zero, taking the common exit on failure. -/

namespace NativeRustcVmArm.Tables.PublicInputPhase

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PublicInputPhase
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Layout (claimsBytes ClaimsWAt claimCap)
open LeanVM.Protocol.Verifier (memory0 memory1 memory2)

set_option linter.concreteInstances false

private abbrev colOf (limb : Option Bool) : Nat := match limb with
  | some second => limbIndex second
  | none => 2

private abbrev valOf (pub : Vector UInt64 4) (ch : EW) (limb : Option Bool) : EW := match limb with
  | some second => limbValue pub ch (limbIndex second)
  | none => 0

private abbrev valAddr [Labels] (m0 : MachineData) (limb : Option Bool) : BitVec 64 := match limb with
  | some _ => base m0 896 + 776#64
  | none => rodataAddr .zero

private abbrev valSym (limb : Option Bool) : Sym := match limb with
  | some _ => .ptr 0 776
  | none => .label zeroLabel

private abbrev pushBlock (limb : Option Bool) : List Directive := match limb with
  | some false => b5
  | some true => b8
  | none => b10

private abbrev pushAt (limb : Option Bool) : Nat := match limb with
  | some second => pushOffset second
  | none => b10Offset

private abbrev afterPush (limb : Option Bool) : Nat := match limb with
  | some false => b6Offset
  | some true => b9Offset
  | none => b11Offset

private abbrev branchBlock (second : Bool) : List Directive := if second then b9 else b6
private abbrev nextLimb (second : Bool) : Nat := if second then b10Offset else b7Offset

section
variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {L : LayoutW}
  {pub : Vector UInt64 4} {cs cur : Array ColumnClaimW} {m0 : MachineData}

private theorem push_here (hp : Placed code k) (hpre : PublicInputPhasePre a s L pub cs m0)
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    (limb : Option Bool) {m : MachineData} (hi : Body a s L cur m0 m)
    (hv : NativeRustcVm.EWAt m.dmem (valAddr m0 limb) (valOf pub s.sponge.squeeze.1 limb))
    (hch : NativeRustcVm.EWAt m.dmem (base m0 896 + 8#64) s.sponge.squeeze.1)
    (hpt : Bus.FrameWords m.dmem (base m0 896) (ptWords s.sponge.squeeze.1))
    (cont : ∀ m', Fr (reb m0 m.dmem) 896 N slots keep
      (fun q ↦ InRange m0.regs.X3.toBitVec claimsBytes q) m' →
      (if cur.size < claimCap then m'.regs.X0 = 1 ∧ ClaimsWAt m'.dmem m0.regs.X3.toBitVec
        (cur.push ⟨colOf limb, pt s.sponge.squeeze.1 (vcOf L), valOf pub s.sponge.squeeze.1 limb⟩)
        else m'.regs.X0 = 0) →
      Args m0 L m' →
      TStateAt m'.dmem m0.regs.X0.toBitVec a {s with sponge := s.sponge.squeeze.2} →
      NativeRustcVm.EWAt m'.dmem (base m0 896 + 8#64) s.sponge.squeeze.1 →
      Bus.FrameWords m'.dmem (base m0 896) (ptWords s.sponge.squeeze.1) →
      Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m', Host.addrOf (k + afterPush limb)⟩) :
    Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m, Host.addrOf (k + pushAt limb)⟩ := by
  obtain ⟨hS, -, -, htok, hco, -, -, -, hn, -, -, hro, -, hcr⟩ := hpre
  have hS1 := StackOk.rebase hS hi.kept
  have hcR : Readable (reb m0 m.dmem) m0.regs.X3.toBitVec claimsBytes :=
    ⟨fun i h ↦ hi.kept _ (hco.1 i h), hco.2.1⟩
  have hap := apart_frame hS.2.1 le_N hco.2.2.2.2.1
  have hF := base_noWrap (m0 := m0) (F := 896) (le_trans le_N hS.2.1)
  have hin : (pushBlock limb).IsInfixAt Host.prog (k + pushAt limb) := by
    rcases limb with _ | (_ | _)
    · exact b10_in_code.trans hp.1 (by simp [b10])
    · exact b5_in_code.trans hp.1 (by simp [b5])
    · exact b8_in_code.trans hp.1 (by simp [b8])
  have hex : exec (pushBlock limb) sF = some (Bus.after (pushBlock limb) sF,
      .call NativeRustcVmArm.Vm.PushClaim.entryLabel) := by
    rcases limb with _ | (_ | _)
    · exact Bus.after_eq run_b10 ▸ run_b10
    · exact Bus.after_eq run_b5 ▸ run_b5
    · exact Bus.after_eq run_b8 ▸ run_b8
  have hnext : k + pushAt limb + (pushBlock limb).length = k + afterPush limb := by
    rcases limb with _ | (_ | _) <;> rfl
  have hr : PushOk (Bus.after (pushBlock limb) sF) (colOf limb) (valSym limb) := by
    rcases limb with _ | (_ | _)
    · exact ok_b10
    · exact ok_b5
    · exact ok_b8
  refine Bus.Gkr.Fr.runBlock hS1 le_N rfl hi.fr hin hex (by rcases limb with _ | (_ | _) <;> native_decide)
    (by rcases limb with _ | (_ | _) <;> native_decide) (by rcases limb with _ | (_ | _) <;> native_decide) (by native_decide)
    fun st hf hd hm hpc ↦ ?_
  rw [hnext] at hpc
  have h0 : st.data.regs.X0.toBitVec = m0.regs.X3.toBitVec := by
    exact congrArg UInt64.toBitVec ((Bus.Gkr.reg_of hm (hr (.X0, .reg .X19) (by simp))).trans hi.args.x19)
  have h1 : st.data.regs.X1.toNat = colOf limb := by
    change (st.data.regs.getXReg .X1).toBitVec.toNat = _
    rw [Bus.Gkr.reg_lit hm (hr (.X1, .lit (colOf limb)) (by simp)), BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rcases limb with _ | (_ | _) <;> native_decide
  have h2 : st.data.regs.X2.toBitVec = base m0 896 + 32#64 := by
    rw [show st.data.regs.X2 = st.data.regs.getXReg .X2 from rfl,
      hm.regs .X2 _ (hr (.X2, .ptr 0 32) (by simp)), eval_ptr0]
    rfl
  have h3 : st.data.regs.X3.toNat = max (vcOf L) 1 :=
    (congrArg UInt64.toNat (Bus.Gkr.reg_of hm (hr (.X3, .reg .X20) (by simp)))).trans hi.args.x20
  have h4 : st.data.regs.X4.toBitVec = valAddr m0 limb := by
    rw [show st.data.regs.X4 = st.data.regs.getXReg .X4 from rfl, hm.regs .X4 _ (hr (.X4, valSym limb) (by simp))]
    cases limb
    · rfl
    · rw [eval_ptr0]; rfl
  have hread : Readable st.data (valAddr m0 limb) 24 ∧ OffStack st.data (valAddr m0 limb) 24 pushClaimStack ∧
      Apart m0.regs.X3.toBitVec claimsBytes (valAddr m0 limb) 24 := by
    cases limb with
    | none =>
      exact ⟨⟨by rw [hd]; exact hv.mapped, hro.noWrap .zero⟩,
        Bus.Fr.offStack hf hS1 (hro.apart .zero) le_push, hcr .zero⟩
    | some second =>
      obtain ⟨hR, hO⟩ := Bus.local_ok (o := 776) (n := 24) hS1 le_push (by native_decide) hf.kept hf.sp
      refine ⟨hR, hO, ?_⟩
      have hn := m0.regs.SP.toNat_lt
      have hb := base_toNat (m0 := m0) (F := 896) (le_trans le_N hS.2.1)
      have e : (base m0 896 + 776#64).toNat = (base m0 896).toNat + 776 :=
        NativeRustcVm.toNat_add_ofNat (by omega)
      change Apart m0.regs.X3.toBitVec claimsBytes (base m0 896 + 776#64) 24
      exact NativeRustcVm.Apart.mono hap (Nat.le_refl _) (Nat.le_refl _) (by omega) (by omega)
  refine push_call hpush hS1 hcR hco.2.2.2.2.1 hf hpc h0 h1 h2 h3 hn h4 hread.1 hread.2.1 hread.2.2
    (by rw [hd]; exact hi.claims) (by rw [hd]; exact hv) (by rw [hd]; exact hpt)
    fun m' hf' hq hcs hpt' hs ↦ ?_
  refine cont m' hf' hq ⟨?_, ?_, ?_⟩ (tstate_fr hf' hS1 htok (out_not_ts hi.ts hco) hi.ts) ?_ hpt'
  · rw [hcs .X19 rfl, Bus.Gkr.reg_of hm (hr (.X19, .reg .X19) (by simp)), hi.args.x19]
  · rw [hcs .X20 rfl, Bus.Gkr.reg_of hm (hr (.X20, .reg .X20) (by simp)), hi.args.x20]
  · rw [hcs .X21 rfl, Bus.Gkr.reg_of hm (hr (.X21, .reg .X21) (by simp)), hi.args.x21]
  · refine Bus.Gkr.keep_frame hf.sp (le_trans le_push hS.2.1) hs
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) (fun i hi' hq' ↦ ?_) (by rw [hd]; exact hch)
    rw [NativeRustcVm.length_ewBytes] at hi'
    exact NativeRustcVm.Apart.not_inRange hap hco.2.1 hF hq'
      (NativeRustcVm.inRange_add (by omega) (by omega))

private theorem push_limb (hp : Placed code k) (hpre : PublicInputPhasePre a s L pub cs m0)
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    (second : Bool) (hc : cur.size = cs.size + limbIndex second) {m : MachineData}
    (hi : Body a s L cur m0 m)
    (hv : NativeRustcVm.EWAt m.dmem (base m0 896 + 776#64) (limbValue pub s.sponge.squeeze.1 (limbIndex second)))
    (hch : NativeRustcVm.EWAt m.dmem (base m0 896 + 8#64) s.sponge.squeeze.1)
    (hpt : Bus.FrameWords m.dmem (base m0 896) (ptWords s.sponge.squeeze.1))
    (cont : ∀ m', Body a s L (cur.push ⟨limbIndex second, pt s.sponge.squeeze.1 (vcOf L),
        limbValue pub s.sponge.squeeze.1 (limbIndex second)⟩) m0 m' →
      NativeRustcVm.EWAt m'.dmem (base m0 896 + 8#64) s.sponge.squeeze.1 →
      Bus.FrameWords m'.dmem (base m0 896) (ptWords s.sponge.squeeze.1) →
      Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m', Host.addrOf (k + nextLimb second)⟩) :
    Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m, Host.addrOf (k + pushOffset second)⟩ := by
  have hS := hpre.1
  refine push_here hp hpre hpush (.some second) hi hv hch hpt fun m' hf hq hargs hts hch' hpt' ↦ ?_
  have hin : (branchBlock second).IsInfixAt Host.prog (k + afterPush (.some second)) := by
    cases second
    · exact b6_in_code.trans hp.1 (by simp [b6])
    · exact b9_in_code.trans hp.1 (by simp [b9])
  have hs : exec (branchBlock second) sF = some (Bus.after (branchBlock second) sF,
      .cond (.cmp .eq .W32 (.reg .X0) (.lit 0)) NativeRustcVmArm.Vm.PublicInputPhase.label_4) := by
    cases second
    · exact Bus.after_eq run_b6 ▸ run_b6
    · exact Bus.after_eq run_b9 ▸ run_b9
  have hx : m'.regs.X0 = okWord (decide (cur.size < claimCap)) := by
    by_cases h : cur.size < claimCap <;> simp only [h, ite_true, ite_false, decide_true, decide_false] at hq ⊢
    · exact hq.1
    · exact hq
  refine branch_push (pub := pub) (cs := cs) hS hi.kept hf hin hs (by cases second <;> native_decide)
    (by cases second <;> native_decide) (by cases second <;> native_decide) (by cases second <;> native_decide) hx
    fun st hf' hd hr hpc ↦ ?_
  by_cases hfit : cur.size < claimCap
  · have hnext : k + afterPush (.some second) + (branchBlock second).length = k + nextLimb second := by
      cases second <;> rfl
    rw [ite_eq_left hfit, hnext] at hpc
    refine Bus.Gkr.at_pc hpc (cont st.data ⟨Fr.rebase (m0 := reb m0 m.dmem) hf', ⟨?_, ?_, ?_⟩, ?_, ?_,
      fun p h ↦ hf'.kept p (hi.kept p h), extend_same hi.same hf'.same⟩
      (by rw [hd]; exact hch') (by rw [hd]; exact hpt'))
    · rw [hr .X19 (by simp), hargs.x19]
    · rw [hr .X20 (by simp), hargs.x20]
    · rw [hr .X21 (by simp), hargs.x21]
    · rw [ite_eq_left hfit] at hq
      rw [hd]; exact hq.2
    · rw [hd]; exact hts
  · rw [ite_eq_right hfit] at hpc hq
    have hno : ¬cs.size + 3 ≤ claimCap := by cases second <;> simp only [limbIndex, Bool.false_eq_true, ite_false, ite_true] at hc <;> omega
    refine Bus.Gkr.at_pc (hpc.trans (hp.label label_4_at))
      (exit11 hp hS hf' hi.kept hi.same ?_ (fun h ↦ (hno h).elim) (by rw [hd]; exact hts))
    rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl, hr .X0 (by simp),
      show m'.regs.getXReg .X0 = m'.regs.X0 from rfl, hq]
    simp [hno, okWord]

/-- The two interpolants and the zero are appended in column order. -/
public theorem append_claims (hp : Placed code k) (hpre : PublicInputPhasePre a s L pub cs m0)
    (hmle : Spec (Labels.label NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hpush : ∀ cs, Spec (Labels.label NativeRustcVmArm.Vm.PushClaim.entryLabel) (PushClaimPre cs) (PushClaimPost cs))
    {m : MachineData} (hi : Body a s L cs m0 m)
    (hch : NativeRustcVm.EWAt m.dmem (base m0 896 + 8#64) s.sponge.squeeze.1)
    (hpt : Bus.FrameWords m.dmem (base m0 896) ptTail) :
    Eventually (step1 Host.exe) (Goal a s L pub cs m0) ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  refine interpolate hp hpre hmle false hi hch hpt fun m1 h1 hc1 hp1 hv1 ↦ ?_
  refine push_limb hp hpre hpush false (by simp) h1 hv1 hc1 hp1 fun m2 h2 hc2 hp2 ↦ ?_
  refine interpolate hp hpre hmle true h2 hc2 hp2 fun m3 h3 hc3 hp3 hv3 ↦ ?_
  refine push_limb hp hpre hpush true (by simp) h3 hv3 hc3 hp3 fun m4 h4 hc4 hp4 ↦ ?_
  have hpre' := hpre
  obtain ⟨hS, -, hts, -, hco, -, -, -, -, -, -, hro, htr, hcr⟩ := hpre'
  have hz0 : NativeRustcVm.EWAt m0.dmem (rodataAddr .zero) (0 : EW) := hro.bytesAt .zero
  have hz : NativeRustcVm.EWAt m4.dmem (rodataAddr .zero) (0 : EW) :=
    NativeRustcVm.Layout.EWAt.of_same hz0 (input_same hS h4.same (hro.noWrap .zero) (hro.apart .zero)
      (htr .zero).symm hts.footprint.1.2 (hcr .zero).symm hco.2.1) (by native_decide)
  refine push_here hp hpre hpush none h4 hz hc4 hp4 fun m5 hf hq _ hts' _ _ ↦ ?_
  have happ (x y z : ColumnClaimW) : ((cs.push x).push y).push z = cs ++ #[x, y, z] := by
    apply Array.toList_inj.mp
    simp
  refine exit11 hp hS hf h4.kept h4.same ?_ ?_ hts'
  · by_cases hfit : cs.size + 3 ≤ claimCap
    · simp only [Array.size_push] at hq
      rw [ite_eq_left (show cs.size + 1 + 1 < claimCap by omega)] at hq
      simpa [hfit, okWord] using hq.1
    · simp only [Array.size_push] at hq
      rw [ite_eq_right (show ¬cs.size + 1 + 1 < claimCap by omega)] at hq
      simpa [hfit, okWord] using hq
  · intro hfit
    simp only [Array.size_push] at hq
    rw [ite_eq_left (show cs.size + 1 + 1 < claimCap by omega)] at hq
    rw [happ] at hq
    exact hq.2

end

end NativeRustcVmArm.Tables.PublicInputPhase
