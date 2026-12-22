module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.Bus.GkrStep.Calls
import NativeRustcVm.Sumcheck.RoundPoly

/-! Read the three child arrays, keeping the sumcheck's claim and point. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt)
open NativeRustcVm.Sumcheck (readScalars_size)

public section

abbrev arity (m0 : MachineData) := 2 ^ m0.regs.X1.toNat

structure ChildData (m0 : MachineData) (xs h0 h1 h2 : Array EW) (m : MachineData) : Prop where
  size : xs.size + m0.regs.X1.toNat ≤ busPointCap
  xsAt : EWsAt m.dmem (loc m0 32) xs.toList
  c0 : EWsAt m.dmem (loc m0 1544) h0.toList
  c1 : EWsAt m.dmem (loc m0 1640) h1.toList
  c2 : EWsAt m.dmem (loc m0 1736) h2.toList
  sz0 : h0.size = arity m0
  sz1 : h1.size = arity m0
  sz2 : h2.size = arity m0

private theorem xs_le {m0 : MachineData} {xs : Array EW}
    (h : xs.size + m0.regs.X1.toNat ≤ busPointCap) : 32 + 24 * xs.toList.length ≤ 1544 := by
  rw [Array.length_toList]
  unfold busPointCap at h
  omega

structure AtProds [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (c cl : EW) (xs h0 h1 h2 : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  args : Args m0 xs.size m
  claim : ClaimRegs cl m
  xi : EWAt m.dmem (loc m0 1976) c
  dataAt : ChildData m0 xs h0 h1 h2 m
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = gkrFinish m0.regs.X1.toNat c cl xs h0 h1 h2 s

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

theorem ChildData.keep_before {xs h0 h1 h2 : Array EW} {m m' : MachineData} {o n : Nat}
    (h : GkrStepPre a s0 g0 m0) (hd : ChildData m0 xs h0 h1 h2 m) (ho : 1832 ≤ o)
    (hk : LocalKept m0 m m' o n) : ChildData m0 xs h0 h1 h2 m' := by
  have hn : 24 * arity m0 ≤ 96 := arity_le h
  have hx := xs_le hd.size
  have l0 : h0.toList.length = arity m0 := Array.length_toList.trans hd.sz0
  have l1 : h1.toList.length = arity m0 := Array.length_toList.trans hd.sz1
  have l2 : h2.toList.length = arity m0 := Array.length_toList.trans hd.sz2
  refine ⟨hd.size, hk.ews (by omega) (.inl (by omega)) hd.xsAt, ?_, ?_, ?_, hd.sz0, hd.sz1, hd.sz2⟩
  · exact hk.ews (by rw [l0]; omega) (.inl (by rw [l0]; omega)) hd.c0
  · exact hk.ews (by rw [l1]; omega) (.inl (by rw [l1]; omega)) hd.c1
  · exact hk.ews (by rw [l2]; omega) (.inl (by rw [l2]; omega)) hd.c2

omit [Host] in
theorem ClaimRegs.block [Labels] {m m' : MachineData} {cl : EW} {S : SState} {rs : List (BitVec 64 × Nat)}
    (hc : ClaimRegs cl m) (hm : Match (Env.ofMachine m rs) S m')
    (h : [XReg.X26, .X27, .X28].all (fun r ↦ S.reg r == some (.reg r)) = true) : ClaimRegs cl m' :=
  let hk := Bus.KeepRegs.of_block hm h
  ⟨(hk .X28 (by simp)).trans hc.c0, (hk .X27 (by simp)).trans hc.c1, (hk .X26 (by simp)).trans hc.c2⟩

private abbrev ReadSpec (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
    (ReadScalarsPre a s) (ReadScalarsPost a s)

private theorem read_call (h : GkrStepPre a s0 g0 m0) (hrs : ReadSpec a) {s : TState}
    {st : MachineState} {next : Int64} {o : Nat} (ho : o + 96 ≤ 2000)
    (hf : SFr m0 st.data) (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel ∧
      retOf st.data = next)
    (h0 : st.data.regs.X0 = m0.regs.X0) (h1 : st.data.regs.X1.toBitVec = loc m0 o)
    (h2 : st.data.regs.X2.toNat = arity m0) (hts : TStateAt st.data.dmem m0.regs.X0.toBitVec a s)
    (cont : ∀ m', SFr m0 m' → m'.regs.X0 = okWord ((readScalars (arity m0)).run s).isSome →
      (∀ ys s', (readScalars (arity m0)).run s = some (ys, s') →
        EWsAt m'.dmem (loc m0 o) ys.toList ∧ TStateAt m'.dmem m0.regs.X0.toBitVec a s') →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      LocalKept m0 st.data m' o (24 * arity m0) →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) st := by
  have hn : 24 * arity m0 ≤ 96 := arity_le h
  let X := fun q ↦ InRange (loc m0 o) (24 * arity m0) q ∨ InRange m0.regs.X0.toBitVec tstateBytes q
  have cx := ctx h
  have hat := at_ h hf
  refine Fr.callLocal (o := o) (n := 24 * arity m0) (X := X) hf h.1.2.1 le_rs keep_callee
    (slots_lo (by omega)) (by omega) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun ht ↦ .inl (.inl ht)) (hrs s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun q hz ↦ ?_, hq.2.2.2.2⟩)
    fun m' hf' hq hk hs ↦ ?_
  · refine ⟨hf.stackOk h.1 rfl le_rs, cx.rcAt hat le_rs, by rw [h0]; exact hts,
      by rw [h0]; exact cx.tstateOk hat le_rs, ?_⟩
    rw [h0, h1, h2]
    exact cx.outOk hat le_rs (o := o) (by omega)
  · rw [h0, h1, h2] at hz
    exact hz.elim (.inr ∘ .inl) (fun hh ↦ hh.elim (.inr ∘ .inr) .inl)
  · obtain ⟨hr, hv, ht, -, -⟩ := hq
    rw [h2] at hr hv ht
    rw [h1] at hv
    rw [h0] at ht
    exact cont m' hf' hr (fun v s' he ↦ ⟨hv v s' he, ht v s' he⟩) hk (kept_call h hf le_rs (by omega) hs)

private abbrev readPtr (o : Nat) : Sym :=
  if o = 1544 then .ptr 0 1544 else .bin .add .W64 (.reg .X25) (.lit (o - 1544))

private abbrev readFailed (bit : Bool) : SBool :=
  if bit then .not (.bit .W32 (.reg .X0) 0) else .cmp .eq .W32 (.reg .X0) (.lit 0)

private theorem read_step (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) (hrs : ReadSpec a)
    {m : MachineData} {s : TState} {n o j jb je : Nat} {cl : EW} (hlo : 1544 ≤ o) (ho : o + 96 ≤ 2000)
    (hf : SFr m0 m) (ha : Args m0 n m) (hc : ClaimRegs cl m) (ht : TStateAt m.dmem m0.regs.X0.toBitVec a s)
    {D B : List Directive} {S U : SState} {bit : Bool}
    (hinD : D.IsInfixAt code j) (hnD : D ≠ []) (hinB : B.IsInfixAt code jb) (hnB : B ≠ [])
    (hd : j + D.length = jb) (hb : jb + B.length = je)
    (hD : exec D frS = some (S, .call NativeRustcVmArm.Vm.TStateReadScalars.entryLabel))
    (hB : exec B frS = some (U, .cond (readFailed bit) label_14))
    (hDS : S.mem = [] ∧ S.sp = .ptr 0 0) (hBS : U.mem = [] ∧ U.sp = .ptr 0 0)
    (hargs : S.reg .X0 = some (.reg .X21) ∧ S.reg .X1 = some (readPtr o) ∧ S.reg .X2 = some (.reg .X23))
    (hDk : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hBk : [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25].all (fun r ↦ U.reg r == some (.reg r)) = true)
    (hDc : [XReg.X26, .X27, .X28].all (fun r ↦ S.reg r == some (.reg r)) = true)
    (hBc : [XReg.X26, .X27, .X28].all (fun r ↦ U.reg r == some (.reg r)) = true)
    (hfail : (readScalars (arity m0)).run s = none → run0 s0 g0 m0 = none)
    (cont : ∀ v s' m', (readScalars (arity m0)).run s = some (v, s') →
      SFr m0 m' → Args m0 n m' → ClaimRegs cl m' → EWsAt m'.dmem (loc m0 o) v.toList →
      TStateAt m'.dmem m0.regs.X0.toBitVec a s' → LocalKept m0 m m' o (24 * arity m0) →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + je)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + j)⟩ := by
  refine Fr.runBlock h.1 N_ge rfl hf (hinD.trans hp.1 hnD) hD hDS.1 hDS.2 rfl rfl
    fun st hf' hmem hm hpc ↦ ?_
  have e0 : st.data.regs.X0 = m0.regs.X0 := (reg_of hm hargs.1).trans ha.transcript
  have e1 : st.data.regs.X1.toBitVec = loc m0 o := by
    show (st.data.regs.getXReg .X1).toBitVec = _
    rw [hm.regs _ _ hargs.2.1]
    by_cases hz : o = 1544
    · subst o; rfl
    · simp only [readPtr, hz, ↓reduceIte, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [ha.children, add_loc, show 1544 + (o - 1544) = o by omega]
  have e2 : st.data.regs.X2.toNat = arity m0 :=
    (congrArg UInt64.toNat (reg_of hm hargs.2.2)).trans ha.arity
  rw [Nat.add_assoc, hd] at hpc
  refine read_call h hrs ho hf' hpc e0 e1 e2 (hmem.symm ▸ ht) fun m' hf' hr hok hsv hkeep ↦ ?_
  have ka := (ha.block hm hDk).call hsv
  have kc := (hc.block hm hDc).call hsv
  refine Fr.runBlock h.1 N_ge rfl hf' (hinB.trans hp.1 hnB) hB hBS.1 hBS.2 rfl rfl
    fun st' hf'' hmem' hm' hpc' ↦ ?_
  have hcond : (readFailed bit).eval (envF m0 m') = !((readScalars (arity m0)).run s).isSome := by
    cases bit
    · show CmpOp.eq.apply .W32 m'.regs.X0.toBitVec 0 = _
      rw [hr]
      cases ((readScalars (arity m0)).run s).isSome <;> rfl
    · show (!(low .W32 m'.regs.X0.toBitVec).getLsbD 0) = _
      rw [hr, okWord_bit]
  simp only [PcOk, hcond, Nat.add_assoc, hb] at hpc'
  cases he : (readScalars (arity m0)).run s with
  | none =>
    simp only [he, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc'
    exact at_pc (hpc'.trans (hp.label (j := b29Offset) label_14_at)) (fail_spec hp h hf'' (hfail he))
  | some p =>
    obtain ⟨v, s'⟩ := p
    simp only [he, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    obtain ⟨hv, ht'⟩ := hok v s' he
    exact at_pc hpc' (cont v s' _ he hf'' (ka.block hm' hBk) (kc.block hm' hBc)
      (hmem'.symm ▸ hv) (hmem'.symm ▸ ht') fun l bs hl hl' hz ↦
        hmem'.symm ▸ hkeep l bs hl hl' (hmem.symm ▸ hz))

/-- Read the three child arrays in order, or take the common rejection branch. -/
theorem reads_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hrs : ∀ s, Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    {c cl : EW} {xs : Array EW} {s : TState} {m : MachineData}
    (hprods : ∀ p0 p1 p2 s' m', AtProds a s0 g0 m0 c cl xs p0 p1 p2 s' m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + b11Offset)⟩)
    (hi : AtChildren a s0 g0 m0 c cl xs s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have ar : 24 * arity m0 ≤ 96 := arity_le h
  have hx := xs_le hi.size
  refine read_step hp h hrs (o := 1544) (je := b7Offset) (by native_decide) (by native_decide) hi.fr hi.args hi.claim hi.ts
    b5_in_code (by native_decide) b6_in_code (by native_decide) (by native_decide) (by native_decide) run_b5 (bit := true) run_b6
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (fun he ↦ by rw [hi.run, gkrChildren, he]; rfl) fun p0 s1 m1 hr0 hf1 ha1 hc1 hp0 ht1 hk1 ↦ ?_
  have hl0 : p0.toList.length = arity m0 := Array.length_toList.trans (readScalars_size hr0)
  refine read_step hp h hrs (o := 1640) (je := b9Offset) (by native_decide) (by native_decide) hf1 ha1 hc1 ht1
    b7_in_code (by native_decide) b8_in_code (by native_decide) (by native_decide) (by native_decide) run_b7 (bit := false) run_b8
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (fun he ↦ by rw [hi.run, gkrChildren, hr0, Option.bind_some, he]; rfl)
    fun p1 s2 m2 hr1 hf2 ha2 hc2 hp1 ht2 hk2 ↦ ?_
  have hl1 : p1.toList.length = arity m0 := Array.length_toList.trans (readScalars_size hr1)
  refine read_step hp h hrs (o := 1736) (je := b11Offset) (by native_decide) (by native_decide) hf2 ha2 hc2 ht2
    b9_in_code (by native_decide) b10_in_code (by native_decide) (by native_decide) (by native_decide) run_b9 (bit := false) run_b10
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (fun he ↦ by rw [hi.run, gkrChildren, hr0, Option.bind_some, hr1, Option.bind_some, he]; rfl)
    fun p2 s3 m3 hr2 hf3 ha3 hc3 hp2 ht3 hk3 ↦ ?_
  have xi := hk3.ew (by native_decide) (.inr (by omega))
    (hk2.ew (by native_decide) (.inr (by omega)) (hk1.ew (by native_decide) (.inr (by omega)) hi.xi))
  have xsAt := hk3.ews (by omega) (.inl (by omega))
    (hk2.ews (by omega) (.inl (by omega)) (hk1.ews (by omega) (.inl (by omega)) hi.xsAt))
  have p0At := hk3.ews (by rw [hl0]; omega) (.inl (by rw [hl0]; omega))
    (hk2.ews (by rw [hl0]; omega) (.inl (by rw [hl0]; omega)) hp0)
  have p1At := hk3.ews (by rw [hl1]; omega) (.inl (by rw [hl1]; omega)) hp1
  exact hprods p0 p1 p2 s3 m3 ⟨hf3, ha3, hc3, xi,
    ⟨hi.size, xsAt, p0At, p1At, hp2, readScalars_size hr0, readScalars_size hr1, readScalars_size hr2⟩, ht3,
    by rw [hi.run, gkrChildren, hr0, Option.bind_some, hr1, Option.bind_some, hr2, Option.bind_some]⟩

end
end NativeRustcVmArm.Bus.GkrStep
