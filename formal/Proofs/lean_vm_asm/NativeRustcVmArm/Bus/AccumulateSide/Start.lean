module

public import NativeRustcVmArm.Bus.AccumulateSide.StartOnes

/-! The second, third and fourth products of the framework's known sum. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout NativeVm.Model
open NativeRustcVm (EWAt WordAt wordOf)
open NativeRustcVm.Bus.AccumulateSide

@[expose] public section

abbrev knownRestCarry := knownCarry ++ [(.reg .X29, 17)] ++ knownBeta ++ knownRegs
abbrev knownPlacement : List (Sym × Nat) := [(.reg .X8, 46), (.reg .X10, 47)]

def knownPay (SL : BusLayoutW) (m0 : MachineData) (j : Nat) : Nat → UInt64
  | 43 => (fpv m0 j).c0 | 44 => (fpv m0 j).c1 | 45 => (fpv m0 j).c2
  | 46 => (SL.framework.getD j default).variableCount.toUInt64
  | 47 => (SL.framework.getD j default).index.toUInt64
  | 48 => (kn SL m0 (j + 1)).c0 | 49 => (kn SL m0 (j + 1)).c1 | 50 => (kn SL m0 (j + 1)).c2
  | i => knownValues SL m0 j i

end

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
private theorem placementNat {j : Nat} (hj : j < SL.framework.size) :
    SL.framework.getD j default = SL.framework[j] := by
  simp [Array.getD_eq_getD_getElem?, hj]

private theorem keepLayoutPtr {m : MachineData} {V : Nat → UInt64} {D : List (Sym × Nat)}
    {rs : List (BitVec 64 × Nat)} (hf : Holds (rs0 m0) V D m)
    (hr : D.all (fun loc ↦ loc0 loc.1) = true)
    (hb : rs = fwRegions m0) (hV : V 18 = sv m0 18) :
    Holds rs V (D ++ [(.ptr 1 0, 18)]) m := by
  subst rs
  refine Holds.append (Holds.reg0 hf hr rfl) ?_
  intro p hp
  have hw := List.mem_singleton.mp hp
  subst p
  unfold tval
  rw [hV]
  simp only [Sym.eval, Env.base_ofMachine_eq, fwRegions, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  change UInt64.ofBitVec (m0.regs.X7.toBitVec + 16#64) = m0.regs.X7 + 16
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_add]
  rfl

/-- Read one framework placement; the fingerprint base is not read at the same time. -/
private theorem loadKnownPlace (h : Pre L rows bl Fm SL m0) {m : MachineData} {i j : Nat}
    {ds : List Directive} {S : SState} (hp : ds.IsInfixAt Host.prog i)
    (hr : exec ds sW = some (S, .fall)) (hsp : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (h8 : S.reg .X8 = some (.load 1 (16 * j) 8))
    (h10 : S.reg .X10 = some (.load 1 (16 * j + 8) 8))
    (hj : j < SL.framework.size) {D : List (Sym × Nat)} (hf : St m0 (knownValues SL m0 j) D m)
    (hD : D.all (fun loc ↦ loc0 loc.1) = true) (hidx : ∀ p ∈ D, p.2 < 43)
    (htrack : trackOk [368, 64] S (D ++ [(.ptr 1 0, 18)]) D = true)
    (hptr : m.regs.X26 = sv m0 18) (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm)
    {R : MachineState → Prop}
    (cont : ∀ st, St m0 (knownPay SL m0 j) (D ++ knownPlacement) st →
      FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hd0 : Holds (rs0 m0) (knownPay SL m0 j) D m := by
    refine Holds.congrV hf.hd fun p hp ↦ ?_
    have := hidx p hp
    unfold knownPay
    split <;> first | omega | rfl
  have hd := keepLayoutPtr hd0 hD rfl rfl
  have hwf := wfFramework h hf.fr.kept
  have hm := matchFramework h.stack hf.fr.sp hptr
  have ⟨hv, hi⟩ := frameworkWords h hf.fr hj
  obtain ⟨hvb, hib, _⟩ := fw_p h hj
  refine St.run h.stack (A := 0) (rs := [(fwAddress m0, 64)]) (sz := [368, 64]) rfl
    hp hr hf.fr hd hwf hm hsp hw (D' := D) (E := knownPlacement)
    (by rw [List.all_append, hD]; rfl) htrack ?_
    fun st hm' hpc hf' ↦ ?_
  · intro st hm' p hp
    simp only [knownPlacement, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · rw [tval_reg_of hm' h8]
      apply UInt64.toNat_inj.mp
      change ((Sym.load 1 (16 * j) 8).eval (Env.ofMachine m (fwRegions m0))).toNat =
        (SL.framework.getD j default).variableCount.toUInt64.toNat
      rw [hv, placementNat hj, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hvb]
    · rw [tval_reg_of hm' h10]
      apply UInt64.toNat_inj.mp
      change ((Sym.load 1 (16 * j + 8) 8).eval (Env.ofMachine m (fwRegions m0))).toNat =
        (SL.framework.getD j default).index.toUInt64.toNat
      rw [hi, placementNat hj, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hib]
  · exact Gkr.at_pc hpc (cont st.data hf' (keep_forms h (frameworkWrites h.stack hm' hwf hw) hG))

abbrev fpBase (m0 : MachineData) : BitVec 64 := (stackArg m0 0).toBitVec
abbrev fpRegions (m0 : MachineData) (j : Nat) : List (BitVec 64 × Nat) :=
  [(base m0 F, F), (fpBase m0, 24 * (j + 1))]

/-- The selected prefix of fingerprints is mapped and distinct from the frame. -/
private theorem wfFingerprints (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {j : Nat} (hj : j < nA m0) :
    (Env.ofMachine m (fpRegions m0 j)).WF := by
  have hp : (fpBase m0, 24 * nA m0) ∈ inputs m0 bl.length := by
    have hn : (stackArg m0 8).toNat ≠ 0 := by change nA m0 ≠ 0; omega
    simp [inputs, hn]
  have he := (h.inputOk _ hp).1
  have hn : 24 * (j + 1) ≤ 24 * nA m0 := by omega
  refine Bus.wf_frame2 h.stack (show F ≤ N by decide) hf.kept ⟨?_, ?_⟩ ?_
  · intro i hi; exact he.1.1 i (by change i < 24 * nA m0; omega)
  · exact NativeRustcVm.NoWrap.mono he.1.2 hn
  · have hs := he.2
    change (fpBase m0).toNat + 24 * nA m0 ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + N ≤ (fpBase m0).toNat at hs
    change (fpBase m0).toNat + 24 * (j + 1) ≤ (stackBelow m0 N).toNat ∨
      (stackBelow m0 N).toNat + N ≤ (fpBase m0).toNat
    omega

private theorem fpWord (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {j o : Nat} (hj : j < nA m0) (ho : o + 8 ≤ 24 * (j + 1)) :
    (Sym.load 1 o 8).eval (Env.ofMachine m (fpRegions m0 j)) =
      (wordOf m0.dmem (fpBase m0 + BitVec.ofNat 64 o)).toBitVec := by
  have hp : (fpBase m0, 24 * nA m0) ∈ inputs m0 bl.length := by
    have hn : (stackArg m0 8).toNat ≠ 0 := by change nA m0 ≠ 0; omega
    simp [inputs, hn]
  rw [Bus.load_r1, word_in h hf hp (by omega)]

private abbrev fpInitial (j : Nat) : SState :=
  init [(368, true), (24 * (j + 1), false)] (.ptr 0 0) [(.X27, .ptr 1 0)]

/-- Read the fingerprint and call the selector on the already-loaded placement. -/
private theorem knownSelect (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    {m : MachineData} {i j : Nat} {ds : List Directive} {S : SState}
    (hp : ds.IsInfixAt Host.prog i)
    (hr : exec ds (fpInitial j) = some (S, .call NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel))
    (hsp : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (h0 : S.reg .X0 = some (.ptr 0 200))
    (h1 : S.reg .X1 = some (selectorCount (.reg .X19) (.reg .X8)))
    (h2 : S.reg .X2 = some (selectorIndex (.reg .X10) (.reg .X8)))
    (h3 : S.reg .X3 = some (selectorSuffix (.reg .X19) (.load 0 112 8) (.reg .X8)))
    (h4 : S.reg .X4 = some (selectorCount (.reg .X19) (.reg .X8)))
    {r0 r1 r2 : XReg}
    (hfp0 : S.reg r0 = some (.load 1 (24 * j) 8))
    (hfp1 : S.reg r1 = some (.load 1 (24 * j + 8) 8))
    (hfp2 : S.reg r2 = some (.load 1 (24 * j + 16) 8))
    (hj : j < cK SL m0) {D E : List (Sym × Nat)}
    (hf : St m0 (knownPay SL m0 j) (D ++ knownPlacement) m)
    (hfptr : m.regs.X27 = stackArg m0 0) (hlen : m.regs.X19 = stackArg m0 48)
    (hpt : (.load 0 112 8, 13) ∈ D)
    (hD : (D ++ knownPlacement).all (fun loc ↦ loc0 loc.1) = true)
    (hE : E.all (fun loc ↦ loc0 loc.1) = true)
    (htrack : trackOk [368, 24 * (j + 1)] S ((D ++ knownPlacement) ++ [(.ptr 1 0, 8)]) E = true)
    (hcall : (E ++ [(Sym.reg r0, 43), (Sym.reg r1, 44), (Sym.reg r2, 45)]).all
      (fun loc ↦ callOk 200 24 loc.1) = true)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ st, St m0 (knownPay SL m0 j) (E ++ [(.reg r0, 43), (.reg r1, 44), (.reg r2, 45)]) st →
      EWAt st.dmem (frameWord m0 200) (sel SL m0 j) → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hjf : j < SL.framework.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left ..)
  have hjn : j < nA m0 := Nat.lt_of_lt_of_le hj (Nat.min_le_right ..)
  have hwf := wfFingerprints h hf.fr hjn
  have hm : Match (Env.ofMachine m (fpRegions m0 j)) (fpInitial j) m := by
    change (m.regs.getXReg .X27) = stackArg m0 0 at hfptr
    have ht := Bus.match_frame2 (r := .X27) (n := 24 * (j + 1)) h.stack (show F ≤ N by decide)
      rfl hf.fr.sp
    rwa [hfptr] at ht
  let rs := fpRegions m0 j
  have ha := St.lift hf hD 0 [(fpBase m0, 24 * (j + 1))]
  have hd : Holds rs (knownPay SL m0 j) ((D ++ knownPlacement) ++ [(.ptr 1 0, 8)]) m := by
    refine Holds.append ha ?_
    intro p hp
    have hp' := List.mem_singleton.mp hp
    subst p
    simp only [tval, Sym.eval, Env.base_ofMachine_eq, rs, fpRegions, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, UInt64.ofBitVec_toBitVec]
    rfl
  refine St.run h.stack (A := 0) (rs := [(fpBase m0, 24 * (j + 1))]) (sz := [368, 24 * (j + 1)]) rfl
    hp hr hf.fr hd hwf hm hsp hw (D' := E) (E := [(.reg r0, 43), (.reg r1, 44), (.reg r2, 45)])
    (by rw [List.all_append, hE]; rfl) htrack ?_
    fun st hm' hpc hst ↦ ?_
  · intro st hm' p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [tval_reg_of hm' hfp0, fpWord h hf.fr hjn (by omega), UInt64.ofBitVec_toBitVec, fp_c0 hjn]
      rfl
    · rw [tval_reg_of hm' hfp1, fpWord h hf.fr hjn (by omega), UInt64.ofBitVec_toBitVec, fp_c1 hjn]
      rfl
    · rw [tval_reg_of hm' hfp2, fpWord h hf.fr hjn (by omega), UInt64.ofBitVec_toBitVec, fp_c2 hjn]
      rfl
  · have ⟨hvs, his, _⟩ := fw_p h hjf
    have hn' : ((Sym.reg .X19).eval (Env.ofMachine m rs)).toNat = (stackArg m0 48).toNat := by
      change m.regs.X19.toNat = _
      rw [hlen]
    have hpa : (Sym.load 0 112 8).eval (Env.ofMachine m rs) = (stackArg m0 40).toBitVec :=
      slotBits ha (s := .load 0 112 8) (i := 13) (List.mem_append_left _ hpt)
    have hvar : ((Sym.reg .X8).eval (Env.ofMachine m rs)).toNat = (SL.framework[j]'hjf).variableCount := by
      rw [slotBits ha (s := .reg .X8) (i := 46) (List.mem_append_right _ (by decide)), UInt64.toNat_toBitVec]
      change (SL.framework.getD j default).variableCount.toUInt64.toNat = _
      rw [placementNat hjf, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hvs]
    have hind : ((Sym.reg .X10).eval (Env.ofMachine m rs)).toNat = (SL.framework[j]'hjf).index := by
      rw [slotBits ha (s := .reg .X10) (i := 47) (List.mem_append_right _ (by decide)), UInt64.toNat_toBitVec]
      change (SL.framework.getD j default).index.toUInt64.toNat = _
      rw [placementNat hjf, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' his]
    have hout : st.data.regs.X0.toBitVec = frameWord m0 200 := hm'.regs .X0 _ h0
    have hargs := selectorArgs hm' hn' hpa hvar hind hout h1 h2 h3 h4
    refine St.eqLocalFrame h he hst (o := 200) (by decide) (SL.framework[j]'hjf) hcall hpc
      hargs.out hargs.count hargs.index hargs.point hargs.length fun m' hf' hv hc ↦ ?_
    have hG1 := keep_forms h (frameworkWrites h.stack hm' hwf hw) hG
    have hG2 := keep_forms h (sameLocalCall h.stack hst.fr.sp le_ee (by decide) hc) hG1
    exact cont m' hf' (by simpa [sel, fsel, placementNat hjf] using hv) hG2

private def betaPlus (o : Nat) (r : XReg) : Sym := .bin .eor .W64 (.load 0 o 8) (.reg r)

/-- Multiply a selector by its affine fingerprint term, using the three local EWs. -/
private theorem knownMul (h : Pre L rows bl Fm SL m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} {i j : Nat} {ds : List Directive} {S : SState}
    (hp : ds.IsInfixAt Host.prog i)
    (hr : exec ds sF = some (S, .call NativeRustcVmArm.Vm.EWMul.entryLabel))
    (hsp : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (h0 : S.reg .X0 = some (.ptr 0 176)) (h1 : S.reg .X1 = some (.ptr 0 200))
    (h2 : S.reg .X2 = some (.ptr 0 224))
    {r0 r1 r2 : XReg} {D E : List (Sym × Nat)}
    (hf : St m0 (knownPay SL m0 j) (D ++ [(.reg r0, 43), (.reg r1, 44), (.reg r2, 45)]) m)
    (hb : ∀ p ∈ knownBeta, p ∈ D)
    (hE : E.all (fun loc ↦ loc0 loc.1) = true)
    (htrack : trackOk [368] S (D ++ [(.reg r0, 43), (.reg r1, 44), (.reg r2, 45)]) E = true)
    (hcall : E.all (fun loc ↦ callOk 176 24 loc.1) = true)
    (hwr0 : ∀ q < 8, findWrite 0 (224 + q) S.mem = some (betaPlus 88 r0, q))
    (hwr1 : ∀ q < 8, findWrite 0 (232 + q) S.mem = some (betaPlus 80 r1, q))
    (hwr2 : ∀ q < 8, findWrite 0 (240 + q) S.mem = some (betaPlus 120 r2, q))
    (hkeep : ∀ q < 24, findWrite 0 (200 + q) S.mem = none)
    (hx : EWAt m.dmem (frameWord m0 200) (sel SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ st, St m0 (knownPay SL m0 j) E st →
      EWAt st.dmem (frameWord m0 176) (term SL m0 j) → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (i + ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by decide) (by decide) hf.fr.sp
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl hp hr hf.fr hf.hd hwf hm hsp hw
    (D' := E) (E := []) (by simpa only [List.append_nil] using hE) htrack
    (fun _ _ _ hp ↦ nomatch hp) fun st hm' hpc hst ↦ ?_
  have hst' : St m0 (knownPay SL m0 j) E st.data := by simpa only [List.append_nil] using hst
  have h0' : st.data.regs.X0.toBitVec = frameWord m0 176 := hm'.regs .X0 _ h0
  have h1' : st.data.regs.X1.toBitVec = frameWord m0 200 := hm'.regs .X1 _ h1
  have h2' : st.data.regs.X2.toBitVec = frameWord m0 224 := hm'.regs .X2 _ h2
  have hx' : EWAt st.data.dmem (frameWord m0 200) (sel SL m0 j) := by
    obtain ⟨hx0, hx1, hx2⟩ := NativeRustcVm.ewAt_iff.mp hx
    rw [NativeRustcVm.ewAt_iff]
    have he1 : frameWord m0 200 + 8#64 = frameWord m0 208 := NativeRustcVm.addr_add_add ..
    have he2 : frameWord m0 200 + 16#64 = frameWord m0 216 := NativeRustcVm.addr_add_add ..
    rw [he1] at hx1 ⊢
    rw [he2] at hx2 ⊢
    exact ⟨Bus.wordAt_keep hm' (o := 200) rfl (by decide) (fun q hq ↦ hkeep q (by omega)) hx0,
      Bus.wordAt_keep hm' (r := 0) (o := 208) (sz := 368) rfl (by decide)
        (fun q hq ↦ by rw [show 208 + q = 200 + (8 + q) by omega]; exact hkeep _ (by omega)) hx1,
      Bus.wordAt_keep hm' (r := 0) (o := 216) (sz := 368) rfl (by decide)
        (fun q hq ↦ by rw [show 216 + q = 200 + (16 + q) by omega]; exact hkeep _ (by omega)) hx2⟩
  have hy : EWAt st.data.dmem (frameWord m0 224) (betaA m0 + fpv m0 j) := by
    rw [NativeRustcVm.ewAt_iff]
    have hh0 := Bus.wordAt_write hm' rfl (by decide) hwr0
    have hh1 := Bus.wordAt_write hm' rfl (by decide) hwr1
    have hh2 := Bus.wordAt_write hm' rfl (by decide) hwr2
    rw [betaPlus, ofBitVec_eor, slotValue hf.hd (s := .load 0 88 8) (i := 37)
      (List.mem_append_left _ (hb _ (by decide))), slotValue hf.hd (s := .reg r0) (i := 43)
      (List.mem_append_right _ (by simp))] at hh0
    rw [betaPlus, ofBitVec_eor, slotValue hf.hd (s := .load 0 80 8) (i := 38)
      (List.mem_append_left _ (hb _ (by decide))), slotValue hf.hd (s := .reg r1) (i := 44)
      (List.mem_append_right _ (by simp))] at hh1
    rw [betaPlus, ofBitVec_eor, slotValue hf.hd (s := .load 0 120 8) (i := 39)
      (List.mem_append_left _ (hb _ (by decide))), slotValue hf.hd (s := .reg r2) (i := 45)
      (List.mem_append_right _ (by simp))] at hh2
    have he1 : frameWord m0 224 + 8#64 = frameWord m0 232 := NativeRustcVm.addr_add_add ..
    have he2 : frameWord m0 224 + 16#64 = frameWord m0 240 := NativeRustcVm.addr_add_add ..
    rw [he1, he2]
    exact ⟨hh0, hh1, hh2⟩
  refine St.mulLocalFrame h hmul hst' (by decide) (by decide) (by decide) hcall hpc
    h0' h1' h2' hx' hy fun m' hf' hv hc ↦ ?_
  have hG1 := keep_forms h (frameworkWrites h.stack hm' hwf hw) hG
  have hG2 := keep_forms h (sameLocalCall h.stack hst'.fr.sp le_mul (by decide) hc) hG1
  exact cont m' hf' hv hG2

private theorem productWords {m : MachineData} {x : EW} (hx : EWAt m.dmem (frameWord m0 176) x) :
    tval (rs0 m0) m (.load 0 176 8) = x.c0 ∧
      tval (rs0 m0) m (.load 0 184 8) = x.c1 ∧
      tval (rs0 m0) m (.load 0 192 8) = x.c2 := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hx
  change WordAt m.dmem (base m0 F + BitVec.ofNat 64 176 + BitVec.ofNat 64 8) x.c1 at h1
  change WordAt m.dmem (base m0 F + BitVec.ofNat 64 176 + BitVec.ofNat 64 16) x.c2 at h2
  rw [NativeRustcVm.addr_add_add] at h1 h2
  exact ⟨tval_load rfl h0, tval_load rfl h1, tval_load rfl h2⟩

private def sumProduct (o : Nat) (r : XReg) : Sym := .bin .eor .W64 (.load 0 o 8) (.reg r)

private theorem productAdd {m : MachineData} {j : Nat} {D : List (Sym × Nat)}
    (hf : St m0 (knownPay SL m0 j) D m) (hx : EWAt m.dmem (frameWord m0 176) (term SL m0 j))
    (hr : ∀ p ∈ knownRegs, p ∈ D) :
    tval (rs0 m0) m (sumProduct 176 .X23) = (kn SL m0 (j + 1)).c0 ∧
    tval (rs0 m0) m (sumProduct 184 .X20) = (kn SL m0 (j + 1)).c1 ∧
    tval (rs0 m0) m (sumProduct 192 .X21) = (kn SL m0 (j + 1)).c2 := by
  have ⟨h0, h1, h2⟩ := productWords hx
  have hs : kn SL m0 (j + 1) = kn SL m0 j + term SL m0 j :=
    knownN_succ SL (ptA m0) (fpsA m0) (betaA m0) j
  refine ⟨?_, ?_, ?_⟩
  · show UInt64.ofBitVec ((sumProduct 176 .X23).eval _) = _
    rw [sumProduct, ofBitVec_eor]
    change tval (rs0 m0) m (.load 0 176 8) ^^^ tval (rs0 m0) m (.reg .X23) = _
    rw [h0, hf.hd (.reg .X23, 40) (hr _ (by decide)), hs, add_c0, UInt64.xor_comm]
    rfl
  · show UInt64.ofBitVec ((sumProduct 184 .X20).eval _) = _
    rw [sumProduct, ofBitVec_eor]
    change tval (rs0 m0) m (.load 0 184 8) ^^^ tval (rs0 m0) m (.reg .X20) = _
    rw [h1, hf.hd (.reg .X20, 41) (hr _ (by decide)), hs, add_c1, UInt64.xor_comm]
    rfl
  · show UInt64.ofBitVec ((sumProduct 192 .X21).eval _) = _
    rw [sumProduct, ofBitVec_eor]
    change tval (rs0 m0) m (.load 0 192 8) ^^^ tval (rs0 m0) m (.reg .X21) = _
    rw [h2, hf.hd (.reg .X21, 42) (hr _ (by decide)), hs, add_c2, UInt64.xor_comm]
    rfl

private abbrev beforeProduct2 := knownCarry ++ [(.reg .X29, 17), (.reg .X22, 19)] ++ knownBeta
private abbrev afterProduct2 : List (Sym × Nat) := [(.reg .X23, 48), (.reg .X20, 49), (.reg .X21, 50)]

private def productIndex (i : Nat) : Nat := if 40 ≤ i ∧ i ≤ 42 then i + 8 else i

private theorem shiftProduct {m : MachineData} {j : Nat}
    (hf : St m0 (knownPay SL m0 j) (beforeProduct2 ++ afterProduct2) m) :
    St m0 (knownValues SL m0 (j + 1)) knownFirstSlots m := by
  refine ⟨hf.fr, fun p hp ↦ ?_⟩
  have hc : (knownFirstSlots.map fun p ↦ (p.1, productIndex p.2)).all
      ((beforeProduct2 ++ afterProduct2).contains ·) = true := by decide
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hc _ (List.mem_map_of_mem hp))
  refine (hf.hd _ hm).trans ?_
  have hc' : ∀ p' ∈ knownFirstSlots, p'.2 ≤ 42 := by decide
  have hidx := hc' p hp
  change knownPay SL m0 j (productIndex p.2) = knownValues SL m0 (j + 1) p.2
  generalize p.2 = i at hidx ⊢
  by_cases hi : 40 ≤ i ∧ i ≤ 42
  · have : i = 40 ∨ i = 41 ∨ i = 42 := by omega
    rcases this with rfl | rfl | rfl <;> rfl
  · rw [productIndex, ite_eq_right hi]
    unfold knownPay
    split <;> try omega
    unfold knownValues
    split <;> first | omega | rfl

/-- A block adding a product to the known sum, then testing whether it was the last. -/
private theorem addProduct (h : Pre L rows bl Fm SL m0) {m : MachineData} {i j : Nat}
    {ds : List Directive} {S : SState} {x : Exit} (hp : ds.IsInfixAt Host.prog i)
    (hr : exec ds sF = some (S, x)) (hs : S.sp = .ptr 0 0) (hw : wrOk S = true)
    (htrack : trackOk [368] S knownFirstSlots beforeProduct2 = true)
    (h23 : S.reg .X23 = some (sumProduct 176 .X23)) (h20 : S.reg .X20 = some (sumProduct 184 .X20))
    (h21 : S.reg .X21 = some (sumProduct 192 .X21))
    (hf : St m0 (knownPay SL m0 j) knownFirstSlots m)
    (hx : EWAt m.dmem (frameWord m0 176) (term SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (cont : ∀ st, St m0 (knownValues SL m0 (j + 1)) knownFirstSlots st.data →
      FormsAt st.data.dmem m0.regs.X1.toBitVec Fm →
      PcOk (Env.ofMachine m (rs0 m0)) x (Host.addrOf (i + ds.length)) st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by decide) (by decide) hf.fr.sp
  have ⟨v0, v1, v2⟩ := productAdd hf hx (by decide)
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl hp hr hf.fr hf.hd hwf hm hs hw
    (D' := beforeProduct2) (E := afterProduct2) (by decide) htrack ?_ fun st hm' hpc hst ↦ ?_
  · intro st hm' p hp
    simp only [afterProduct2, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [tval_reg_of hm' h23]
      exact v0
    · rw [tval_reg_of hm' h20]
      exact v1
    · rw [tval_reg_of hm' h21]
      exact v2
  · exact cont st (shiftProduct hst) (keep_forms h (frameworkWrites h.stack hm' hwf hw) hG) hpc

omit [Host] in
private theorem minIs [Labels] (h : Pre L rows bl Fm SL m0) {m : MachineData} {j : Nat}
    (hf : St m0 (knownValues SL m0 j) knownFirstSlots m) {n : Nat} (hn : n < 2 ^ 64) :
    SBool.eval (Env.ofMachine m (rs0 m0)) (.cmp .eq .W64 (.reg .X22) (.lit n)) =
      decide (cK SL m0 = n) := by
  have he := slotBits hf.hd (s := .reg .X22) (i := 19) (by decide)
  simp only [SBool.eval, CmpOp.apply, low_W64, he]
  change ((sv m0 19).toBitVec == BitVec.ofNat 64 n) = decide (cK SL m0 = n)
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← sv19 h]
  constructor
  · intro hh
    have := congrArg BitVec.toNat hh
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] using this
  · intro hh
    apply BitVec.eq_of_toNat_eq
    simpa only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] using hh

private theorem addSecond (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hf : St m0 (knownPay SL m0 1) knownFirstSlots m)
    (hx : EWAt m.dmem (frameWord m0 176) (term SL m0 1))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (secondDone : ∀ st, St m0 (knownValues SL m0 2) knownFirstSlots st →
      FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + (if cK SL m0 = 2 then b10Offset else b7Offset))⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b6Offset)⟩ := by
  refine addProduct h (b6_in_code.trans hp.1 (by simp [b6])) run_b6 rfl (by decide) (by decide)
    rfl rfl rfl hf hx hG fun st hs hG' hpc ↦ ?_
  have hz := minIs h (m := m) (j := 1) ⟨hf.fr, Holds.congrV hf.hd fun p hp ↦ by
    have := List.all_eq_true.mp (show knownFirstSlots.all (fun p ↦ decide (p.2 < 43)) = true by decide) p hp
      |> of_decide_eq_true
    unfold knownPay
    split <;> first | omega | rfl⟩ (by decide : 2 < 2 ^ 64)
  change st.pc = (if SBool.eval _ _ then _ else _) at hpc
  rw [hz, hp.label (j := b10Offset) label_4_at, Nat.add_assoc, b6_next] at hpc
  have he : st.pc = Host.addrOf (k + if cK SL m0 = 2 then b10Offset else b7Offset) := by
    by_cases hq : cK SL m0 = 2 <;> simpa [hq] using hpc
  exact Gkr.at_pc he (secondDone st.data hs hG')

private theorem addThird (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hf : St m0 (knownPay SL m0 2) knownFirstSlots m)
    (hx : EWAt m.dmem (frameWord m0 176) (term SL m0 2))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (thirdDone : ∀ st, St m0 (knownValues SL m0 3) knownFirstSlots st →
      FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, Host.addrOf (k + (if cK SL m0 = 3 then b10Offset else b40Offset))⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  refine addProduct h (b9_in_code.trans hp.1 (by simp [b9])) run_b9 rfl (by decide) (by decide)
    rfl rfl rfl hf hx hG fun st hs hG' hpc ↦ ?_
  have hz := minIs h (m := m) (j := 2) ⟨hf.fr, Holds.congrV hf.hd fun p hp ↦ by
    have := List.all_eq_true.mp (show knownFirstSlots.all (fun p ↦ decide (p.2 < 43)) = true by decide) p hp
      |> of_decide_eq_true
    unfold knownPay
    split <;> first | omega | rfl⟩ (by decide : 3 < 2 ^ 64)
  change st.pc = (if ! SBool.eval _ _ then _ else _) at hpc
  rw [hz, hp.label (j := b40Offset) label_23_at, Nat.add_assoc, b9_next] at hpc
  have he : st.pc = Host.addrOf (k + if cK SL m0 = 3 then b10Offset else b40Offset) := by
    by_cases hq : cK SL m0 = 3 <;> simpa [hq] using hpc
  exact Gkr.at_pc he (thirdDone st.data hs hG')

private theorem addFourth (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {m : MachineData} (hn : cK SL m0 = 4)
    (hf : St m0 (knownPay SL m0 3) knownRestCarry m)
    (hx : EWAt m.dmem (frameWord m0 176) (term SL m0 3))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (done : ∀ st, OnesReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b42Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by decide) hf.fr.kept
  have hm := Bus.match_frame h.stack (show F ≤ N by decide) (by decide) hf.fr.sp
  have ⟨v0, v1, v2⟩ := productAdd hf hx (by decide)
  let D := knownRestoreSlots.drop 3
  let E := knownRestoreSlots.take 3
  refine St.run h.stack (A := 0) (rs := []) (sz := [368]) rfl
    (b42_in_code.trans hp.1 (by simp [b42])) run_b42 hf.fr hf.hd hwf hm rfl (by decide)
    (D' := D) (E := E) (by decide) (by decide) ?_ fun st hm' hpc hs ↦ ?_
  · intro st hm' p hp
    simp only [E, knownRestoreSlots, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [tval_write hm' rfl rfl (by decide) (v := sumProduct 176 .X23)
        (by intro i hi; interval_cases i <;> rfl)]
      change tval (rs0 m0) m (sumProduct 176 .X23) = (kn SL m0 (cK SL m0)).c0
      rw [hn]
      exact v0
    · rw [tval_write hm' rfl rfl (by decide) (v := sumProduct 184 .X20)
        (by intro i hi; interval_cases i <;> rfl)]
      change tval (rs0 m0) m (sumProduct 184 .X20) = (kn SL m0 (cK SL m0)).c1
      rw [hn]
      exact v1
    · rw [tval_write hm' rfl rfl (by decide) (v := sumProduct 192 .X21)
        (by intro i hi; interval_cases i <;> rfl)]
      change tval (rs0 m0) m (sumProduct 192 .X21) = (kn SL m0 (cK SL m0)).c2
      rw [hn]
      exact v2
  · have hc : st.pc = Host.addrOf (k + b11Offset) := hpc.trans (hp.label (j := b11Offset) label_5_at)
    have hd : Holds (rs0 m0) (knownPay SL m0 3) knownRestoreSlots st.data :=
      narrowDesc hs.hd (by decide)
    have hf' : St m0 (frameworkValues SL m0) knownRestoreSlots st.data := by
      refine ⟨hs.fr, Holds.congrV hd fun p hp ↦ ?_⟩
      have hlt : ∀ p' ∈ knownRestoreSlots, p'.2 < 37 := by decide
      have := hlt p hp
      unfold knownPay
      split <;> try omega
      unfold knownValues
      split <;> first | omega | rfl
    exact Gkr.at_pc hc (known_restore hp h hf' (keep_forms h (frameworkWrites h.stack hm' hwf (by decide)) hG) done)

private theorem known_fourth (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hj : 3 < cK SL m0)
    (hf : St m0 (knownValues SL m0 3) knownFirstSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (done : ∀ st, OnesReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b40Offset)⟩ := by
  have hin := b40_in_code.trans hp.1 (by simp [b40])
  rw [b40_split] at hin
  obtain ⟨ha, hb⟩ := hin.append
  have hjf : 3 < SL.framework.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left ..)
  refine loadKnownPlace h ha run_b40a rfl (by decide) rfl rfl hjf hf
    (by decide) (by decide) (by decide) (Holds.reg hf.hd (r := .X26) (i := 18) (by decide)) hG
    fun st hf1 hG1 ↦ ?_
  refine knownSelect h he (j := 3) hb run_b40b rfl (by decide) rfl rfl rfl rfl rfl
    (r0 := .X22) (r1 := .X24) (r2 := .X25) rfl rfl rfl hj hf1
    (Holds.reg hf1.hd (r := .X27) (i := 8) (by decide))
    (Holds.reg hf1.hd (r := .X19) (i := 14) (by decide)) (by decide)
    (by decide) (E := knownRestCarry) (by decide) (by decide) (by decide) hG1
    fun st' hf2 hx hG2 ↦ ?_
  have hnext : k + b40Offset + b40a.length + b40b.length = k + b41Offset := by
    rw [Nat.add_assoc, Nat.add_assoc]; rfl
  rw [hnext]
  refine knownMul h hmul (b41_in_code.trans hp.1 (by simp [b41])) run_b41 rfl (by decide) rfl rfl rfl
    hf2 (by decide) (E := knownRestCarry) (by decide) (by decide) (by decide)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    hx hG2 fun st'' hf3 hw hG3 ↦ ?_
  rw [Nat.add_assoc, b41_next]
  have hfour : cK SL m0 = 4 := by
    have hle : cK SL m0 ≤ SL.framework.size := Nat.min_le_left ..
    have := fw_le h
    omega
  exact addFourth hp h hfour hf3 hw hG3 done

private theorem known_third (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hj : 2 < cK SL m0)
    (hf : St m0 (knownValues SL m0 2) knownFirstSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (done : ∀ st, OnesReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b7Offset)⟩ := by
  have hin := b7_in_code.trans hp.1 (by simp [b7])
  rw [b7_split] at hin
  obtain ⟨ha, hb⟩ := hin.append
  have hjf : 2 < SL.framework.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left ..)
  refine loadKnownPlace h ha run_b7a rfl (by decide) rfl rfl hjf hf
    (by decide) (by decide) (by decide) (Holds.reg hf.hd (r := .X26) (i := 18) (by decide)) hG
    fun st hf1 hG1 ↦ ?_
  refine knownSelect h he (j := 2) hb run_b7b rfl (by decide) rfl rfl rfl rfl rfl
    (r0 := .X24) (r1 := .X25) (r2 := .X28) rfl rfl rfl hj hf1
    (Holds.reg hf1.hd (r := .X27) (i := 8) (by decide))
    (Holds.reg hf1.hd (r := .X19) (i := 14) (by decide)) (by decide)
    (by decide) (E := knownFirstSlots) (by decide) (by decide) (by decide) hG1
    fun st' hf2 hx hG2 ↦ ?_
  have hnext : k + b7Offset + b7a.length + b7b.length = k + b8Offset := by
    rw [Nat.add_assoc, Nat.add_assoc]; rfl
  rw [hnext]
  refine knownMul h hmul (b8_in_code.trans hp.1 (by simp [b8])) run_b8 rfl (by decide) rfl rfl rfl
    hf2 (by decide) (E := knownFirstSlots) (by decide) (by decide) (by decide)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    hx hG2 fun st'' hf3 hw hG3 ↦ ?_
  rw [Nat.add_assoc, b8_next]
  refine addThird hp h hf3 hw hG3 fun st''' hf4 hG4 ↦ ?_
  by_cases hn : cK SL m0 = 3
  · simpa only [hn, ↓reduceIte] using known_store hp h hn hf4 hG4 done
  · simpa only [hn, ↓reduceIte] using known_fourth hp h he hmul (by omega) hf4 hG4 done

private theorem known_second (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hj : 1 < cK SL m0)
    (hf : St m0 (knownValues SL m0 1) knownFirstSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (done : ∀ st, OnesReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have hin := b4_in_code.trans hp.1 (by simp [b4])
  rw [b4_split] at hin
  obtain ⟨ha, hb⟩ := hin.append
  have hjf : 1 < SL.framework.size := Nat.lt_of_lt_of_le hj (Nat.min_le_left ..)
  refine loadKnownPlace h ha run_b4a rfl (by decide) rfl rfl hjf hf
    (by decide) (by decide) (by decide) (Holds.reg hf.hd (r := .X26) (i := 18) (by decide)) hG
    fun st hf1 hG1 ↦ ?_
  refine knownSelect h he (j := 1) hb run_b4b rfl (by decide) rfl rfl rfl rfl rfl
    (r0 := .X24) (r1 := .X25) (r2 := .X28) rfl rfl rfl hj hf1
    (Holds.reg hf1.hd (r := .X27) (i := 8) (by decide))
    (Holds.reg hf1.hd (r := .X19) (i := 14) (by decide)) (by decide)
    (by decide) (E := knownFirstSlots) (by decide) (by decide) (by decide) hG1
    fun st' hf2 hx hG2 ↦ ?_
  have hnext : k + b4Offset + b4a.length + b4b.length = k + b5Offset := by
    rw [Nat.add_assoc, Nat.add_assoc]; rfl
  rw [hnext]
  refine knownMul h hmul (b5_in_code.trans hp.1 (by simp [b5])) run_b5 rfl (by decide) rfl rfl rfl
    hf2 (by decide) (E := knownFirstSlots) (by decide) (by decide) (by decide)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    (by intro i hi; interval_cases i <;> rfl) (by intro i hi; interval_cases i <;> rfl)
    hx hG2 fun st'' hf3 hw hG3 ↦ ?_
  rw [Nat.add_assoc, b5_next]
  refine addSecond hp h hf3 hw hG3 fun st''' hf4 hG4 ↦ ?_
  by_cases hn : cK SL m0 = 2
  · simpa only [hn, ↓reduceIte] using known_store hp h hn hf4 hG4 done
  · simpa only [hn, ↓reduceIte] using known_third hp h he hmul (by omega) hf4 hG4 done

/-- Continue the known sum after placement zero. -/
theorem known_remainder (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (he : Spec (Labels.label NativeRustcVmArm.Vm.EqEvalFnOfProgramEvaluate.entryLabel)
      EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hj : 0 < cK SL m0)
    (hf : St m0 (knownValues SL m0 1) knownFirstSlots m)
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec Fm) {R : MachineState → Prop}
    (done : ∀ st, OnesReady SL m0 st → FormsAt st.dmem m0.regs.X1.toBitVec Fm →
      Eventually (step1 Host.exe) R ⟨st, onesEntry SL k⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + if cK SL m0 = 1 then b10Offset else b4Offset)⟩ := by
  by_cases hn : cK SL m0 = 1
  · simpa only [hn, ↓reduceIte] using known_store hp h hn hf hG done
  · simpa only [hn, ↓reduceIte] using known_second hp h he hmul (by omega) hf hG done

end
end NativeRustcVmArm.Bus.AccumulateSide
