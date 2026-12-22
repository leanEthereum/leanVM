module

public import NativeRustcVmArm.Whir.BasisWEval.Calls
public import Bridge.NativeRustcVmArm.Code.Vm.LayoutWPlacement.Names

/-! Read the basis header, obtain QKECCAK's placement, and spill the first cubic scale. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Whir
open NativeRustcVmArm.Vm.BasisWEval NativeRustcVm.Layout
open NativeRustcVm (EWAt WordAt addr_add_add)
open LeanVM.Protocol.Verifier (qkeccak)

@[expose] public section

abbrev addr (m : MachineData) (o : Nat) : BitVec 64 := base m 320 + BitVec.ofNat 64 o

/-- The basis header and saved arguments at the ring call. -/
structure AtRing (m : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (s : MachineData) : Prop where
  fr : Fr0 m s
  x2 : s.regs.X2 = (v.L.placement qkeccak).variableCount.toUInt64
  x6 : s.regs.X6 = (v.L.placement qkeccak).index.toUInt64
  x19 : s.regs.X19.toBitVec = ba.scales
  x20 : s.regs.X20 = ba.count.toUInt64
  x21 : s.regs.X21 = m.regs.X2
  x22 : s.regs.X22 = m.regs.X1
  x23 : s.regs.X23 = UInt64.ofBitVec ba.layout
  x25 : s.regs.X25 = m.regs.X0
  x24 : s.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * min 1 ba.count)
  scale : EWAt s.dmem (addr m 152) (sAt b.scales 0)

end

public section

variable {m : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

section
variable [Host] {k : Nat}

/-- Symbolic evidence for a three-limb scale copy. `next` is the cursor expression. -/
@[expose] def ScaleWrites (S : SState) (o : Nat) (next a c d : Sym) : Prop :=
  (∀ i : Fin 8, findWrite 0 (o + i.val) S.mem = some (a, i.val)) ∧
  (∀ i : Fin 8, findWrite 0 (o + 8 + i.val) S.mem = some (c, i.val)) ∧
  (∀ i : Fin 8, findWrite 0 (o + 16 + i.val) S.mem = some (d, i.val)) ∧
  S.reg .X24 = some next ∧ S.sp = .ptr 0 0 ∧
  S.mem.all (fun w ↦ decide (w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + 24)) = true

/-- Copy the next real scale, reading the three limbs before the scratch slot is written. -/
theorem takeScale (hp : Placed code k) (h : In m ba b v) {sl : List (Nat × XReg)}
    {st : MachineState} {ds : List Directive} {i j o δ : Nat} {r : XReg} {T : SState} {x : Exit}
    {G : MachineState → Prop} (hin : ds.IsInfixAt code i) (hne : ds ≠ [])
    (hx : exec ds (scaleS r) = some (T, x)) (hpc : st.pc = Host.addrOf (k + i))
    (hf : Fr m 320 basisWEvalStack sl [] (fun _ ↦ False) st.data) (hsl : ∀ p ∈ sl, p.1 + 8 ≤ 320)
    (hj : j < ba.count) (ho : o + 24 ≤ 320)
    (hr : (st.data.regs.getXReg r).toBitVec = ba.scales + BitVec.ofNat 64 (24 * j))
    (hw : frameWrites T 320 sl [] = true)
    (hs : ScaleWrites T o (.ptr 1 δ) (.load 1 0 8) (.load 1 8 8) (.load 1 16 8))
    (cont : ∀ st', Fr m 320 basisWEvalStack sl [] (fun _ ↦ False) st'.data →
      PcOk (Env.ofMachine st.data [(base m 320, 320), (ba.scales + BitVec.ofNat 64 (24 * j), 24)])
        x (Host.addrOf (k + i + ds.length)) st' →
      Match (Env.ofMachine st.data [(base m 320, 320), (ba.scales + BitVec.ofNat 64 (24 * j), 24)]) T st'.data →
      st'.data.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * j + δ) →
      EWAt st'.data.dmem (addr m o) (sAt b.scales j) → Eventually (step1 Host.exe) G st') :
    Eventually (step1 Host.exe) G st := by
  let source := ba.scales + BitVec.ofNat 64 (24 * j)
  let env := Env.ofMachine st.data [(base m 320, 320), (source, 24)]
  have hwf : env.WF := Env.wf_of ⟨frame_of h hf, mapped_of hf (h.scaleIn hj), trivial⟩
    (List.pairwise_pair.mpr (frame_apart h (h.scaleIn hj)).symm)
  have hm : Match env (scaleS r) st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stackOk stack_le.2.2.2.2.2 rfl, rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩ (by rw [hf.sp]; simp [Sym.eval])
      ⟨by change _ = source + 0#64; rwa [BitVec.add_zero], trivial⟩
      trivial trivial trivial
  obtain ⟨h0, h1, h2, h24, hsp, hbox⟩ := hs
  refine body hp hin hne hx hpc h hf hsl hwf hm hsp ho hw
    (fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp hbox w hw)) fun st' hf' hm' hc _ ↦ ?_
  obtain ⟨e0, e1, e2⟩ := KeccakGkr.load_ew (env := env) (r := 1) (o := 0)
    (by change EWAt st.data.dmem (source + 0#64) _; rw [BitVec.add_zero]; exact h.scaleAt hf hj)
  have hout := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := o) rfl ho (fun i hi ↦ h0 ⟨i, hi⟩) (fun i hi ↦ h1 ⟨i, hi⟩) (fun i hi ↦ h2 ⟨i, hi⟩)
  change EWAt st'.data.dmem (addr m o) ⟨UInt64.ofBitVec (env.load 1 0 8),
    UInt64.ofBitVec (env.load 1 8 8), UInt64.ofBitVec (env.load 1 16 8)⟩ at hout
  rw [e0, e1, e2, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hout
  refine cont st' hf' hc hm' ?_ (by generalize sAt b.scales j = a at hout ⊢; cases a; exact hout)
  rw [show st'.data.regs.X24 = st'.data.regs.getXReg .X24 from rfl, hm'.regs _ _ h24]
  change source + BitVec.ofInt 64 (δ : Int) = _
  rw [BitVec.ofInt_natCast, addr_add_add]

/-- Exhausted scales use the literal zero element. -/
theorem zeroScale (hp : Placed code k) (h : In m ba b v) {sl : List (Nat × XReg)}
    {st : MachineState} {ds : List Directive} {i j o : Nat} {T : SState} {x : Exit}
    {G : MachineState → Prop} {next : Sym} (hin : ds.IsInfixAt code i) (hne : ds ≠ [])
    (hx : exec ds frameS = some (T, x)) (hpc : st.pc = Host.addrOf (k + i))
    (hf : Fr m 320 basisWEvalStack sl [] (fun _ ↦ False) st.data) (hsl : ∀ p ∈ sl, p.1 + 8 ≤ 320)
    (hj : ba.count ≤ j) (ho : o + 24 ≤ 320) (hw : frameWrites T 320 sl [] = true)
    (hs : ScaleWrites T o next (.lit 0) (.lit 0) (.lit 0))
    (cont : ∀ st', Fr m 320 basisWEvalStack sl [] (fun _ ↦ False) st'.data →
      PcOk (Env.ofMachine st.data [(base m 320, 320)]) x (Host.addrOf (k + i + ds.length)) st' →
      Match (Env.ofMachine st.data [(base m 320, 320)]) T st'.data →
      st'.data.regs.X24.toBitVec = next.eval (Env.ofMachine st.data [(base m 320, 320)]) →
      EWAt st'.data.dmem (addr m o) (sAt b.scales j) → Eventually (step1 Host.exe) G st') :
    Eventually (step1 Host.exe) G st := by
  obtain ⟨hwf, hm⟩ := frame_env h hf
  obtain ⟨h0, h1, h2, h24, hsp, hbox⟩ := hs
  refine body hp hin hne hx hpc h hf hsl hwf hm hsp ho hw
    (fun w hw ↦ of_decide_eq_true (List.all_eq_true.mp hbox w hw)) fun st' hf' hm' hc _ ↦ ?_
  have hout := KeccakGkr.Match.ewAt_write hm' (r := 0) (o := o) rfl ho (fun i hi ↦ h0 ⟨i, hi⟩) (fun i hi ↦ h1 ⟨i, hi⟩) (fun i hi ↦ h2 ⟨i, hi⟩)
  have hcnt := h.pre.2.1.scales_size
  exact cont st' hf' hc hm' (hm'.regs _ _ h24) (by rwa [sAt_ge (by omega : b.scales.size ≤ j)])

end

variable [Host] {k : Nat}

/-- Expose the layout and scale arguments through the two entry branches. -/
theorem entry (hp : Placed code k) (h : In m ba b v)
    (hpl : ∀ L, Spec (Labels.label NativeRustcVmArm.Vm.LayoutWPlacement.entryLabel) (LayoutWPlacementPre L)
      (LayoutWPlacementPost L)) {G : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + b4Offset) → AtRing m ba b v st.data →
      Eventually (step1 Host.exe) G st) :
    Eventually (step1 Host.exe) G ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  have hS := h.stackOk
  have hN := h.hN
  obtain ⟨-, -, -, -, hs5, hs6⟩ := stack_le
  let p := m.regs.X1.toBitVec
  let env := Env.ofMachine m [(base m 320, 320), (p, 56)]
  have hwf : env.WF :=
    Env.wf_of ⟨⟨frame_mapped hS hs6, base_noWrap (by omega)⟩, ⟨h.basis.1.1, h.basis.1.2⟩, trivial⟩
      (List.pairwise_pair.mpr (frame_apart h h.basis).symm)
  have hm : Match env entryS m :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS hs6 rfl, rfl,
        fun h ↦ absurd h (by native_decide), trivial⟩
      (by simp [Sym.eval, base]) ⟨by simp [Sym.eval, p]; rfl, trivial⟩ trivial trivial trivial
  have hw0 : ∀ i (hi : i < 7), WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 (8 * i))
      ([UInt64.ofBitVec ba.scales, ba.count.toUInt64, UInt64.ofBitVec ba.layout,
        UInt64.ofBitVec ba.ring, UInt64.ofBitVec ba.keccak, UInt64.ofBitVec ba.claims,
        UInt64.ofBitVec ba.ood][i]'(by simpa using hi)) :=
    fun i hi ↦ h.pre.2.1.words.getElem (by simpa using hi)
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  have hf1 : Fr0 m st1.data :=
    Fr.ofPrologue hN hs6 hm1 hwf rfl (by native_decide) (by native_decide) (by native_decide)
      (fun _ h ↦ absurd h (by simp))
  have hx0 : st1.data.regs.X0 = UInt64.ofBitVec ba.layout :=
    reg_of hm1 (r := .X0) rfl (Ring.load_word (hw0 2 (by native_decide)))
  have hx1 : st1.data.regs.X1 = 5 := reg_of hm1 (r := .X1) rfl rfl
  have hx19 : st1.data.regs.X19.toBitVec = ba.scales :=
    (hm1.regs .X19 _ rfl).trans (Ring.load_word (hw0 0 (by native_decide)))
  have hx20 : st1.data.regs.X20 = ba.count.toUInt64 :=
    reg_of hm1 (r := .X20) rfl (Ring.load_word (hw0 1 (by native_decide)))
  have hx21 : st1.data.regs.X21 = m.regs.X2 := reg_of hm1 (r := .X21) rfl rfl
  have hx22 : st1.data.regs.X22 = m.regs.X1 := reg_of hm1 (r := .X22) rfl (by simp [Sym.eval]; rfl)
  have hx23 : st1.data.regs.X23 = UInt64.ofBitVec ba.layout :=
    reg_of hm1 (r := .X23) rfl (Ring.load_word (hw0 2 (by native_decide)))
  have hx25 : st1.data.regs.X25 = m.regs.X0 := reg_of hm1 (r := .X25) rfl rfl
  have hpre : LayoutWPlacementPre v.L st1.data := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hx1]; native_decide
    · rw [hx0, UInt64.toBitVec_ofBitVec]; exact h.layoutAt hf1
    · rw [hx0, UInt64.toBitVec_ofBitVec]; exact mapped_of hf1 h.layoutIn
  refine Fr.leaf hf1 hN hs5 (fun _ h ↦ absurd h (by simp)) (by native_decide) (fun _ h ↦ h.elim)
    (hpl v.L) (fun _ _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ h ↦ h.elim, hq.2.2.2⟩)
    hpc1 hpre fun m2 hf2 hq2 hcs2 ↦ ?_
  obtain ⟨hy0, hy1, -, -⟩ := hq2
  rw [hx1, show (5 : UInt64).toNat = qkeccak from rfl] at hy0 hy1
  refine hf2.regsBlock (inf hp b1_in_code (by simp [b1])) run_b1 rfl rfl rfl (by rfl)
    fun st3 hf3 _ hm3 hpc3 ↦ ?_
  have hk3 (r : XReg) (h2 : r ≠ .X2) (h6 : r ≠ .X6) (hr : calleeSaved r = true) :
      st3.data.regs.getXReg r = st1.data.regs.getXReg r :=
    (reg_of hm3 (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl).trans (hcs2 r hr)
  have h2 : st3.data.regs.X2 = (v.L.placement qkeccak).variableCount.toUInt64 :=
    (reg_of hm3 (r := .X2) rfl rfl).trans hy0
  have h6 : st3.data.regs.X6 = (v.L.placement qkeccak).index.toUInt64 :=
    (reg_of hm3 (r := .X6) rfl rfl).trans hy1
  have h19 : st3.data.regs.X19.toBitVec = ba.scales := (congrArg UInt64.toBitVec (hk3 .X19 (by native_decide) (by native_decide) rfl)).trans hx19
  have h20 := (hk3 .X20 (by native_decide) (by native_decide) rfl).trans hx20
  have h21 := (hk3 .X21 (by native_decide) (by native_decide) rfl).trans hx21
  have h22 := (hk3 .X22 (by native_decide) (by native_decide) rfl).trans hx22
  have h23 := (hk3 .X23 (by native_decide) (by native_decide) rfl).trans hx23
  have h25 := (hk3 .X25 (by native_decide) (by native_decide) rfl).trans hx25
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  have hz : ((m2.regs.getXReg .X20).toBitVec == 0#64) = decide (ba.count = 0) := by
    rw [hcs2 .X20 rfl, show st1.data.regs.getXReg .X20 = st1.data.regs.X20 from rfl, hx20, bv_beq_toNat]
    rw [UInt64.toNat_toBitVec, natCast_toUInt64_toNat (count_lt h)]
    rfl
  rw [show ((Env.ofMachine m2 []).regs .X20 == 0#64) = _ from hz] at hpc3
  by_cases hc : ba.count = 0
  · have pc3 : st3.pc = Host.addrOf (k + b3Offset) :=
      (by simpa only [hc, decide_true, ↓reduceIte] using hpc3 : st3.pc = Labels.label label_2).trans
        (hp.label label_2_at)
    refine zeroScale hp h b3_in_code (by native_decide) run_b3 pc3 hf3 (by native_decide) (j := 0) (o := 152) (by omega)
      (by native_decide) (by native_decide) (next := .reg .X19) (by unfold ScaleWrites; native_decide) fun st hf pc hm hc' he ↦ ?_
    have rg (r : XReg) (hr : r ≠ .X24) : st.data.regs.getXReg r = st3.data.regs.getXReg r :=
      reg_of hm (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl
    exact cont st pc ⟨hf, (rg .X2 (by simp)).trans h2, (rg .X6 (by simp)).trans h6,
      (congrArg UInt64.toBitVec (rg .X19 (by simp))).trans h19, (rg .X20 (by simp)).trans h20,
      (rg .X21 (by simp)).trans h21, (rg .X22 (by simp)).trans h22, (rg .X23 (by simp)).trans h23,
      (rg .X25 (by simp)).trans h25,
      by rw [hc', hc]; change st3.data.regs.X19.toBitVec = _; simpa using h19, he⟩
  · have pc2 : st3.pc = Host.addrOf (k + b2Offset) := by
      simpa only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b1_next] using hpc3
    refine takeScale hp h b2_in_code (by native_decide) run_b2 pc2 hf3 (by native_decide) (j := 0) (o := 152) (by omega)
      (by native_decide) (h19.trans (BitVec.add_zero _).symm) (by native_decide) (δ := 24)
      (by unfold ScaleWrites; native_decide)
      fun st hf pc hm hc' he ↦ ?_
    have rg (r : XReg) (hr : r ∉ [.X8, .X9, .X10, .X19, .X24]) :
        st.data.regs.getXReg r = st3.data.regs.getXReg r :=
      reg_of hm (v := .reg r) (by cases r <;> first | rfl | (exfalso; exact hr (by simp))) rfl
    refine cont st (pc.trans (hp.label label_3_at)) ⟨hf, (rg .X2 (by simp)).trans h2,
      (rg .X6 (by simp)).trans h6, hm.regs .X19 _ rfl |>.trans (by simp [Sym.eval]),
      (rg .X20 (by simp)).trans h20, (rg .X21 (by simp)).trans h21, (rg .X22 (by simp)).trans h22,
      (rg .X23 (by simp)).trans h23, (rg .X25 (by simp)).trans h25,
      by rwa [show min 1 ba.count = 1 by omega], he⟩

end

end NativeRustcVmArm.Whir.BasisWEval
