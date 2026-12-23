module

public import NativeRustcVmArm.Whir.BasisWEval.Loop
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names

/-! The out-of-domain term, three-limb output, and exact epilogue. -/

namespace NativeRustcVmArm.Whir.BasisWEval

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Whir
open NativeRustcVmArm.Vm.BasisWEval NativeRustcVm.Layout
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off)

public section

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

omit [Host] in
/-- **The value**: the scales against the weights met, then the out-of-domain claim's. -/
theorem eval_eq (h : In m0 ba b v) :
    b.eval (xpt m0) = dot b.scales ((ws v (xpt m0) v.cs.size).push (eqEval v.z (xpt m0))) := by
  obtain ⟨sc, cl⟩ := b
  have he : cl = stackClaims v.L v.target v.kp v.coeffs v.cs v.z v.value := h.eq
  subst he
  rw [basis_eval]
  simp [ws, ringW]

private abbrev goal (m : MachineData) (b : BasisW) (s : MachineState) :=
  s.pc = retOf m ∧ BasisWEvalPost b m s.data

private theorem return_value (hp : Placed code k) (h : In m0 ba b v) {s : MachineState}
    (pc : s.pc = Host.addrOf (k + b26Offset)) (hf : Fr1 m0 s.data)
    (a p : EW) (h0 : s.data.regs.X25 = a.c0) (h1 : s.data.regs.X26 = a.c1) (h2 : s.data.regs.X27 = a.c2)
    (hval : EWAt s.data.dmem (addr m0 128) p) (hresult : a + p = b.eval (xpt m0)) :
    Eventually (step1 Host.exe) (goal m0 b) s := by
  let out := m0.regs.X0.toBitVec
  let env := Env.ofMachine s.data [(base m0 320, 320), (out, 32)]
  have hwf : env.WF := Env.wf_of ⟨frame_of h hf, mapped_of hf h.out, trivial⟩
    (List.pairwise_pair.mpr (frame_apart h h.out).symm)
  have hm : Match env outS s.data := by
    refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stackOk stack_le.2.2.2.2.2 rfl, rfl,
      fun h ↦ False.elim (by cases h), trivial⟩ (by rw [hf.sp]; simp [Sym.eval])
      trivial trivial trivial ⟨?_, trivial⟩
    show env.load 0 8 8 = out + 0#64
    rw [BitVec.add_zero]
    exact Ring.load_word (env := env) (r := 0) (off := 8) (hf.slots (8, .X0) (by simp [slots]))
  refine exec_at (inf hp b26_in_code (by native_decide)) run_b26 hwf pc hm fun s1 hm1 pc1 ↦ ?_
  refine exec_at (inf hp b27_in_code (by native_decide)) (exec_after run_b26 run_b27) hwf pc1 hm1
    fun s2 hm2 pc2 ↦ Eventually.done _ ?_
  obtain ⟨hr, hsv⟩ := hf.exit hm2 hwf (by native_decide)
  refine ⟨pc2.trans (by simp only [retOf] at hr ⊢; exact hr), ?_, ?_, hsv⟩
  · refine ⟨?_, ?_⟩
    · have htag := Match.wordAt_write hm2 (r := 1) (o := 0) rfl (by native_decide) (v := .lit 1) (by native_decide)
      rwa [NativeRustcVm.addr_add_zero] at htag
    · obtain ⟨p0, p1, p2⟩ := KeccakGkr.load_ew (env := env) (r := 0) (o := 128) hval
      have hw := KeccakGkr.Match.ewAt_write hm2 (r := 1) (o := 8) rfl (by native_decide)
        (v0 := .bin .eor .W64 (.load 0 128 8) (.reg .X25))
        (v1 := .bin .eor .W64 (.load 0 136 8) (.reg .X26))
        (v2 := .bin .eor .W64 (.load 0 144 8) (.reg .X27)) (by native_decide) (by native_decide) (by native_decide)
      sym_simp at hw
      change EWAt s2.data.dmem (off out 8) ⟨
        UInt64.ofBitVec (env.load 0 128 8 ^^^ s.data.regs.X25.toBitVec),
        UInt64.ofBitVec (env.load 0 136 8 ^^^ s.data.regs.X26.toBitVec),
        UInt64.ofBitVec (env.load 0 144 8 ^^^ s.data.regs.X27.toBitVec)⟩ at hw
      rw [p0, p1, p2, h0, h1, h2] at hw
      show EWAt s2.data.dmem (off out 8) (b.eval (xpt m0))
      rw [← hresult]
      change EWAt s2.data.dmem (off out 8) ⟨a.c0 ^^^ p.c0, a.c1 ^^^ p.c1, a.c2 ^^^ p.c2⟩
      simpa only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] using hw
  · intro p hnot
    have hW : ∀ w ∈ (after b27 (after b26 outS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by native_decide
    have noWrite : ¬Written env (after b27 (after b26 outS)) p := fun hw ↦ hnot (.inl ⟨⟨out, 32⟩, List.mem_singleton_self _,
      Written.inRange (r := 1) rfl h.out.1.2 hW hw⟩)
    rw [hm2.get?_mem0 hwf (after_eq (exec_after run_b26 run_b27) ▸ noWrite)]
    exact hf.same p fun h ↦ h.elim (fun h ↦ hnot (.inr h)) False.elim

private theorem ood_product (hp : Placed code k) (h : In m0 ba b v)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (pc : s.pc = Host.addrOf (k + b25Offset)) (hf : Fr1 m0 s.data)
    (a : EW) (ha0 : s.data.regs.X25 = a.c0) (ha1 : s.data.regs.X26 = a.c1) (ha2 : s.data.regs.X27 = a.c2)
    (sc : EW) (hsc : EWAt s.data.dmem (addr m0 176) sc)
    (he : EWAt s.data.dmem (addr m0 72) (eqEval v.z (xpt m0)))
    (hr : a + sc * eqEval v.z (xpt m0) = b.eval (xpt m0)) :
    Eventually (step1 Host.exe) (goal m0 b) s := by
  obtain ⟨hwf, hm⟩ := frame_env h hf
  refine exec_at (inf hp b25_in_code (by native_decide)) run_b25 hwf pc hm fun s1 ms ps ↦ ?_
  have f1 : Fr1 m0 s1.data := Fr.ofBlock hf hm ms hwf rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd := ms.dmem_eq hwf rfl
  refine mul_call h hmul f1 ps (o := 128) (l := 176) (r := 72) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (ms.regs .X0 _ rfl) (ms.regs .X1 _ rfl) (ms.regs .X2 _ rfl)
    (by rwa [hd]) (by rwa [hd]) fun t ft ht hk _ ↦ ?_
  exact return_value hp h rfl ft a _ ((hk .X25 rfl).trans ((reg_of ms (r := .X25) rfl rfl).trans ha0))
    ((hk .X26 rfl).trans ((reg_of ms (r := .X26) rfl rfl).trans ha1))
    ((hk .X27 rfl).trans ((reg_of ms (r := .X27) rfl rfl).trans ha2)) ht hr

private theorem ood_eq (hp : Placed code k) (h : In m0 ba b v)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (pc : s.pc = Host.addrOf (k + b24Offset)) (hf : Fr1 m0 s.data)
    (hx21 : s.data.regs.X21 = m0.regs.X2) (hx22 : s.data.regs.X22 = m0.regs.X1)
    (a : EW) (ha0 : s.data.regs.X25 = a.c0) (ha1 : s.data.regs.X26 = a.c1) (ha2 : s.data.regs.X27 = a.c2)
    (sc : EW) (hsc : EWAt s.data.dmem (addr m0 176) sc) (hr : a + sc * eqEval v.z (xpt m0) = b.eval (xpt m0)) :
    Eventually (step1 Host.exe) (goal m0 b) s := by
  have hw := stack_le.2.2.2.1
  let env := Env.ofMachine s.data [(base m0 320, 320), (m0.regs.X1.toBitVec, 56), (ba.ood, 8)]
  have hi := h.oodIn
  have hz := BufEWAt.of_same h.ood.1 (same_of h.hN hf hi) (by native_decide)
  have hn : v.z.toList.length ≤ 30 := hz.1
  have hbo : Apart m0.regs.X1.toBitVec 56 ba.ood 8 :=
    NativeRustcVm.Apart.mono h.aparts.2.2.1 (by rfl) (Nat.le_refl _) (by rfl)
      (Nat.add_le_add_left (by decide : 8 ≤ eqClaimBytes) _)
  have ho : WordAt s.data.dmem (m0.regs.X1.toBitVec + BitVec.ofNat 64 48) (UInt64.ofBitVec ba.ood) :=
    h.word hf 6 (by native_decide)
  obtain ⟨hwf, hm⟩ := basis_env h hf hx22 (WhirIn.mono hi (by native_decide)) hbo ho
  have hl : env.load 2 0 8 = v.z.toList.length.toUInt64.toBitVec :=
    Ring.load_word (by change WordAt s.data.dmem (ba.ood + 0#64) _; rw [BitVec.add_zero]; exact hz.2.1)
  have hp' : env.load 1 48 8 = ba.ood := Ring.load_word (env := env) (r := 1) (off := 48) ho
  have hl' : v.z.toList.length.toUInt64.toNat = v.z.toList.length := natCast_toUInt64_toNat (by omega)
  have hb : v.z.toList.length.toUInt64.toBitVec.ult 31#64 = true := count_ult hn (by native_decide)
  have h16 : env.load 0 16 8 = m0.regs.X3.toBitVec :=
    Ring.load_word (env := env) (r := 0) (off := 16) (hf.slots (16, .X3) (by simp [slots, slots0]))
  refine exec_at (inf hp b24_in_code (by native_decide)) run_b24 hwf pc hm fun s1 ms pc1 ↦ ?_
  have f1 : Fr1 m0 s1.data := Fr.ofBlock hf hm ms hwf rfl rfl rfl (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hd := ms.dmem_eq hwf rfl
  have x0 : s1.data.regs.X0.toBitVec = addr m0 72 := ms.regs .X0 _ rfl
  have x1 : s1.data.regs.X1 = UInt64.ofBitVec (ba.ood + BitVec.ofNat 64 8) := reg_eq <| by
    refine (ms.regs .X1 _ rfl).trans ?_
    change (Sym.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 31))
      (.bin .add .W64 (.load 1 48 8) (.lit 8)) (.lit 8)).eval env = _
    sym_simp
    rw [hl, hp', hb]; rfl
  have x2 : s1.data.regs.X2 = v.z.toList.length.toUInt64 := reg_eq <| by
    refine (ms.regs .X2 _ rfl).trans ?_
    change (Sym.ite (.cmp .ult .W64 (.load 2 0 8) (.lit 31)) (.load 2 0 8) (.lit 0)).eval env = _
    sym_simp
    rw [hl, hb]; rfl
  have x3 : s1.data.regs.X3 = m0.regs.X2 := (reg_of ms (r := .X3) rfl rfl).trans hx21
  have x4 : s1.data.regs.X4 = m0.regs.X3 := reg_of ms (r := .X4) rfl h16
  have hpre : EqEvalPre s1.data := by
    refine ⟨f1.stackOk h.stackOk rfl hw, ?_, ?_, ?_⟩
    · unfold SliceOk
      rw [x1, x2, hl', UInt64.toBitVec_ofBitVec]
      exact h.argOk f1 (WhirIn.sub hi (o := 8) (by unfold eqClaimBytes NativeRustcVm.Layout.stackCap; omega)) hw
    · rw [x3, x4]; exact h.argOk f1 h.point hw
    · rw [x0]; exact frame_arg h f1 (by native_decide) hw
  refine Fr.leafIn f1 h.hN hw (lo := 72) (n := 24) (by native_decide) (fun _ h ↦ False.elim (List.not_mem_nil h))
    (by native_decide) (fun _ h ↦ h.elim) heq pc1 hpre (fun _ hq ↦ ⟨?_, hq.2.2⟩) fun t ft ht hk ↦ ?_
  · exact NativeRustcVm.SameOutside.mono hq.2.1 fun p hp ↦ by
      rw [x0] at hp; exact hp.elim (fun h ↦ .inr (.inl h)) Or.inl
  · obtain ⟨he, hc, -⟩ := ht
    have hzs : slice s1.data s1.data.regs.X1 s1.data.regs.X2 = v.z := by
      unfold slice
      rw [x1, x2, UInt64.toBitVec_ofBitVec, hl', hd]
      change (NativeRustcVm.ewsOf s.data.dmem (ba.ood + 8#64) v.z.toList.length).toArray = v.z
      rw [NativeRustcVm.ewsOf_of_ewsAt hz.2.2, Array.toArray_toList]
    rw [x0, hzs, h.xpt_eq f1 x3 x4] at he
    rw [x0] at hc
    have hsc' : EWAt s1.data.dmem (addr m0 176) sc := by rwa [hd]
    exact ood_product hp h hmul rfl ft a ((hk .X25 rfl).trans ((reg_of ms (r := .X25) rfl rfl).trans ha0))
      ((hk .X26 rfl).trans ((reg_of ms (r := .X26) rfl rfl).trans ha1))
      ((hk .X27 rfl).trans ((reg_of ms (r := .X27) rfl rfl).trans ha2)) sc
      (call_keep (le_trans hw h.hN) f1.sp (by native_decide) (by native_decide) (by native_decide) hsc' hc) he hr

/-- The selected scale multiplies the OOD equality weight, completing the basis dot product. -/
theorem finish (hp : Placed code k) (h : In m0 ba b v)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqEval.entryLabel) EqEvalPre EqEvalPost)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (pc : st.pc = Host.addrOf (k + b21Offset)) (he : End m0 ba b v st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ BasisWEvalPost b m0 s.data) st := by
  let W := ws v (xpt m0) v.cs.size
  let j := W.size
  have hres : dot b.scales W + sAt b.scales j * eqEval v.z (xpt m0) = b.eval (xpt m0) := by
    rw [eval_eq h, dot_push]
  refine he.keep.fr.regsBlock (inf hp b21_in_code (by native_decide)) run_b21 pc rfl rfl rfl fun s hf _ hm p ↦ ?_
  have hz : (st.data.regs.X24.toBitVec == st.data.regs.X28.toBitVec) = decide (ba.count ≤ j) := by
    rw [he.acc.x24, he.acc.x28]; exact h.scale_beq j
  simp only [PcOk] at p
  sym_simp at p
  change s.pc = (if (st.data.regs.X24.toBitVec == st.data.regs.X28.toBitVec) = true then _ else _) at p
  rw [hz] at p
  have rg (r : XReg) : s.data.regs.getXReg r = st.data.regs.getXReg r :=
    reg_of hm (r := r) (v := .reg r) (by cases r <;> rfl) rfl
  have run (t : MachineState) (p : t.pc = Host.addrOf (k + b24Offset)) (hf : Fr1 m0 t.data)
      (hregs : ∀ r ∈ [XReg.X21,.X22,.X25,.X26,.X27], t.data.regs.getXReg r = s.data.regs.getXReg r)
      (hs : EWAt t.data.dmem (addr m0 176) (sAt b.scales j)) : Eventually (step1 Host.exe) (goal m0 b) t := by
    have r (r : XReg) (hr : r ∈ [XReg.X21,.X22,.X25,.X26,.X27]) := (hregs r hr).trans (rg r)
    exact ood_eq hp h heq hmul p hf ((r .X21 (by simp)).trans he.keep.x21) ((r .X22 (by simp)).trans he.keep.x22)
      _ ((r .X25 (by simp)).trans he.acc.x25) ((r .X26 (by simp)).trans he.acc.x26)
      ((r .X27 (by simp)).trans he.acc.x27) _ hs hres
  by_cases hj : ba.count ≤ j
  · have p23 : s.pc = Host.addrOf (k + b23Offset) :=
      (by simpa only [hj, decide_true, ↓reduceIte] using p : s.pc = Labels.label label_18).trans (hp.label label_18_at)
    refine zeroScale hp h b23_in_code (by native_decide) run_b23 p23 hf (by native_decide) (o := 176) hj
      (by native_decide) (by native_decide) (next := .reg .X24) (by unfold ScaleWrites; native_decide)
      fun t ft pt mt _ hs ↦ run t pt ft (fun r _ ↦ reg_of mt (r := r) (v := .reg r) (by cases r <;> rfl) rfl) hs
  · have p22 : s.pc = Host.addrOf (k + b22Offset) := by
      simpa only [decide_eq_false hj, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b21_next] using p
    have hsc : s.data.regs.X24.toBitVec = ba.scales + BitVec.ofNat 64 (24 * j) :=
      (congrArg UInt64.toBitVec (rg .X24)).trans (by
        change st.data.regs.X24.toBitVec = _
        rw [he.acc.x24, show min (ws v (xpt m0) v.cs.size).size ba.count = j from
          Nat.min_eq_left (show j ≤ ba.count by omega)])
    refine takeScale hp h b22_in_code (by native_decide) run_b22 p22 hf (by native_decide) (j := j) (o := 176)
      (by omega) (by native_decide) hsc (by native_decide) (δ := 0) (by unfold ScaleWrites; native_decide)
      fun t ft pt mt _ hs ↦ run t (pt.trans (hp.label label_19_at)) ft (fun r hr ↦ ?_) hs
    exact reg_of mt (r := r) (v := .reg r) (by cases r <;> first | rfl | contradiction) rfl

end

end NativeRustcVmArm.Whir.BasisWEval
