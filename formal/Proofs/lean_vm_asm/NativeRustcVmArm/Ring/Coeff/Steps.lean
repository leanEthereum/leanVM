module

public import NativeRustcVmArm.Ring.Coeff.Env

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Ring

@[expose] public section

/-- The order of the three symbolic stores in a copied element. -/
def copy3 (r dst src : Nat) : List Write :=
  [⟨r, dst+16, 8, .load 0 (src+16) 8⟩, ⟨r, dst+8, 8, .load 0 (src+8) 8⟩,
    ⟨r, dst, 8, .load 0 src 8⟩]

/-- The body blocks preserve all the loop registers until the back edge. -/
def steady (S : SState) : Prop :=
  S.sp = midS.sp ∧ S.reg .X19 = some (.reg .X19) ∧ S.reg .X20 = some (.ptr 1 96) ∧
  S.reg .X21 = some (.ptr 0 0) ∧ S.reg .X22 = some (.reg .X22) ∧
  (∀ r ∈ keep, S.reg r = some (.reg r))

instance (S : SState) : Decidable (steady S) := by unfold steady; infer_instance

instance (flo fhi olo ohi : Nat) (w : Write) : Decidable (window flo fhi olo ohi w) := by
  unfold window
  infer_instance

end

public section

variable {m0 m m' : MachineData} {p : Nat}

theorem copy_window {r dst src : Nat} {w : Write} (h : w ∈ copy3 r dst src) :
    w.r = r ∧ dst ≤ w.off ∧ w.off+w.n ≤ dst+24 := by
  simp only [copy3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl, by simp, by simp⟩

theorem copy_element [Labels] {S : SState} (hm : Match (envB m0 p m) S m')
    {r dst src sz : Nat} {a : BitVec 64} {xs ys : List Write}
    (hr : (envB m0 p m).regions[r]? = some (a,sz)) (hd : dst+24 ≤ sz)
    (hw : S.mem = xs ++ copy3 r dst src ++ ys)
    (hp : ∀ w ∈ xs, w.r ≠ r ∨ w.off+w.n ≤ dst ∨ dst+24 ≤ w.off)
    {v : EW} (hv : NativeRustcVm.EWAt m.dmem (atF m0 src) v) :
    NativeRustcVm.EWAt m'.dmem (a + BitVec.ofNat 64 dst) v := by
  have hw' : S.mem = xs ++ ⟨r, dst+16, 8, .load 0 (src+16) 8⟩ ::
      ⟨r, dst+8, 8, .load 0 (src+8) 8⟩ :: ⟨r, dst, 8, .load 0 src 8⟩ :: ys := by
    simpa [copy3, List.append_assoc] using hw
  have he := KeccakGkr.Match.ewAt_write3 hm hw' hp hr hd
  have hload := KeccakGkr.load_ew (env := envB m0 p m) (r := 0) (o := src) hv
  simpa [Sym.eval, hload.1, hload.2.1, hload.2.2] using he

theorem body_steady [Labels] (h : P m0) (b : Body m0 p m) {S : SState}
    (hm : Match (envB m0 p m) S m') (hs : steady S) (hf : CFr m0 m') : Body m0 p m' := by
  have hm0 := body_match h b
  obtain ⟨_, h19, h20, h21, h22, _⟩ := hs
  refine ⟨hf, b.lt, ?_, ?_, ?_, ?_⟩
  · rw [Match.reg_eq hm0 hm rfl h19]; exact b.x19
  · rw [Match.reg_eq hm0 hm rfl h20]; exact b.x20
  · rw [Match.reg_eq hm0 hm rfl h21]; exact b.x21
  · rw [Match.reg_eq hm0 hm rfl h22]; exact b.x22

theorem body_call (b : Body m0 p m) (hf : CFr m0 m') (hcs : ∀ r, calleeSaved r = true →
    m'.regs.getXReg r = m.regs.getXReg r) : Body m0 p m' :=
  ⟨hf, b.lt, by rw [hcs .X19 rfl]; exact b.x19, by rw [hcs .X20 rfl]; exact b.x20,
    by rw [hcs .X21 rfl]; exact b.x21, by rw [hcs .X22 rfl]; exact b.x22⟩

theorem produced_len (hp : p < 8) (b : Nat) : ((rc m0 p).1.toList ++ prods m0 p b).length = 8*p+b := by
  rw [List.length_append, rc_length1 (by omega), prods_length]

theorem put_product [Labels] (h : P m0) {j : Nat} (hj : j < 8) (d : MulD m0 p j m)
    {S : SState} (hm : Match (envB m0 p m) S m') {xs : List Write}
    (hw : S.mem = xs ++ copy3 1 (24*j) 216)
    (hxs : ∀ w ∈ xs, w.r = 0 ∧ 216 ≤ w.off ∧ w.off+w.n ≤ 240) : Produced m0 p (j+1) m' := by
  have hwin : ∀ w ∈ S.mem, window 0 0 (24*j) (24*j+24) w := by
    rw [hw]
    intro w hw
    rcases List.mem_append.mp hw with hx | hx
    · have ⟨hr, hl, hh⟩ := hxs _ hx
      exact Or.inl ⟨hr, .inr ⟨hl, hh⟩⟩
    · exact Or.inr (copy_window hx)
  have he := copy_element hm (r := 1) (a := rowA m0 p) (sz := 192) (dst := 24*j) (src := 216) rfl (by omega)
    (ys := []) (by simpa using hw) (fun w h ↦ .inl (by rw [(hxs _ h).1]; native_decide)) d.prod
  have hlen := produced_len (m0 := m0) d.lt j
  change NativeRustcVm.EWsAt _ _ _
  rw [prods_succ, ← List.append_assoc, NativeRustcVm.ewsAt_append_iff, NativeRustcVm.ewsAt_singleton_iff, hlen]
  refine ⟨out_block h d.toBody hm hwin (by native_decide) (by omega) (by have := d.lt; omega) d.out, ?_⟩
  rw [rowA, NativeRustcVm.addr_add_add] at he
  rw [Nat.mul_add, show 24 * (8 * p) = 192*p by omega]
  exact he

variable [Host]

theorem call_mul (h : P m0) (b : Body m0 p m)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {j : Nat} (hj : j < 8) {pc next : Int64}
    (hpc : pc = Labels.label Vm.EWMul.entryLabel ∧ retOf m = next)
    (h0 : m.regs.X0.toBitVec = atF m0 216) (h1 : m.regs.X1.toBitVec = fP m0 p)
    (h2 : m.regs.X2.toBitVec = atF m0 (24*j))
    (hg : GG m0 p 0 m) (ho : Produced m0 p j m) {R : MachineState → Prop}
    (cont : ∀ m', MulD m0 p j m' → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R ⟨m, pc⟩ := by
  have hn : 288 + ewMulStack ≤ ringCoefficientsStack := by native_decide
  have a0 := h.argF b.fr (lo := 216) (n := 24) (by native_decide) hn
  have a1 := h.argExt b.fr h.f h.fs (lo := 24*p) (n := 24) (by have := b.lt; omega) (by native_decide) hn
  have a2 := h.argF b.fr (lo := 24*j) (n := 24) (by omega) hn
  refine Fr.leafIn b.fr h.hN hn (by decide : 216+24 ≤ 288) keep_cs ?_ (fun _ hx ↦ h.off hx) hs hpc
    ⟨b.fr.stackOk h.st (by native_decide) hn, h0 ▸ a0.1, h0 ▸ a0.2, h1 ▸ a1.1, h1 ▸ a1.2, h2 ▸ a2.1, h2 ▸ a2.2⟩
    (fun _ q ↦ ?_) fun m' hf q hc ↦ ?_
  · exact fun a ha ↦ ⟨slots_le a ha, .inr (slots_ge a ha)⟩
  · refine ⟨NativeRustcVm.SameOutside.mono q.2.1 ?_, q.2.2⟩
    intro a ha
    rw [h0] at ha
    exact ha.elim (fun ha ↦ .inr (.inl ha)) Or.inl
  · have hh : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m ewMulStack) ewMulStack q ∨
        InRange (atF m0 216) 24 q := by
      intro a ha
      apply q.2.1 a
      rw [h0]
      exact fun ha' ↦ ha (ha'.elim Or.inr Or.inl)
    refine cont m' ⟨body_call b hf hc, fun a ha ↦ g_keep h b.fr hn hh (by native_decide) (by native_decide) ha (hg a ha),
      out_call h b.fr hn hh (by native_decide) (by rw [produced_len b.lt]; have := b.lt; omega) ho, ?_⟩
    rw [← h0]
    exact q.1 _ _ (h1 ▸ h.atFp b.fr b.lt) (h2 ▸ by simpa using hg j hj)

/-- First product: the previous block is the loop head, so there is no pending store. -/
theorem step_head (h : P m0) {i : Nat} (hk : Vm.RingCoefficients.b2.IsInfixAt Host.prog i)
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost) (b : Head m0 p m) {R : MachineState → Prop}
    (cont : ∀ m', MulD m0 p 0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+Vm.RingCoefficients.b2.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  have hwf := body_wf h b.toBody
  refine exec_then hk run_b2 hwf (body_match h b.toBody) fun st hm hpc ↦ ?_
  have hf := body_block h b.toBody hm rfl (by native_decide) (flo := 0) (fhi := 0) (olo := 0) (ohi := 0)
    (by native_decide) (by native_decide) (by native_decide)
  have hb := body_steady h b.toBody hm (by native_decide) hf
  have hd := hm.dmem_eq hwf rfl
  have hx1 := hm.regs .X1 _ (show _ = some (.reg .X19) from rfl)
  refine call_mul h hb hs (j := 0) (by native_decide) hpc (hm.regs .X0 (.ptr 0 216) rfl)
    (hx1.trans b.x19) ?_ ?_ ?_ cont
  · change (st.data.regs.getXReg .X2).toBitVec = _
    simpa [Sym.eval] using hm.regs .X2 (.ptr 0 0) rfl
  · intro j hj; rw [hd]; exact b.g j hj
  · unfold Produced; rw [hd]; exact b.out

theorem step_mul (h : P m0) {i j : Nat} (hj : j+1 < 8) {ds : List Directive} {S : SState}
    (hk : ds.IsInfixAt Host.prog i) (hx : exec ds midS = some (S, .call Vm.EWMul.entryLabel))
    (hs : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost) (b : MulD m0 p j m)
    (hb : steady S) (hw : S.mem = copy3 1 (24*j) 216)
    (h0 : S.reg .X0 = some (.ptr 0 216)) (h1 : S.reg .X1 = some (.reg .X19))
    (h2 : S.reg .X2 = some (.ptr 0 (24*(j+1) : Nat))) {R : MachineState → Prop}
    (cont : ∀ m', MulD m0 p (j+1) m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  refine exec_then hk hx (body_wf h b.toBody) (body_match h b.toBody) fun st hm hpc ↦ ?_
  have hwin : ∀ w ∈ S.mem, window 0 0 (24*j) (24*j+24) w := by
    rw [hw]
    intro w hw
    exact Or.inr (copy_window hw)
  have hf := body_block h b.toBody hm hb.1 hb.2.2.2.2.2 (by native_decide) (by omega) hwin
  have hB := body_steady h b.toBody hm hb hf
  have hg : GG m0 p 0 st.data := fun a ha ↦ g_block h b.toBody hm hwin (by omega) ha (.inr (Nat.zero_le _)) (b.g a ha)
  refine call_mul h hB hs hj hpc (hm.regs .X0 _ h0) ((hm.regs .X1 _ h1).trans b.x19) ?_ hg
    (put_product h (by omega) b hm (xs := []) hw (by simp)) cont
  change (st.data.regs.getXReg .X2).toBitVec = _
  rw [hm.regs .X2 _ h2]
  change fb m0 + BitVec.ofInt 64 ((24*(j+1) : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]

theorem call_sq (h : P m0) (b : Body m0 p m)
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    {j : Nat} (hj : j < 8) {pc next : Int64}
    (hpc : pc = Labels.label Vm.EWSqIter.entryLabel ∧ retOf m = next)
    (h0 : m.regs.X0.toBitVec = atF m0 192) (h1 : m.regs.X1.toNat = 8)
    (h2 : m.regs.X2.toBitVec = atF m0 216)
    (hg : GG m0 p j m) (ho : Produced m0 p 8 m)
    (hv : NativeRustcVm.EWAt m.dmem (atF m0 216) (gG m0 p j)) {R : MachineState → Prop}
    (cont : ∀ m', SqD m0 p j m' → Eventually (step1 Host.exe) R ⟨m', next⟩) :
    Eventually (step1 Host.exe) R ⟨m, pc⟩ := by
  have hn : 288 + ewSqIterStack ≤ ringCoefficientsStack := by native_decide
  have a0 := h.argF b.fr (lo := 192) (n := 24) (by native_decide) hn
  have a2 := h.argF b.fr (lo := 216) (n := 24) (by native_decide) hn
  have widen {a : BitVec 64} (hx : InRange (atF m0 216) 24 a) : InRange (atF m0 192) 48 a := by
    rw [show atF m0 216 = atF m0 192 + BitVec.ofNat 64 24 from (NativeRustcVm.addr_add_add (fb m0) 192 24).symm] at hx
    exact NativeRustcVm.InRange.of_sub hx (NativeRustcVm.NoWrap.sub h.frame.2 (by decide : 192+48 ≤ 288)) (by native_decide)
  have widen' {a : BitVec 64} (hx : InRange (atF m0 192) 24 a) : InRange (atF m0 192) 48 a :=
    NativeRustcVm.InRange.of_sub (o := 0) (by rw [NativeRustcVm.addr_add_zero]; exact hx)
      (NativeRustcVm.NoWrap.sub h.frame.2 (by decide : 192+48 ≤ 288)) (by native_decide)
  refine Fr.leafIn b.fr h.hN hn (by decide : 192+48 ≤ 288) keep_cs ?_ (fun _ hx ↦ h.off hx) hs hpc
    ⟨b.fr.stackOk h.st (by native_decide) hn, h0 ▸ a0.1, h0 ▸ a0.2, h2 ▸ a2.1, h2 ▸ a2.2⟩
    (fun _ q ↦ ?_) fun m' hf q hc ↦ ?_
  · exact fun a ha ↦ ⟨slots_le a ha, .inr (slots_ge a ha)⟩
  · refine ⟨NativeRustcVm.SameOutside.mono q.2.1 ?_, q.2.2⟩
    intro a ha
    rw [h0, h2] at ha
    rcases ha with ha | ha | ha
    · exact .inr (.inl (widen' ha))
    · exact .inr (.inl (widen ha))
    · exact .inl ha
  · have hh : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m ewSqIterStack) ewSqIterStack q ∨
        InRange (atF m0 192) 48 q := by
      intro a ha
      apply q.2.1 a
      rw [h0, h2]
      rintro (ha' | ha' | ha')
      · exact ha (.inr (widen' ha'))
      · exact ha (.inr (widen ha'))
      · exact ha (.inl ha')
    refine cont m' ⟨body_call b hf hc, fun a ha ↦ g_keep h b.fr hn hh (by native_decide) (by native_decide) ha (hg a ha),
      out_call h b.fr hn hh (by native_decide) (by rw [produced_len b.lt]; have := b.lt; omega) ho, ?_⟩
    rw [gG_succ b.lt hj, frobenius8_one, ← h1, ← h0]
    exact q.1 _ (h2 ▸ hv)

omit [Host] in
theorem commit_g [Labels] (h : P m0) {j : Nat} (hj : j < 8) (b : SqD m0 p j m)
    {S : SState} (hm : Match (envB m0 p m) S m') {xs : List Write}
    (hw : S.mem = xs ++ copy3 0 (24*j) 192)
    (hxs : ∀ w ∈ xs, w.r = 0 ∧ 216 ≤ w.off ∧ w.off+w.n ≤ 240) : GG m0 p (j+1) m' := by
  have hwin : ∀ w ∈ S.mem, window (24*j) (24*j+24) 0 0 w := by
    rw [hw]
    intro w hw
    rcases List.mem_append.mp hw with hh | hh
    · exact Or.inl ⟨(hxs _ hh).1, .inr (hxs _ hh).2⟩
    · exact Or.inl ⟨(copy_window hh).1, .inl (copy_window hh).2⟩
  intro a ha
  by_cases he : a = j
  · subst a
    rw [ite_eq_left (by omega)]
    exact copy_element hm (r := 0) (a := fb m0) (sz := 288) rfl (by omega) (ys := []) (by simpa using hw)
      (fun w h ↦ .inr (.inr (by have := (hxs _ h).2.1; omega))) b.sq
  · have hi : (if a < j+1 then p+1 else p) = (if a < j then p+1 else p) := by
      split <;> split <;> omega
    rw [hi]
    exact g_block h b.toBody hm hwin (by native_decide) ha (by omega) (b.g a ha)

omit [Host] in
theorem sq_regs [Labels] {S : SState} (hm : Match (envB m0 p m) S m')
    (h0 : S.reg .X0 = some (.ptr 0 192)) (h1 : S.reg .X1 = some (.lit 8))
    (h2 : S.reg .X2 = some (.ptr 0 216)) :
    m'.regs.X0.toBitVec = atF m0 192 ∧ m'.regs.X1.toNat = 8 ∧ m'.regs.X2.toBitVec = atF m0 216 :=
  ⟨hm.regs .X0 _ h0, congrArg BitVec.toNat (hm.regs .X1 _ h1), hm.regs .X2 _ h2⟩

theorem step_sq0 (h : P m0) {i : Nat} (hk : Vm.RingCoefficients.b10.IsInfixAt Host.prog i)
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    (b : MulD m0 p 7 m) {R : MachineState → Prop}
    (cont : ∀ m', SqD m0 p 0 m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+Vm.RingCoefficients.b10.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  refine exec_then hk run_b10 (body_wf h b.toBody) (body_match h b.toBody) fun st hm hpc ↦ ?_
  have hf := body_block h b.toBody hm rfl (by native_decide) (flo := 0) (fhi := 0) (olo := 168) (ohi := 192)
    (by native_decide) (by native_decide) (by native_decide)
  have hb := body_steady h b.toBody hm (by native_decide) hf
  have ⟨h0, h1, h2⟩ := sq_regs hm rfl rfl rfl
  refine call_sq h hb hs (j := 0) (by native_decide) hpc h0 h1 h2 ?_
    (put_product h (by native_decide) b hm (xs := copy3 0 216 0) rfl (fun w hw ↦ copy_window hw)) ?_ cont
  · exact fun j hj ↦ g_block h b.toBody hm (flo := 0) (fhi := 0) (olo := 168) (ohi := 192)
      (by native_decide) (by native_decide) hj (.inr (Nat.zero_le _)) (b.g j hj)
  · exact copy_element hm (r := 0) (dst := 216) (src := 0) (a := fb m0) (sz := 288)
      rfl (by native_decide) (xs := []) (ys := copy3 1 168 216) rfl (by simp) (b.g 0 (by native_decide))

theorem step_sq (h : P m0) {i j : Nat} (hj : j+1 < 8) {ds : List Directive} {S : SState}
    (hk : ds.IsInfixAt Host.prog i) (hx : exec ds midS = some (S, .call Vm.EWSqIter.entryLabel))
    (hs : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost) (b : SqD m0 p j m)
    (hb : steady S) (hw : S.mem = copy3 0 216 (24*(j+1)) ++ copy3 0 (24*j) 192)
    (h0 : S.reg .X0 = some (.ptr 0 192)) (h1 : S.reg .X1 = some (.lit 8))
    (h2 : S.reg .X2 = some (.ptr 0 216)) {R : MachineState → Prop}
    (cont : ∀ m', SqD m0 p (j+1) m' → Eventually (step1 Host.exe) R ⟨m', Host.addrOf (i+ds.length)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf i⟩ := by
  refine exec_then hk hx (body_wf h b.toBody) (body_match h b.toBody) fun st hm hpc ↦ ?_
  have hwin : ∀ w ∈ S.mem, window (24*j) (24*j+24) 192 192 w := by
    rw [hw]
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inl ⟨(copy_window h).1, .inr (copy_window h).2⟩
    · exact Or.inl ⟨(copy_window h).1, .inl (copy_window h).2⟩
  have hf := body_block h b.toBody hm hb.1 hb.2.2.2.2.2 (by omega) (by native_decide) hwin
  have hB := body_steady h b.toBody hm hb hf
  obtain ⟨h0', h1', h2'⟩ := sq_regs hm h0 h1 h2
  refine call_sq h hB hs hj hpc h0' h1' h2'
    (commit_g h (by omega) b hm hw (fun w hh ↦ copy_window hh)) ?_ ?_ cont
  · exact out_block h b.toBody hm hwin (by omega)
      (by rw [produced_len b.lt]; omega) (by rw [produced_len b.lt]; have := b.lt; omega) b.out
  · exact copy_element hm (r := 0) (dst := 216) (src := 24*(j+1)) (a := fb m0) (sz := 288) rfl
      (by native_decide) (xs := []) (ys := copy3 0 (24*j) 192) hw (by simp) (by simpa using b.g (j+1) hj)

end

end NativeRustcVmArm.Ring.Coeff
