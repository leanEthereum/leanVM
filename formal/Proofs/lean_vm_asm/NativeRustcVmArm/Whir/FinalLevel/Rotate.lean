module

public import Bridge.NativeRustcVmArm.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.Whir.FinalLevel.Glued

/-! The basis consumes the left rotation of the point by the number of lane folds. The
unrotated workspace point is unchanged and remains the source of each glued suffix. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.FinalLevel
open NativeRustcVm (EWAt EWsAt WordAt BufEWAt)
open NativeRustcVmArm.Transcript (load_ofMachine load_of_wordAt wordAt_write)

public section

structure RotData [Labels] (a : NativeRustcVm.Region) (m0 m : MachineData) (w : WhirStateW)
    (folded tail : Array EW) (claim : EW) (s5 : TState) : Prop where
  fr : FFr m0 m
  x19 : m.regs.X19 = m0.regs.X5
  x20 : m.regs.X20.toNat = 2 ^ mu m0
  x21 : m.regs.X21.toBitVec = bA m0
  x22 : m.regs.X22.toNat = m0.regs.X6.toNat
  x23 : m.regs.X23.toBitVec = tailAddr m0 w
  x24 : m.regs.X24.toBitVec = loc m0 1360
  x25 : m.regs.X25 = claim.c2
  x26 : m.regs.X26.toNat = (w.alphas ++ tail).size
  x27 : m.regs.X27 = claim.c1
  x28 : m.regs.X28 = claim.c0
  x29 : m.regs.X29.toBitVec = pA m0
  size : folded.size = 2 ^ mu m0
  tail_size : tail.size = mu m0
  fold : EWsAt m.dmem (loc m0 32) folded.toList
  point : EWsAt m.dmem (pointAddr m0) (w.alphas ++ tail).toList
  ptr : WordAt m.dmem (loc m0 16) (UInt64.ofBitVec (pointAddr m0))
  ts : TStateAt m.dmem (tA m0) a s5

@[expose] def rotRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

theorem RotData.saved [Labels] {a m0 m m' w folded tail claim s5}
    (h : RotData a m0 m w folded tail claim s5) (hf : FFr m0 m')
    (hk : ∀ r ∈ rotRegs, m'.regs.getXReg r = m.regs.getXReg r)
    (hf' : EWsAt m'.dmem (loc m0 32) folded.toList)
    (hp' : EWsAt m'.dmem (pointAddr m0) (w.alphas ++ tail).toList)
    (hp : WordAt m'.dmem (loc m0 16) (UInt64.ofBitVec (pointAddr m0)))
    (hs : TStateAt m'.dmem (tA m0) a s5) : RotData a m0 m' w folded tail claim s5 :=
  ⟨hf, (hk .X19 (by simp [rotRegs])).trans h.x19, (congrArg UInt64.toNat (hk .X20 (by simp [rotRegs]))).trans h.x20,
    (congrArg UInt64.toBitVec (hk .X21 (by simp [rotRegs]))).trans h.x21,
    (congrArg UInt64.toNat (hk .X22 (by simp [rotRegs]))).trans h.x22,
    (congrArg UInt64.toBitVec (hk .X23 (by simp [rotRegs]))).trans h.x23,
    (congrArg UInt64.toBitVec (hk .X24 (by simp [rotRegs]))).trans h.x24,
    (hk .X25 (by simp [rotRegs])).trans h.x25, (congrArg UInt64.toNat (hk .X26 (by simp [rotRegs]))).trans h.x26,
    (hk .X27 (by simp [rotRegs])).trans h.x27, (hk .X28 (by simp [rotRegs])).trans h.x28,
    (congrArg UInt64.toBitVec (hk .X29 (by simp [rotRegs]))).trans h.x29, h.size, h.tail_size, hf', hp', hp, hs⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {w : WhirStateW} {m0 : MachineData} {k : Nat}

theorem RotData.regs {m m' : MachineData} {folded tail claim s5}
    (h : RotData a m0 m w folded tail claim s5) (hf : FFr m0 m') (hd : m'.dmem = m.dmem)
    (hk : ∀ r ∈ rotRegs, m'.regs.getXReg r = m.regs.getXReg r) : RotData a m0 m' w folded tail claim s5 :=
  h.saved hf hk (hd ▸ h.fold) (hd ▸ h.point) (hd ▸ h.ptr) (hd ▸ h.ts)

private theorem RotData.keep (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {folded tail claim s5}
    (h : RotData a m0 m w folded tail claim s5) (hf : FFr m0 m')
    (hk : ∀ r ∈ rotRegs, m'.regs.getXReg r = m.regs.getXReg r)
    (hm : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 32) 768)
    (hp : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 16) 8)
    (hkept : Keeps m.dmem m'.dmem) (hstk : SameOutside m.dmem m'.dmem (Ctx.Stk m0)) :
    RotData a m0 m' w folded tail claim s5 := by
  have hmass : 24 * folded.size ≤ 768 := by rw [h.size]; have := c.foldedCap; omega
  exact h.saved hf hk
    (ewsAt_same h.fold hm (by rwa [Array.length_toList]))
    (ewsAt_same h.point (c.same_in hstk c.point_in) (by
      have := c.alphas
      change w.alphas.size + mu m0 ≤ 30 at this
      simp only [Array.length_toList, Array.size_append, h.tail_size]
      omega))
    (word_same h.ptr hp) (c.ts_stk hkept hstk h.ts)

theorem RotData.call (c : Ctx a s0 level ba b w m0) {m m' : MachineData} {folded tail claim s5}
    (h : RotData a m0 m w folded tail claim s5) (hf : FFr m0 m') {N lo n : Nat}
    (hle : 2256 + N ≤ finalLevelStack) (hr : lo + n ≤ 2160) (hlo : 800 ≤ lo)
    (hmem : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 lo) n q))
    (hk : Saved m m') : RotData a m0 m' w folded tail claim s5 := by
  have hw : SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N) N q ∨ InRange (loc m0 lo) n q ∨ outs m0 q) :=
    NativeRustcVm.SameOutside.mono hmem fun _ y ↦ y.elim .inl (fun x ↦ .inr (.inl x))
  exact h.keep c hf (fun r hr ↦ hk.1 r (by revert r; native_decide))
    (c.same_call h.fr hle hw (o := 32) (len := 768) (by native_decide) (.inl hlo) (hr.trans (by native_decide)))
    (c.same_call h.fr hle hw (o := 16) (len := 8) (by native_decide) (.inl (by omega)) (hr.trans (by native_decide)))
    hk.2.2 (c.call_stk h.fr hle (hr.trans (by native_decide)) hmem)

omit [Host] in
private theorem buf_eq {d : DataMem} {p : BitVec 64} {xs : List EW} (h : BufEWAt d p 30 xs) :
    NativeRustcVm.bufEWOf d p = xs := by
  unfold NativeRustcVm.bufEWOf
  have hl : xs.length ≤ 30 := h.1
  rw [NativeRustcVm.wordOf_of_wordAt h.2.1, Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
    NativeRustcVm.ewsOf_of_ewsAt h.2.2]

private theorem rotate_extend (c : Ctx a s0 level ba b w m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {st : MachineState} {next : Int64} {folded tail xs ys : Array EW} {claim : EW} {s5 : TState}
    {p : BitVec 64} (h : RotData a m0 st.data w folded tail claim s5)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel ∧ retOf st.data = next)
    (x0 : st.data.regs.X0.toBitVec = loc m0 1352) (x1 : st.data.regs.X1.toBitVec = p)
    (x2 : st.data.regs.X2.toNat = ys.size) (hbuf : BufEWAt st.data.dmem (loc m0 1352) 30 xs.toList)
    (hys : EWsAt st.data.dmem p ys.toList) (hin : WhirIn m0 p (24 * ys.size) finalLevelStack)
    (hsize : xs.size + ys.size ≤ 30)
    (cont : ∀ m', RotData a m0 m' w folded tail claim s5 → m'.regs.X0 = 1 →
      BufEWAt m'.dmem (loc m0 1352) 30 (xs ++ ys).toList →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) ⟨m', next⟩) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  have hle : 2256 + bufExtendStack ≤ finalLevelStack := by native_decide
  have hn : (NativeRustcVm.wordOf st.data.dmem (loc m0 1352)).toNat = xs.size := by
    rw [NativeRustcVm.wordOf_of_wordAt hbuf.2.1, Array.length_toList, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have hpre : BufEWExtendPre 30 st.data := by
    unfold BufEWExtendPre
    rw [x0, x1, x2, hn]
    exact ⟨by omega, (c.locIn h.fr hle (by native_decide)).1, (c.whirIn' h.fr hle hin).1,
      NativeRustcVm.Apart.symm (c.apart_loc hin (by native_decide))⟩
  have effect : ∀ m', BufEWExtendPost 30 st.data m' → SameOutside st.data.dmem m'.dmem (fun q ↦
      InRange (stackBelow st.data bufExtendStack) bufExtendStack q ∨ InRange (loc m0 1352) 728 q) := by
    intro m' hq
    refine NativeRustcVm.SameOutside.mono (x0 ▸ hq.2.1) fun _ hh ↦ hh.elim .inr .inl
  refine c.call h.fr (lo := 1352) (n := 728) hle (by native_decide) hext hpc hpre
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono (effect m' hq) fun _ hh ↦ hh.elim .inl (fun gg ↦ .inr (.inl gg)),
       hq.2.2⟩) fun m' hf' hq _ ↦ ?_
  have hv := hq.1
  rw [x0, hn, x2, ite_eq_left hsize, buf_eq hbuf, slice_eq x1 x2 hys, ← Array.toList_append] at hv
  exact cont m' (h.call c hf' hle (by native_decide) (by native_decide) (effect m' hq) hq.2.2) hv.1 hv.2

private theorem basis_call (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hbw : ∀ ba' b', Spec (Labels.label NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba' b') (BasisWEvalPost b'))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState}
    (hpc : st.pc = Host.addrOf (k + b28Offset)) (h : RotData a m0 st.data w folded tail claim s5)
    (hbuf : BufEWAt st.data.dmem (loc m0 1352) 30
      (((w.alphas ++ tail).extract m0.regs.X6.toNat (w.alphas ++ tail).size) ++
        ((w.alphas ++ tail).extract 0 m0.regs.X6.toNat)).toList)
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b30Offset) → FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X29.toBitVec = pA m0 → u.data.regs.X26.toNat = (w.alphas ++ tail).size →
      EWAt u.data.dmem (loc m0 2112) (weightAt m0.regs.X6.toNat b w tail 0) →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  let pt := w.alphas ++ tail
  let rot := pt.extract m0.regs.X6.toNat pt.size ++ pt.extract 0 m0.regs.X6.toNat
  have hn : rot.size ≤ 30 := by have := hbuf.1; rwa [Array.length_toList] at this
  have hwf := c.fwf h.fr
  have hm := c.fmatch h.fr
  refine exec_at (inf hp b28_in_code (by simp [b28])) run_b28 hwf hpc hm fun u hu hpu ↦ ?_
  have hu' : Match (fenv m0 st.data []) (after b28 fS) u.data := after_eq run_b28 ▸ hu
  have wr : ∀ y ∈ (after b28 fS).mem, y.r = 0 ∧ y.off + y.n ≤ 2160 := by native_decide
  have hfu := c.fr_block h.fr hm hu' hwf rfl wr
  have hs := c.suffix_stk hu' hwf wr
  have du := h.keep c hfu (fun r hr ↦ reg_of hu' (kept_of (by native_decide) r hr) rfl)
    (Ctx.same_block hu' hwf (by native_decide) (by native_decide)) (Ctx.same_block hu' hwf (by native_decide) (by native_decide)) (hu'.kept hwf) hs
  have hcl := wordAt_write hu' (r := 0) (o := 24) rfl (by decide : 24 + 8 ≤ 2256)
    (v := .reg .X25) (by native_decide)
  change WordAt u.data.dmem (loc m0 24) st.data.regs.X25 at hcl
  rw [h.x25] at hcl
  have lcount : (fenv m0 st.data []).load 0 1352 8 = rot.toList.length.toUInt64.toBitVec :=
    load_ofMachine (r := 0) (o := 1352) rfl hbuf.2.1
  have nc : ((fenv m0 st.data []).load 0 1352 8).toNat = rot.size := by
    rw [lcount, UInt64.toNat_toBitVec, Array.length_toList, Nat.toUInt64, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  have x0 : u.data.regs.X0.toBitVec = loc m0 2104 := reg_val hu (r := .X0) (v := .ptr 0 2104) rfl
  have x1 : u.data.regs.X1.toBitVec = bA m0 := (reg_val hu (r := .X1) (v := .reg .X21) rfl).trans h.x21
  have x2 : u.data.regs.X2.toBitVec = loc m0 1360 := by
    rw [show u.data.regs.X2.toBitVec = _ from hu.regs .X2
      (.ite (.cmp .ult .W64 (.load 0 1352 8) (.lit 31)) (.reg .X24) (.lit 8)) rfl,
      ite_ult (by exact nc.trans_lt (by omega)) (by native_decide)]
    exact h.x24
  have x3 : u.data.regs.X3.toNat = rot.size := by
    rw [← UInt64.toNat_toBitVec, show u.data.regs.X3.toBitVec = _ from hu.regs .X3
      (.ite (.cmp .ult .W64 (.load 0 1352 8) (.lit 31)) (.load 0 1352 8) (.lit 0)) rfl,
      ite_ult (by exact nc.trans_lt (by omega)) (by native_decide)]
    exact nc
  have hrot : EWsAt u.data.dmem (loc m0 1360) rot.toList := by
    refine ewsAt_same ?_ (Ctx.same_block hu' hwf (o := 1360) (len := 720) (by native_decide) (by native_decide)) ?_
    · rw [← loc_off m0 1352 8]; exact hbuf.2.2
    · rw [Array.length_toList]; omega
  have hle : 2256 + basisWEvalStack ≤ finalLevelStack := by native_decide
  have hpre : BasisWEvalPre ba b u.data := by
    refine ⟨c.stackOk' hfu hle, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [x1]; exact c.basis_at hfu
    · rw [x1, x0]
      exact ⟨c.whirIn' hfu hle c.bp.1, c.apart_loc c.bp.1 (by native_decide), fun r hr ↦
        ⟨c.whirIn' hfu hle (c.bp.2.2 r hr).1, c.apart_loc (c.bp.2.2 r hr).1 (by native_decide)⟩⟩
    · rw [x3]; exact hn
    · unfold SliceOk
      rw [x2, x3]; exact c.locIn hfu hle (by change 1360 + 24 * rot.size ≤ 2256; omega)
    · rw [x0]; exact c.locIn hfu hle (by native_decide)
    · rw [x1]; exact c.bap
  have hpu' : PcOk (fenv m0 st.data []) (.call NativeRustcVmArm.Vm.BasisWEval.entryLabel)
      (Host.addrOf (k + b29Offset)) u := by simpa only [← b28_next, ← Nat.add_assoc] using hpu
  refine c.call hfu (lo := 2104) (n := 32) hle (by native_decide) (hbw ba b) hpu' hpre
    (fun m' hq ↦ ⟨optCall (x0 ▸ hq.2.1), hq.2.2⟩) fun m hfm hq _ ↦ ?_
  have eff : SameOutside u.data.dmem m.dmem (fun q ↦
      InRange (stackBelow u.data basisWEvalStack) basisWEvalStack q ∨ InRange (loc m0 2104) 32 q) := by
    refine NativeRustcVm.SameOutside.mono (x0 ▸ hq.2.1) fun _ hh ↦ hh.elim ?_ .inl
    rintro ⟨r, hr, hp'⟩
    simp only [List.mem_singleton] at hr
    subst r
    exact .inr hp'
  have dm := du.call c hfm hle (by native_decide) (by native_decide) eff hq.2.2
  have hcl' := word_same hcl
    (c.same_call hfu hle (optCall (x0 ▸ hq.2.1)) (o := 24) (len := 8) (by native_decide) (by native_decide) (by native_decide))
  have hval := hq.1
  rw [x0, slice_eq x2 x3 hrot, ← weightAt_zero] at hval
  refine c.fblock hp b29_in_code (by simp [b29]) run_b29 rfl rfl rfl hfm fun v hv hpv hfv hdv hkv ↦ ?_
  simp only [PcOk] at hpv
  rw [cbz_load (load_of_wordAt hval.1)] at hpv
  simp only [show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpv
  have dv := dm.regs hfv hdv (fun r hr ↦ hkv r (kept_of (by native_decide) r hr))
  exact done v (hpv.trans (by rw [Nat.add_assoc, b29_next]))
    ⟨dv.fr, dv.x19, dv.x20, dv.x23, dv.x28, dv.x27, dv.size, dv.tail_size, dv.fold, dv.point, dv.ptr,
      hdv ▸ hcl', dv.ts⟩ dv.x29 dv.x26 (by rw [hdv, ← loc_off m0 2104 8]; exact hval.2)

/-- Rotate by taking the suffix after the lane folds, then the prefix before them. -/
theorem rotate (hp : Placed code k) (c : Ctx a s0 level ba b w m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hbw : ∀ ba' b', Spec (Labels.label NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba' b') (BasisWEvalPost b'))
    {st : MachineState} {folded tail : Array EW} {claim : EW} {s5 : TState}
    (hpc : st.pc = Host.addrOf (k + b24Offset)) (h : RotData a m0 st.data w folded tail claim s5)
    (hdiff : st.data.regs.X2.toNat = (w.alphas ++ tail).size - m0.regs.X6.toNat)
    (done : ∀ u : MachineState, u.pc = Host.addrOf (k + b30Offset) → FinalData a m0 u.data w folded tail claim s5 →
      u.data.regs.X29.toBitVec = pA m0 → u.data.regs.X26.toNat = (w.alphas ++ tail).size →
      EWAt u.data.dmem (loc m0 2112) (weightAt m0.regs.X6.toNat b w tail 0) →
      Eventually (step1 Host.exe) (Goal a s0 level b w m0) u) :
    Eventually (step1 Host.exe) (Goal a s0 level b w m0) st := by
  let pt := w.alphas ++ tail
  let lf := m0.regs.X6.toNat
  let rest := pt.extract lf pt.size
  let pref := pt.extract 0 lf
  have hlf : lf ≤ pt.size := by rw [Array.size_append, h.tail_size]; exact c.lane
  have hn : pt.size ≤ 30 := by rw [Array.size_append, h.tail_size]; exact c.alphas
  have hrest : rest.size = pt.size - lf := by simp [rest]
  have hpref : pref.size = lf := by simp [pref, Nat.min_eq_left hlf]
  have hrp : rest.size + pref.size ≤ 30 := by rw [hrest, hpref]; omega
  have hwf := c.fwf h.fr
  have hm := c.fmatch h.fr
  refine exec_at (inf hp b24_in_code (by simp [b24])) run_b24 hwf hpc hm fun u hu hpu ↦ ?_
  have hu' : Match (fenv m0 st.data []) (after b24 fS) u.data := after_eq run_b24 ▸ hu
  have wr : ∀ y ∈ (after b24 fS).mem, y.r = 0 ∧ y.off + y.n ≤ 2160 := by native_decide
  have hfu := c.fr_block h.fr hm hu' hwf rfl wr
  have hs := c.suffix_stk hu' hwf wr
  have du := h.keep c hfu (fun r hr ↦ reg_of hu' (kept_of (by native_decide) r hr) rfl)
    (Ctx.same_block hu' hwf (by native_decide) (by native_decide)) (Ctx.same_block hu' hwf (by native_decide) (by native_decide)) (hu'.kept hwf) hs
  have hw0 : WordAt u.data.dmem (loc m0 1352) 0 := wordAt_write hu' (r := 0) (o := 1352) rfl (by native_decide)
    (v := .lit 0) (by native_decide)
  have hbuf : BufEWAt u.data.dmem (loc m0 1352) 30 (#[] : Array EW).toList :=
    ⟨by native_decide, hw0, NativeRustcVm.ewsAt_nil _ _⟩
  have x0 : u.data.regs.X0.toBitVec = loc m0 1352 := reg_val hu (r := .X0) (v := .ptr 0 1352) rfl
  have x1 : u.data.regs.X1.toBitVec = off (pointAddr m0) (24 * lf) := by
    have hl : st.data.regs.X22.toBitVec = BitVec.ofNat 64 lf := by
      apply BitVec.eq_of_toNat_eq
      rw [UInt64.toNat_toBitVec, h.x22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X6.toNat_lt]
    rw [show u.data.regs.X1.toBitVec = _ from hu.regs .X1
      (.bin .add .W64 (.bin .mul .W64 (.reg .X22) (.lit 24)) (.bin .add .W64 (.reg .X29) (.lit 32))) rfl]
    sym_simp
    rw [show (fenv m0 st.data []).regs .X22 = _ from hl, show (fenv m0 st.data []).regs .X29 = _ from h.x29]
    rw [BitVec.add_comm, ← BitVec.ofNat_mul, Nat.mul_comm]
  have x2 : u.data.regs.X2.toNat = rest.size := by
    exact (congrArg UInt64.toNat (reg_of hu (r := .X2) (v := .reg .X2) rfl rfl)).trans (hdiff.trans hrest.symm)
  have hys : EWsAt u.data.dmem (off (pointAddr m0) (24 * lf)) rest.toList := by
    rw [show rest.toList = pt.toList.drop lf by simp [rest]]
    exact NativeRustcVm.EWsAt.drop du.point lf
  have hIn : WhirIn m0 (off (pointAddr m0) (24 * lf)) (24 * rest.size) finalLevelStack :=
    WhirIn.sub c.point_in (by omega)
  have hpu' : PcOk (fenv m0 st.data []) (.call NativeRustcVmArm.Vm.BufEW30Extend.entryLabel)
      (Host.addrOf (k + b25Offset)) u := by simpa only [← b24_next, ← Nat.add_assoc] using hpu
  refine rotate_extend c hext du hpu' x0 x1 x2 hbuf hys hIn (by simp; omega) fun m dm hm0 hmBuf ↦ ?_
  have hmBuf' : BufEWAt m.dmem (loc m0 1352) 30 rest.toList := by simpa using hmBuf
  refine c.fblock hp b25_in_code (by simp [b25]) run_b25 rfl rfl rfl dm.fr fun v hv hpv hfv hdv hkv ↦ ?_
  simp only [PcOk] at hpv
  rw [cbz_ok (b := true) (congrArg UInt64.toBitVec hm0)] at hpv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpv
  have dv := dm.regs hfv hdv (fun r hr ↦ hkv r (kept_of (by native_decide) r hr))
  refine c.fblock hp b26_in_code (by simp [b26]) run_b26 rfl rfl
    (hpv.trans (by rw [Nat.add_assoc, b25_next])) hfv fun t ht hpt hft hdt hkt ↦ ?_
  have dt := dv.regs hft hdt (fun r hr ↦ hkt r (kept_of (by native_decide) r hr))
  have t0 : t.data.regs.X0.toBitVec = loc m0 1352 := reg_val ht (r := .X0) (v := .ptr 0 1352) rfl
  have t1 : t.data.regs.X1.toBitVec = pointAddr m0 := by
    rw [show t.data.regs.X1.toBitVec = _ from ht.regs .X1 (.bin .add .W64 (.reg .X29) (.lit 32)) rfl]
    sym_simp
    rw [show (fenv m0 v.data []).regs .X29 = _ from dv.x29]
  have t2 : t.data.regs.X2.toNat = pref.size := by
    exact (congrArg UInt64.toNat (reg_of ht (r := .X2) (v := .reg .X22) rfl rfl)).trans (dv.x22.trans hpref.symm)
  have hxs : EWsAt t.data.dmem (pointAddr m0) pref.toList := by
    rw [show pref.toList = pt.toList.take lf by simp [pref]]
    exact NativeRustcVm.EWsAt.take dt.point lf
  have hIn2 : WhirIn m0 (pointAddr m0) (24 * pref.size) finalLevelStack :=
    whirIn_pre c.point_in (by omega)
  have hpt' : PcOk (fenv m0 v.data []) (.call NativeRustcVmArm.Vm.BufEW30Extend.entryLabel)
      (Host.addrOf (k + b27Offset)) t := by simpa only [← b26_next, ← Nat.add_assoc] using hpt
  refine rotate_extend c hext dt hpt' t0 t1 t2 (hdt ▸ hdv ▸ hmBuf') hxs hIn2 hrp fun m' dm' h0 hrot ↦ ?_
  refine c.fblock hp b27_in_code (by simp [b27]) run_b27 rfl rfl rfl dm'.fr fun q hq hpq hfq hdq hkq ↦ ?_
  simp only [PcOk] at hpq
  rw [cbz_ok (b := true) (congrArg UInt64.toBitVec h0)] at hpq
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpq
  exact basis_call hp c hbw (hpq.trans (by rw [Nat.add_assoc, b27_next]))
    (dm'.regs hfq hdq (fun r hr ↦ hkq r (kept_of (by native_decide) r hr))) (hdq ▸ hrot) done

end
end NativeRustcVmArm.Whir.FinalLevel
