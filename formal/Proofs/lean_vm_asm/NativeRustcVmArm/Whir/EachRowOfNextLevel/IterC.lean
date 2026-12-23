module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.IterA
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul
public import NativeRustcVm.Ring.Math

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.EachRowOfNextLevel NativeVm.Model
open NativeRustcVm (Region EWAt ewOf)

public section

variable [Host] {k j : Nat} {m0 d d' : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

abbrev mulSpec := Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

omit [Host] in
theorem keepEW {p z : BitVec 64} {n : Nat} {x : EW} (hx : EWAt d.dmem p x)
    (hp : NoWrap p 24) (hz : NoWrap z n) (hap : Apart p 24 z n)
    (hc : SameOutside d.dmem d'.dmem (InRange z n)) : EWAt d'.dmem p x :=
  NativeRustcVmArm.Transcript.ewAt_frame hx hp hc (fun _ hw hp' ↦
    NativeRustcVm.Transcript.not_inRange_of_apart hap hp hz hp' hw)

omit [Host] in
theorem lambdaAt (h : Ctx a q rows m0) (f : FR m0 d) : EWAt d.dmem (lam m0) (lambdaOf m0) := by
  have hs : NativeRustcVm.Layout.Same m0.dmem d.dmem (lam m0) 24 :=
    inputSame h f ⟨lam m0, 24⟩ (by simp [Inputs]) h.lin
  change EWAt d.dmem (lam m0) (ewOf m0.dmem (lam m0))
  rw [← NativeRustcVm.ewOf_congr hs]
  exact NativeRustcVm.ewAt_of_mapped (f.readable h.lin.1).1

/-- Both multiplications use the same local result address; the left operand in the closure
is the original power for the entire turn. -/
theorem callProduct (hmul : mulSpec) (h : Ctx a q rows m0) (f : FR m0 d)
    {env : Env} {k' : Nat} {s : MachineState} (hs : s.data = d)
    (pc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) (Host.addrOf (k + k')) s)
    (x0 : d.regs.X0.toBitVec = prodAddr m0)
    (x1 : d.regs.X1.toBitVec = pow m0) {rhs : BitVec 64}
    (x2 : d.regs.X2.toBitVec = rhs) (hin : WhirIn d rhs 24 ewMulStack)
    {w x : EW} (hw : EWAt d.dmem (pow m0) w) (hx : EWAt d.dmem rhs x)
    {R : MachineState → Prop}
    (next : ∀ st, FR m0 st → EWAt st.dmem (prodAddr m0) (w * x) →
      SameOutside d.dmem st.dmem (StackOnly m0) → Saved d st →
      Eventually (step1 Host.exe) R (atBlock k k' st)) :
    Eventually (step1 Host.exe) R s := by
  have hle : F + ewMulStack ≤ N := by native_decide
  have hpre : EWMulPre d := by
    have ho := EachRow.localIn f h.stk (o := 2120) (n := 24) (by native_decide) hle (by native_decide)
    have hp := EachRow.argIn f h.stk h.win hle
    unfold EWMulPre
    rw [x0, x1, x2]
    exact ⟨f.stackOk h.stk (by native_decide) hle, ho.1, ho.2, hp.1, hp.2, hin.1, hin.2⟩
  refine call_then pc hmul (hs.symm ▸ hpre) fun ⟨dst, ret⟩ hpc ⟨val, hc, hsv⟩ ↦ ?_
  simp only at hpc
  subst ret
  change (∀ a b, EWAt s.data.dmem s.data.regs.X1.toBitVec a → EWAt s.data.dmem s.data.regs.X2.toBitVec b →
    EWAt dst.dmem s.data.regs.X0.toBitVec (a * b)) at val
  change Changes s.data dst ewMulStack s.data.regs.X0.toBitVec 24 at hc
  change Saved s.data dst at hsv
  rw [hs, x0, x1, x2] at val
  rw [hs, x0] at hc
  rw [hs] at hsv
  have hc' : ChangesIn d dst ewMulStack [⟨prodAddr m0, 24⟩] := fun p hp ↦ hc p fun he ↦
    hp (he.elim (fun h' ↦ .inl ⟨_, .head _, h'⟩) .inr)
  obtain ⟨f', mem'⟩ := callTemp (o := 2120) (n := 24) h.stk f hle (by native_decide) (by native_decide) hc' hsv
  exact next _ f' (val _ _ hw hx) mem' hsv

/-- Retain the old sum's three limbs in the saved registers across the first multiply. -/
theorem rowProduct (hp : Placed code k) (hmul : mulSpec) (h : Ctx a q rows m0)
    {b w x : EW} (hI : Ready m0 d j b w) (hfold : EWAt d.dmem (foldAddr m0) x) {R : MachineState → Prop}
    (next : ∀ st, Ready m0 st j b w → EWAt st.dmem (prodAddr m0) (w * x) →
      rg st .X19 = b.c0.toBitVec → rg st .X20 = b.c1.toBitVec → rg st .X23 = b.c2.toBitVec →
      Eventually (step1 Host.exe) R (atBlock k b8Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b7Offset d) := by
  let e := envAt m0 d [(bat m0, 24)]
  have w0 : e.WF := wfInput h.stk hI.frame h.bin
  have m0' : Match e batchS d := oneMatch h.stk hI.frame hI.cur.ptrs.x28
  obtain ⟨hb0, hb1, hb2⟩ := EachRow.loadEW (env := e) (r := 1) (o := 0) (x := b)
    (show EWAt d.dmem (off (bat m0) 0) b by rw [off_zero]; exact hI.acc.batAt)
  refine exec_then (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b7 w0 m0' fun st1 hm1 pc1 ↦ ?_
  obtain ⟨f1, mem1⟩ := blockTemps h.stk hI.frame w0 m0' hm1 rfl (by native_decide)
  have c1 : Cursor m0 st1.data j := hI.cur.block m0' hm1 (by native_decide)
  have a1 := hI.acc.keepStack h mem1
  have x0 : st1.data.regs.X0.toBitVec = prodAddr m0 := hm1.regs .X0 (.ptr 0 2120) rfl
  have x1 : st1.data.regs.X1.toBitVec = pow m0 := (hm1.regs .X1 (.reg .X25) rfl).trans hI.cur.ptrs.x25
  have x2 : st1.data.regs.X2.toBitVec = foldAddr m0 := (hm1.regs .X2 _ rfl).trans (by
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64]
    change off (rg d .X29) 8 = _
    rw [hI.cur.ptrs.x29, off_off])
  have x19 : rg st1.data .X19 = b.c0.toBitVec := (hm1.regs .X19 (.load 1 0 8) rfl).trans hb0
  have x20 : rg st1.data .X20 = b.c1.toBitVec := (hm1.regs .X20 (.load 1 8 8) rfl).trans hb1
  have x23 : rg st1.data .X23 = b.c2.toBitVec := (hm1.regs .X23 (.load 1 16 8) rfl).trans hb2
  have hs := same_region_le hm1 w0 (r := 0) (b := fb m0) (sz := F) (len := 2096) rfl (by native_decide) (by native_decide)
  have hfn : (fb m0).toNat + 2240 ≤ 2 ^ 64 := frame_nw h.stk
  have hfo : (foldAddr m0).toNat = (fb m0).toNat + 2096 := toNat_off (by omega)
  have hf' : EWAt st1.data.dmem (foldAddr m0) x := keepEW hfold (by unfold NoWrap; rw [hfo]; omega)
    (by unfold NoWrap; omega) (.inr (by rw [hfo])) hs
  have hle : F + ewMulStack ≤ N := by native_decide
  have hin := EachRow.localIn f1 h.stk (o := 2096) (n := 24) (by native_decide) hle (by native_decide)
  have pc1' : PcOk e (.call NativeRustcVmArm.Vm.EWMul.entryLabel) (Host.addrOf (k + b8Offset)) st1 := by
    simpa only [Nat.add_assoc, b7_next] using pc1
  refine callProduct (k := k) hmul h f1 rfl pc1' x0 x1 x2 hin a1.powAt hf' fun st2 f2 pr mem2 hsv ↦ ?_
  exact next _ ⟨f2, c1.call hsv, a1.keepStack h mem2⟩ pr
    ((savedBits hsv .X19 rfl).trans x19) ((savedBits hsv .X20 rfl).trans x20) ((savedBits hsv .X23 rfl).trans x23)

/-- Add all three limbs to the sum, then ask `EW::mul` for the next power. -/
theorem addAndAdvance (hp : Placed code k) (hmul : mulSpec) (h : Ctx a q rows m0)
    {b w x : EW} (hI : Ready m0 d j b w) (hprod : EWAt d.dmem (prodAddr m0) (w * x))
    (x19 : rg d .X19 = b.c0.toBitVec) (x20 : rg d .X20 = b.c1.toBitVec) (x23 : rg d .X23 = b.c2.toBitVec)
    {R : MachineState → Prop}
    (next : ∀ st, Ready m0 st j (b + w * x) w → EWAt st.dmem (prodAddr m0) (w * lambdaOf m0) →
      Eventually (step1 Host.exe) R (atBlock k b9Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b8Offset d) := by
  let e := envAt m0 d [(bat m0, 24)]
  have w0 : e.WF := wfInput h.stk hI.frame h.bin
  have m0' : Match e batchS d := oneMatch h.stk hI.frame hI.cur.ptrs.x28
  obtain ⟨load0, load1, load2⟩ := EachRow.loadEW (env := e) (r := 0) (o := 2120) hprod
  refine exec_then (b8_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b8 w0 m0' fun st1 hm1 pc1 ↦ ?_
  obtain ⟨f1, mem1⟩ := blockOutput h.stk hI.frame h.bin (.head _) w0 m0' hm1 rfl (by native_decide)
  have c1 := hI.cur.block m0' hm1 (by native_decide)
  have b1 : EWAt st1.data.dmem (bat m0) (b + w * x) := by
    have hwr := EachRow.writeEW hm1 (r := 1) (o := 0) (sz := 24) (b := bat m0) rfl (by native_decide)
      (.bin .eor .W64 (.load 0 2120 8) (.reg .X19))
      (.bin .eor .W64 (.load 0 2128 8) (.reg .X20))
      (.bin .eor .W64 (.load 0 2136 8) (.reg .X23)) (by native_decide) (by native_decide) (by native_decide)
    simp only [Sym.eval, BinOp.apply, Sym.low_W64, Sym.ext_W64] at hwr
    change EWAt st1.data.dmem (off (bat m0) 0) ⟨
      UInt64.ofBitVec (e.load 0 2120 8 ^^^ rg d .X19), UInt64.ofBitVec (e.load 0 2128 8 ^^^ rg d .X20),
      UInt64.ofBitVec (e.load 0 2136 8 ^^^ rg d .X23)⟩ at hwr
    rw [off_zero, load0, load1, load2, x19, x20, x23] at hwr
    simpa only [NativeRustcVm.Ring.EW.add_def, UInt64.ofBitVec_xor, UInt64.ofBitVec_toBitVec, UInt64.xor_comm] using hwr
  have w1 := keepEW hI.acc.powAt h.win.1.2 h.bin.1.2 (NativeRustcVmArm.Transcript.Apart.symm' h.bw) mem1
  have x0 : st1.data.regs.X0.toBitVec = prodAddr m0 := hm1.regs .X0 (.ptr 0 2120) rfl
  have x1 : st1.data.regs.X1.toBitVec = pow m0 := (hm1.regs .X1 (.reg .X25) rfl).trans hI.cur.ptrs.x25
  have x2 : st1.data.regs.X2.toBitVec = lam m0 := (hm1.regs .X2 (.reg .X24) rfl).trans hI.cur.ptrs.x24
  have hin := EachRow.argIn f1 h.stk h.lin (by decide : F + ewMulStack ≤ N)
  have pc1' : PcOk e (.call NativeRustcVmArm.Vm.EWMul.entryLabel) (Host.addrOf (k + b9Offset)) st1 := by
    simpa only [Nat.add_assoc, b8_next] using pc1
  refine callProduct (k := k) hmul h f1 rfl pc1' x0 x1 x2 hin w1 (lambdaAt h f1) fun st2 f2 pr mem2 hsv ↦ ?_
  exact next _ ⟨f2, c1.call hsv, (show Acc m0 st1.data (b + w * x) w from ⟨b1, w1⟩).keepStack h mem2⟩ pr

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
