module

public import Bridge.NativeRustcVmArm.Code.Vm.SumE.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.Sumcheck.RoundPoly.Post

/-! Read and sum the tail, shared by the equality and plain branches. -/
namespace NativeRustcVmArm.Sumcheck.RoundPoly

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : EW} {e : Option EW} {m0 : MachineData}

abbrev ReadTailSpec := ∀ a s,
  Spec (Labels.label NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s)

abbrev SumSpec := Spec (Labels.label NativeRustcVmArm.Vm.SumE.entryLabel) SumEPre SumEPost

/-- Read the tail at offset `o`, passing the exact changed range to the continuation. -/
theorem readTail (h : RoundPolyPre a s c e m0) (hrs : ReadTailSpec)
    {env : Env} {st : MachineState} {next : Int64}
    (pc : PcOk env (.call NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) next st)
    (hf : RFrame m0 st.data) {si : TState} (ht : TStateAt st.data.dmem (tAt m0) a si)
    {o n : Nat} (hon : o + 24 * n ≤ 120) (ho : o < 120)
    (h0 : st.data.regs.X0.toBitVec = tAt m0)
    (h1 : st.data.regs.X1.toBitVec = msgAt m0 + BitVec.ofNat 64 o)
    (h2 : st.data.regs.X2.toNat = n)
    {P : MachineState → Prop} (cont : ∀ st', st'.pc = next → RFrame m0 st'.data →
      st'.data.regs.X0 = okWord ((readScalars n).run si).isSome →
      (∀ xs sj, (readScalars n).run si = some (xs, sj) →
        NativeRustcVm.EWsAt st'.data.dmem (msgAt m0 + BitVec.ofNat 64 o) xs.toList ∧
          TStateAt st'.data.dmem (tAt m0) a sj) →
      SameOutside st.data.dmem st'.data.dmem (fun q ↦
        InRange (msgAt m0 + BitVec.ofNat 64 o) (24 * n) q ∨ InRange (tAt m0) tstateBytes q ∨
        InRange (stackBelow st.data readScalarsStack) readScalarsStack q) →
      Saved st.data st'.data → Eventually (step1 Host.exe) P st') :
    Eventually (step1 Host.exe) P st := by
  have ctx := ctx_of h
  have hat := hf.at_ h
  have hle : 144 + readScalarsStack ≤ roundPolyStack := by native_decide
  refine call_then pc (hrs a si) ?_ fun st' hpc hpost ↦ ?_
  · simp only [ReadScalarsPre, h0, h1, h2]
    exact ⟨ctx.stackOk hat hle, ctx.rcAt hat hle, ht, ctx.tstateOk hat hle, msgOut h hf hle hon ho⟩
  · simp only [ReadScalarsPost, h0, h1, h2] at hpost
    obtain ⟨hok, hmsg, hts, hs, hsv⟩ := hpost
    have hf' := hf.callExt h hle (R := fun q ↦
      InRange (msgAt m0 + BitVec.ofNat 64 o) (24 * n) q ∨ InRange (tAt m0) tstateBytes q)
      (fun _ hq ↦ hq.elim (.inl ∘ msgRange h hon) .inr)
      (NativeRustcVm.SameOutside.mono hs fun _ hq ↦
        hq.elim (.inl ∘ .inl) (fun hq ↦ hq.elim (.inl ∘ .inr) .inr)) hsv
    exact cont st' hpc hf' hok (fun xs sj hr ↦ ⟨hmsg xs sj hr, hts xs sj hr⟩) hs hsv

/-- `sum_e` sums a slice into the first 24 bytes of the frame. -/
theorem sumTail (h : RoundPolyPre a s c e m0) (hsum : SumSpec)
    {env : Env} {st : MachineState} {next : Int64}
    (pc : PcOk env (.call NativeRustcVmArm.Vm.SumE.entryLabel) next st)
    (hf : RFrame m0 st.data) {o : Nat} {xs : Array EW} (hon : o + 24 * xs.size ≤ 120) (ho : o < 120)
    (hxs : NativeRustcVm.EWsAt st.data.dmem (msgAt m0 + BitVec.ofNat 64 o) xs.toList)
    (h0 : st.data.regs.X0.toBitVec = fr m0) (h1 : st.data.regs.X1.toBitVec = msgAt m0 + BitVec.ofNat 64 o)
    (h2 : st.data.regs.X2.toNat = xs.size)
    {P : MachineState → Prop} (cont : ∀ st', st'.pc = next → RFrame m0 st'.data →
      NativeRustcVm.EWAt st'.data.dmem (fr m0) (sumE xs) →
      (∀ si, TStateAt st.data.dmem (tAt m0) a si → TStateAt st'.data.dmem (tAt m0) a si) →
      (∀ o bs, o + bs.length ≤ 120 →
        NativeRustcVm.BytesAt st.data.dmem (msgAt m0 + BitVec.ofNat 64 o) bs →
        NativeRustcVm.BytesAt st'.data.dmem (msgAt m0 + BitVec.ofNat 64 o) bs) →
      Saved st.data st'.data → Eventually (step1 Host.exe) P st') :
    Eventually (step1 Host.exe) P st := by
  have ctx := ctx_of h
  have hat := hf.at_ h
  have hle : 144 + sumEStack ≤ roundPolyStack := by native_decide
  have hlocal := ctx.outOk hat hle (o := 0) (n := 24) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hlocal
  have hm := msgOut h hf hle hon ho
  refine call_then pc hsum ?_ fun st' hpc hpost ↦ ?_
  · unfold SumEPre SliceOk
    rw [h0, h1, h2]
    exact ⟨ctx.stackOk hat hle, by omega, ⟨⟨hm.1, hm.2.1⟩, hm.2.2.2.2.1⟩,
      ⟨hlocal.1, hlocal.2.1⟩, hlocal.2.2.2.2.1⟩
  · obtain ⟨hsum, hs, hsv⟩ := hpost
    have hslice : slice st.data st.data.regs.X1 st.data.regs.X2 = xs := by
      unfold slice
      rw [h1, show st.data.regs.X2.toNat = xs.toList.length by simpa using h2,
        NativeRustcVm.ewsOf_of_ewsAt hxs]
    rw [h0, hslice] at hsum
    change SameOutside _ _ (fun q ↦ InRange st.data.regs.X0.toBitVec 24 q ∨
      InRange (stackBelow st.data sumEStack) sumEStack q) at hs
    rw [h0] at hs
    have hf' := hf.localCall h hle (o := 0) (n := 24) (by native_decide) (R := fun _ ↦ False)
      (fun _ hq ↦ hq.elim) (NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim
        (fun hq ↦ .inl (by rwa [NativeRustcVm.addr_add_zero])) (.inr ∘ .inr)) hsv
    have hR : ∀ q, (InRange (fr m0) 24 q ∨ InRange (stackBelow st.data sumEStack) sumEStack q) →
        InRange (stackBelow m0 roundPolyStack) roundPolyStack q := fun _ hq ↦
      hq.elim (fun hq ↦ ctx.inRange_frame (NativeRustcVm.InRange.mono hq hlocal.2.1 ctx.noWrap_fr
        (Nat.le_refl _) (Nat.add_le_add_left (by decide : 24 ≤ 144) _))) (ctx.inRange_stack hat hle)
    exact cont st' hpc hf' hsum
      (fun _ ht ↦ keep_t h hs hsv.2.2 (fun q hq ↦ .inr (hR q hq)) ht)
      (fun _ _ hsize hbytes ↦ msgKeep h hs (fun q hq ↦ stack_not_msg h (hR q hq)) hsize hbytes) hsv

end
end NativeRustcVmArm.Sumcheck.RoundPoly
