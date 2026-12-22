module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Exit
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names

/-! Native layer operations on the stack frame. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeVm.Model
open NativeRustcVm (Region EWAt EWsAt)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVmArm.Bus.Gkr (keep_frame)

public section

variable [Host] {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
omit [Host] in
theorem branch_at [Kraken.Labels] {env : Env} {cond : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond cond l) next st) :
    (cond.eval env = true → st.pc = Kraken.Labels.label! l) ∧ (cond.eval env = false → st.pc = next) := by
  simp only [PcOk] at h
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩ <;> rw [h] <;> simp [hc]


/-- Run one block whose only writes are to locals. -/
theorem block (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {d : List Directive} {j : Nat} {S : SState} {x : Exit} {R : MachineState → Prop}
    (hd : d.IsInfixAt Host.prog j) (he : exec d frS = some (S, x)) (hpc : st.pc = Host.addrOf j)
    (hsp : S.sp = frS.sp) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ localBytes)
    (cont : ∀ st', Body m0 st'.data → Match (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) S st'.data →
      PcOk (Env.ofMachine st.data [(base m0 frameBytes, frameBytes)]) x (Host.addrOf (j + d.length)) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  exec_at hd he (wf_fr h hb) hpc (match_fr h hb) fun st' hm hp ↦ cont st' (hb.block h hm hsp hw) hm hp

/-- Stack-local bytes kept by a call whose other writes miss them. -/
theorem keep_local (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o : Nat} (hn : frameBytes + N ≤ verifyLayerStack) {X : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun q ↦ InRange (stackBelow m N) N q ∨ X q)
    {bs : List UInt8} (ho : o + bs.length ≤ frameBytes) (hx : ∀ i < bs.length, ¬X (loc m0 (o + i)))
    (hbs : NativeRustcVm.BytesAt m.dmem (loc m0 o) bs) : NativeRustcVm.BytesAt m'.dmem (loc m0 o) bs :=
  keep_frame hb.sp (hn.trans h.1.2.1) hs ho hx hbs

/-- Clear a subrange of the layer frame. -/
theorem zero_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {o n : Nat} (hon : o + n ≤ localBytes) {next : Int64}
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel ∧ retOf st.data = next)
    (hx : st.data.regs.X0.toBitVec = loc m0 o) (hn : st.data.regs.X2.toNat = n)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem (InRange (loc m0 o) n) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have hr := (ctx h).outOk (hb.at_ h) (Nc := 0) (by decide) (hon.trans (by decide))
  have pre : MemsetPre st.data := by unfold MemsetPre; rw [hx, hn]; exact ⟨hr.1, hr.2.1⟩
  refine call_foot h hb (N := 0) (by decide) hon (fun _ hw ↦ .inr hw) hs hpc pre
    (fun m' hp ↦ ⟨?_, hp.2.2.2⟩) fun m' hb' hp hg _ ↦ cont m' hb' hg hp.2.2.2.2.2 ?_
  · have hm := hp.2.2.1
    rw [hx, hn] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ .inr hw
  · have hm := hp.2.2.1
    rw [hx, hn] at hm
    exact hm

/-- Read scalars into a subrange of the layer frame. -/
theorem read_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    {s₁ : TState} (ht : TStateAt st.data.dmem (tA m0) a s₁)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s₁) (ReadScalarsPost a s₁))
    {o n : Nat} (hon : o + 24 * n ≤ localBytes) {next : Int64}
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel ∧ retOf st.data = next)
    (hx : st.data.regs.X0.toBitVec = tA m0) (ho : st.data.regs.X1.toBitVec = loc m0 o)
    (hn : st.data.regs.X2.toNat = n) {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → m'.regs.X0 = okWord ((readScalars n).run s₁).isSome →
      (∀ xs s', (readScalars n).run s₁ = some (xs, s') →
        EWsAt m'.dmem (loc m0 o) xs.toList ∧ TStateAt m'.dmem (tA m0) a s') →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m'.dmem (fun q ↦ InRange (stackBelow st.data readScalarsStack) readScalarsStack q ∨
        InRange (loc m0 o) (24 * n) q ∨ InRange (tA m0) tstateBytes q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have cx := ctx h
  have ha := hb.at_ h
  have he : frameBytes + readScalarsStack ≤ verifyLayerStack := by decide
  have pre : ReadScalarsPre a s₁ st.data := by
    unfold ReadScalarsPre
    rw [hx, ho, hn]
    exact ⟨cx.stackOk ha he, cx.rcAt ha he, ht, cx.tstateOk ha he,
      cx.outOk ha he (hon.trans (by decide))⟩
  refine call_foot h hb he hon (X := fun q ↦ InRange (loc m0 o) (24 * n) q ∨ InRange (tA m0) tstateBytes q)
    (fun _ hw ↦ hw.elim Or.inr fun ht' ↦ .inl (.inl ht')) hs hpc pre
    (fun m' hp ↦ ⟨?_, hp.2.2.2.2⟩) fun m' hb' hp hg hm ↦ ?_
  · have hm := hp.2.2.2.1
    rw [hx, ho, hn] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.elim (fun h' ↦ .inr (.inl h'))
      fun h' ↦ h'.elim (fun h'' ↦ .inr (.inr h'')) Or.inl
  · obtain ⟨h0, hw, ht', -, -⟩ := hp
    rw [hn] at h0
    rw [ho, hn] at hw
    rw [hx, hn] at ht'
    refine cont m' hb' h0 (fun xs s' hr ↦ ⟨hw xs s' hr, ?_⟩) hg hm
    exact ht' xs s' hr

/-- Multiply two cubic field values, returning the product in a frame local. -/
theorem mul_call (h : VerifyLayerPre a s c m0) {st : MachineState} (hb : Body m0 st.data)
    (hs : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {o : Nat} (hon : o + 24 ≤ localBytes) {next : Int64}
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    (hx : st.data.regs.X0.toBitVec = loc m0 o)
    {x y : EW} (h1 : EWAt st.data.dmem st.data.regs.X1.toBitVec x)
    (h2 : EWAt st.data.dmem st.data.regs.X2.toBitVec y)
    (n1 : NoWrap st.data.regs.X1.toBitVec 24) (s1 : OffStack st.data st.data.regs.X1.toBitVec 24 ewMulStack)
    (n2 : NoWrap st.data.regs.X2.toBitVec 24) (s2 : OffStack st.data st.data.regs.X2.toBitVec 24 ewMulStack)
    {R : MachineState → Prop}
    (cont : ∀ m', Body m0 m' → EWAt m'.dmem (loc m0 o) (x * y) →
      (∀ r, calleeSaved r = true → m'.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem m'.dmem →
      SameOutside st.data.dmem m'.dmem
        (fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨ InRange (loc m0 o) 24 q) →
      Eventually (step1 Host.exe) R ⟨m', next⟩) : Eventually (step1 Host.exe) R st := by
  have ha := hb.at_ h
  have he : frameBytes + ewMulStack ≤ verifyLayerStack := by decide
  have ho := (ctx h).outOk ha he (hon.trans (by decide))
  have pre : EWMulPre st.data := by
    unfold EWMulPre
    rw [hx]
    exact ⟨(ctx h).stackOk ha he, ⟨ho.1, ho.2.1⟩, ho.2.2.2.2.1,
      ⟨by simpa only [Mapped, NativeRustcVm.Mapped, NativeRustcVm.length_ewBytes] using h1.mapped, n1⟩, s1,
      ⟨by simpa only [Mapped, NativeRustcVm.Mapped, NativeRustcVm.length_ewBytes] using h2.mapped, n2⟩, s2⟩
  refine call_foot h hb he hon (fun _ hw ↦ .inr hw) hs hpc pre (fun m' hp ↦ ⟨?_, hp.2.2⟩)
    fun m' hb' hp hg hm ↦ ?_
  · have hm := hp.2.1
    unfold Changes at hm
    rw [hx] at hm
    exact NativeRustcVm.SameOutside.mono hm fun _ hw ↦ hw.symm
  · have hw := hp.1 x y h1 h2
    rw [hx] at hw
    exact cont m' hb' hw hg hp.2.2.2.2 hm

/-- Moving from one layer block to another changes the transcript only through its calls. -/
theorem keep_ts_local (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o n : Nat} (hn : frameBytes + N ≤ verifyLayerStack) (hon : o + n ≤ frameBytes)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q))
    {s₁ : TState} (ht : TStateAt m.dmem (tA m0) a s₁) : TStateAt m'.dmem (tA m0) a s₁ := by
  have cx := ctx h
  have hc := cx.tstateOk (hb.at_ h) hn
  have hnw := Bus.stack_noWrap (cx.stackOk (hb.at_ h) hn)
  refine ht.frame hk (fun q hq ↦ ?_) hs
  rcases hq with hq | hq
  · exact ⟨NativeRustcVm.Apart.not_inRange hc.1.symm hnw ht.footprint.1.2 hq,
      NativeRustcVm.Apart.not_inRange hc.2.1.symm hnw ht.footprint.2.1.2 hq⟩
  · exact Bus.Gkr.frame_not_tstate cx (range_sub cx.noWrap_fr hon hq)

/-- Every read-only entry region still contains its initial bytes. -/
theorem keep_ro (h : VerifyLayerPre a s c m0) {m : MachineData} (hb : Body m0 m)
    {r : Region} (hr : r ∈ readonly a) {bs : List UInt8} (hn : bs.length ≤ r.size)
    (ht : NativeRustcVm.BytesAt m0.dmem r.addr bs) : NativeRustcVm.BytesAt m.dmem r.addr bs := by
  refine ht.of_sameOutside hb.same fun i hi hq ↦ ?_
  have hqr : InRange r.addr r.size (r.addr + BitVec.ofNat 64 i) :=
    NativeRustcVm.inRange_add (hi.trans_le hn) (by have := (ro_ok h hr).2; unfold NativeRustcVm.NoWrap at this; omega)
  exact hq.elim (fun hs ↦ NativeRustcVm.Apart.not_inRange (ro_stack h hr) (ro_ok h hr).2
    (Bus.stack_noWrap h.1) hqr hs) (fun ho ↦ outs_not_ro h hr _ ho hqr)

/-- Before the local equality tables are constructed, only the entering stack and transcript
have been written. -/
abbrev BeforeLocal (m0 : MachineData) (d d' : DataMem) : Prop :=
  SameOutside d d' (fun q ↦ InRange (stackBelow m0 verifyLayerStack) verifyLayerStack q ∨
    InRange (tA m0) tstateBytes q)

omit [Host] in
theorem BeforeLocal.trans {m0 : MachineData} {d d' d'' : DataMem}
    (h : BeforeLocal m0 d d') (h' : BeforeLocal m0 d' d'') : BeforeLocal m0 d d'' :=
  fun q hq ↦ (h' q hq).trans (h q hq)

/-- Local writes by a callee leave the original claim and bit weights intact. -/
theorem before_call (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o n : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (hon : o + n ≤ frameBytes)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨
      InRange (loc m0 o) n q ∨ InRange (tA m0) tstateBytes q)) : BeforeLocal m0 m.dmem m'.dmem :=
  NativeRustcVm.SameOutside.mono hs fun _ hq ↦ hq.elim
    (fun hs ↦ .inl ((ctx h).inRange_stack (hb.at_ h) hN hs))
    fun ht ↦ ht.elim (fun hq ↦ .inl ((ctx h).inRange_frame (range_sub (ctx h).noWrap_fr hon hq))) Or.inr

/-- A stack-only native block also leaves the original claim and bit weights intact. -/
theorem before_block (h : VerifyLayerPre a s c m0) {m m' : MachineData}
    {S : SState} {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hwf : (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) : BeforeLocal m0 m.dmem m'.dmem :=
  NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hq ↦
    .inl ((ctx h).inRange_frame (Bus.Written.inRange (r := 0) rfl (ctx h).noWrap_fr hw hq))

/-- A contiguous local range kept by a call whose locals do not intersect it. -/
theorem local_same (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {N o n p l : Nat} (hN : frameBytes + N ≤ verifyLayerStack) (hon : o + n ≤ frameBytes)
    (hp : p + l ≤ frameBytes) (hd : o + n ≤ p ∨ p + l ≤ o)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨
      InRange (loc m0 p) l q ∨ InRange (tA m0) tstateBytes q)) :
    NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 o) n := by
  intro i hi
  have cx := ctx h
  have ha := hb.at_ h
  have hsub : InRange (loc m0 o) n (loc m0 o + BitVec.ofNat 64 i) :=
    NativeRustcVm.inRange_add hi (by unfold frameBytes at hon; omega)
  have hframe := range_sub cx.noWrap_fr hon hsub
  have hstk : ¬InRange (stackBelow m N) N (loc m0 o + BitVec.ofNat 64 i) :=
    NativeRustcVm.Apart.not_inRange (cx.apart_frame ha hN hon) (cx.noWrap_frame hon)
      (Bus.stack_noWrap (cx.stackOk ha hN)) hsub
  refine hs _ fun hq ↦ hq.elim hstk fun hq ↦ hq.elim (fun hw ↦ ?_) (Bus.Gkr.frame_not_tstate cx hframe).1
  rw [NativeRustcVm.addr_add_add] at hw
  exact Bus.Gkr.not_loc (bounds_frame.trans h.1.2.1) hp (by omega) (by omega) hw

/-- The same preservation rule for a native block storing into one local range. -/
theorem local_same_block (h : VerifyLayerPre a s c m0) {m m' : MachineData} (hb : Body m0 m)
    {S : SState} (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    {o n p l : Nat} (hon : o + n ≤ frameBytes) (hd : o + n ≤ p ∨ p + l ≤ o)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ p ≤ w.off ∧ w.off + w.n ≤ p + l) :
    NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 o) n := by
  intro i hi
  rw [NativeRustcVm.addr_add_add]
  have hwf := wf_fr h hb
  exact hm.get?_mem0 hwf (Bus.Gkr.not_written hwf (sizes := [frameBytes]) rfl (r := 0)
    (b := base m0 frameBytes) rfl (show o + i < frameBytes by omega) fun w hw' ↦
      .inl (by obtain ⟨hr, hlo, hhi⟩ := hw w hw'; exact ⟨hr, by omega⟩))

end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
