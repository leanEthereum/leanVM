module

public import Bridge.NativeRustcVmArm.Code.Vm.SpongeWSqueeze.Names
public import NativeRustcVmArm.Whir.Block
public import NativeRustcVmArm.Spec.Whir
public import NativeRustcVmArm.Sumcheck.Common
public import NativeRustcVm.Whir.Sample
public import NativeRustcVm.Transcript.Update

/-!
# Calls from a frame holding a `TState`

`TCtx m0 F N t a outs`: the entry `m0` of a function keeping a `F`-byte frame of its `N` bytes of
stack, with the `TState` at `t` (reading the decoded area `a`) among its outputs `outs`, which are
apart from the frame, the round constants and the decoded area. In a state of the frame (`Fr`) a
callee using `N'` bytes below the frame gets its stack (`stackOk`), the round constants (`rcAt`),
the `TState`'s footprint (`tstateOk`), an output in the frame (`localOk`) or among the caller's
(`outOk`). `Fr.callW`: a call whose writes are its stack, a range of the frame off the slots, and
the outputs. `tsqueeze`: `SpongeW::squeeze` on the `TState`'s sponge.
-/

namespace NativeRustcVmArm.Whir

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring

public section

/-- **A call** whose writes are its stack (`N'` bytes below the frame), the frame's `n` bytes at
`o` (off the slots), and the outputs: the frame kept. -/
theorem _root_.NativeRustcVmArm.Ring.Fr.callW [Host] {m0 : MachineData} {F N : Nat}
    {slots : List (Nat × XReg)} {keep : List XReg} {outs : BitVec 64 → Prop} {l : Label}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {N' : Nat}
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (h : Fr m0 F N slots keep outs st.data) (hN : N ≤ m0.regs.SP.toNat) (hle : F + N' ≤ N)
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) (hsl : ∀ p ∈ slots, p.1 + 8 ≤ F)
    (hfr : ∀ q, outs q → ¬InRange (base m0 F) F q) {o n : Nat} (hon : o + n ≤ F)
    (hos : ∀ p ∈ slots, o + n ≤ p.1 ∨ p.1 + 8 ≤ o) (hspec : Spec (Kraken.Labels.label! l) P Q)
    (hQ : ∀ m m', Q m m' → SameOutside m.dmem m'.dmem (fun q ↦
      InRange (stackBelow m N') N' q ∨ InRange (base m0 F + BitVec.ofNat 64 o) n q ∨ outs q) ∧
      Saved m m')
    (hpc : st.pc = Kraken.Labels.label! l ∧ retOf st.data = next) (hP : P st.data)
    (cont : ∀ m2, Fr m0 F N slots keep outs m2 → Q st.data m2 →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st :=
  Eventually.bind (Spec.apply hspec hpc.1 hP) fun ⟨m2, pc⟩ ⟨hpc', hq⟩ ↦ by
    simp only at hpc' hq
    rw [hpc', hpc.2]
    obtain ⟨hs, hS⟩ := hQ _ _ hq
    have hsb := stackBelow_eq h.sp (N' := N') (by omega)
    have hnw : NoWrap (base m0 (F + N')) N' := by
      unfold NoWrap; rw [base_toNat (by omega)]; have := m0.regs.SP.toNat_lt; omega
    have hnwN := base_noWrap (m0 := m0) (F := N) hN
    have hF := base_noWrap (m0 := m0) (F := F) (by omega)
    have hbF := base_toNat (m0 := m0) (F := F) (by omega)
    have hlo : NoWrap (base m0 F + BitVec.ofNat 64 o) n := NativeRustcVm.NoWrap.sub hF hon
    refine cont m2 (h.step hS.2.1 (fun r hr ↦ hS.1 r (hkeep r hr)) hS.2.2 hs (fun q hq ↦ ?_) ?_)
      hq hS.1
    · rcases hq with hq | hq | hq
      · left
        rw [hsb, Sym.inRange_iff hnw] at hq
        rw [Sym.inRange_iff hnwN, base_toNat hN]
        rw [base_toNat (by omega)] at hq
        omega
      · left
        have := NativeRustcVm.InRange.of_sub hq hF hon
        rw [NativeRustcVm.inRange_iff hF] at this
        rw [Sym.inRange_iff hnwN, base_toNat hN]
        rw [hbF] at this
        omega
      · exact .inr hq
    · intro p hp i hi hq
      have hp8 := hsl p hp
      have hq' : base m0 F + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i =
          base m0 F + BitVec.ofNat 64 (p.1 + i) := NativeRustcVm.addr_add_add _ _ _
      have hin : InRange (base m0 F) F (base m0 F + BitVec.ofNat 64 (p.1 + i)) :=
        NativeRustcVm.inRange_add (by omega) (by unfold NoWrap at hF; omega)
      rw [hq'] at hq
      rcases hq with hq | hq | hq
      · rw [hsb, Sym.inRange_iff hnw] at hq
        rw [Sym.inRange_iff hF] at hin
        rw [base_toNat (by omega)] at hq
        rw [hbF] at hin
        omega
      · rw [Sym.inRange_iff hlo, NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hF; omega),
          NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hF; omega)] at hq
        rcases hos p hp with h1 | h1 <;> omega
      · exact hfr _ hq hin

section
variable [Kraken.Labels]

/-- **A function's context** with a `TState` at `t`. -/
structure TCtx (m0 : MachineData) (F N : Nat) (t : BitVec 64) (a : NativeRustcVm.Region)
    (outs : BitVec 64 → Prop) : Prop where
  stack : StackOk m0 N
  rc : RcAt m0 N
  tok : TStateOk m0 t a N
  fp : Footprint m0.dmem t a
  hF : F ≤ N
  h16 : F % 16 = 0
  rc_outs : ∀ q, outs q → ¬InRange rcAddr 192 q
  dec_outs : ∀ q, outs q → ¬InRange a.addr a.size q
  t_outs : ∀ q, InRange t tstateBytes q → outs q
  frame_outs : ∀ q, outs q → ¬InRange (base m0 F) F q

namespace TCtx

variable {m0 : MachineData} {F N : Nat} {t : BitVec 64} {a : NativeRustcVm.Region} {outs : BitVec 64 → Prop}
  {slots : List (Nat × XReg)} {keep : List XReg} {st : MachineData}

theorem hN (c : TCtx m0 F N t a outs) : N ≤ m0.regs.SP.toNat := c.stack.2.1

theorem stackOk (c : TCtx m0 F N t a outs) (h : Fr m0 F N slots keep outs st) {N' : Nat}
    (hle : F + N' ≤ N) : StackOk st N' := h.stackOk c.stack c.h16 hle

theorem rcAt (c : TCtx m0 F N t a outs) (h : Fr m0 F N slots keep outs st) {N' : Nat}
    (hle : F + N' ≤ N) : RcAt st N' := by
  have hrc := c.rc
  have hN := c.hN
  refine Sumcheck.RcAt.sub hrc h.sp hle hN fun p hp ↦ h.same p fun hq ↦ ?_
  have hnrc : NoWrap rcAddr 192 := hrc.2.1
  rcases hq with hq | hq
  · exact NativeRustcVm.Apart.not_inRange hrc.2.2 hnrc (base_noWrap hN) hp hq
  · exact c.rc_outs _ hq hp

theorem tstateOk (c : TCtx m0 F N t a outs) (h : Fr m0 F N slots keep outs st) {N' : Nat}
    (hle : F + N' ≤ N) : TStateOk st t a N' :=
  ⟨h.apart c.hN c.tok.1 hle, h.apart c.hN c.tok.2.1 hle, c.tok.2.2⟩

/-- An output among the caller's. -/
theorem outOk (c : TCtx m0 F N t a outs) (h : Fr m0 F N slots keep outs st) {N' : Nat}
    (hle : F + N' ≤ N) {o : BitVec 64} {n : Nat} (ho : OutOk m0 t a o n N) : OutOk st t a o n N' :=
  ⟨fun i hi ↦ h.kept _ (ho.1 i hi), ho.2.1, ho.2.2.1, ho.2.2.2.1, h.apart c.hN ho.2.2.2.2.1 hle,
    ho.2.2.2.2.2⟩

/-- An output in the frame, `n` bytes at `o`. -/
theorem localOk (c : TCtx m0 F N t a outs) (h : Fr m0 F N slots keep outs st) {N' : Nat}
    (hle : F + N' ≤ N) {o n : Nat} (hon : o + n ≤ F) :
    OutOk st t a (base m0 F + BitVec.ofNat 64 o) n N' := by
  have hN := c.hN
  have hbF := base_toNat (m0 := m0) (F := F) (by have := c.hF; omega)
  have hbN : (stackBelow m0 N).toNat = m0.regs.SP.toNat - N := base_toNat hN
  have hF := base_noWrap (m0 := m0) (F := F) (by have := c.hF; omega)
  have hlo : (base m0 F + BitVec.ofNat 64 o).toNat = m0.regs.SP.toNat - F + o := by
    have := m0.regs.SP.toNat_lt
    rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hF; omega), hbF]
  have hsb : (stackBelow st N').toNat = m0.regs.SP.toNat - F - N' := by
    rw [stackBelow_eq h.sp (N' := N') (by omega), base_toNat (by omega)]; omega
  obtain ⟨hto, hda, -⟩ := c.tok
  have hrc := c.rc.2.2
  unfold Apart at hto hda hrc
  rw [hbN] at hto hda hrc
  refine ⟨fun i hi ↦ ?_, NativeRustcVm.NoWrap.sub hF hon, ?_, ?_, ?_, ?_⟩
  · have := h.kept _ (frame_mapped c.stack c.hF (o + i) (by omega))
    rwa [← NativeRustcVm.addr_add_add] at this
  all_goals unfold Apart
  all_goals rw [hlo]
  · omega
  · omega
  · rw [hsb]; omega
  · omega

end TCtx

end

/-- A contract with a condition on the entry carried to the exit. -/
theorem spec_with [NativeRustcArm.Host] {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec e P Q) (C : MachineData → Prop) :
    Spec e (fun m ↦ P m ∧ C m) (fun m m' ↦ Q m m' ∧ C m) := by
  intro m hpc
  exact Eventually.mono (h m hpc.1) fun _ hh ↦ ⟨hh.1, hh.2, hpc.2⟩

theorem sponge_le' : spongeBytes ≤ tstateBytes := by decide

/-- Squeeze the transcript's sponge, storing the three-limb challenge in the caller's frame. -/
theorem tsqueezeWrites [Host] {m0 : MachineData} {F N : Nat} {t : BitVec 64} {a : NativeRustcVm.Region}
    {outs : BitVec 64 → Prop} {slots : List (Nat × XReg)} {keep : List XReg}
    (c : TCtx m0 F N t a outs)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hf : Fr m0 F N slots keep outs st.data) (hle : F + squeezeStack ≤ N)
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) (hsl : ∀ p ∈ slots, p.1 + 8 ≤ F)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel ∧ retOf st.data = next)
    {o : Nat} (hon : o + 24 ≤ F) (hos : ∀ p ∈ slots, o + 24 ≤ p.1 ∨ p.1 + 8 ≤ o)
    (hx0 : st.data.regs.X0.toBitVec = off (base m0 F) o)
    (hx1 : st.data.regs.X1.toBitVec = t) {s : TState} (hts : TStateAt st.data.dmem t a s)
    (cont : ∀ m2 : MachineData, Fr m0 F N slots keep outs m2 →
      TStateAt m2.dmem t a (NativeRustcVm.Whir.sq s).2 →
      NativeRustcVm.EWAt m2.dmem (off (base m0 F) o) (NativeRustcVm.Whir.sq s).1 →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦
        InRange (off (base m0 F) o) 24 q ∨ InRange t spongeBytes q ∨
        InRange (stackBelow st.data squeezeStack) squeezeStack q) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hN := c.hN
  have hfp := hts.footprint
  have htok := c.tstateOk hf hle
  have hnwt : NoWrap t spongeBytes := NativeRustcVm.NoWrap.mono hfp.1.2 sponge_le'
  have hnws : NoWrap (stackBelow st.data squeezeStack) squeezeStack := by
    rw [stackBelow_eq hf.sp (by have := c.hF; omega)]
    exact NativeRustcVm.NoWrap.mono (base_noWrap (m0 := m0) (F := F + squeezeStack) (by omega))
      (by omega)
  have hout := c.localOk hf hle hon
  have hpre : SqueezePre s.sponge st.data := by
    unfold SqueezePre SpongeOk
    rw [hx0, hx1]
    refine ⟨c.stackOk hf hle, c.rcAt hf hle, ⟨NativeRustcVm.Mapped.mono hfp.1.1 sponge_le', hnwt,
      ?_, ?_⟩, hts.sponge, hout.1, hout.2.1, ?_, hout.2.2.2.2.1, hout.2.2.2.2.2⟩
    · exact NativeRustcVm.Apart.mono htok.1 le_rfl (Nat.add_le_add_left sponge_le' _) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono htok.2.2 le_rfl (Nat.add_le_add_left sponge_le' _) le_rfl le_rfl
    · exact NativeRustcVm.Apart.mono hout.2.2.1 le_rfl le_rfl le_rfl (Nat.add_le_add_left sponge_le' _)
  refine Fr.callW hf hN hle hkeep hsl c.frame_outs hon hos
    (spec_with (hsq s.sponge) fun m ↦ m.regs.X0.toBitVec = off (base m0 F) o ∧ m.regs.X1.toBitVec = t)
    (fun m m' hq ↦ ?_) hpc ⟨hpre, hx0, hx1⟩ fun m2 hf2 hq hcs ↦ ?_
  · obtain ⟨⟨-, -, hs, hsv⟩, e0, e1⟩ := hq
    refine ⟨NativeRustcVm.SameOutside.mono hs fun q hq ↦ ?_, hsv⟩
    rcases hq with hq | hq | hq
    · exact .inr (.inl (by rw [e0] at hq; exact hq))
    · right; right
      rw [e1] at hq
      exact c.t_outs _ (NativeRustcVm.InRange.mono hq hnwt hfp.1.2 le_rfl
        (Nat.add_le_add_left sponge_le' _))
    · exact .inl hq
  · obtain ⟨⟨hv, hsp, hs, hsv⟩, -, -⟩ := hq
    rw [hx0, hx1] at hs
    rw [hx1] at hsp
    refine cont m2 hf2 ?_ (hx0 ▸ hv) hcs hs
    refine hts.with_sponge (R := fun q ↦ InRange (off (base m0 F) o) 24 q ∨
      InRange (stackBelow st.data squeezeStack) squeezeStack q) hsv.2.2 ?_
      (NativeRustcVm.SameOutside.mono hs ?_) hsp
    · rintro q (hq | hq)
      · exact ⟨NativeRustcVm.Apart.not_inRange hout.2.2.1 hout.2.1 hfp.1.2 hq,
          NativeRustcVm.Apart.not_inRange hout.2.2.2.1 hout.2.1 hfp.2.1.2 hq⟩
      · exact ⟨NativeRustcVm.Apart.not_inRange htok.1.symm hnws hfp.1.2 hq,
          NativeRustcVm.Apart.not_inRange htok.2.1.symm hnws hfp.2.1.2 hq⟩
    · rintro q (hq | hq | hq)
      · exact .inr (.inl hq)
      · left
        obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
        exact ⟨i, Nat.lt_of_lt_of_le hi sponge_le', hi, rfl⟩
      · exact .inr (.inr hq)

/-- Squeeze a transcript when the callers only need the resulting challenge and transcript. -/
theorem tsqueeze [Host] {m0 : MachineData} {F N : Nat} {t : BitVec 64} {a : NativeRustcVm.Region}
    {outs : BitVec 64 → Prop} {slots : List (Nat × XReg)} {keep : List XReg}
    (c : TCtx m0 F N t a outs)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    {st : MachineState} {next : Int64} {R : MachineState → Prop}
    (hf : Fr m0 F N slots keep outs st.data) (hle : F + squeezeStack ≤ N)
    (hkeep : ∀ r ∈ keep, calleeSaved r = true) (hsl : ∀ p ∈ slots, p.1 + 8 ≤ F)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel ∧ retOf st.data = next)
    {o : Nat} (hon : o + 24 ≤ F) (hos : ∀ p ∈ slots, o + 24 ≤ p.1 ∨ p.1 + 8 ≤ o)
    (hx0 : st.data.regs.X0.toBitVec = off (base m0 F) o)
    (hx1 : st.data.regs.X1.toBitVec = t) {s : TState} (hts : TStateAt st.data.dmem t a s)
    (cont : ∀ m2 : MachineData, Fr m0 F N slots keep outs m2 →
      TStateAt m2.dmem t a (NativeRustcVm.Whir.sq s).2 →
      NativeRustcVm.EWAt m2.dmem (off (base m0 F) o) (NativeRustcVm.Whir.sq s).1 →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st :=
  tsqueezeWrites c hsq hf hle hkeep hsl hpc hon hos hx0 hx1 hts fun m fr ts ew hr _ ↦ cont m fr ts ew hr

/-- **Frame bytes across a call** writing its stack, another range of the frame and the
outputs. -/
theorem _root_.NativeRustcVmArm.Ring.Fr.bytes_keep {m0 : MachineData} {F N : Nat}
    {slots : List (Nat × XReg)} {keep : List XReg} {outs : BitVec 64 → Prop} {st : MachineData}
    (h : Fr m0 F N slots keep outs st) (hN : N ≤ m0.regs.SP.toNat)
    (hfr : ∀ q, outs q → ¬InRange (base m0 F) F q) {N' o' n' : Nat} (hle : F + N' ≤ N)
    (ho' : o' + n' ≤ F)
    {d' : Mem 64} (hs : SameOutside st.dmem d' fun q ↦ InRange (stackBelow st N') N' q ∨
      InRange (base m0 F + BitVec.ofNat 64 o') n' q ∨ outs q)
    {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ F)
    (hd : o + bs.length ≤ o' ∨ o' + n' ≤ o)
    (hb : NativeRustcVm.BytesAt st.dmem (base m0 F + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt d' (base m0 F + BitVec.ofNat 64 o) bs := by
  have hF := base_noWrap (m0 := m0) (F := F) (by omega)
  have hbF := base_toNat (m0 := m0) (F := F) (by omega)
  have hsp := m0.regs.SP.toNat_lt
  refine hb.of_sameOutside hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.addr_add_add] at hq
  have hq0 : (base m0 F + BitVec.ofNat 64 (o + i)).toNat = m0.regs.SP.toNat - F + (o + i) := by
    rw [NativeRustcVm.toNat_add_ofNat (by omega), hbF]
  rcases hq with hq | hq | hq
  · have hnw : NoWrap (base m0 (F + N')) N' := by
      unfold NoWrap; rw [base_toNat (by omega)]; omega
    rw [stackBelow_eq h.sp (N' := N') (by omega), Sym.inRange_iff hnw, base_toNat (by omega),
      hq0] at hq
    omega
  · have hlo : NoWrap (base m0 F + BitVec.ofNat 64 o') n' := NativeRustcVm.NoWrap.sub hF ho'
    rw [Sym.inRange_iff hlo, NativeRustcVm.toNat_add_ofNat (by omega), hbF, hq0] at hq
    omega
  · exact hfr _ hq (by
      rw [Sym.inRange_iff hF, hq0, hbF]; omega)

/-- The writes of a block: in region `r` apart from `[o, o + n)`, or in another region within its
size. -/
@[expose] def missAt (S : SState) (r o n : Nat) : Bool :=
  S.mem.all fun w ↦ (w.r == r && (decide (w.off + w.n ≤ o) || decide (o + n ≤ w.off))) ||
    (w.r != r && match S.regions[w.r]? with
      | some (sz, _) => decide (w.off + w.n ≤ sz)
      | none => false)

/-- The writes of a block missing `[o, o + n)` of the frame (region 0). -/
abbrev missFrame (S : SState) (o n : Nat) : Bool := missAt S 0 o n

/-- **Bytes of a region across a block** whose writes miss them. -/
theorem bytes_region [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) {r : Nat} {b : BitVec 64} {F : Nat} (h0 : env.regions[r]? = some (b, F))
    {o n : Nat} (hmem : missAt S r o n = true) (ho : o + n ≤ F) {bs : List UInt8}
    (hl : bs.length = n) (hb : NativeRustcVm.BytesAt env.mem0 (b + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have hnw := hwf.noWrap r b F h0
  refine hb.of_sameOutside (hm.sameOutside hwf) fun i hi ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ ?_
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.toNat_add_ofNat (by omega)] at h1 h2
  simp only [missAt, List.all_eq_true] at hmem
  have := hmem w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at this
  rcases this with ⟨hr, hd⟩ | ⟨hr, hsz⟩
  · rw [hr, h0] at hb'
    cases hb'
    omega
  · split at hsz
    · rename_i sz' al hreg
      obtain ⟨b'', hb'', -⟩ := hm.regions _ _ _ hreg
      rw [hb'] at hb''
      cases hb''
      have := hwf.disjoint w.r r b' b sz F hr hb' h0
      simp only [decide_eq_true_eq] at hsz
      omega
    · cases hsz

/-- **Frame bytes across a block** whose writes miss them. -/
theorem bytes_block [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WF) {b : BitVec 64} {F : Nat} (h0 : env.regions[0]? = some (b, F)) {o n : Nat}
    (hmem : missFrame S o n = true) (ho : o + n ≤ F) {bs : List UInt8} (hl : bs.length = n)
    (hb : NativeRustcVm.BytesAt env.mem0 (b + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m.dmem (b + BitVec.ofNat 64 o) bs :=
  bytes_region hm hwf h0 hmem ho hl hb

end

end NativeRustcVmArm.Whir
