module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Whir.VerifyStackedOpening.CountLoop

/-!
# `verify_stacked_opening`: the frame's words, the calls

`FW d m0 L`: the frame holds word `v` at offset `o` for each `(o, v)` of `L`; kept across a call
writing below the frame and in the outputs (`fw_call`), across a block whose writes miss them
(`fw_block`); a block's write (`fw_write`); read back (`fw_load`). `mul_call`: `EW::mul` from a
state of the frame. `out_keep`: bytes of the outputs a callee does not write.
-/

namespace NativeRustcVmArm.Whir.VerifyStackedOpening

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir NativeRustcVmArm.Vm.VerifyStackedOpening

@[expose] public section

/-- The frame's words. -/
def FW (d : Mem 64) (m0 : MachineData) (L : List (Nat × UInt64)) : Prop :=
  ∀ o v, (o, v) ∈ L → NativeRustcVm.WordAt d (loc m0 o) v

end

public section

section
variable {m0 : MachineData}

theorem FW.nil (d : Mem 64) (m0 : MachineData) : FW d m0 [] := fun _ _ h ↦ by cases h

theorem FW.cons {d : Mem 64} {o : Nat} {v : UInt64} {L : List (Nat × UInt64)}
    (h : NativeRustcVm.WordAt d (loc m0 o) v) (hL : FW d m0 L) : FW d m0 ((o, v) :: L) := by
  intro o' v' hp
  rcases List.mem_cons.mp hp with hp | hp
  · cases hp; exact h
  · exact hL o' v' hp

theorem FW.sub {d : Mem 64} {L L' : List (Nat × UInt64)} (h : FW d m0 L) (hs : ∀ p ∈ L', p ∈ L) :
    FW d m0 L' := fun o v hp ↦ h o v (hs _ hp)

theorem FW.get {d : Mem 64} {L : List (Nat × UInt64)} (h : FW d m0 L) {o : Nat} {v : UInt64}
    (hp : (o, v) ∈ L) : NativeRustcVm.WordAt d (loc m0 o) v := h o v hp

end

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- **Across a call** writing below the frame and in the outputs. -/
theorem fw_call (h : Parts a s layout target coefficients point slices cs z value m0)
    {st : MachineData} (hf : VFr m0 st) {N' : Nat}
    (hle : 560 + N' ≤ verifyStackedOpeningStack) {d' : Mem 64}
    (hs : SameOutside st.dmem d' fun q ↦ InRange (stackBelow st N') N' q ∨ outs m0 q)
    {L : List (Nat × UInt64)} (hL : ∀ p ∈ L, p.1 + 8 ≤ 560) (hw : FW st.dmem m0 L) :
    FW d' m0 L := fun o v hp ↦ by
  have := Fr.bytes_keep (o' := 0) (n' := 0) hf h.hN h.ctx.frame_outs hle (by decide)
    (NativeRustcVm.SameOutside.mono hs fun q hq ↦ by
      rcases hq with hq | hq
      · exact .inl hq
      · exact .inr (.inr hq)) (o := o) (bs := NativeRustcVm.wordBytes v)
    (by rw [NativeRustcVm.length_wordBytes]; exact hL _ hp) (.inr (by omega)) (hw o v hp)
  exact this

/-- **Across a block** whose writes miss the words. -/
theorem fw_block {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    (h0 : env.regions[0]? = some (base m0 560, 560)) {L : List (Nat × UInt64)}
    (hmiss : L.all (fun p ↦ missFrame S p.1 8 && decide (p.1 + 8 ≤ 560)) = true)
    (hw : FW env.mem0 m0 L) : FW m.dmem m0 L := fun o v hp ↦ by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmiss
  obtain ⟨h1, h2⟩ := hmiss _ hp
  exact bytes_block hm hwf h0 h1 h2 (NativeRustcVm.length_wordBytes _) (hw o v hp)

/-- **Across a block** whose writes miss the words, the offsets checked on their own. -/
theorem fw_block' {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    (h0 : env.regions[0]? = some (base m0 560, 560)) {L : List (Nat × UInt64)} (os : List Nat)
    (hos : L.map Prod.fst = os)
    (hmiss : os.all (fun o ↦ missFrame S o 8 && decide (o + 8 ≤ 560)) = true)
    (hw : FW env.mem0 m0 L) : FW m.dmem m0 L := fun o v hp ↦ by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmiss
  obtain ⟨h1, h2⟩ := hmiss o (by rw [← hos]; exact List.mem_map.mpr ⟨(o, v), hp, rfl⟩)
  exact bytes_block hm hwf h0 h1 h2 (NativeRustcVm.length_wordBytes _) (hw o v hp)

/-- **A block's write** of `v` at offset `o` of the frame. -/
theorem fw_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h0 : env.regions[0]? = some (base m0 560, 560)) {o : Nat} (ho : o + 8 ≤ 560) {v : Sym}
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) :
    NativeRustcVm.WordAt m.dmem (loc m0 o) (UInt64.ofBitVec (v.eval env)) := by
  have := hm.bytesAt_write h0 ho hw
  rw [wordBytes_reg] at this
  exact this

omit [Kraken.Labels] in
/-- **A word read back** by a block of the frame. -/
theorem fw_load {env : Env} (hb0 : env.base 0 = base m0 560) {L : List (Nat × UInt64)}
    (hw : FW env.mem0 m0 L) {o : Nat} {v : UInt64} (hp : (o, v) ∈ L) :
    env.load 0 o 8 = v.toBitVec :=
  load_word (by rw [hb0]; exact hw o v hp)

end

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

omit [Host] in
/-- Words read by a symbolic block over the frame. -/
theorem fw_ew_load [Kraken.Labels] {env : Env} (hb : env.base 0 = base m0 560)
    {o : Nat} {e : EW} (he : NativeRustcVm.EWAt env.mem0 (loc m0 o) e) :
    env.load 0 o 8 = e.c0.toBitVec ∧ env.load 0 (o + 8) 8 = e.c1.toBitVec ∧
      env.load 0 (o + 16) 8 = e.c2.toBitVec := by
  refine ⟨load_word (hb ▸ he.limb0), load_word ?_, load_word ?_⟩
  · rw [hb, ← NativeRustcVm.addr_add_add]; exact he.limb1
  · rw [hb, ← NativeRustcVm.addr_add_add]; exact he.limb2

omit [Host] in
/-- Three words written by a symbolic block over the frame. -/
theorem fw_ew_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h0 : env.regions[0]? = some (base m0 560, 560)) {o : Nat} (ho : o + 24 ≤ 560) {x y z : Sym}
    (hx : ∀ i < 8, findWrite 0 (o + i) S.mem = some (x, i))
    (hy : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (y, i))
    (hz : ∀ i < 8, findWrite 0 (o + 16 + i) S.mem = some (z, i)) :
    NativeRustcVm.EWAt m.dmem (loc m0 o)
      ⟨UInt64.ofBitVec (x.eval env), UInt64.ofBitVec (y.eval env), UInt64.ofBitVec (z.eval env)⟩ := by
  apply NativeRustcVm.ewAt_iff.mpr
  refine ⟨fw_write hm h0 (by omega) hx, ?_, ?_⟩
  · rw [NativeRustcVm.addr_add_add]; exact fw_write hm h0 (by omega) hy
  · rw [NativeRustcVm.addr_add_add]; exact fw_write hm h0 (by omega) hz

/-- An EW range in the frame supplies a field call's argument. -/
theorem Parts.local_read (h : Parts a s layout target coefficients point slices cs z value m0)
    {st : MachineData} (hf : VFr m0 st) {N o : Nat} (hle : 560 + N ≤ verifyStackedOpeningStack)
    (ho : o + 24 ≤ 560) : Readable st (loc m0 o) 24 ∧ OffStack st (loc m0 o) 24 N :=
  let ho := h.ctx.localOk hf hle ho
  ⟨⟨ho.1, ho.2.1⟩, ho.2.2.2.2.1⟩

/-- An EW range in an input supplies a field call's argument. -/
theorem Parts.input_read (h : Parts a s layout target coefficients point slices cs z value m0)
    {st : MachineData} (hf : VFr m0 st) {N : Nat} {r : NativeRustcVm.Region}
    (hle : 560 + N ≤ verifyStackedOpeningStack) (hr : r ∈ vsoInputs m0) {o : Nat}
    (ho : o + 24 ≤ r.size) :
    Readable st (off r.addr o) 24 ∧ OffStack st (off r.addr o) 24 N := by
  have hi := (h.ins r hr).1
  have hn := hi.1.2
  refine ⟨⟨NativeRustcVm.Mapped.sub (h.in_ok hf hr).1 ho, NativeRustcVm.NoWrap.sub hn ho⟩, ?_⟩
  exact NativeRustcVm.Apart.mono (hf.apart h.hN hi.2 hle)
    (by rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)]; omega)
    (by rw [NativeRustcVm.toNat_add_ofNat (by unfold NoWrap at hn; omega)]; omega) le_rfl le_rfl

/-- EW multiplication with the result in a scratch slot. -/
theorem mul_call (h : Parts a s layout target coefficients point slices cs z value m0)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (hf : VFr m0 st.data)
    (hpc : st.pc = Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    {o : Nat} (ho : o + 24 ≤ 560) (hos : ∀ p ∈ slots, o + 24 ≤ p.1 ∨ p.1 + 8 ≤ o)
    (hx0 : st.data.regs.X0.toBitVec = loc m0 o)
    (h1 : Readable st.data st.data.regs.X1.toBitVec 24 ∧ OffStack st.data st.data.regs.X1.toBitVec 24 ewMulStack)
    (h2 : Readable st.data st.data.regs.X2.toBitVec 24 ∧ OffStack st.data st.data.regs.X2.toBitVec 24 ewMulStack)
    {x y : EW} (hax : NativeRustcVm.EWAt st.data.dmem st.data.regs.X1.toBitVec x)
    (hay : NativeRustcVm.EWAt st.data.dmem st.data.regs.X2.toBitVec y)
    (cont : ∀ m2, VFr m0 m2 → NativeRustcVm.EWAt m2.dmem (loc m0 o) (x * y) →
      (∀ r, calleeSaved r = true → m2.regs.getXReg r = st.data.regs.getXReg r) →
      SameOutside st.data.dmem m2.dmem (fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨
        InRange (loc m0 o) 24 q) →
      Kept st.data.dmem m2.dmem → Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hle : 560 + ewMulStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; decide
  have h0 := h.local_read hf hle ho
  have hp : EWMulPre st.data := ⟨h.ctx.stackOk hf hle, hx0 ▸ h0.1, hx0 ▸ h0.2, h1.1, h1.2, h2.1, h2.2⟩
  refine Fr.callW hf h.hN hle (fun _ h ↦ by cases h) slots_le h.ctx.frame_outs ho hos
    (spec_with hmul fun m ↦ m.regs.X0.toBitVec = loc m0 o) (fun m m' ⟨hq, he⟩ ↦ ?_)
    hpc ⟨hp, hx0⟩ fun m2 hf2 ⟨hq, _⟩ hcs ↦ ?_
  · refine ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ ?_, hq.2.2⟩
    rcases hq' with hq' | hq'
    · exact .inr (.inl (by change InRange (loc m0 o) 24 q; rw [← he]; exact hq'))
    · exact .inl hq'
  · exact cont m2 hf2 (hx0 ▸ hq.1 x y hax hay) hcs
      (NativeRustcVm.SameOutside.mono hq.2.1 fun q hq' ↦ hq'.elim (fun hq' ↦ .inr (hx0 ▸ hq')) .inl)
      hq.2.2.2.2

end

end

end NativeRustcVmArm.Whir.VerifyStackedOpening
