module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec
public import NativeRustcVmArm.Sumcheck.Ctx
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVm.Transcript.Update

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Sumcheck (Ctx At frAt)
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff rowsOff eqOff wordEqOff outBytes off)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev fbA (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - 272#64
abbrev loc (m : MachineData) (o : Nat) : BitVec 64 := fbA m + BitVec.ofNat 64 o
abbrev tA (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev oA (m : MachineData) : BitVec 64 := openOut m
abbrev scA (m : MachineData) : BitVec 64 := openScratch m
abbrev iwA (m : MachineData) : BitVec 64 := off (scA m) (wordEqOff + 16 * keccakInputBase)
abbrev eqA (m : MachineData) : BitVec 64 := off (scA m) eqOff
abbrev inRowA (m : MachineData) : BitVec 64 := off (scA m) rowsOff
abbrev comRowA (m : MachineData) : BitVec 64 := off (scA m) (rowsOff + 1024)

/-- The prologue's callee-saved register slots. -/
def slots : List (Nat × XReg) :=
  [(264, .X19), (256, .X20), (248, .X21), (240, .X22), (232, .X23), (224, .X24),
    (216, .X25), (208, .X26), (200, .X27), (192, .X28), (176, .X29), (184, .X30)]

abbrev wsOf (m : MachineData) : List Region :=
  [⟨tA m, tstateBytes⟩, ⟨oA m, outBytes⟩] ++ openScratchWrites (scA m)

abbrev rsOf [Labels] (a : Region) (n : Nat) (m : MachineData) : List Region :=
  [a, ewsRegion m.regs.X1.toBitVec n, ⟨m.regs.X3.toBitVec, claimBytes⟩,
    ⟨m.regs.X4.toBitVec, claimBytes⟩, ⟨scA m, weightsBytes⟩,
    ⟨off (scA m) weightsOff, weightsBytes⟩, ewsRegion (iwA m) keccakInputWords,
    rcRegion, inputWindowsRegion, ⟨m.regs.SP.toBitVec, 24⟩]

abbrev Body (m0 st : MachineData) : Prop := Frame m0 272 keccakOpenStack slots (wsOf m0) st

/-- The model's input values at entry. -/
abbrev committed (m : MachineData) : EW := ⟨m.regs.X5, m.regs.X6⟩

abbrev runOpen (s : TState) (inst : Array EW) (first claim : KeccakClaimW)
    (iw : Array EW) (m : MachineData) :=
  (keccakOpen inst.size inst first claim (committed m) (iw, openInputValue m)).run s

end

public section


/-- The saved words and output that the row update and the final check share. -/
structure DataAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (st : MachineData) : Prop where
  ts : TStateAt st.dmem (tA m0) a t
  out : NativeRustcVm.KeccakGkr.KeccakOutAt st.dmem (oA m0) p sl
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  w16 : NativeRustcVm.WordAt st.dmem (loc m0 16) (UInt64.ofBitVec (scA m0))
  w24 : NativeRustcVm.WordAt st.dmem (loc m0 24)
    (UInt64.ofBitVec (off m0.regs.X4.toBitVec 288))
  w32 : NativeRustcVm.WordAt st.dmem (loc m0 32) value.c1
  w40 : NativeRustcVm.WordAt st.dmem (loc m0 40) (m0.regs.X2 - 4)
  w48 : NativeRustcVm.WordAt st.dmem (loc m0 48) (UInt64.ofBitVec (oA m0))
  w56 : NativeRustcVm.WordAt st.dmem (loc m0 56) (UInt64.ofBitVec (iwA m0))
  w88 : NativeRustcVm.WordAt st.dmem (loc m0 88) (UInt64.ofBitVec (eqA m0))
  w96 : NativeRustcVm.WordAt st.dmem (loc m0 96) (UInt64.ofBitVec (comRowA m0))
  w104 : NativeRustcVm.WordAt st.dmem (loc m0 104) value.c0
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) m0.regs.X1
  w128 : NativeRustcVm.WordAt st.dmem (loc m0 128) gamma.c1
  w136 : NativeRustcVm.WordAt st.dmem (loc m0 136) gamma.c0
  w144 : NativeRustcVm.WordAt st.dmem (loc m0 144) m0.regs.X4

/-- The first input word, at `b23`, with both slice rows initialized. -/
structure WinAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (iw slots inputRow row : Array EW) (st : MachineData) : Prop where
  body : Body m0 st
  data : DataAt a m0 t p sl gamma value st
  x9 : st.regs.X9 = 0
  x19 : st.regs.X19 = m0.regs.X2
  x22 : st.regs.X22.toBitVec = oA m0
  x24 : st.regs.X24.toBitVec = off (oA m0) 8
  x26 : st.regs.X26 = 1
  x28 : st.regs.X28.toBitVec = eqA m0
  iw : NativeRustcVm.EWsAt st.dmem (iwA m0) iw.toList
  slots : NativeRustcVm.EWsAt st.dmem (eqA m0) slots.toList
  inputRow : NativeRustcVm.EWsAt st.dmem (inRowA m0) inputRow.toList
  row : NativeRustcVm.EWsAt st.dmem (comRowA m0) row.toList
theorem slots_le : ∀ p ∈ slots, 176 ≤ p.1 ∧ p.1 + 8 ≤ 272 := by decide

theorem all_slots : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ ([] : List XReg) := by
  intro r hr hn
  exfalso
  apply hn
  cases r <;> simp_all [calleeSaved, slots]

theorem frame_le : 272 ≤ keccakOpenStack := by decide

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 st : MachineData}

/-- The opening's read and write footprints. -/
theorem pre_areas (h : KeccakOpenPre a s inst first claim iw m0) :
    Areas m0 keccakOpenStack (wsOf m0) (rsOf a inst.size m0) := by
  unfold KeccakOpenPre at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
  exact h

theorem pre_ts (h : KeccakOpenPre a s inst first claim iw m0) : TStateAt m0.dmem (tA m0) a s :=
  h.2.2.2.1

omit [Labels] in
theorem mem_ts : (⟨tA m0, tstateBytes⟩ : Region) ∈ wsOf m0 := by simp

omit [Labels] in
theorem mem_out : (⟨oA m0, outBytes⟩ : Region) ∈ wsOf m0 := by simp

omit [Labels] in
theorem mem_eq : ewsRegion (eqA m0) 64 ∈ wsOf m0 := by simp [openScratchWrites]

omit [Labels] in
theorem mem_rows : ewsRegion (inRowA m0) 128 ∈ wsOf m0 := by simp [openScratchWrites]

theorem mem_rc : rcRegion ∈ rsOf a inst.size m0 := by simp

theorem mem_args : (⟨m0.regs.SP.toBitVec, 24⟩ : Region) ∈ rsOf a inst.size m0 := by simp

omit [Labels] in
theorem writes_ts {q : BitVec 64} (h : InRange (tA m0) tstateBytes q) : InAny (wsOf m0) q :=
  ⟨_, mem_ts, h⟩

/-- The entry supplies the common transcript context. -/
theorem ctx (h : KeccakOpenPre a s inst first claim iw m0) : Ctx m0 (tA m0) a keccakOpenStack 272 := by
  have ha := pre_areas h
  have ht := Areas.apart_stack ha mem_ts
  have har := Areas.stack_rs ha (r := a) (by simp)
  have hap := Areas.apart_rs ha mem_ts (r := a) (by simp)
  exact ⟨h.1, h.2.1, ⟨ht, har.symm, Areas.apart_rs ha mem_ts mem_rc⟩,
    ⟨Areas.ok ha (.inl mem_ts), Areas.ok ha (r := a) (.inr (by simp)), hap⟩, frame_le, by decide⟩

/-- At the body the round constants still agree with the entry. -/
theorem atBody (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) : At m0 272 st := by
  have ha := pre_areas h
  have hr := mem_rc (m0 := m0) (a := a) (inst := inst)
  refine ⟨hb.sp, hb.kept, fun p hp ↦ hb.same p ?_⟩
  refine NativeRustcVm.not_inAny_of_apart (fun r hr' ↦ ?_) (Areas.ok ha (.inr hr)).2 hp
  rcases List.mem_cons.mp hr' with rfl | hw
  · exact ⟨(Areas.stack_rs ha hr).symm, noWrap_stackBelow h.1⟩
  · exact ⟨(Areas.apart_rs ha hw hr).symm, (Areas.ok ha (.inl hw)).2⟩

/-- The caller's argument area, still readable above the frame. -/
theorem frame_args (h : KeccakOpenPre a s inst first claim iw m0) :
    Mapped m0.dmem (fbA m0) 296 ∧ NoWrap (fbA m0) 296 := by
  obtain ⟨hm, _, hn⟩ := frame_ok h.1 frame_le
  have hargs := Areas.ok (pre_areas h) (.inr mem_args)
  have e : loc m0 272 = m0.regs.SP.toBitVec := BitVec.sub_add_cancel _ _
  refine ⟨show Mapped m0.dmem (fbA m0) (272 + 24) from
    NativeRustcVm.mapped_append_iff.mpr ⟨hm, by rw [show fbA m0 + 272#64 = _ from e]; exact hargs.1⟩, ?_⟩
  have hs : m0.regs.SP.toBitVec.toNat + 24 ≤ 2 ^ 64 := hargs.2
  have hn' := h.1.2.1
  unfold NoWrap
  rw [hn]
  omega

/-- Match a block that reads from the frame, including incoming stack words. -/
theorem match_body (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) :
    (Env.ofMachine st [(fbA m0, 296)]).WF ∧ Match (Env.ofMachine st [(fbA m0, 296)]) bodyS st := by
  obtain ⟨hm, hn⟩ := frame_args h
  exact ⟨wf_one (Mapped.kept' hm hb.kept) hn,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

/-- One of the three incoming stack words. -/
theorem arg_word (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {o : Nat} (ho : o + 8 ≤ 24) :
    NativeRustcVm.WordAt st.dmem (loc m0 (272 + o))
      (NativeRustcVm.wordOf m0.dmem (off m0.regs.SP.toBitVec o)) := by
  have ha := Areas.ok (pre_areas h) (.inr mem_args)
  have hw := NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub ha.1 ho)
  have e : loc m0 (272 + o) = off m0.regs.SP.toBitVec o := by
    change fbA m0 + BitVec.ofNat 64 (272 + o) = m0.regs.SP.toBitVec + BitVec.ofNat 64 o
    rw [← NativeRustcVm.addr_add_add]; exact congrArg (· + BitVec.ofNat 64 o) (BitVec.sub_add_cancel _ _)
  rw [e]
  exact hb.bytesAt (pre_areas h) h.1 mem_args (o := o) (by rw [NativeRustcVm.length_wordBytes]; exact ho) hw

/-- Preserve the completed opening data across changes away from its frame words and outputs. -/
theorem DataAt.keep (hpre : KeccakOpenPre a s inst first claim iw m0)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st' : MachineData} {R : BitVec 64 → Prop}
    (h : DataAt a m0 t p sl gamma value st) (hk : Kept st.dmem st'.dmem)
    (hs : SameOutside st.dmem st'.dmem R)
    (hframe : ∀ o i, o ∈ [16, 24, 32, 40, 48, 56, 88, 96, 104, 112, 128, 136, 144] →
      i < 8 → ¬ R (loc m0 o + BitVec.ofNat 64 i))
    (ht : ∀ q, InRange (tA m0) tstateBytes q → ¬ R q)
    (hout : ∀ q, InRange (oA m0) outBytes q → ¬ R q)
    (ha : ∀ q, InRange a.addr a.size q → ¬ R q) :
    DataAt a m0 t p sl gamma value st' := by
  have hno := (Areas.ok (pre_areas hpre) (.inl mem_out)).2
  have keepOut {off' : Nat} {bs : List UInt8}
      (hw : NativeRustcVm.BytesAt st.dmem (off (oA m0) off') bs)
      (hl : off' + bs.length ≤ outBytes) :
      NativeRustcVm.BytesAt st'.dmem (off (oA m0) off') bs := by
    refine NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦ ?_
    change ¬ R (oA m0 + BitVec.ofNat 64 off' + BitVec.ofNat 64 i)
    rw [NativeRustcVm.addr_add_add]
    have hn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := hno
    exact hout _ (NativeRustcVm.inRange_add (by omega) (by omega))
  have w {o : Nat} {v : UInt64}
      (ho : o ∈ [16, 24, 32, 40, 48, 56, 88, 96, 104, 112, 128, 136, 144])
      (hw : NativeRustcVm.WordAt st.dmem (loc m0 o) v) :
      NativeRustcVm.WordAt st'.dmem (loc m0 o) v :=
    NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦
      hframe o i ho (by rwa [NativeRustcVm.length_wordBytes] at hi)
  refine ⟨h.ts.frame hk (fun q hq ↦ ⟨fun hq' ↦ ht q hq' hq, fun hq' ↦ ha q hq' hq⟩) hs,
    ?_, h.pointSize, w (by decide) h.w16, w (by decide) h.w24, w (by decide) h.w32,
    w (by decide) h.w40, w (by decide) h.w48, w (by decide) h.w56, w (by decide) h.w88,
    w (by decide) h.w96, w (by decide) h.w104, w (by decide) h.w112, w (by decide) h.w128,
    w (by decide) h.w136, w (by decide) h.w144⟩
  obtain ⟨⟨hpl, hpt, hp⟩, hsl, hse⟩ := h.out
  refine ⟨⟨hpl, ?_, keepOut hp ?_⟩, hsl, keepOut hse ?_⟩
  · have hw : NativeRustcVm.WordAt st.dmem (off (oA m0) 0) p.toList.length.toUInt64 := by
      simpa only [off, NativeRustcVm.addr_add_zero] using hpt
    have hw' : NativeRustcVm.WordAt st'.dmem (off (oA m0) 0) p.toList.length.toUInt64 :=
      keepOut hw (by rw [NativeRustcVm.length_wordBytes]; decide)
    simpa only [off, NativeRustcVm.addr_add_zero] using hw'
  · rw [NativeRustcVm.length_ewsBytes]
    unfold outBytes NativeRustcVm.KeccakGkr.outPointCap at *
    omega
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsl]
    decide

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
