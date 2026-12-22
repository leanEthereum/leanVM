module

public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Model
public import NativeRustcVmArm.Sumcheck.Ctx
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVm.Transcript.Update

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Sumcheck (Ctx At frAt)
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff rowsOff eqOff wordWeightsOff outBytes off)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev fbA (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec - 448#64
abbrev loc (m : MachineData) (o : Nat) : BitVec 64 := fbA m + BitVec.ofNat 64 o
abbrev tA (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
abbrev oA (m : MachineData) : BitVec 64 := openOut m
abbrev scA (m : MachineData) : BitVec 64 := openScratch m
abbrev iwA (m : MachineData) : BitVec 64 := off (scA m) (wordWeightsOff + 24 * keccakOutputWords)
abbrev eqA (m : MachineData) : BitVec 64 := off (scA m) eqOff
abbrev inRowA (m : MachineData) : BitVec 64 := off (scA m) rowsOff
abbrev comRowA (m : MachineData) : BitVec 64 := off (scA m) (rowsOff + 1536)

/-- The prologue's callee-saved register slots. -/
def slots : List (Nat × XReg) :=
  [(440, .X19), (432, .X20), (424, .X21), (416, .X22), (408, .X23), (400, .X24),
    (392, .X25), (384, .X26), (376, .X27), (368, .X28), (352, .X29), (360, .X30)]

abbrev wsOf (m : MachineData) : List Region :=
  [⟨tA m, tstateBytes⟩, ⟨oA m, outBytes⟩] ++ openScratchWrites (scA m)

abbrev rsOf [Labels] (a : Region) (n : Nat) (m : MachineData) : List Region :=
  [a, ewsRegion m.regs.X1.toBitVec n, ⟨m.regs.X3.toBitVec, claimBytes⟩,
    ⟨m.regs.X4.toBitVec, claimBytes⟩, ⟨scA m, weightsBytes⟩,
    ⟨off (scA m) weightsOff, weightsBytes⟩, ewsRegion (iwA m) keccakInputWords,
    rcRegion, inputWindowsRegion, ewsRegion m.regs.X5.toBitVec 1, ewsRegion m.regs.X6.toBitVec 1,
    ⟨m.regs.SP.toBitVec, 8⟩]

abbrev Body (m0 st : MachineData) : Prop := Frame m0 448 keccakOpenStack slots (wsOf m0) st

/-- The model's input values at entry. -/
abbrev committed (m : MachineData) : EW := openCommitted m


end

public section


/-- The saved words and output that the row update and the final check share. -/
structure DataAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (st : MachineData) : Prop where
  ts : TStateAt st.dmem (tA m0) a t
  out : NativeRustcVm.KeccakGkr.KeccakOutAt st.dmem (oA m0) p sl
  pointSize : p.size = m0.regs.X2.toNat + qkeccakSlotBits
  w8 : NativeRustcVm.WordAt st.dmem (loc m0 8) value.c2
  w16 : NativeRustcVm.WordAt st.dmem (loc m0 16) value.c1
  w24 : NativeRustcVm.WordAt st.dmem (loc m0 24) m0.regs.X2
  w32 : NativeRustcVm.WordAt st.dmem (loc m0 32)
    (UInt64.ofBitVec (off m0.regs.X4.toBitVec 424))
  w40 : NativeRustcVm.WordAt st.dmem (loc m0 40) (m0.regs.X2 - 4)
  w48 : NativeRustcVm.WordAt st.dmem (loc m0 48) value.c0
  w96 : NativeRustcVm.WordAt st.dmem (loc m0 96) (UInt64.ofBitVec (comRowA m0))
  w128 : NativeRustcVm.WordAt st.dmem (loc m0 128) m0.regs.X1
  w136 : NativeRustcVm.WordAt st.dmem (loc m0 136) m0.regs.X4
  gammaAt : NativeRustcVm.EWAt st.dmem (loc m0 328) gamma

/-- The first input word, at `b18`, with both slice rows initialized. -/
structure WinAt (a : Region) (m0 : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (iw slots inputRow row : Array EW) (st : MachineData) : Prop where
  body : Body m0 st
  data : DataAt a m0 t p sl gamma value st
  x9 : st.regs.X9 = 0
  x22 : st.regs.X22.toBitVec = eqA m0
  x23 : st.regs.X23.toBitVec = oA m0
  x25 : st.regs.X25.toBitVec = off (oA m0) 8
  w56 : NativeRustcVm.WordAt st.dmem (loc m0 56) (UInt64.ofBitVec (off (oA m0) 8))
  w64 : NativeRustcVm.WordAt st.dmem (loc m0 64) (UInt64.ofBitVec (oA m0))
  w72 : NativeRustcVm.WordAt st.dmem (loc m0 72) (UInt64.ofBitVec (iwA m0))
  w88 : NativeRustcVm.WordAt st.dmem (loc m0 88) (UInt64.ofBitVec (eqA m0))
  w112 : NativeRustcVm.WordAt st.dmem (loc m0 112) (UInt64.ofBitVec (scA m0))
  iw : NativeRustcVm.EWsAt st.dmem (iwA m0) iw.toList
  slots : NativeRustcVm.EWsAt st.dmem (eqA m0) slots.toList
  inputRow : NativeRustcVm.EWsAt st.dmem (inRowA m0) inputRow.toList
  row : NativeRustcVm.EWsAt st.dmem (comRowA m0) row.toList
theorem slots_le : ∀ p ∈ slots, 352 ≤ p.1 ∧ p.1 + 8 ≤ 448 := by native_decide

theorem all_slots : ∀ r, calleeSaved r = true → r ∉ slots.map (·.2) → r ∈ ([] : List XReg) := by
  intro r hr hn
  exfalso
  apply hn
  cases r <;> simp_all [calleeSaved, slots]

theorem frame_le : 448 ≤ keccakOpenStack := by native_decide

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

theorem mem_args : (⟨m0.regs.SP.toBitVec, 8⟩ : Region) ∈ rsOf a inst.size m0 := by simp

omit [Labels] in
theorem writes_ts {q : BitVec 64} (h : InRange (tA m0) tstateBytes q) : InAny (wsOf m0) q :=
  ⟨_, mem_ts, h⟩

/-- The entry supplies the common transcript context. -/
theorem ctx (h : KeccakOpenPre a s inst first claim iw m0) : Ctx m0 (tA m0) a keccakOpenStack 448 := by
  have ha := pre_areas h
  have ht := Areas.apart_stack ha mem_ts
  have har := Areas.stack_rs ha (r := a) (by simp)
  have hap := Areas.apart_rs ha mem_ts (r := a) (by simp)
  exact ⟨h.1, h.2.1, ⟨ht, har.symm, Areas.apart_rs ha mem_ts mem_rc⟩,
    ⟨Areas.ok ha (.inl mem_ts), Areas.ok ha (r := a) (.inr (by simp)), hap⟩, frame_le, by decide⟩

/-- At the body the round constants still agree with the entry. -/
theorem atBody (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) : At m0 448 st := by
  have ha := pre_areas h
  have hr := mem_rc (m0 := m0) (a := a) (inst := inst)
  refine ⟨hb.sp, hb.kept, fun p hp ↦ hb.same p ?_⟩
  refine NativeRustcVm.not_inAny_of_apart (fun r hr' ↦ ?_) (Areas.ok ha (.inr hr)).2 hp
  rcases List.mem_cons.mp hr' with rfl | hw
  · exact ⟨(Areas.stack_rs ha hr).symm, noWrap_stackBelow h.1⟩
  · exact ⟨(Areas.apart_rs ha hw hr).symm, (Areas.ok ha (.inl hw)).2⟩

/-- The caller's argument area, still readable above the frame. -/
theorem frame_args (h : KeccakOpenPre a s inst first claim iw m0) :
    Mapped m0.dmem (fbA m0) 456 ∧ NoWrap (fbA m0) 456 := by
  obtain ⟨hm, _, hn⟩ := frame_ok h.1 frame_le
  have hargs := Areas.ok (pre_areas h) (.inr mem_args)
  have e : loc m0 448 = m0.regs.SP.toBitVec := BitVec.sub_add_cancel _ _
  refine ⟨show Mapped m0.dmem (fbA m0) (448 + 8) from
    NativeRustcVm.mapped_append_iff.mpr ⟨hm, by rw [show fbA m0 + 448#64 = _ from e]; exact hargs.1⟩, ?_⟩
  have hs : m0.regs.SP.toBitVec.toNat + 8 ≤ 2 ^ 64 := hargs.2
  have hn' := h.1.2.1
  unfold NoWrap
  rw [hn]
  omega

/-- Match a block that reads the local frame. -/
theorem match_body (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) :
    (Env.ofMachine st [(fbA m0, 448)]).WF ∧ Match (Env.ofMachine st [(fbA m0, 448)]) bodyS st := by
  obtain ⟨hm, hn, _⟩ := frame_ok h.1 frame_le
  exact ⟨wf_one (Mapped.kept' hm hb.kept) hn,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

/-- The incoming result pointer is not changed by the opening. -/
theorem arg_word (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st) :
    NativeRustcVm.WordAt st.dmem (loc m0 448)
      (NativeRustcVm.wordOf m0.dmem m0.regs.SP.toBitVec) := by
  have ha := Areas.ok (pre_areas h) (.inr mem_args)
  have hw := NativeRustcVm.wordAt_of_mapped ha.1
  rw [show loc m0 448 = m0.regs.SP.toBitVec from BitVec.sub_add_cancel _ _]
  have hw' : NativeRustcVm.WordAt m0.dmem
      (m0.regs.SP.toBitVec + BitVec.ofNat 64 0) (NativeRustcVm.wordOf m0.dmem m0.regs.SP.toBitVec) := by
    rw [NativeRustcVm.addr_add_zero]
    exact hw
  have hz := hb.bytesAt (pre_areas h) h.1 mem_args (o := 0)
    (by rw [NativeRustcVm.length_wordBytes]) hw'
  rwa [NativeRustcVm.addr_add_zero] at hz

/-- Preserve the completed opening data across changes away from its frame words and outputs. -/
theorem DataAt.keep (hpre : KeccakOpenPre a s inst first claim iw m0)
    {t : TState} {p sl : Array EW} {gamma value : EW} {st' : MachineData} {R : BitVec 64 → Prop}
    (h : DataAt a m0 t p sl gamma value st) (hk : Kept st.dmem st'.dmem)
    (hs : SameOutside st.dmem st'.dmem R)
    (hframe : ∀ o i, o ∈ [8, 16, 24, 32, 40, 48, 96, 128, 136] →
      i < 8 → ¬ R (loc m0 o + BitVec.ofNat 64 i))
    (hgamma : ∀ i < 24, ¬ R (loc m0 328 + BitVec.ofNat 64 i))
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
      (ho : o ∈ [8, 16, 24, 32, 40, 48, 96, 128, 136])
      (hw : NativeRustcVm.WordAt st.dmem (loc m0 o) v) :
      NativeRustcVm.WordAt st'.dmem (loc m0 o) v :=
    NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦
      hframe o i ho (by rwa [NativeRustcVm.length_wordBytes] at hi)
  refine ⟨h.ts.frame hk (fun q hq ↦ ⟨fun hq' ↦ ht q hq' hq, fun hq' ↦ ha q hq' hq⟩) hs,
    ?_, h.pointSize, w (by native_decide) h.w8, w (by native_decide) h.w16, w (by native_decide) h.w24,
    w (by native_decide) h.w32, w (by native_decide) h.w40, w (by native_decide) h.w48, w (by native_decide) h.w96,
    w (by native_decide) h.w128,
    w (by native_decide) h.w136, NativeRustcVm.BytesAt.of_sameOutside h.gammaAt hs fun i hi ↦
      hgamma i (by rwa [NativeRustcVm.length_ewBytes] at hi)⟩
  obtain ⟨⟨hpl, hpt, hp⟩, hsl, hse⟩ := h.out
  refine ⟨⟨hpl, ?_, keepOut hp ?_⟩, hsl, keepOut hse ?_⟩
  · have hw : NativeRustcVm.WordAt st.dmem (off (oA m0) 0) p.toList.length.toUInt64 := by
      simpa only [off, NativeRustcVm.addr_add_zero] using hpt
    have hw' : NativeRustcVm.WordAt st'.dmem (off (oA m0) 0) p.toList.length.toUInt64 :=
      keepOut hw (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    simpa only [off, NativeRustcVm.addr_add_zero] using hw'
  · rw [NativeRustcVm.length_ewsBytes]
    unfold outBytes NativeRustcVm.KeccakGkr.outPointCap at *
    omega
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsl]
    native_decide

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
