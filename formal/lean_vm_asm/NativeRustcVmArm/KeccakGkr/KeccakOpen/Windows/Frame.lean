module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Table
public import NativeRustcVmArm.Code.Vm.EWMul.Names

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWAt EWsAt)
open NativeRustcVm.KeccakGkr (off)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev cell (m : MachineData) (i : Nat) : BitVec 64 := off (comRowA m) (16 * i)
abbrev mulBase (m : MachineData) : BitVec 64 := fbA m - BitVec.ofNat 64 ewMulStack

/-- Bit loops change only the committed row and the stack of their multiplication calls. -/
def BitWrites (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (mulBase m) ewMulStack q ∨ InRange (comRowA m) 1024 q

/-- In addition to bit-loop writes, the word loop saves four scratch words. -/
def WordWrites (m : MachineData) (q : BitVec 64) : Prop :=
  BitWrites m q ∨ InRange (loc m 64) 24 q ∨ InRange (loc m 120) 8 q

abbrev MulSpec [Host] : Prop :=
  Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

/-- The state shared by input-word iterations. -/
structure Fixed (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (gamma value : EW)
    (iw weights inputRow : Array EW) (st : MachineData) : Prop where
  body : Body m st
  data : DataAt a m t p sl gamma value st
  x19 : st.regs.X19 = m.regs.X2
  x24 : st.regs.X24.toBitVec = off (oA m) 8
  x26 : st.regs.X26 = 1
  iw : EWsAt st.dmem (iwA m) iw.toList
  weights : EWsAt st.dmem (eqA m) weights.toList
  inputRow : EWsAt st.dmem (inRowA m) inputRow.toList

end

public section

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData} {st st' : MachineData}

theorem row_ok (h : KeccakOpenPre a s inst first claim iw m) :
    Region.Ok m.dmem ⟨comRowA m, 1024⟩ := by
  have hr := Areas.ok (pre_areas h) (.inl (mem_rows (m0 := m)))
  have he : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
  exact he ▸ sub_ok hr (o := 1024) (n := 1024) (by decide)

theorem cell_ok (h : KeccakOpenPre a s inst first claim iw m) {i : Nat} (hi : i < 64) :
    Region.Ok m.dmem ⟨cell m i, 16⟩ :=
  sub_ok (row_ok h) (o := 16 * i) (n := 16) (by omega)

theorem call_body (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m st)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st ewMulStack) ewMulStack))
    (hsaved : Saved st st') : Body m st' :=
  hb.call h.1 (by decide) (fun p hp ↦ (slots_le p hp).2)
    (wsOff_of_areas (pre_areas h) h.1) hs (fun _ q ↦ Or.inl q) hsaved

omit [Labels] in
theorem call_same (hb : Body m st)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st ewMulStack) ewMulStack)) :
    SameOutside st.dmem st'.dmem (BitWrites m) := by
  unfold stackBelow at hs
  rw [hb.sp] at hs
  exact NativeRustcVm.SameOutside.mono hs fun _ h ↦ Or.inl h

/-- A multiply preserves the committed row, which lies outside the opening's stack. -/
theorem row_keep_call (h : KeccakOpenPre a s inst first claim iw m)
    {row : Array EW} (hrow : row.size = 64) (hr : EWsAt st.dmem (comRowA m) row.toList)
    (hb : Body m st)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st ewMulStack) ewMulStack)) :
    EWsAt st'.dmem (comRowA m) row.toList := by
  have ha := pre_areas h
  have hfull : NoWrap (inRowA m) 2048 := (Areas.ok ha (.inl (mem_rows (m0 := m)))).2
  have hp := Areas.apart_stack ha (mem_rows (m0 := m))
  change Apart (inRowA m) 2048 (stackBelow m keccakOpenStack) keccakOpenStack at hp
  have he : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
  change NativeRustcVm.BytesAt st'.dmem (comRowA m) (row.toList.flatMap NativeRustcVm.ewBytes)
  refine NativeRustcVm.BytesAt.of_sameOutside (a := comRowA m)
    (bs := row.toList.flatMap NativeRustcVm.ewBytes) hr hs fun i hi hc ↦ ?_
  rw [length_flatMap_ewBytes, Array.length_toList, hrow] at hi
  have ho : off (inRowA m) 1024 + BitVec.ofNat 64 i = off (inRowA m) (1024 + i) :=
    NativeRustcVm.addr_add_add ..
  rw [← he, ho] at hc
  have hn : InRange (inRowA m) 2048 (off (inRowA m) (1024 + i)) :=
    NativeRustcVm.inRange_add (by omega) (by omega)
  have hc' := hb.stack_in h.1 (n := ewMulStack) (show 272 + ewMulStack ≤ keccakOpenStack by decide) hc
  exact NativeRustcVm.Apart.not_inRange hp hfull (noWrap_stackBelow h.1) hn hc'

omit [Labels] in
private theorem frame_byte_below (m : MachineData) (o i : Nat) (ho : o + i < 296) :
    ¬ InRange (mulBase m) ewMulStack (loc m o + BitVec.ofNat 64 i) := by
  change ¬ InRange (fbA m - BitVec.ofNat 64 ewMulStack) ewMulStack
    (fbA m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [NativeRustcVm.addr_add_add]
  exact not_inRange_below (by unfold ewMulStack; omega)

theorem word_not_bits (h : KeccakOpenPre a s inst first claim iw m)
    {o i : Nat} (ho : o + i < 272) : ¬ BitWrites m (loc m o + BitVec.ofNat 64 i) := by
  intro hw
  rcases hw with hb | hr
  · exact frame_byte_below m o i (by omega) hb
  · have hh := Areas.apart_stack (pre_areas h) (mem_rows (m0 := m))
    have hp : InRange (fbA m) 272 (loc m o + BitVec.ofNat 64 i) := by
      change InRange (fbA m) 272 (fbA m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add ho (by omega)
    have hst := local_inStack h.1 frame_le (lo := 272) (by decide) hp
    have he : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
    rw [← he] at hr
    exact NativeRustcVm.Apart.not_inRange hh (Areas.ok (pre_areas h) (.inl mem_rows)).2
      (noWrap_stackBelow h.1) (inRange_mono hr (show 1024 + 1024 ≤ 2048 by decide)) hst

/-- Scratch words from the word setup are unchanged throughout either bit loop. -/
theorem word_keep_bits (h : KeccakOpenPre a s inst first claim iw m)
    {o : Nat} {w : UInt64} (ho : o + 8 ≤ 272) (hw : WordAt st.dmem (loc m o) w)
    (hs : SameOutside st.dmem st'.dmem (BitWrites m)) : WordAt st'.dmem (loc m o) w :=
  NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦ by
    rw [NativeRustcVm.length_wordBytes] at hi
    exact word_not_bits h (by omega)

/-- `WordWrites` stays in the opening's stack or its committed row. -/
theorem within_stack_or_row (h : KeccakOpenPre a s inst first claim iw m) {q : BitVec 64}
    (hq : WordWrites m q) : InRange (stackBelow m keccakOpenStack) keccakOpenStack q ∨
      InRange (comRowA m) 1024 q := by
  rcases hq with (hc | hr) | hf | hf
  · have hb : (fbA m : BitVec 64) = m.regs.SP.toBitVec - BitVec.ofNat 64 272 := rfl
    have he : mulBase m = stackBelow m (272 + ewMulStack) := by
      unfold mulBase stackBelow
      rw [hb]
      bv_omega
    rw [he] at hc
    have hle : 272 + ewMulStack ≤ keccakOpenStack := by decide
    have he' : stackBelow m (272 + ewMulStack) =
        stackBelow m keccakOpenStack + BitVec.ofNat 64 (keccakOpenStack - (272 + ewMulStack)) := by
      unfold stackBelow
      bv_omega
    rw [he'] at hc
    exact .inl (inRange_mono hc (by omega))
  · exact .inr hr
  · exact .inl (local_inStack h.1 frame_le (lo := 176) (by decide) (inRange_mono hf (by decide)))
  · exact .inl (local_inStack h.1 frame_le (lo := 176) (by decide) (inRange_mono hf (by decide)))

private theorem apart_word_writes (h : KeccakOpenPre a s inst first claim iw m)
    {b : BitVec 64} {n : Nat} (hn : NoWrap b n)
    (hstack : Apart b n (stackBelow m keccakOpenStack) keccakOpenStack)
    (hrow : Apart b n (comRowA m) 1024) {q : BitVec 64} (hq : InRange b n q) :
    ¬ WordWrites m q := by
  intro hw
  rcases within_stack_or_row h hw with hs | hr
  · exact NativeRustcVm.Apart.not_inRange hstack hn (noWrap_stackBelow h.1) hq hs
  · exact NativeRustcVm.Apart.not_inRange hrow hn (row_ok h).2 hq hr

private theorem keep_ews (h : KeccakOpenPre a s inst first claim iw m)
    {b : BitVec 64} {row : Array EW} (hn : NoWrap b (16 * row.size))
    (hstack : Apart b (16 * row.size) (stackBelow m keccakOpenStack) keccakOpenStack)
    (hrow : Apart b (16 * row.size) (comRowA m) 1024) (hr : EWsAt st.dmem b row.toList)
    (hs : SameOutside st.dmem st'.dmem (WordWrites m)) : EWsAt st'.dmem b row.toList :=
  NativeRustcVm.BytesAt.of_sameOutside hr hs fun i hi ↦ by
    rw [length_flatMap_ewBytes, Array.length_toList] at hi
    exact apart_word_writes h hn hstack hrow (NativeRustcVm.inRange_add hi (by unfold NoWrap at hn; omega))

/-- Frame, inputs and output progress independently of the committed row updates. -/
theorem Fixed.advance {t : TState} {p sl weights inputRow : Array EW} {gamma value : EW}
    (h : KeccakOpenPre a s inst first claim iw m) (hiw : iw.size = keccakInputWords)
    (hweights : weights.size = 64) (hin : inputRow.size = 64)
    (hI : Fixed a m t p sl gamma value iw weights inputRow st)
    (hb : Body m st') (hk : Kept st.dmem st'.dmem) (hs : SameOutside st.dmem st'.dmem (WordWrites m))
    (h19 : st'.regs.X19 = st.regs.X19) (h24 : st'.regs.X24 = st.regs.X24)
    (h26 : st'.regs.X26 = st.regs.X26) : Fixed a m t p sl gamma value iw weights inputRow st' := by
  have ha := pre_areas h
  have he : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
  have hrow : Region.Ok m.dmem ⟨inRowA m, 2048⟩ := Areas.ok ha (.inl (mem_rows (m0 := m)))
  have hzero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := NativeRustcVm.addr_add_zero x
  have hsub {b : BitVec 64} {n : Nat} (hap : Apart b n (inRowA m) 2048) :
      Apart b n (comRowA m) 1024 := by
    rw [← he]
    have hn : (inRowA m).toNat + 2048 ≤ 2 ^ 64 := hrow.2
    have hz : (off (inRowA m) 1024).toNat = (inRowA m).toNat + 1024 :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    exact NativeRustcVm.Apart.mono_right hap (by rw [hz]; omega) (by rw [hz])
  refine ⟨hb, ?_, h19.trans hI.x19, congrArg UInt64.toBitVec h24 |>.trans hI.x24,
    h26.trans hI.x26, ?_, ?_, ?_⟩
  · apply hI.data.keep h hk hs
    · intro o i ho hi hw
      rcases hw with hb | h1 | h2
      · exact word_not_bits h (by simp at ho; omega) hb
      · exact (not_inRange_off (a := fbA m) (x := o + i) (o := 64) (n := 24)
          (by simp at ho; omega) (by decide) (by simp at ho; omega))
          (by dsimp only [loc] at h1; rwa [NativeRustcVm.addr_add_add] at h1)
      · exact (not_inRange_off (a := fbA m) (x := o + i) (o := 120) (n := 8)
          (by simp at ho; omega) (by decide) (by simp at ho; omega))
          (by dsimp only [loc] at h2; rwa [NativeRustcVm.addr_add_add] at h2)
    · exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inl mem_ts)).2
        (Areas.apart_stack ha mem_ts)
        (hsub (Areas.apart_ws ha (i := 0) (j := 3)
          (by show 0 < 4; decide) (by show 3 < 4; decide) (by decide))) hq
    · exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inl mem_out)).2
        (Areas.apart_stack ha mem_out)
        (hsub (Areas.apart_ws ha (i := 1) (j := 3)
          (by show 1 < 4; decide) (by show 3 < 4; decide) (by decide))) hq
    · have hmem : a ∈ rsOf a inst.size m := by simp
      exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inr hmem)).2
        (Areas.stack_rs ha hmem).symm
        (hsub (Areas.apart_rs ha mem_rows hmem).symm) hq
  · have hm : ewsRegion (iwA m) keccakInputWords ∈ rsOf a inst.size m := by simp
    have hw := Areas.ok ha (.inr hm)
    refine keep_ews h (by rw [hiw]; exact hw.2) (by rw [hiw]; exact (Areas.stack_rs ha hm).symm)
      (by rw [hiw]; exact hsub (Areas.apart_rs ha mem_rows hm).symm) hI.iw hs
  · have hw := Areas.ok ha (.inl (mem_eq (m0 := m)))
    have hp := Areas.apart_ws ha (i := 2) (j := 3) (by show 2 < 4; decide)
      (by show 3 < 4; decide) (by decide)
    have hst := Areas.apart_stack ha (mem_eq (m0 := m))
    exact keep_ews h (by rw [hweights]; exact hw.2) (by rw [hweights]; exact hst)
      (by rw [hweights]; exact hsub hp) hI.weights hs
  · have hn : NoWrap (inRowA m) 1024 := NativeRustcVm.NoWrap.mono hrow.2 (show 1024 ≤ 2048 by decide)
    have hps := Areas.apart_stack ha (mem_rows (m0 := m))
    change Apart (inRowA m) 2048 (stackBelow m keccakOpenStack) keccakOpenStack at hps
    have hp : Apart (inRowA m) 1024 (stackBelow m keccakOpenStack) keccakOpenStack :=
      NativeRustcVm.Apart.mono hps (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    have hr := apart_in (show NoWrap (inRowA m) 2048 from hrow.2) (o := 0) (n := 1024)
      (o' := 1024) (n' := 1024) (by decide) (by decide)
    rw [hzero] at hr
    change Apart (inRowA m) 1024 (off (inRowA m) 1024) 1024 at hr
    rw [he] at hr
    refine keep_ews h (row := inputRow) ?_ ?_ ?_ hI.inputRow hs
    · rw [hin]; exact hn
    · rw [hin]; exact hp
    · rw [hin]; exact hr

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
