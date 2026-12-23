module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Table
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWAt EWsAt)
open NativeRustcVm.KeccakGkr (off)
open LeanVM.Protocol.Verifier

@[expose] public section

abbrev cell (m : MachineData) (i : Nat) : BitVec 64 := off (comRowA m) (24 * i)
abbrev mulBase (m : MachineData) : BitVec 64 := fbA m - BitVec.ofNat 64 ewMulStack

/-- Bit loops change only the committed row and the stack of their multiplication calls. -/
def BitWrites (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (mulBase m) ewMulStack q ∨ InRange (comRowA m) 1536 q

/-- The window loops also use two product slots and local descriptor fields. -/
def WordLocal (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (loc m 80) 8 q ∨ InRange (loc m 104) 8 q ∨ InRange (loc m 120) 8 q ∨
    InRange (loc m 144) 8 q ∨ InRange (loc m 176) 24 q ∨ InRange (loc m 304) 24 q

def WordWrites (m : MachineData) (q : BitVec 64) : Prop := BitWrites m q ∨ WordLocal m q

abbrev MulSpec [Host] : Prop :=
  Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

abbrev KmulSpec [Host] : Prop :=
  Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost

/-- The state shared by input-word iterations. -/
structure Fixed (a : Region) (m : MachineData) (t : TState) (p sl : Array EW) (gamma value : EW)
    (iw weights inputRow : Array EW) (st : MachineData) : Prop where
  body : Body m st
  data : DataAt a m t p sl gamma value st
  w56 : WordAt st.dmem (loc m 56) (UInt64.ofBitVec (off (oA m) 8))
  w64 : WordAt st.dmem (loc m 64) (UInt64.ofBitVec (oA m))
  w72 : WordAt st.dmem (loc m 72) (UInt64.ofBitVec (iwA m))
  w88 : WordAt st.dmem (loc m 88) (UInt64.ofBitVec (eqA m))
  w112 : WordAt st.dmem (loc m 112) (UInt64.ofBitVec (scA m))
  iw : EWsAt st.dmem (iwA m) iw.toList
  weights : EWsAt st.dmem (eqA m) weights.toList
  inputRow : EWsAt st.dmem (inRowA m) inputRow.toList

end

public section

variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData} {st st' : MachineData}

omit [Labels] in
theorem comRow_split : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..

theorem row_ok (h : KeccakOpenPre a s inst first claim iw m) :
    Region.Ok m.dmem ⟨comRowA m, 1536⟩ := by
  have hr := Areas.ok (pre_areas h) (.inl (mem_rows (m0 := m)))
  have he : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..
  exact he ▸ sub_ok hr (o := 1536) (n := 1536) (by native_decide)

theorem cell_ok (h : KeccakOpenPre a s inst first claim iw m) {i : Nat} (hi : i < 64) :
    Region.Ok m.dmem ⟨cell m i, 24⟩ :=
  sub_ok (row_ok h) (o := 24 * i) (n := 24) (by omega)

theorem call_body (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m st)
    (hs : SameOutside st.dmem st'.dmem (InRange (stackBelow st ewMulStack) ewMulStack))
    (hsaved : Saved st st') : Body m st' :=
  hb.call h.1 (by native_decide) (fun p hp ↦ (slots_le p hp).2)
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
  have hfull : NoWrap (inRowA m) 3072 := (Areas.ok ha (.inl (mem_rows (m0 := m)))).2
  have hp := Areas.apart_stack ha (mem_rows (m0 := m))
  change Apart (inRowA m) 3072 (stackBelow m keccakOpenStack) keccakOpenStack at hp
  have he : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..
  change NativeRustcVm.BytesAt st'.dmem (comRowA m) (row.toList.flatMap NativeRustcVm.ewBytes)
  refine NativeRustcVm.BytesAt.of_sameOutside (a := comRowA m)
    (bs := row.toList.flatMap NativeRustcVm.ewBytes) hr hs fun i hi hc ↦ ?_
  rw [length_flatMap_ewBytes, Array.length_toList, hrow] at hi
  have ho : off (inRowA m) 1536 + BitVec.ofNat 64 i = off (inRowA m) (1536 + i) :=
    NativeRustcVm.addr_add_add ..
  rw [← he, ho] at hc
  have hn : InRange (inRowA m) 3072 (off (inRowA m) (1536 + i)) :=
    NativeRustcVm.inRange_add (by omega) (by omega)
  have hc' := hb.stack_in h.1 (n := ewMulStack) (show 448 + ewMulStack ≤ keccakOpenStack by native_decide) hc
  exact NativeRustcVm.Apart.not_inRange hp hfull (noWrap_stackBelow h.1) hn hc'

omit [Labels] in
private theorem frame_byte_below (m : MachineData) (o i : Nat) (ho : o + i < 448) :
    ¬ InRange (mulBase m) ewMulStack (loc m o + BitVec.ofNat 64 i) := by
  change ¬ InRange (fbA m - BitVec.ofNat 64 ewMulStack) ewMulStack
    (fbA m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [NativeRustcVm.addr_add_add]
  exact not_inRange_below (by unfold ewMulStack; omega)

theorem word_not_bits (h : KeccakOpenPre a s inst first claim iw m)
    {o i : Nat} (ho : o + i < 448) : ¬ BitWrites m (loc m o + BitVec.ofNat 64 i) := by
  intro hw
  rcases hw with hb | hr
  · exact frame_byte_below m o i (by omega) hb
  · have hh := Areas.apart_stack (pre_areas h) (mem_rows (m0 := m))
    have hp : InRange (fbA m) 448 (loc m o + BitVec.ofNat 64 i) := by
      change InRange (fbA m) 448 (fbA m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
      rw [NativeRustcVm.addr_add_add]
      exact NativeRustcVm.inRange_add ho (by omega)
    have hst := local_inStack h.1 frame_le (lo := 448) (by native_decide) hp
    have he : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..
    rw [← he] at hr
    exact NativeRustcVm.Apart.not_inRange hh (Areas.ok (pre_areas h) (.inl mem_rows)).2
      (noWrap_stackBelow h.1) (inRange_mono hr (show 1536 + 1536 ≤ 3072 by native_decide)) hst

/-- Scratch words from the word setup are unchanged throughout either bit loop. -/
theorem word_keep_bits (h : KeccakOpenPre a s inst first claim iw m)
    {o : Nat} {w : UInt64} (ho : o + 8 ≤ 448) (hw : WordAt st.dmem (loc m o) w)
    (hs : SameOutside st.dmem st'.dmem (BitWrites m)) : WordAt st'.dmem (loc m o) w :=
  NativeRustcVm.BytesAt.of_sameOutside hw hs fun i hi ↦ by
    rw [NativeRustcVm.length_wordBytes] at hi
    exact word_not_bits h (by omega)

/-- `WordWrites` stays in the opening's stack or its committed row. -/
theorem within_stack_or_row (h : KeccakOpenPre a s inst first claim iw m) {q : BitVec 64}
    (hq : WordWrites m q) : InRange (stackBelow m keccakOpenStack) keccakOpenStack q ∨
      InRange (comRowA m) 1536 q := by
  have local' {o n : Nat} (hl : o + n ≤ 352) (hp : InRange (loc m o) n q) :
      InRange (stackBelow m keccakOpenStack) keccakOpenStack q :=
    local_inStack h.1 frame_le (lo := 352) (by native_decide) (inRange_mono hp hl)
  rcases hq with (hc | hr) | hf
  · have hb : (fbA m : BitVec 64) = m.regs.SP.toBitVec - BitVec.ofNat 64 448 := rfl
    have he : mulBase m = stackBelow m (448 + ewMulStack) := by
      unfold mulBase stackBelow
      rw [hb]
      bv_omega
    rw [he] at hc
    have hle : 448 + ewMulStack ≤ keccakOpenStack := by native_decide
    have he' : stackBelow m (448 + ewMulStack) =
        stackBelow m keccakOpenStack + BitVec.ofNat 64 (keccakOpenStack - (448 + ewMulStack)) := by
      unfold stackBelow
      bv_omega
    rw [he'] at hc
    exact .inl (inRange_mono hc (by omega))
  · exact .inr hr
  · refine .inl ?_
    rcases hf with hy | hy | hy | hy | hy | hy <;> exact local' (by native_decide) hy

private theorem apart_word_writes (h : KeccakOpenPre a s inst first claim iw m)
    {b : BitVec 64} {n : Nat} (hn : NoWrap b n)
    (hstack : Apart b n (stackBelow m keccakOpenStack) keccakOpenStack)
    (hrow : Apart b n (comRowA m) 1536) {q : BitVec 64} (hq : InRange b n q) :
    ¬ WordWrites m q := by
  intro hw
  rcases within_stack_or_row h hw with hs | hr
  · exact NativeRustcVm.Apart.not_inRange hstack hn (noWrap_stackBelow h.1) hq hs
  · exact NativeRustcVm.Apart.not_inRange hrow hn (row_ok h).2 hq hr

private theorem keep_ews (h : KeccakOpenPre a s inst first claim iw m)
    {b : BitVec 64} {row : Array EW} (hn : NoWrap b (24 * row.size))
    (hstack : Apart b (24 * row.size) (stackBelow m keccakOpenStack) keccakOpenStack)
    (hrow : Apart b (24 * row.size) (comRowA m) 1536) (hr : EWsAt st.dmem b row.toList)
    (hs : SameOutside st.dmem st'.dmem (WordWrites m)) : EWsAt st'.dmem b row.toList :=
  NativeRustcVm.BytesAt.of_sameOutside hr hs fun i hi ↦ by
    rw [length_flatMap_ewBytes, Array.length_toList] at hi
    exact apart_word_writes h hn hstack hrow (NativeRustcVm.inRange_add hi (by unfold NoWrap at hn; omega))

/-- Frame, inputs and output progress independently of the committed row updates. -/
theorem Fixed.advance {t : TState} {p sl weights inputRow : Array EW} {gamma value : EW}
    (h : KeccakOpenPre a s inst first claim iw m) (hiw : iw.size = keccakInputWords)
    (hweights : weights.size = 64) (hin : inputRow.size = 64)
    (hI : Fixed a m t p sl gamma value iw weights inputRow st)
    (hb : Body m st') (hk : Kept st.dmem st'.dmem) (hs : SameOutside st.dmem st'.dmem (WordWrites m)) :
    Fixed a m t p sl gamma value iw weights inputRow st' := by
  have ha := pre_areas h
  have he : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..
  have hrow : Region.Ok m.dmem ⟨inRowA m, 3072⟩ := Areas.ok ha (.inl (mem_rows (m0 := m)))
  have hzero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := NativeRustcVm.addr_add_zero x
  have hsub {b : BitVec 64} {n : Nat} (hap : Apart b n (inRowA m) 3072) :
      Apart b n (comRowA m) 1536 := by
    rw [← he]
    have hn : (inRowA m).toNat + 3072 ≤ 2 ^ 64 := hrow.2
    have hz : (off (inRowA m) 1536).toNat = (inRowA m).toNat + 1536 :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    exact NativeRustcVm.Apart.mono_right hap (by rw [hz]; omega) (by rw [hz])
  have noLoc {o i : Nat} (hi : o + i < 448)
      (hne : (o + i < 80 ∨ 88 ≤ o + i) ∧ (o + i < 104 ∨ 112 ≤ o + i) ∧
        (o + i < 120 ∨ 128 ≤ o + i) ∧ (o + i < 144 ∨ 152 ≤ o + i) ∧
        (o + i < 176 ∨ 200 ≤ o + i) ∧ (o + i < 304 ∨ 328 ≤ o + i)) :
      ¬ WordWrites m (loc m o + BitVec.ofNat 64 i) := by
    intro hw
    rcases hw with hb | hw
    · exact word_not_bits h hi hb
    · rcases hw with hw | hw | hw | hw | hw | hw <;>
        dsimp only [loc] at hw <;> rw [NativeRustcVm.addr_add_add] at hw <;>
        exact not_inRange_off (by omega) (by native_decide) (by omega) hw
  have keepW {o v} (hword : WordAt st.dmem (loc m o) v)
      (ho : o ∈ [56, 64, 72, 88, 112]) : WordAt st'.dmem (loc m o) v :=
    NativeRustcVm.BytesAt.of_sameOutside hword hs fun i hi ↦ by
      rw [NativeRustcVm.length_wordBytes] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      exact noLoc (by omega) (by omega)
  refine ⟨hb, ?_, keepW hI.w56 (by native_decide), keepW hI.w64 (by native_decide), keepW hI.w72 (by native_decide),
    keepW hI.w88 (by native_decide), keepW hI.w112 (by native_decide), ?_, ?_, ?_⟩
  · apply hI.data.keep h hk hs
    · intro o i ho hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      exact noLoc (by omega) (by omega)
    · intro i hi; exact noLoc (by omega) (by omega)
    · exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inl mem_ts)).2
        (Areas.apart_stack ha mem_ts)
        (hsub (Areas.apart_ws ha (i := 0) (j := 3)
          (by show 0 < 4; native_decide) (by show 3 < 4; native_decide) (by native_decide))) hq
    · exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inl mem_out)).2
        (Areas.apart_stack ha mem_out)
        (hsub (Areas.apart_ws ha (i := 1) (j := 3)
          (by show 1 < 4; native_decide) (by show 3 < 4; native_decide) (by native_decide))) hq
    · have hmem : a ∈ rsOf a inst.size m := by simp
      exact fun q hq ↦ apart_word_writes h (Areas.ok ha (.inr hmem)).2
        (Areas.stack_rs ha hmem).symm
        (hsub (Areas.apart_rs ha mem_rows hmem).symm) hq
  · have hm : ewsRegion (iwA m) keccakInputWords ∈ rsOf a inst.size m := by simp
    have hw := Areas.ok ha (.inr hm)
    refine keep_ews h (by rw [hiw]; exact hw.2) (by rw [hiw]; exact (Areas.stack_rs ha hm).symm)
      (by rw [hiw]; exact hsub (Areas.apart_rs ha mem_rows hm).symm) hI.iw hs
  · have hw := Areas.ok ha (.inl (mem_eq (m0 := m)))
    have hp := Areas.apart_ws ha (i := 2) (j := 3) (by show 2 < 4; native_decide)
      (by show 3 < 4; native_decide) (by native_decide)
    have hst := Areas.apart_stack ha (mem_eq (m0 := m))
    exact keep_ews h (by rw [hweights]; exact hw.2) (by rw [hweights]; exact hst)
      (by rw [hweights]; exact hsub hp) hI.weights hs
  · have hn : NoWrap (inRowA m) 1536 := NativeRustcVm.NoWrap.mono hrow.2 (show 1536 ≤ 3072 by native_decide)
    have hps := Areas.apart_stack ha (mem_rows (m0 := m))
    change Apart (inRowA m) 3072 (stackBelow m keccakOpenStack) keccakOpenStack at hps
    have hp : Apart (inRowA m) 1536 (stackBelow m keccakOpenStack) keccakOpenStack :=
      NativeRustcVm.Apart.mono hps (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)
    have hr := apart_in (show NoWrap (inRowA m) 3072 from hrow.2) (o := 0) (n := 1536)
      (o' := 1536) (n' := 1536) (by native_decide) (by native_decide)
    rw [hzero] at hr
    change Apart (inRowA m) 1536 (off (inRowA m) 1536) 1536 at hr
    rw [he] at hr
    refine keep_ews h (row := inputRow) ?_ ?_ ?_ hI.inputRow hs
    · rw [hin]; exact hn
    · rw [hin]; exact hp
    · rw [hin]; exact hr


/-- Writes before the bit loop starts: only local setup slots and callees' stack. -/
@[expose] def SetupWrites (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (mulBase m) ewMulStack q ∨ WordLocal m q

omit [Labels] in
theorem setup_writes_word {q : BitVec 64} (h : SetupWrites m q) : WordWrites m q :=
  h.elim (fun h ↦ .inl (.inl h)) Or.inr

theorem row_keep_setup (h : KeccakOpenPre a s inst first claim iw m)
    {row : Array EW} (hrow : row.size = 64) (hr : EWsAt st.dmem (comRowA m) row.toList)
    (hs : SameOutside st.dmem st'.dmem (SetupWrites m)) : EWsAt st'.dmem (comRowA m) row.toList := by
  have ha := pre_areas h
  have hfull : NoWrap (inRowA m) 3072 := (Areas.ok ha (.inl (mem_rows (m0 := m)))).2
  have hp := Areas.apart_stack ha (mem_rows (m0 := m))
  have he : off (inRowA m) 1536 = comRowA m := NativeRustcVm.addr_add_add ..
  refine NativeRustcVm.BytesAt.of_sameOutside hr hs fun i hi hc ↦ ?_
  rw [length_flatMap_ewBytes, Array.length_toList, hrow] at hi
  have hin : InRange (inRowA m) 3072 (comRowA m + BitVec.ofNat 64 i) := by
    rw [← he, NativeRustcVm.addr_add_add]
    exact NativeRustcVm.inRange_add (by omega) (by omega)
  have hst : InRange (stackBelow m keccakOpenStack) keccakOpenStack
      (comRowA m + BitVec.ofNat 64 i) := by
    rcases hc with hc | hc
    · have hle : 448 + ewMulStack ≤ keccakOpenStack := by native_decide
      have e : mulBase m = stackBelow m keccakOpenStack +
          BitVec.ofNat 64 (keccakOpenStack - (448 + ewMulStack)) := by
        unfold mulBase fbA stackBelow
        rw [show keccakOpenStack = 2768 from rfl, show ewMulStack = 592 from rfl]
        bv_omega
      rw [e] at hc
      exact inRange_mono hc (by omega)
    · rcases hc with hc | hc | hc | hc | hc | hc <;> exact
        local_inStack h.1 frame_le (lo := 352) (by native_decide) (inRange_mono hc (by native_decide))
  exact NativeRustcVm.Apart.not_inRange hp hfull (noWrap_stackBelow h.1) hin hst

/-- A word in the current frame is mapped and above any `EW::mul` callee's stack. -/
theorem local_mul_ok (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m st)
    {o : Nat} (ho : o + 24 ≤ 448) :
    Readable st (loc m o) 24 ∧ OffStack st (loc m o) 24 ewMulStack := by
  obtain ⟨hm, hn, hf⟩ := frame_ok h.1 frame_le
  have hh := sub_ok (show Region.Ok m.dmem ⟨fbA m, 448⟩ from ⟨hm, hn⟩) ho
  refine ⟨⟨Mapped.kept' hh.1 hb.kept, hh.2⟩, ?_⟩
  have hsp : 448 + ewMulStack ≤ m.regs.SP.toBitVec.toNat :=
    Nat.le_trans (by decide : 448 + ewMulStack ≤ keccakOpenStack) h.1.2.1
  have hn' : (fbA m).toNat + 448 ≤ 2 ^ 64 := hn
  unfold OffStack Apart
  right
  unfold stackBelow
  rw [hb.sp]
  change ((fbA m) - BitVec.ofNat 64 ewMulStack).toNat + ewMulStack ≤
    (fbA m + BitVec.ofNat 64 o).toNat
  have hbase : ewMulStack ≤ (fbA m).toNat := by rw [hf]; omega
  have ho' : (fbA m).toNat + o < 2 ^ 64 := by omega
  rw [toNat_sub_ofNat hbase, toNat_add_ofNat' ho', Nat.sub_add_cancel hbase]
  exact Nat.le_add_right _ _

theorem external_mul_ok (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m st)
    {r : Region} (hr : r.Ok m.dmem) (hap : Apart r.addr r.size (stackBelow m keccakOpenStack) keccakOpenStack)
    {o : Nat} (ho : o + 24 ≤ r.size) :
    Readable st (r.addr + BitVec.ofNat 64 o) 24 ∧
      OffStack st (r.addr + BitVec.ofNat 64 o) 24 ewMulStack := by
  have hsub := sub_ok hr ho
  have hsep := Apart.sub (n := 24) (o := o) (o' := 0) (n' := keccakOpenStack) hap hr.2
    (noWrap_stackBelow h.1) ho (by simp) (by native_decide) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hsep
  exact ⟨⟨Mapped.kept' hsub.1 hb.kept, hsub.2⟩, hb.apart_callee h.1 (by native_decide) hsep⟩

theorem local_setup {S T : SState} {env : Env} (h : KeccakOpenPre a s inst first claim iw m)
    (hb : Body m st) (hm : Match env S st) (hm' : Match env T st') (hwf : env.WF)
    (hd : env.mem0 = st.dmem) (hk : keepsRegs S T [] = true)
    (hlocal : ∀ q, Written env T q → WordLocal m q)
    (hloc : ∀ q, WordLocal m q → InRange (fbA m) 352 q) :
    Body m st' ∧ Kept st.dmem st'.dmem ∧ SameOutside st.dmem st'.dmem (SetupWrites m) := by
  exact ⟨hb.write_local h.1 frame_le slots_le (by native_decide) (wsOff_of_areas (pre_areas h) h.1)
      hm hm' hwf hd.symm all_slots hk (fun q hh ↦ Or.inr (hloc q (hlocal q hh))),
    hd ▸ hm'.kept hwf, hd ▸ NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf)
      (fun q hh ↦ Or.inr (hlocal q hh))⟩

omit [Labels] in
theorem wordLoc_local {q : BitVec 64} (h : WordLocal m q) : InRange (fbA m) 352 q := by
  rcases h with h | h | h | h | h | h <;> exact inRange_mono h (by native_decide)

theorem mul_setup (h : KeccakOpenPre a s inst first claim iw m) (hb : Body m st)
    {o : Nat} (ho : st.regs.X0.toBitVec = loc m o)
    (hlocal : ∀ q, InRange (loc m o) 24 q → WordLocal m q) (hpost : EWMulPost st st') :
    Body m st' ∧ Kept st.dmem st'.dmem ∧ SameOutside st.dmem st'.dmem (SetupWrites m) := by
  have hx : ∀ q, InRange st.regs.X0.toBitVec 24 q ∨ InRange (stackBelow st ewMulStack) ewMulStack q →
      InRange (stackBelow st ewMulStack) ewMulStack q ∨ NativeRustcVm.InAny (wsOf m) q ∨ InRange (fbA m) 352 q := by
    intro q hq
    rcases hq with hq | hq
    · exact .inr (.inr (wordLoc_local (hlocal q (ho ▸ hq))))
    · exact .inl hq
  refine ⟨hb.call_local h.1 (n := ewMulStack) (by native_decide) slots_le (by native_decide)
    (wsOff_of_areas (pre_areas h) h.1) hpost.2.1 hx hpost.2.2, hpost.2.2.2.2, ?_⟩
  apply NativeRustcVm.SameOutside.mono hpost.2.1
  intro q hq
  rcases hq with hq | hq
  · exact .inr (hlocal q (ho ▸ hq))
  · unfold stackBelow at hq
    rw [hb.sp] at hq
    exact .inl hq

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
