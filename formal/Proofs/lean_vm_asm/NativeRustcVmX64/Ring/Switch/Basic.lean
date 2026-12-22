module

public import NativeRustcVmX64.Ring.Switch.Exec
public import NativeRustcVmX64.Ring.Stack
public import NativeRustcVmX64.Transcript.Callee
public import NativeRustcVmX64.Got
public import NativeRustcVm.Ring.Math
public import NativeRustcVm.Transcript.Loop
public meta import NativeRustcVmX64.Ring.Switch.Exec

/-! Geometry of the two challenge arrays and the target temporary. The caller's transcript,
proof tape, slices, output, frame and loader slots retain their separation across calls. -/

namespace NativeRustcVmX64.Ring.Switch

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Ring

@[expose] public section

abbrev fb (m : MachineData) := stackBelow m 464
abbrev tr (m : MachineData) := reg m .rdi
abbrev sl (m : MachineData) := reg m .rsi
abbrev out (m : MachineData) := reg m .rdx
abbrev areas [Labels] (m : MachineData) (a : NativeRustcVm.Region) : List (BitVec 64 × Nat) :=
  [(tr m, tstateBytes), (a.addr, a.size), (out m, ringWBytes), (sl m, 24 * coeffCount), (rcAddr, 192)]

abbrev Ch (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (out m) ringWBytes q ∨ InRange (tr m) tstateBytes q ∨
    InRange (stackBelow m ringSwitchStack) ringSwitchStack q

structure P [Labels] (m : MachineData) (a : NativeRustcVm.Region) (s : TState) : Prop where
  st : StackOk m ringSwitchStack
  rc : RcAt m ringSwitchStack
  ts : TStateAt m.dmem (tr m) a s
  tok : TStateOk m (tr m) a ringSwitchStack
  outOk : OutOk m (tr m) a (out m) ringWBytes ringSwitchStack
  slOk : ArrOk m (sl m) coeffCount ringSwitchStack
  slT : Apart (sl m) (24 * coeffCount) (tr m) tstateBytes
  slO : Apart (sl m) (24 * coeffCount) (out m) ringWBytes
  got : GotAt m ringSwitchStack (areas m a) ["memcpy", "memset"]

structure Ctx (m : MachineData) (o : Nat) (d : MachineData) : Prop where
  frame : Frame m 464 slots o d
  same : SameOutside m.dmem d.dmem (Ch m)

end

public section

variable [Labels] {m d d' : MachineData} {a : NativeRustcVm.Region} {s : TState}

theorem P.intro (h : RingSwitchPre a s m) : P m a s := by
  obtain ⟨hst, hrc, hts, htok, ho, hs, hst', hso, hg⟩ := h
  exact ⟨hst, hrc, hts, htok, ho, hs, hst', hso, hg⟩

omit [Labels] in
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 464 := by native_decide
omit [Labels] in
theorem slots_ge : ∀ p ∈ slots, 416 ≤ p.1 := by native_decide
omit [Labels] in
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem P.frame_le (_h : P m a s) : 464 ≤ ringSwitchStack := by unfold ringSwitchStack; omega

theorem P.frame_nw (h : P m a s) : NativeRustcVm.NoWrap (fb m) 472 := frame_noWrap h.st h.frame_le

theorem P.frame_m (h : P m a s) (hk : Kept m.dmem d.dmem) : Mapped d.dmem (fb m) 472 :=
  Mapped.keeps (frame_mapped h.st h.frame_le) hk

theorem P.off_nat (h : P m a s) {o : Nat} (ho : o < 472) :
    (off (fb m) o).toNat = (fb m).toNat + o :=
  toNat_off (by have hw : (fb m).toNat + 472 ≤ 2 ^ 64 := h.frame_nw; omega)

theorem P.in_frame (h : P m a s) {q : BitVec 64} {o n : Nat} (hn : o + n ≤ 464)
    (hq : InRange (off (fb m) o) n q) : InRange (fb m) 464 q :=
  inRange_of_off (h.frame_nw.mono (by native_decide)) hn hq

theorem P.frame_ch (h : P m a s) {q : BitVec 64} (hq : InRange (fb m) 464 q) : Ch m q :=
  .inr (.inr (Ring.frame_in h.st h.frame_le hq))

theorem P.callee_ch (h : P m a s) {n : Nat} (hsp : rspOf d = fb m) (hn : 464 + n ≤ ringSwitchStack)
    {q : BitVec 64} (hq : InRange (stackBelow d n) n q) : Ch m q :=
  .inr (.inr (Ring.callee_in h.st hsp hn hq))

theorem P.off_not_in (h : P m a s) {p : BitVec 64} {n o : Nat}
    (ha : Apart p n (stackBelow m ringSwitchStack) (ringSwitchStack + 8))
    (hp : NoWrap p n) (ho : o < 472) : ¬ InRange p n (off (fb m) o) := fun hi ↦
  NativeRustcVm.Apart.not_inRange (apart_frame ha h.st.1 h.frame_le) hp h.frame_nw hi
    (inRange_off_self ho (by have hn : (fb m).toNat + 472 ≤ 2 ^ 64 := h.frame_nw; omega))

theorem P.frame_misses (h : P m a s) {q : BitVec 64} (hq : InRange (fb m) 464 q) :
    ¬ InRange (tr m) tstateBytes q ∧ ¬ InRange a.addr a.size q := by
  obtain ⟨⟨_, ht⟩, ⟨_, ha⟩, _⟩ := h.ts.footprint
  exact ⟨NativeRustcVm.Apart.not_inRange
    (apart_frame h.tok.1 h.st.1 h.frame_le).symm h.frame_nw ht (Ring.inRange_le hq (by native_decide)),
    NativeRustcVm.Apart.not_inRange
      (apart_frame h.tok.2.1 h.st.1 h.frame_le).symm h.frame_nw ha (Ring.inRange_le hq (by native_decide))⟩

theorem P.ch_misses_rc (h : P m a s) {q : BitVec 64} (hq : Ch m q) : ¬ InRange rcAddr 192 q := by
  obtain ⟨⟨_, ht⟩, _, _⟩ := h.ts.footprint
  rcases hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange h.outOk.2.2.2.2.2 h.outOk.2.1 h.rc.2.1 hq
  · exact NativeRustcVm.Apart.not_inRange h.tok.2.2 ht h.rc.2.1 hq
  · exact NativeRustcVm.Apart.not_inRange h.rc.2.2.symm (noWrap_stackBelow h.st) h.rc.2.1
      (Ring.inRange_le hq (by omega))

theorem P.arr_sl (h : P m a s) (hs : SameOutside m.dmem d.dmem (Ch m)) :
    arr d (sl m) coeffCount = arr m (sl m) coeffCount := by
  obtain ⟨⟨_, ht⟩, _, _⟩ := h.ts.footprint
  refine congrArg List.toArray (NativeRustcVm.ewsOf_congr fun j hj ↦ hs _ ?_)
  rintro (hq | hq | hq)
  · exact NativeRustcVm.Apart.not_inRange_add h.slO h.slOk.1.2 h.outOk.2.1 hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.slT h.slOk.1.2 ht hj hq
  · exact NativeRustcVm.Apart.not_inRange_add h.slOk.2 h.slOk.1.2
      (noWrap_stackBelow h.st) hj (Ring.inRange_le hq (by omega))

theorem P.frame_read (h : P m a s) (hk : Kept m.dmem d.dmem) {o n : Nat} (hn : o + n ≤ 464) :
    Readable d (off (fb m) o) n := by
  refine ⟨mapped_off (h.frame_m hk) (by omega), ?_⟩
  change (off (fb m) o).toNat + n ≤ 2 ^ 64
  rw [h.off_nat (by omega)]
  have hw : (fb m).toNat + 472 ≤ 2 ^ 64 := h.frame_nw
  omega

theorem P.frame_arr (h : P m a s) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = fb m)
    {N o n : Nat} (ho : 8 ≤ o) (hf : o + 24 * n ≤ 464) (hN : 464 + N ≤ ringSwitchStack) :
    ArrOk d (off (fb m) o) n N := by
  refine ⟨h.frame_read hk hf, ?_⟩
  have hn := h.st.1
  have hb := stackBelow_toNat (m := m) (n := 464) (by omega)
  have hcallee := stackBelow_toNat (m := m) (n := 464 + N) (by omega)
  unfold OffStack Apart
  rw [h.off_nat (by omega), stackBelow_callee hsp (by omega), hcallee, hb]
  omega

theorem P.off_disj (h : P m a s) {x y n k : Nat} (hx : x < 472) (hy : y < 472)
    (hap : x + n ≤ y ∨ y + k ≤ x) : Apart (off (fb m) x) n (off (fb m) y) k := by
  unfold Apart
  rw [h.off_nat (by omega), h.off_nat (by omega)]
  omega

theorem P.got_keep (h : P m a s) (hs : SameOutside m.dmem d.dmem (Ch m)) :
    ∀ l ∈ ["memcpy", "memset"], ∀ j < 8,
      d.dmem.get? (off (gotAddr l) j) = m.dmem.get? (off (gotAddr l) j) := by
  have hx := h.ts.footprint
  apply h.got.unchanged h.st
  · intro p hp
    simp only [areas, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hx.1.2
    · exact hx.2.1.2
    · exact h.outOk.2.1
    · exact h.slOk.1.2
    · exact h.rc.2.1
  · intro q hq
    apply hs
    rintro (hq' | hq' | hq')
    · exact hq (.inr ⟨(out m, ringWBytes), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self), hq'⟩)
    · exact hq (.inr ⟨(tr m, tstateBytes), List.mem_cons_self, hq'⟩)
    · exact hq (.inl hq')

theorem P.got_memcpy (h : P m a s) (hs : SameOutside m.dmem d.dmem (Ch m))
    (hsp : rspOf d = fb m) {N : Nat} (hn : 464 + N ≤ ringSwitchStack)
    {rs : List (BitVec 64 × Nat)}
    (hcover : ∀ p ∈ rs, ∃ q ∈ (stackBelow m ringSwitchStack, ringSwitchStack + 8) :: areas m a,
      q.1.toNat ≤ p.1.toNat ∧ p.1.toNat + p.2 ≤ q.1.toNat + q.2) : GotAt d N rs ["memcpy"] := by
  apply NativeRustcVmX64.GotAt.callee (h.got.symbols (by simp)) ?_ _ _ hcover
  · intro l hl j hj
    rw [List.mem_singleton.mp hl]
    exact h.got_keep hs "memcpy" (by simp) j hj
  · have hss := stackBelow_toNat (m := m) (n := 464 + N) (by have := h.st.1; omega)
    rw [stackBelow_callee hsp (by have := h.st.1; omega), hss, stackBelow_toNat h.st.1]
    omega
  · have hss := stackBelow_toNat (m := m) (n := 464 + N) (by have := h.st.1; omega)
    rw [stackBelow_callee hsp (by have := h.st.1; omega), hss, stackBelow_toNat h.st.1]
    have := h.st.1
    omega

/-- Every fixed-size frame buffer is covered by the caller's declared stack. -/
theorem P.cover_frame (h : P m a s) {o n : Nat} (hn : o + n ≤ 464) :
    (stackBelow m ringSwitchStack).toNat ≤ (off (fb m) o).toNat ∧
      (off (fb m) o).toNat + n ≤ (stackBelow m ringSwitchStack).toNat + (ringSwitchStack + 8) := by
  have hn' := h.st.1
  have hF := h.frame_le
  rw [h.off_nat (by omega), stackBelow_toNat h.st.1, stackBelow_toNat (m := m) (n := 464) (by omega)]
  omega

omit [Labels] in
theorem Ctx.sp (hc : Ctx m 0 d) : rspOf d = fb m := by rw [hc.frame.sp, off_zero]

theorem Ctx.of_block (hp : P m a s) (hc : Ctx m 8 d) {rs : List (BitVec 64 × Nat)}
    {ret : BitVec 64} {S : SState} (hwf : (frameEnv m d 464 rs (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m d 464 rs (fun _ ↦ 0) ret) S d') (hb : bodyS S) :
    Ctx m 0 d' ∧ SameOutside d.dmem d'.dmem (InRange (fb m) 8) := by
  have hs := sameOutside_low hwf hm (r := 0) rfl (show 8 ≤ 472 by native_decide) hb.2
  exact ⟨⟨hc.frame.of_block hwf hm hb.1 slots_le,
    NativeRustcVm.SameOutside.trans' hc.same (hs.mono fun _ hq ↦ hp.frame_ch (Ring.inRange_le hq (by native_decide)))⟩, hs⟩

omit [Labels] in
/-- A subcall preserves the saved slots, its effects being confined to the declared regions. -/
theorem Ctx.call (hc : Ctx m 0 d) (hs : Saved d d') (hsp : rspOf d' = rspOf d + 8#64)
    {R : BitVec 64 → Prop} (hm : SameOutside d.dmem d'.dmem R)
    (hmem : ∀ q, R q → Ch m q) (hslots : ∀ o, 416 ≤ o → o < 472 → ¬ R (off (fb m) o)) :
    Ctx m 8 d' :=
  ⟨hc.frame.call_slots hs hsp hm
      (fun p hp j hj ↦ hslots _ (by have := slots_ge p hp; omega) (by have := slots_le p hp; omega))
      (fun j hj ↦ hslots _ (by omega) (by omega)),
    NativeRustcVm.SameOutside.trans' hc.same (NativeRustcVm.SameOutside.mono hm hmem)⟩

omit [Labels] in
/-- Load a sampled challenge array with the exact length supplied by the transcript. -/
theorem arr_sample {xs : Array EW} (hi : xs.size = 8) {b : BitVec 64}
    (hx : NativeRustcVm.EWsAt d.dmem b xs.toList) : arr d b ringWidth = xs := by
  have he := NativeRustcVm.ewsOf_of_ewsAt hx
  rw [Array.length_toList, hi] at he
  simp [arr, ringWidth, he]

end
end NativeRustcVmX64.Ring.Switch
