module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateClimbLevel.Names
public import NativeRustcVmArm.Sumcheck.QueryOpenings.TailFacts
public import NativeRustcVmArm.Whir.RowsMove
public import NativeRustcVm.Layout.RepLemmas

/-! A climb call reads one node array and writes the other, keeping the rows and root. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

public section

section
variable [Labels] {a : Region} {s : TState} {Q : Array UInt64} {m0 d : MachineData}

private theorem stack_nw (h : QueryOpeningsPre a s Q m0) :
    NoWrap (stackBelow m0 queryOpeningsStack) queryOpeningsStack := frame_noWrap h.1.2.1

private theorem array_nat (h : QueryOpeningsPre a s Q m0) (j : Nat) :
    (nodeArray m0 j).toNat = (merkle m0).toNat + merkleNodesOff (j % 2) := by
  have hw := (pre_merkle h).2.1
  have hb := array_bound j
  change (merkle m0).toNat + merkleBytes ≤ 2 ^ 64 at hw
  have hc : nodeBytes * queryCap = 8920 := rfl
  exact toNat_off (by omega)

private theorem array_apart (h : QueryOpeningsPre a s Q m0) (j : Nat) :
    Apart (nodeArray m0 (j + 1)) (nodeBytes * queryCap) (nodeArray m0 j) (nodeBytes * queryCap) := by
  unfold Apart
  rw [array_nat h, array_nat h, parity_succ]
  have he : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases he with he | he <;> rw [he]
  · change (merkle m0).toNat + 10704 + 8920 ≤ (merkle m0).toNat + 1784 ∨
      (merkle m0).toNat + 1784 + 8920 ≤ (merkle m0).toNat + 10704
    omega
  · change (merkle m0).toNat + 1784 + 8920 ≤ (merkle m0).toNat + 10704 ∨
      (merkle m0).toNat + 10704 + 8920 ≤ (merkle m0).toNat + 1784
    omega

private theorem array_pos_apart (h : QueryOpeningsPre a s Q m0) (j : Nat) :
    Apart (nodeArray m0 j) (nodeBytes * queryCap) (merkle m0) (8 * queryCap) := by
  unfold Apart
  rw [array_nat h]
  exact Or.inr (Nat.add_le_add_left (Nat.le_add_right _ _) _)

private theorem sub_apart (h : QueryOpeningsPre a s Q m0) (j : Nat) {x : BitVec 64} {n : Nat}
    (ha : Apart (merkle m0) merkleBytes x n) : Apart (nodeArray m0 j) (nodeBytes * queryCap) x n := by
  have hb := array_bound j
  refine NativeRustcVm.Apart.mono ha ?_ ?_ le_rfl le_rfl <;> rw [array_nat h] <;> omega

private theorem work_not_rc (h : QueryOpeningsPre a s Q m0) {q : BitVec 64}
    (hq : Work m0 q) : ¬InRange rcAddr 192 q := by
  have hrc := h.2.1
  have ht := (pre_tstate h).footprint.1.2
  have hm := pre_merkle h
  rcases hq with hq | hq | hq
  · exact not_inRange_of_apart (pre_state_ok h).2.2 ht hrc.2.1 hq
  · exact not_inRange_of_apart hm.2.2.2.2.2 hm.2.1 hrc.2.1 hq
  · exact not_inRange_of_apart (NativeRustcVm.Apart.symm hrc.2.2) (stack_nw h) hrc.2.1 hq

private theorem work_not_area (h : QueryOpeningsPre a s Q m0) {q : BitVec 64}
    (hq : Work m0 q) : ¬InRange a.addr a.size q := by
  have ht := (pre_tstate h).footprint
  have hm := pre_merkle h
  rcases hq with hq | hq | hq
  · exact not_inRange_of_apart ht.2.2 ht.1.2 ht.2.1.2 hq
  · exact not_inRange_of_apart hm.2.2.2.1 hm.2.1 ht.2.1.2 hq
  · exact not_inRange_of_apart (NativeRustcVm.Apart.symm (pre_state_ok h).2.1) (stack_nw h) ht.2.1.2 hq

private theorem work_of_array (h : QueryOpeningsPre a s Q m0) (j : Nat) {p : BitVec 64}
    (hp : InRange (nodeArray m0 j) (nodeBytes * queryCap) p) : Work m0 p :=
  Or.inr (Or.inl (inRange_of_off (pre_merkle h).2.1 (array_bound j) hp))

private theorem apart_merkle_frame (h : QueryOpeningsPre a s Q m0) :
    Apart (merkle m0) merkleBytes (fb m0) frameBytes :=
  apart_frame (pre_merkle h).2.2.2.2.1 h.1.2.1 frame_le

private theorem apart_t_frame (h : QueryOpeningsPre a s Q m0) :
    Apart (transcript m0) tstateBytes (fb m0) frameBytes :=
  apart_frame (pre_state_ok h).1 h.1.2.1 frame_le

omit [Labels] in
private theorem sameAt {d d' : DataMem} {x : BitVec 64} {n : Nat} {R : BitVec 64 → Prop}
    (hs : SameOutside d d' R) (hnw : NoWrap x n) (havoid : ∀ q, R q → ¬InRange x n q) :
    NativeRustcVm.Layout.Same d d' x n :=
  NativeRustcVm.Layout.Same.of_sameOutside hs fun _ hi hq ↦ havoid _ hq (inRange_off_self hi (by
    change x.toNat + n ≤ 2 ^ 64 at hnw; omega))

private theorem pre_climb (h : QueryOpeningsPre a s Q m0) (hf : BodyAt m0 d)
    {j : Nat} {sr : TState} {ns : List NodeW} (hn : NodesAt d.dmem (nodeArray m0 j) ns)
    (hcap : ns.length ≤ queryCap) (hts : TStateAt d.dmem (transcript m0) a sr)
    (h0 : d.regs.X0.toBitVec = transcript m0) (h1 : d.regs.X1.toBitVec = nodeArray m0 j)
    (h2 : d.regs.X2.toNat = ns.length) (h3 : d.regs.X3.toBitVec = nodeArray m0 (j + 1)) :
    ClimbLevelPre a sr ns d := by
  let sp := hf.frame.sp
  have hM := pre_merkle h
  have hT := pre_state_ok h
  have hk := hf.frame.kept
  have hs : d.regs.SP.toNat = m0.regs.SP.toNat - frameBytes := by
    rw [← UInt64.toNat_toBitVec, sp, frameBase_toNat h.1.2.1 frame_le]
  have hrc : RcAt d climbLevelStack :=
    RcAt.callee h.2.1 (rc_keep hf.same (fun _ ↦ work_not_rc h)) h.1.2.1 frame_le hs climb_stack_le
  have hsub : nodeBytes * ns.length ≤ nodeBytes * queryCap := Nat.mul_le_mul_left _ hcap
  have hbound := (Nat.add_le_add_left hsub _).trans (array_bound j)
  have oldStack := sub_apart h j (apart_callee hM.2.2.2.2.1 sp h.1.2.1 frame_le climb_stack_le)
  have oldT := sub_apart h j hM.2.2.1
  let out := nodeArray m0 (j + 1)
  have hOut : OutOk d (transcript m0) a out (nodeBytes * queryCap) climbLevelStack :=
    ⟨Mapped.keeps (mapped_off hM.1 (array_bound (j + 1))) hk,
      NativeRustcVm.NoWrap.sub hM.2.1 (array_bound (j + 1)), sub_apart h (j + 1) hM.2.2.1,
      sub_apart h (j + 1) hM.2.2.2.1,
      sub_apart h (j + 1) (apart_callee hM.2.2.2.2.1 sp h.1.2.1 frame_le climb_stack_le),
      sub_apart h (j + 1) hM.2.2.2.2.2⟩
  unfold ClimbLevelPre
  rw [h0, h1, h2, h3]
  exact ⟨stackOk_callee h.1 hk sp frame_le (by decide) climb_stack_le, hrc, hts,
    TStateOk.callee hT sp h.1.2.1 frame_le climb_stack_le, rfl, hcap, hn,
    NativeRustcVm.NoWrap.sub hM.2.1 hbound,
    NativeRustcVm.Apart.mono oldStack le_rfl (Nat.add_le_add_left hsub _) le_rfl le_rfl,
    NativeRustcVm.Apart.mono oldT le_rfl (Nat.add_le_add_left hsub _) le_rfl le_rfl, hOut,
    NativeRustcVm.Apart.mono_right (array_apart h j) le_rfl (Nat.add_le_add_left hsub _)⟩

end

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}

/-- Call one level, preserving the root words and the row descriptor and its backing slices. -/
theorem call_level (hpre : QueryOpeningsPre a s Q m0)
    (hc : ∀ a s ns, Spec (Labels.label NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
      (ClimbLevelPre a s ns) (ClimbLevelPost a s ns))
    {st : MachineState} {e : Env} {next : Int64} {j : Nat} {rows : RowsW} {D : List UInt64}
    {sr : TState} {ns : List NodeW}
    (hpc : PcOk e (.call NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel) next st) (hf : BodyAt m0 st.data)
    (hroot : WordsAt st.data.dmem (off (fb m0) 8) D) (hlen : D.length ≤ 4)
    (hrows : RowsAt st.data.dmem (off (fb m0) 40) a (merkle m0) rows)
    (hts : TStateAt st.data.dmem (transcript m0) a sr) (hn : NodesAt st.data.dmem (nodeArray m0 j) ns)
    (hcap : ns.length ≤ queryCap) (h0 : st.data.regs.X0.toBitVec = transcript m0)
    (h1 : st.data.regs.X1.toBitVec = nodeArray m0 j) (h2 : st.data.regs.X2.toNat = ns.length)
    (h3 : st.data.regs.X3.toBitVec = nodeArray m0 (j + 1)) {G : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → BodyAt m0 st'.data → Saved st.data st'.data →
      WordsAt st'.data.dmem (off (fb m0) 8) D → RowsAt st'.data.dmem (off (fb m0) 40) a (merkle m0) rows →
      st'.data.regs.X0 = okWord ((climbLevel ns).run sr).isSome →
      (∀ ps sr', (climbLevel ns).run sr = some (ps, sr') → st'.data.regs.X1.toNat = ps.length ∧
        NodesAt st'.data.dmem (nodeArray m0 (j + 1)) ps ∧ TStateAt st'.data.dmem (transcript m0) a sr') →
      Eventually (step1 Host.exe) G st') : Eventually (step1 Host.exe) G st := by
  refine call_then hpc (hc a sr ns) (pre_climb hpre hf hn hcap hts h0 h1 h2 h3)
    fun st' hpc' ⟨htag, hn', ht', hso, hsv⟩ ↦ ?_
  let out := nodeArray m0 (j + 1)
  change SameOutside st.data.dmem st'.data.dmem (fun q ↦ InRange st.data.regs.X3.toBitVec (nodeBytes * queryCap) q ∨
    InRange st.data.regs.X0.toBitVec tstateBytes q ∨ InRange (stackBelow st.data climbLevelStack) climbLevelStack q) at hso
  rw [h3, h0] at hso
  let R := fun q ↦ InRange out (nodeBytes * queryCap) q ∨ InRange (transcript m0) tstateBytes q ∨
    InRange (stackBelow st.data climbLevelStack) climbLevelStack q
  have hM := pre_merkle hpre
  have houtNW : NoWrap out (nodeBytes * queryCap) := NativeRustcVm.NoWrap.sub hM.2.1 (array_bound (j + 1))
  have htnw := hts.footprint.1.2
  have hsnw : NoWrap (stackBelow st.data climbLevelStack) climbLevelStack :=
    frame_noWrap (stackOk_callee hpre.1 hf.frame.kept hf.frame.sp frame_le (by decide) climb_stack_le).2.1
  have hstk := fun q hq ↦ inRange_callee hf.frame.sp hpre.1.2.1 frame_le climb_stack_le (q := q) hq
  have hwork : ∀ q, R q → Work m0 q := by
    rintro q (hq | hq | hq)
    · exact work_of_array hpre (j + 1) hq
    · exact .inl hq
    · exact .inr (.inr (hstk q hq).1)
  have hfnw := frame_no_wrap hpre
  have hframe : ∀ q, R q → ¬InRange (fb m0) frameBytes q := by
    rintro q (hq | hq | hq)
    · exact not_inRange_of_apart (sub_apart hpre (j + 1) (apart_merkle_frame hpre)) houtNW hfnw hq
    · exact not_inRange_of_apart (apart_t_frame hpre) htnw hfnw hq
    · exact (hstk q hq).2
  have hf' : BodyAt m0 st'.data := ⟨hf.frame.call hsv hso hframe hfnw slots_le,
    fun q hq ↦ (hso q (hq ∘ hwork q)).trans (hf.same q hq)⟩
  have hsameF := sameAt hso hfnw hframe
  have hroot' : WordsAt st'.data.dmem (off (fb m0) 8) D :=
    NativeRustcVm.Tables.WordsAt.of_same hroot (hsameF.sub (o := 8) (k := 32)
      (by have hsz : frameBytes = 208 := rfl; omega)) (by omega)
  have hsameA := sameAt hso hts.footprint.2.1.2 (fun q hq ↦ work_not_area hpre (hwork q hq))
  have hsameP : NativeRustcVm.Layout.Same st.data.dmem st'.data.dmem (merkle m0) (8 * queryCap) := by
    have hpN := NativeRustcVm.NoWrap.mono hM.2.1 (by decide : 8 * queryCap ≤ merkleBytes)
    refine sameAt hso hpN ?_
    rintro q (hq | hq | hq)
    · exact not_inRange_of_apart (array_pos_apart hpre (j + 1)) houtNW hpN hq
    · exact not_inRange_of_apart (NativeRustcVm.Apart.mono_right (NativeRustcVm.Apart.symm hM.2.2.1) le_rfl
        (Nat.add_le_add_left (by decide : 8 * queryCap ≤ merkleBytes) _)) htnw hpN hq
    · exact not_inRange_of_apart (NativeRustcVm.Apart.mono_right
        (NativeRustcVm.Apart.symm (apart_callee hM.2.2.2.2.1 hf.frame.sp hpre.1.2.1 frame_le climb_stack_le))
        le_rfl (Nat.add_le_add_left (by decide : 8 * queryCap ≤ merkleBytes) _)) hsnw hpN hq
  have hrows' : RowsAt st'.data.dmem (off (fb m0) 40) a (merkle m0) rows :=
    Whir.Levels.rowsAt_move hrows (fun i hi u hw ↦ by
      rw [off_off] at hw ⊢
      exact NativeRustcVm.Layout.WordAt.of_same hw
        (hsameF.sub (o := 40 + 8 * i) (k := 8) (by have hsz : frameBytes = 208 := rfl; omega)) le_rfl)
      hsameA hsameP
  exact cont st' hpc' hf' hsv hroot' hrows' htag (fun ps sr' hr ↦ by
    obtain ⟨hn1, hn2⟩ := hn' ps sr' hr
    rw [h3] at hn2
    have ht2 := ht' ps sr' hr
    rw [h0] at ht2
    exact ⟨hn1, hn2, ht2⟩)

end

end NativeRustcVmArm.Sumcheck.QueryOpenings
