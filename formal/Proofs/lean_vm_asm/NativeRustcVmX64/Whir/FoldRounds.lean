module

public import NativeRustcVmX64.Whir.FoldRounds.Exit
public import NativeRustcVmX64.Whir.State
public import NativeRustcVm.Sumcheck.Size

namespace NativeRustcVmX64.Whir.FoldRounds

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Vm.FoldRounds
open NativeRustcVm (EWAt EWsAt WordAt)

public section

variable [Host] {k : Nat} {m : MachineData} {a : NativeRustcVm.Region} {s : TState} {w : WhirStateW}

private abbrev F := 96
private abbrev N := foldRoundsStack
private abbrev S := sumcheckPlainStack

private theorem hS (h : FoldRoundsPre a s w m) : StackOk m N := h.1.1
private theorem hP (h : FoldRoundsPre a s w m) : OutOk m (tA m) a (pA m) stateBytes N :=
  h.2.2.2.2.2.1.1
private theorem hT (h : FoldRoundsPre a s w m) : Footprint m.dmem (tA m) a :=
  (show TStateAt m.dmem (tA m) a s from h.2.1).footprint

private abbrev calleeWrites (m call : MachineData) (w : WhirStateW) (q : BitVec 64) : Prop :=
  InRange (outA m) 32 q ∨ InRange (alphaA m w) (24 * count m) q ∨
    InRange (tA m) tstateBytes q ∨ InRange (claimA m) 24 q ∨ InRange (stackBelow call S) S q

private abbrev epiWrites (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (fb m) F q ∨ InRange (pA m) 24 q

private theorem frame_out_sub (h : FoldRoundsPre a s w m) {o n : Nat} (hb : o + n ≤ F)
    {q : BitVec 64} (hq : InRange (off (fb m) o) n q) : InRange (fb m) F q :=
  Transcript.inRange_of_off (NativeRustcVm.NoWrap.mono (context h).fnw (by native_decide)) hb hq

private theorem frame_below (h : FoldRoundsPre a s w m) {q : BitVec 64}
    (hq : InRange (fb m) F q) : InRange (stackBelow m N) N q := (context h).frame_stack hq

private theorem p_nw (h : FoldRoundsPre a s w m) : NativeRustcVm.NoWrap (pA m) stateBytes := (hP h).2.1

private theorem state_sub (h : FoldRoundsPre a s w m) {o n : Nat} (hb : o + n ≤ stateBytes)
    {q : BitVec 64} (hq : InRange (off (pA m) o) n q) : InRange (pA m) stateBytes q :=
  Transcript.inRange_of_off (p_nw h) hb hq

private theorem no_p_stack (h : FoldRoundsPre a s w m) {q : BitVec 64}
    (hq : InRange (pA m) stateBytes q) (hs : InRange (stackBelow m N) N q) : False :=
  NativeRustcVm.Apart.not_inRange (hP h).2.2.2.2.1 (p_nw h) (noWrap_stackBelow (hS h))
    hq (Transcript.inRange_mono hs (by omega))

private theorem no_p_t (h : FoldRoundsPre a s w m) {q : BitVec 64}
    (hq : InRange (pA m) stateBytes q) : ¬ InRange (tA m) tstateBytes q :=
  NativeRustcVm.Apart.not_inRange (hP h).2.2.1 (p_nw h) (hT h).1.2 hq

private theorem epilogue_keeps_t (h : FoldRoundsPre a s w m) :
    ∀ q, epiWrites m q → ¬ InRange (tA m) tstateBytes q ∧ ¬ InRange a.addr a.size q := by
  intro q hq
  rcases hq with hq | hq
  · exact (context h).stack_not_t (frame_below h hq)
  · have hb := Transcript.inRange_mono hq (by decide : 24 ≤ stateBytes)
    exact ⟨no_p_t h hb, NativeRustcVm.Apart.not_inRange (hP h).2.2.2.1 (p_nw h) (hT h).2.1.2 hb⟩

omit [Host] in
private theorem logical_run (w : WhirStateW) (n : Nat) (s : TState) :
    (foldRounds n w).run s = ((sumcheckPlain w.claim 3 n).run s).map
      (fun r ↦ (({w with claim := r.1.2, alphas := w.alphas ++ r.1.1}, r.1.1), r.2)) := by
  simp only [foldRounds, StateT.run_bind]
  cases (sumcheckPlain w.claim 3 n).run s <;> rfl

private theorem fold_state (h : FoldRoundsPre a s w m) {call d e : MachineData}
    (hh : HeadAt m w call) (hc : SameOutside call.dmem d.dmem (calleeWrites m call w))
    (he : SameOutside d.dmem e.dmem (epiWrites m)) {xs : Array EW} (hlen : xs.size = count m)
    {c : EW} (hout : EWAt e.dmem (pA m) c) (hxs : EWsAt d.dmem (alphaA m w) xs.toList) :
    WhirStateAt e.dmem (pA m) {w with claim := c, alphas := w.alphas ++ xs} := by
  have hw : WhirStateAt m.dmem (pA m) w := h.2.2.1
  have cctx := context h
  have hsp : rspOf call = fb m := hh.frame.sp.trans (off_zero _)
  have calSub {q} (hq : InRange (stackBelow call S) S q) : InRange (stackBelow m N) N q :=
    (Transcript.inRange_callee hsp cctx.h8 cctx.hN (show F + S ≤ N from le_rfl) hq).1
  have hpnw : (pA m).toNat + stateBytes ≤ 2 ^ 64 := p_nw h
  have htot := tail_bound h
  have hloc : ∀ i < stateBytes, (off (pA m) i).toNat = (pA m).toNat + i := fun i hi ↦
    toNat_off (by omega)
  have hcount := hh.len
  have hsz : w.alphas.size + count m ≤ stackCap := h.2.2.2.2.1
  have hskip {i : Nat} (hi : i < stateBytes) (hw : ¬ foldWrites w (count m) i) :
      ¬ InRange (alphaA m w) (24 * count m) (off (pA m) i) := by
    intro hq
    have hb : tailOff w < stateBytes := by
      simp only [tailOff, stateBytes, stackCap] at hsz ⊢
      omega
    rw [Sym.inRange_iff (by rw [hloc _ hb]; omega), hloc _ hi, hloc _ hb] at hq
    apply hw
    unfold foldWrites tailOff at *
    omega
  refine WhirStateAt.fold hw (by simpa only [hlen] using hsz) ?_ hout ?_ ?_
  · rw [hlen]
    intro i hi hskip'
    have hp : InRange (pA m) stateBytes (off (pA m) i) := inRange_off_self hi (by omega)
    have hstart : 32 ≤ i := by
      unfold foldWrites at hskip'
      omega
    rw [he _ ?_, hc _ ?_, hh.same _ ?_]
    · rintro (hf | hf)
      · exact no_p_stack h hp (frame_below h hf)
      · have hb := hloc 24 (by native_decide)
        rw [Sym.inRange_iff (by rw [hb]; unfold stateBytes at hpnw; omega), hloc i hi, hb] at hf
        omega
    · rintro (hf | hf | hf | hf | hf)
      · exact no_p_stack h hp (frame_below h (frame_out_sub h (by native_decide) hf))
      · exact hskip hi hskip' hf
      · exact no_p_t h hp hf
      · exact no_p_stack h hp (frame_below h (frame_out_sub h (by native_decide) hf))
      · exact no_p_stack h hp (calSub hf)
    · rintro (hf | hf)
      · exact no_p_stack h hp (frame_below h hf)
      · rw [Sym.inRange_iff (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _) hpnw),
          hloc i hi] at hf
        omega
  · rw [hlen]
    refine NativeRustcVm.BytesAt.of_sameOutside (NativeRustcVm.BytesAt.of_sameOutside hcount hc ?_) he ?_
    all_goals
      intro i hi heq
      rw [NativeRustcVm.length_wordBytes] at hi
      rw [show off (pA m) alphasOff + BitVec.ofNat 64 i = off (pA m) (24 + i) from off_off _ _ _] at heq
      have hp : InRange (pA m) stateBytes (off (pA m) (24 + i)) := inRange_off_self (by unfold stateBytes; omega) (by omega)
      rcases heq with hf | hf
      · first
        | exact no_p_stack h hp (frame_below h hf)
        | exact no_p_stack h hp (frame_below h (frame_out_sub h (by native_decide) hf))
      · first
        | rw [Sym.inRange_iff (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _) hpnw),
            hloc _ (by unfold stateBytes; omega)] at hf; omega
        | rcases hf with hf | hf | hf | hf
          · have hb : tailOff w < stateBytes := by
              simp only [tailOff, stateBytes, stackCap] at hsz ⊢
              omega
            have hj : 24 + i < stateBytes := by unfold stateBytes; omega
            rw [Sym.inRange_iff (by rw [hloc _ hb]; omega), hloc _ hj, hloc _ hb] at hf
            unfold tailOff at hf
            omega
          · exact no_p_t h hp hf
          · exact no_p_stack h hp (frame_below h (frame_out_sub h (by native_decide) hf))
          · exact no_p_stack h hp (calSub hf)
  · refine NativeRustcVm.BytesAt.of_sameOutside hxs he fun i hi hq ↦ ?_
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hlen] at hi
    rw [show alphaA m w + BitVec.ofNat 64 i = off (pA m) (tailOff w + i) from off_off _ _ _] at hq
    have hp : InRange (pA m) stateBytes (off (pA m) (tailOff w + i)) := inRange_off_self (by omega) (by omega)
    rcases hq with hq | hq
    · exact no_p_stack h hp (frame_below h hq)
    · rw [Sym.inRange_iff (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ stateBytes) _) hpnw),
        hloc _ (by omega)] at hq
      unfold tailOff at hq
      omega

/-- The native fold rounds resize the existing alpha buffer, run the plain sumcheck once,
and install its claim only when that call returns `Some`. -/
theorem foldRounds_spec (hp : Placed code k)
    (hsc : ∀ a s x, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    (a : NativeRustcVm.Region) (s : TState) (w : WhirStateW) :
    Spec (Labels.label entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) := by
  intro m h
  let cctx := context h
  refine (enter hp h).bind fun call ⟨hl, hn, hh⟩ ↦ ?_
  have pre := call_pre h hh
  have hfnw : (fb m).toNat + (F + 8) ≤ 2 ^ 64 := cctx.fnw
  have post {d : MachineData} (hd : SumcheckPlainPost a s w.claim call.data d) :
      SameOutside call.data.dmem d.dmem (calleeWrites m call.data w) := by
    have hs := hd.2.1
    rw [hh.rdi, hh.r8, hh.r9, hh.rsi, hh.rdx] at hs
    exact hs
  refine call0 cctx hh.frame (hh.same' h) (by native_decide)
    (show F + S ≤ N from le_rfl) (hsc a s w.claim)
    (Lf := fun q ↦ InRange (outA m) 32 q ∨ InRange (claimA m) 24 q)
    (fun d hd ↦ ⟨hd.2.2, SameOutside.mono (post hd) fun q hq ↦ ?_⟩)
    (fun _ hq ↦ hq.elim (frame_out_sub h (by native_decide)) (frame_out_sub h (by native_decide)))
    (fun p hp i hi ↦ by
      have he : p = (88, Reg64.rbx) := by simpa [slots] using hp
      subst p
      exact fun hq ↦ hq.elim
        (off_not_in (N := F + 8) hfnw (show 88 + i < 104 by omega) (by native_decide)
          (.inr (show 64 ≤ 88 + i by omega)))
        (off_not_in (N := F + 8) hfnw (show 88 + i < 104 by omega) (by native_decide)
          (.inr (show 32 ≤ 88 + i by omega))))
    ⟨hl, hn⟩ pre fun st hs fr hd _ ↦ ?_
  · rcases hq with hq | hq | hq | hq | hq
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inr (.inl (alpha_range h hq)))
    · exact .inr (.inr (.inr hq))
    · exact .inr (.inl (.inr hq))
    · exact .inl hq
  have hbx : reg st.data .rbx = pA m := (hd.2.2.1 .rbx (by native_decide)).trans hh.rbx
  have hdata := hd.1
  rw [hh.rsi, hh.rdi, hh.r8, hh.rcx, hh.r9] at hdata
  let r := (sumcheckPlain w.claim 3 (count m)).run s
  change SumcheckOut st.data.dmem (tA m) a (outA m) (alphaA m w) r at hdata
  refine (exit hp h hs fr.fr hbx _ hdata.1).mono fun st' ⟨hpc, hsp, hsv, hkept, hal, hclaim, hse⟩ ↦ ?_
  refine ⟨hpc, hsp, ?_, ?_, ?_, hsv⟩
  · rw [logical_run]
    simpa only [← show r = (sumcheckPlain w.claim 3 (count m)).run s from rfl, Option.isSome_map] using hal
  · intro w' alphas s' hv
    rw [logical_run] at hv
    change r.map _ = some ((w', alphas), s') at hv
    obtain ⟨⟨⟨xs, claim⟩, s'₀⟩, hr, he⟩ := Option.map_eq_some_iff.mp hv
    cases he
    have hlen := NativeRustcVm.Sumcheck.sumcheckPlain_size hr
    exact ⟨fold_state h hh (post hd) hse hlen (hclaim _ (by rw [hr]; rfl)) (hdata.2.1 _ _ _ hr),
      (hdata.2.2 _ _ hr).frame hkept (epilogue_keeps_t h) hse⟩
  · intro q hq
    change ¬ (NativeRustcVm.InAny [⟨pA m, stateBytes⟩, ⟨tA m, tstateBytes⟩] q ∨
      InRange (stackBelow m N) N q) at hq
    have hp' : ¬ InRange (pA m) stateBytes q := fun H ↦ hq (.inl ⟨⟨pA m, stateBytes⟩, by simp, H⟩)
    have ht' : ¬ InRange (tA m) tstateBytes q := fun H ↦ hq (.inl ⟨⟨tA m, tstateBytes⟩, by simp, H⟩)
    have hstk : ¬ InRange (stackBelow m N) N q := fun H ↦ hq (.inr H)
    rw [hse q (fun H ↦ H.elim (fun J ↦ hstk (frame_below h J))
      (fun J ↦ hp' (Transcript.inRange_mono J (by native_decide))))]
    exact fr.same q (fun H ↦ H.elim (fun J ↦ J.elim hp' ht') hstk)

end

end NativeRustcVmX64.Whir.FoldRounds
