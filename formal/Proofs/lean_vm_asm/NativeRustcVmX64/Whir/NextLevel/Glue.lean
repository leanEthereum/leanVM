module

public import NativeRustcVmX64.Whir.NextLevel.Ops
public import NativeRustcVmX64.Whir.NextLevel.Rows
public import Bridge.NativeRustcVmX64.Code.Vm.GlueLevel.Names

set_option linter.concreteInstances false

namespace NativeRustcVmX64.Whir.Levels.NL

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Whir NativeRustcVmX64.Vm.NextLevel LeanVM.Parameters
open NativeRustcVm (Region ewOf)
open NativeRustcVm.Layout (Same)

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {level : Whir.Level} {w : WhirStateW}
  {m : MachineData} {alphas ood : Array EW} {v lam bt : EW} {qs : Array UInt64}

private structure GlueCall (a : Region) (m : MachineData) (w : WhirStateW) (ood : Array EW)
    (qs : Array UInt64) (v lam bt : EW) (t : TState) (d : MachineData) : Prop where
  frame : Transcript.Frame m 256 slots 0 d
  changes : tailSame m d
  pre : GlueLevelPre w ood qs d
  ts : TStateAt d.dmem (trPtr m) a t
  work : reg d .rdi = workPtr m
  challenge : ewOf d.dmem (reg d .rsi) = lam
  value : ewOf d.dmem (reg d .rdx) = v
  batch : ewOf d.dmem (reg d .rcx) = bt

/-- Take the addresses of the three scalars already staged in the caller's frame. -/
private theorem glueEnter (hp : Placed code k) (c : PrefixInput a s level w m)
    {t : TState} {st : MachineState} (pc : st.pc = Host.addrOf (k + b17Offset))
    (h : Batched a m w ood v qs lam bt t st.data) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Labels.label NativeRustcVmX64.Vm.GlueLevel.entryLabel →
      retOf st'.data = Host.addrOf (k + b18Offset) → GlueCall a m w ood qs v lam bt t st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have ctx := c.tailCtx
  let ret := (Host.addrOf (k + b18Offset)).toBitVec
  let env := envNL m st.data [] ret
  have hwf := c.wf (ret := ret) h.body.fr.kept
  refine exec_at (infix_of b17_in_code (by native_decide) hp) run_b17 hwf (fun _ _ ↦ rfl) pc
    (tailMatch h.body) fun st1 hm1 pc1 ↦ ?_
  have hmid : MidOk 256 0 slots (after b17 body) = true := by native_decide
  have hL : ∀ wr ∈ (after b17 body).mem, wr.r = 0 ∧ wr.off + wr.n ≤ 8 := by native_decide
  rw [after_eq run_b17] at hmid hL
  have hf1 := Frame.of_blockA h.body.fr hwf hm1 hmid nlSlots
  have hs : SameOutside st.data.dmem st1.data.dmem (InRange (prefixFrame m) 8) :=
    sameOutside_low hwf hm1 (r := 0) rfl (by native_decide) hL
  have hsp1 : rspOf st1.data = prefixFrame m := by rw [hf1.sp, off_zero]
  have hc1 : tailSame m st1.data := by
    intro p hp
    rw [hs p fun hq ↦ hp (.inr (ctx.frame_stack (inRange_mono hq (by native_decide))))]
    exact h.body.same p hp
  have rdi : reg st1.data .rdi = workPtr m := (hm1.regs _ (.reg .r14) rfl).trans h.workReg
  have rsi : reg st1.data .rsi = atF m 184 := hm1.regs _ (.ptr 0 184) rfl
  have rdx : reg st1.data .rdx = atF m 88 := hm1.regs _ (.ptr 0 88) rfl
  have rcx : reg st1.data .rcx = atF m 64 := hm1.regs _ (.ptr 0 64) rfl
  have hl : 256 + glueLevelStack ≤ nextLevelStack := by native_decide
  have hworkSame : Same st.data.dmem st1.data.dmem (workPtr m) merkleOff := by
    refine Same.of_sameOutside hs fun i hi hq ↦ ctx.ofr _ (.inl ?_) (inRange_mono hq (by native_decide))
    have hn := c.workOut.2.1
    change (workPtr m).toNat + whirBytes ≤ 2 ^ 64 at hn
    have : merkleOff ≤ whirBytes := by native_decide
    exact inRange_off_self (by omega) (by omega)
  have hlocSame {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 256) :
      Same st.data.dmem st1.data.dmem (atF m o) 24 :=
    Same.of_sameOutside hs fun i hi hq ↦ by
      change InRange (prefixFrame m) 8 (off (atF m o) i) at hq
      rw [off_off] at hq
      have hn : NativeRustcVm.NoWrap (prefixFrame m) 8 := ctx.fnw.mono (by native_decide)
      rw [Sym.inRange_iff hn, c.frameOff (by omega)] at hq
      omega
  have hkeep := h.staged.keep c hworkSame
    (hlocSame (o := 88) (by native_decide) (by native_decide)) (hlocSame (o := 184) (by native_decide) (by native_decide))
  have hb1 := NativeRustcVm.Layout.EWAt.of_same h.batch (hlocSame (o := 64) (by native_decide) (by native_decide)) le_rfl
  have ts1 := ctx.ts_frame (hm1.kept hwf) (by native_decide) hs h.ts
  have geo : Apart (workPtr m) whirBytes (prefixFrame m) 264 :=
    Transcript.apart_frame c.workOut.2.2.2.2.1 c.stack.1 ctx.hF
  have hin {o : Nat} (ho : 8 ≤ o) (hn : o + 24 ≤ 256) :
      WhirIn st1.data (atF m o) 24 glueLevelStack ∧ Apart (atF m o) 24 (workPtr m) stateBytes := by
    refine ⟨Levels.in_frame c.stack hf1.kept hsp1 hl ho (by omega) (by omega), ?_⟩
    unfold Apart at geo ⊢
    rw [c.frameOff (by omega)]
    have hb : stateBytes ≤ whirBytes := by native_decide
    omega
  have hw1 := c.workIn hf1.kept hsp1 hl (o := 0) (n := stateBytes) (by native_decide)
  rw [off_zero] at hw1
  have hpre : GlueLevelPre w ood qs st1.data := by
    simp only [GlueLevelPre, glueSlot, rdi, rsi, rdx, rcx]
    refine ⟨ctx.stackOk hf1.kept hsp1 hl, hkeep.work, c.room, hkeep.point, hkeep.queries, hw1,
      fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hin (o := 184) (by native_decide) (by native_decide)
    · exact hin (o := 88) (by native_decide) (by native_decide)
    · exact hin (o := 64) (by native_decide) (by native_decide)
  simp only [PcOk, Nat.add_assoc, b17_next] at pc1
  refine cont st1 pc1.1 pc1.2 ⟨hf1, hc1, hpre, ts1, rdi, ?_, ?_, ?_⟩
  · rw [rsi]; exact NativeRustcVm.ewOf_of_ewAt hkeep.challenge
  · rw [rdx]; exact NativeRustcVm.ewOf_of_ewAt hkeep.oodValue
  · rw [rcx]; exact NativeRustcVm.ewOf_of_ewAt hb1

/-- Commit exactly one staged glue record and return a successful verdict. -/
theorem glueTail (hp : Placed code k) (c : PrefixInput a s level w m)
    (hgl : ∀ w p qs, Spec (Labels.label NativeRustcVmX64.Vm.GlueLevel.entryLabel)
      (GlueLevelPre w p qs) (GlueLevelPost w p qs))
    {t : TState} {st : MachineState} (pc : st.pc = Host.addrOf (k + b17Offset))
    (h : Batched a m w ood v qs lam bt t st.data)
    (hrun : prefixRun m s level w alphas = some (glueLevel w lam ood v qs bt, t)) :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  refine glueEnter hp c pc h fun st1 pc1 ret1 h1 ↦ ?_
  have ctx := c.tailCtx
  have hl : 256 + glueLevelStack ≤ nextLevelStack := by native_decide
  have hsp1 : rspOf st1.data = prefixFrame m := by rw [h1.frame.sp, off_zero]
  refine Whir.call0 ctx h1.frame h1.changes nlSlots hl (hgl w ood qs) (Lf := fun _ ↦ False)
    (fun d hd ↦ ⟨hd.2.2.2, ?_⟩) (fun _ h ↦ False.elim h) (fun _ _ _ _ h ↦ h.elim)
    ⟨pc1, ret1⟩ h1.pre
    fun st2 pc2 hb2 hd _ ↦ ?_
  · intro p hp
    apply hd.2.2.1 p
    rintro (⟨r, hr, hq⟩ | hq)
    · have hR : r = (⟨reg st1.data .rdi, stateBytes⟩ : Region) := List.mem_singleton.mp hr
      subst r
      change InRange (reg st1.data .rdi) stateBytes p at hq
      rw [h1.work] at hq
      exact hp (.inr (.inr (.inl (inRange_mono hq (by native_decide)))))
    · exact hp (.inl hq)
  obtain ⟨hal, hw2, hm2, hsv⟩ := hd
  change WhirStateAt st2.data.dmem (reg st1.data .rdi)
    (glueLevel w (ewOf st1.data.dmem (reg st1.data .rsi)) ood
      (ewOf st1.data.dmem (reg st1.data .rdx)) qs (ewOf st1.data.dmem (reg st1.data .rcx))) at hw2
  rw [h1.work, h1.challenge, h1.value, h1.batch] at hw2
  have ts2 : TStateAt st2.data.dmem (trPtr m) a t := by
    refine h1.ts.frame hsv.2 (fun p hp ↦ ?_) hm2
    rcases hp with ⟨r, hr, hq⟩ | hq
    · have he : r = (⟨reg st1.data .rdi, stateBytes⟩ : Region) := List.mem_singleton.mp hr
      subst r
      change InRange (reg st1.data .rdi) stateBytes p at hq
      rw [h1.work] at hq
      have hw : InRange (workPtr m) whirBytes p := inRange_mono hq (by native_decide)
      exact ⟨not_inRange_of_apart c.workOut.2.2.1 c.workOut.2.1 ctx.fp.1.2 hw,
        ctx.oa _ (.inl hw)⟩
    · exact ctx.stack_not_t (Transcript.inRange_callee hsp1 ctx.h8 ctx.hN hl hq).1
  have hwf2 := c.wf (ret := 0) hb2.fr.kept
  refine exec_at (infix_of b18_in_code (by native_decide) hp) run_b18 hwf2 nofun pc2 (tailMatch hb2)
    fun st3 hm3 pc3 ↦ ?_
  have hd3 := hm3.dmem_eq hwf2 (by native_decide)
  have hf3 := Frame.of_blockA hb2.fr hwf2 hm3 (o' := 8) (by native_decide) nlSlots
  have hs3 : TailBody m st3.data := ⟨hf3, fun p hp ↦ by rw [hd3]; exact hb2.same p hp⟩
  have r14 := hm3.regs .r14 (.un .trunc .W32 (.reg .rax)) rfl
  have hAl : (reg st3.data .r14).toNat % 256 = 1 := by
    change (st3.data.regs.get64 .r14).toNat % 256 = 1
    simp only [r14, Sym.eval]
    change (UnOp.apply .trunc .W32 (reg st2.data .rax)).toNat % 256 = 1
    rw [tailAlTrunc]
    exact hal
  refine tailReturn hp c pc3 hs3 (by rw [hrun]; exact hAl) ?_ ?_
  · rw [hrun, hd3]; intro x t' h; cases h; exact ts2
  · intro w' t' he; rw [hrun] at he; cases he; rw [hd3]; exact hw2

/-- Continue from the squeezed λ to the committed next level or an ordinary rejection. -/
theorem finishNext (hp : Placed code k)
    (hqo : ∀ a s Q, Spec (Labels.label NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    (her : ∀ a q rows, Spec (Labels.label NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel)
      (EachRowNextPre a q rows) (EachRowNextPost rows))
    (hgl : ∀ w p qs, Spec (Labels.label NativeRustcVmX64.Vm.GlueLevel.entryLabel)
      (GlueLevelPre w p qs) (GlueLevelPost w p qs))
    (hpre : NextLevelPre a s level w alphas m) {st : MachineState} {t : TState}
    (pc : st.pc = Host.addrOf (k + b12Offset))
    (h : AfterSqueeze a s level w alphas m ood v qs lam t st.data) :
    Eventually (step1 Host.exe) (PrefixGoal a s level w alphas m) st := by
  have c := PrefixInput.of_pre hpre
  obtain ⟨_, _, _, _, _, _, _, _, hstart, halphas, hfold, _⟩ := hpre
  exact openings hp c hqo pc h fun _ _ _ pc14 opened eq ↦
    NL.rows hp c her hstart halphas hfold pc14 opened eq fun _ _ pc17 batched eq' ↦
      glueTail hp c hgl pc17 batched eq'

end
end NativeRustcVmX64.Whir.Levels.NL
