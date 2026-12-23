module

public import NativeRustcVmX64.Whir.GlueLevel.Mem

namespace NativeRustcVmX64.Whir.GlueLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.GlueLevel NativeRustcVmX64.Whir.Levels
open NativeRustcVm (EWAt BufEWAt BufWordsAt WordAt ewOf InAny Region)
open NativeRustcVm.Layout (Same)
open NativeRustcVmX64.Arrays (stackOk_mono not_inRange_of_apart inRange_add)

public section

variable {s : WhirStateW} {p : Array EW} {qs : Array UInt64} {m0 mc d d' : MachineData}

theorem slots_le : ∀ q ∈ slots, q.1 + 8 ≤ 112 := by native_decide
theorem slots_ge : ∀ q ∈ slots, 64 ≤ q.1 := by native_decide
theorem slots_cs : ∀ q ∈ slots, calleeSaved q.2 = true := by native_decide

theorem Ctx.ext_in (c : Ctx s p qs m0) (hf : Fr m0 0 mc) {N : Nat}
    (hle : 112 + N ≤ glueLevelStack) {r : Reg64} (hr : r ∈ [Reg64.rsi, .rdx, .rcx]) :
    EWArgOk mc (reg m0 r) N := by
  have h := whirIn_callee (c.inputIn r hr).1 c.stack hf.kept
    (show rspOf mc = base m0 by simpa [off] using hf.sp) hle
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Ctx.local_in (c : Ctx s p qs m0) (hf : Fr m0 0 mc) {N o : Nat}
    (hle : 112 + N ≤ glueLevelStack) (ho : 8 ≤ o) (hh : o + 24 ≤ 64) : EWArgOk mc (loc m0 o) N := by
  have h := in_frame c.stack hf.kept (show rspOf mc = base m0 by simpa [off] using hf.sp)
    hle ho (by omega) (show o + 24 ≤ 120 by omega)
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Ctx.callee_stack (c : Ctx s p qs m0) (hf : Fr m0 0 mc) {N : Nat}
    (hle : 112 + N ≤ glueLevelStack) : StackOk mc N :=
  Transcript.stackOk_callee c.stack hf.kept (by simpa [off] using hf.sp) hle

theorem Ctx.frame_range (c : Ctx s p qs m0) {j : Nat} (hj : j < 112) :
    InRange (stackBelow m0 glueLevelStack) glueLevelStack (loc m0 j) :=
  inRange_frame c.stack (by decide : 112 ≤ glueLevelStack) le_rfl
    (inRange_add ((noWrap_stackBelow (stackOk_mono c.stack (by decide : 112 ≤ glueLevelStack))).mono
      (by native_decide)) hj)

theorem Ctx.state_stack_apart (c : Ctx s p qs m0) {o n : Nat} (h : o + n ≤ stateBytes)
    {j : Nat} (hj : j < n) :
    ¬ InRange (stackBelow m0 glueLevelStack) glueLevelStack
      (off (off (pOf m0) o) j) := by
  rw [off_off]
  exact not_inRange_of_apart (Arrays.apart_mono c.stateIn.2 (by omega)) c.stateIn.1.2
    ((noWrap_stackBelow c.stack).mono (by omega)) (by omega)

theorem Ctx.field_after (c : Ctx s p qs m0) (hf : Fr m0 0 mc) (hc : Changes m0 mc)
    {N o : Nat} (hle : 112 + N ≤ glueLevelStack) (ho : 8 ≤ o) (hhi : o + 24 ≤ 64)
    (hsp : rspOf d' = rspOf mc + 8#64) (sv : Saved mc d')
    (hb : SameOutside mc.dmem d'.dmem (fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (stackBelow mc N) N q)) :
    Fr m0 8 d' ∧ Changes m0 d' ∧ Same mc.dmem d'.dmem (pOf m0) stateBytes := by
  have hS := stackOk_mono c.stack hle
  have hbase : rspOf mc = base m0 := by simpa [off] using hf.sp
  have hN := noWrap_stackBelow (stackOk_mono c.stack (by decide : 112 ≤ glueLevelStack))
  have hs : ∀ q, InRange (loc m0 o) 24 q ∨ InRange (stackBelow mc N) N q →
      InRange (stackBelow m0 glueLevelStack) glueLevelStack q := by
    rintro q (hq | hq)
    · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists hq
      rw [off_add]
      exact c.frame_range (by omega)
    · exact inRange_callee c.stack hbase hle hq
  refine ⟨after_call hf hS (by native_decide) (fun q hq ↦ ⟨by have := slots_ge q hq; omega, slots_le q hq⟩)
    (fun j _ hj hs' ↦ ?_) sv hsp hb, fun q hq ↦ (hb q (fun h ↦ hq (.inr (hs q h)))).trans (hc q hq),
    fun j hj ↦ hb _ (fun h ↦ c.state_stack_apart (o := 0) (by simp) hj
      (by rw [off_zero]; exact hs _ h))⟩
  have hj' : 64 ≤ j := hs'.elim (by omega) fun ⟨q,hq,hl,_⟩ ↦ by have := slots_ge q hq; omega
  intro he
  have h0 := hN.sub (o := o) (m := 24) (by omega)
  rw [Sym.inRange_iff h0, toNat_off (by unfold NativeRustcVm.NoWrap at hN; omega),
    toNat_off (by unfold NativeRustcVm.NoWrap at hN; omega)] at he
  omega

/-- The saved pointer to the row batch is below the result of either field call. -/
theorem keep_batch (c : Ctx s p qs m0) (h : Fr m0 0 mc) {N o : Nat}
    (hN : 112 + N ≤ glueLevelStack) (ho : 16 ≤ o) (ho' : o + 24 ≤ 112)
    (hs : SameOutside mc.dmem d'.dmem (fun q ↦ InRange (loc m0 o) 24 q ∨ InRange (stackBelow mc N) N q))
    (hb : WordAt mc.dmem (loc m0 8) (.ofBitVec (reg m0 .rcx))) :
    WordAt d'.dmem (loc m0 8) (.ofBitVec (reg m0 .rcx)) := by
  refine NativeRustcVm.BytesAt.of_sameOutside hb hs fun j hj hh ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  rw [off_add] at hh
  have hn : NativeRustcVm.NoWrap (base m0) 120 :=
    noWrap_stackBelow (Arrays.stackOk_mono c.stack (by decide : 112 ≤ glueLevelStack))
  rcases hh with hh | hh
  · rw [Sym.inRange_iff (hn.sub (o := o) (show o + 24 ≤ 120 by omega)),
      toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega),
      toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)] at hh
    omega
  · exact not_inRange_callee (Arrays.stackOk_mono c.stack hN)
      (by simpa [off] using h.sp) le_rfl (by omega) hh

set_option linter.concreteInstances false in
theorem bounded_above [Labels] {env : Env} {x : Sym} {n : Nat}
    (hn : n < 2 ^ 64) (hx : (x.eval env).toNat ≤ n) :
    (SBool.and (SBool.cmp .ult .W64 x (.lit n)).not (SBool.cmp .eq .W64 x (.lit n)).not).eval env = false := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, Whir.bv_ult_toNat, Whir.bv_beq_toNat]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  by_cases hh : (x.eval env).toNat < n
  · simp [hh]
  · have he : (x.eval env).toNat = n := by omega
    simp [he]

theorem ew_xor (x y : EW) : x + y = ⟨x.c0 ^^^ y.c0, x.c1 ^^^ y.c1, x.c2 ^^^ y.c2⟩ := rfl

end
end NativeRustcVmX64.Whir.GlueLevel
