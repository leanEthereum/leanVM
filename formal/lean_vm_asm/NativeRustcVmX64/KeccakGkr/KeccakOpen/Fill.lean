module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Step
public import NativeRustcVmX64.Spec.Scaled

/-!
# `keccak_open`: a round's `Scaled` (x86-64)

A block from `pS ks` checked by `fOk` loads round `t`'s challenge and calls `Scaled::fill` on the
`Scaled` (`fill_run`): the state around the fold, the known registers and saved words after it,
the rows kept, and the `Scaled` holding the challenge's tables. The `Scaled` and the stack below
the frame's `16` are the bytes it changes (`rows_keepX`, `callee_safe`).
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)
open NativeRustcVm.Field (scaledBytes ScaledAt)
open NativeRustcVm.Transcript (off off_zero off_off off_add toNat_off inRange_iff' Mapped.keeps
  bytesAt_congr inRange_off_self Touch)

public section

variable [Labels] {a : Region} {s : TState} {c : KeccakClaimW} {cx : Cx} {m0 d d' : MachineData}

/-- The `Scaled` is data memory and does not wrap. -/
theorem sc_ok (h : PreOk a s c m0) : (⟨scA m0, scaledBytes⟩ : Region).Ok m0.dmem :=
  Areas.ok h.areas (List.mem_append_left _ (by simp [wsOf]))

/-- The `Scaled` is apart from the stack and the return address. -/
theorem sc_stack (h : PreOk a s c m0) :
    NativeRustcVm.Apart (scA m0) scaledBytes (stackBelow m0 keccakOpenStack) (keccakOpenStack + 8) :=
  Areas.apart_stack (w := ⟨scA m0, scaledBytes⟩) h.areas (by simp [wsOf])

/-- **The rows kept** where memory changed only in the stack and the `Scaled`. -/
theorem rows_keepX (h : PreOk a s c m0) {f : Nat → EW} (hr : ElemsAt d.dmem (rwA m0) f 4096)
    {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → ((rspOf m0).toNat - 3200 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) ∨
      NativeRustcVm.InRange (scA m0) scaledBytes q) : ElemsAt d'.dmem (rwA m0) f 4096 := by
  have hn := nums h
  have := hn.r1; have := hn.w; have := hn.sw; have := hn.wx; have := hn.x
  refine hr.keep hs (fun q hq hq' ↦ ?_) (by unfold NativeRustcVm.NoWrap; omega)
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)] at hq
  rcases hR q hq' with hx | hx
  · omega
  · have := sc_n h hx
    omega

/-- The callee's stack, called with RSP at the frame's `16`, is `Safe` and below the frame's
`16`. -/
theorem callee_safe (h : PreOk a s c m0) (hsp : rspOf d = stackBelow m0 2192) {n : Nat}
    (hn : 2192 + n ≤ keccakOpenStack) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow d n) n q) :
    (rspOf m0).toNat - 3200 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 2208 + 16 := by
  have hst := h.st.1
  rw [stack_eq] at hst hn
  obtain ⟨h1, h2⟩ := inRange_callee hsp h.st.2.1 h.st.1 (by rw [stack_eq]; exact hn) hq
  have hs := stackBelow_toNat (m := m0) (n := 3200) (by omega)
  have hf := stackBelow_toNat (m := m0) (n := 2192) (by omega)
  rw [stack_eq, inRange_iff' (by unfold NativeRustcVm.NoWrap; omega), hs] at h1
  have hcal : (stackBelow d n).toNat = (rspOf m0).toNat - (2192 + n) := by
    rw [stackBelow_callee hsp (by omega), stackBelow_toNat (by omega)]
  rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; rw [hcal]; omega), hcal] at hq
  omega

end

public section

variable [Host] {a : Region} {s : TState} {c : KeccakClaimW} {cx : Cx} {m0 : MachineData}
  {vars : Nat → BitVec 64} {ks ks' : List (Reg64 × Sym)} {ws ws' : List (Nat × Sym)}

/-- **`Scaled::fill` called** from the frame's `16` on the `Scaled` with `cc`: the state around
the fold, the known registers, the saved words and the rows kept. -/
theorem fill_call (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel)
      ScaledFillPre ScaledFillPost)
    (h : PreOk a s c m0) (hA : cx.a = a) {env : Env} {next : Int64} {st1 : MachineState}
    (hpc1 : PcOk env (.call NativeRustcVmX64.Vm.ScaledFill.entryLabel) next st1)
    (hmid1 : Mid cx m0 16 st1.data) {cc : EW} (hX7 : reg st1.data .rdi = scA m0)
    (hX6 : reg st1.data .rsi = cc.c0.toBitVec) (hX2 : reg st1.data .rdx = cc.c1.toBitVec)
    (hk1 : KAt m0 vars ks st1.data) (hwk : wfK ks = true) (hw1 : Words m0 vars ws st1.data)
    (hwsB : ws.all (fun p ↦ decide (24 ≤ p.1) && decide (p.1 + 8 ≤ 64)) = true)
    {G : Nat → EW} (hrows : ElemsAt st1.data.dmem (rwA m0) G 4096) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = next ∧
      Mid cx m0 24 st'.data ∧ KAt m0 vars ks st'.data ∧ Words m0 vars ws st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) G 4096 ∧
      ScaledAt st'.data.dmem (scA m0) (Scaled.fill cc)) st1 := by
  have hn := nums h
  have := hn.r1; have := hn.r2; have := hn.w; have := hn.sw; have := hn.x; have := hn.sx
  have hsp1 : rspOf st1.data = stackBelow m0 2192 := by
    rw [hmid1.fr.sp, off_stackBelow (by decide)]
  have hfS : 2192 + scaledFillStack ≤ keccakOpenStack := by decide
  have hpre : ScaledFillPre st1.data := by
    refine ⟨stackOk_callee h.st hmid1.fr.kept hsp1 hfS, ?_, ?_⟩ <;> rw [hX7]
    · exact ⟨Mapped.keeps (sc_ok h).1 hmid1.fr.kept, (sc_ok h).2⟩
    · exact apart_callee (sc_stack h) hsp1 h.st.1 hfS
  refine call_then hpc1 hfill hpre fun st2 hpc2 hrsp2 ⟨hsc2, hch2, hsv2⟩ ↦ ?_
  rw [hX7, hX6, hX2] at hsc2
  rw [hX7] at hch2
  have hcal := fun q (hq : NativeRustcVm.InRange (stackBelow st1.data scaledFillStack)
    scaledFillStack q) ↦ callee_safe h hsp1 hfS hq
  have hnotF : ∀ j, 16 ≤ j → j < 2216 → ¬ (NativeRustcVm.InRange (scA m0) scaledBytes
      (off (fbA m0) j) ∨ NativeRustcVm.InRange (stackBelow st1.data scaledFillStack)
        scaledFillStack (off (fbA m0) j)) := by
    rintro j hj hj' (hq | hq)
    · have := sc_n h hq
      rw [fb_off h (by omega)] at this
      omega
    · have := hcal _ hq
      rw [fb_off h (by omega)] at this
      omega
  have hf2 : Frame m0 2208 slots 24 st2.data :=
    Frame.call_at hmid1.fr hsv2 hrsp2 hch2
      (fun p hp' i hi ↦ hnotF _ (by have := slots_le p hp'; omega)
        (by have := slots_le p hp'; omega))
      (fun j hj ↦ hnotF _ (by omega) (by omega))
  have hmid2 := Mid.keepX h hmid1 hf2 hsv2.2 hch2 (fun q hq ↦ hq.elim .inr fun hq ↦
    .inl (.inl ⟨(hcal q hq).1, by have := (hcal q hq).2; omega⟩)) hA
  refine .done _ ⟨hpc2, hmid2, KAt.call hk1 hwk hsv2, Words.keep h hw1 hwsB hch2 fun q hq ↦ ?_,
    rows_keepX h hrows hch2 fun q hq ↦ hq.elim .inr fun hq ↦ .inl (by
      have := hcal q hq; omega), hsc2⟩
  rcases hq with hq | hq
  · have := sc_n h hq
    omega
  · have := hcal q hq
    omega

/-- **A round's `Scaled`**: a block calling `Scaled::fill` with round `t`'s challenge. -/
theorem fill_run {k : Nat} (hp : Placed code k)
    (hfill : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (h : PreOk a s c m0) (hA : cx.a = a) {t : Nat} (hv : VarsOk m0 cx t vars)
    (hwk : wfK ks = true) (hws : wfW ws = true)
    {b : List Directive} {kb : Nat} (hin : b.IsInfixAt code kb) (hne : b ≠ [])
    {S : SState} (hx : exec b (pS ks) = some (S, .call NativeRustcVmX64.Vm.ScaledFill.entryLabel))
    (hok : fOk t ws S ks' ws' = true)
    {G : Nat → EW} {st : MachineState} (hpc : st.pc = Host.addrOf (k + kb))
    (hm : Mid cx m0 24 st.data) (hk : KAt m0 vars ks st.data) (hw : Words m0 vars ws st.data)
    (hrows : ElemsAt st.data.dmem (rwA m0) G 4096) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + kb + b.length) ∧
      Mid cx m0 24 st'.data ∧ KAt m0 vars ks' st'.data ∧ Words m0 vars ws' st'.data ∧
      ElemsAt st'.data.dmem (rwA m0) G 4096 ∧
      ScaledAt st'.data.dmem (scA m0) (Scaled.fill (cx.sl.getD t 0))) st := by
  have hn := nums h
  have := hn.r1; have := hn.r2; have := hn.w; have := hn.sw
  unfold fOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hblk, hdi⟩, hsi⟩, hdx⟩ := hok
  have hwk' := wfK_of_regsOk (by simp only [blkOk, Bool.and_eq_true] at hblk; exact hblk.1.2)
  have hwsB := wsB_of_wordsOk (by simp only [blkOk, Bool.and_eq_true] at hblk; exact hblk.2)
  refine blk_run hp h hA hv hwk hws hin hne hx hblk (ret := (Host.addrOf (k + kb + b.length)).toBitVec)
    (fun _ _ ↦ rfl) hpc hm hk hw fun st1 hpc1 hm1 hmid1 hk1 hw1 hso1 ↦ ?_
  have hkl := kl_ok h hm hv hw hws (ret := (Host.addrOf (k + kb + b.length)).toBitVec)
  have hreg : ∀ {r : Reg64} {v : Sym}, (S.reg r).map (subst (klOf t ws)) = some v →
      reg st1.data r = v.eval (E m0 st.data vars (Host.addrOf (k + kb + b.length)).toBitVec) := by
    intro r v hr
    cases hrs : S.reg r with
    | none => rw [hrs] at hr; cases hr
    | some e =>
      rw [hrs, Option.map_some, Option.some.injEq] at hr
      rw [show reg st1.data r = _ from hm1.regs r e hrs, ← subst_eval hkl e, hr]
  exact fill_call hfill h hA hpc1 hmid1 ((hreg hdi).trans hv.2.2.2) ((hreg hsi).trans hv.2.1)
    ((hreg hdx).trans hv.2.2.1) hk1 hwk' hw1 hwsB
    (rows_keepX h hrows hso1 fun q ⟨j, _, hj', he⟩ ↦ .inl (by
      rw [he, fb_off h (by omega)]; omega))

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
