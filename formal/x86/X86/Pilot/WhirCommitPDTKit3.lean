module

public import X86.Pilot.WhirCommitPDTKit2

/-!
# `commit_words`: `__rust_alloc` from a `top_layers` cut

`tq_alloc`: a call of `__rust_alloc(n, 8)` with `TQ` at the call (RSP at `G - 8`): the continuation gets `TQ` at the
return, RSP `G`, the block at RAX (`Blk`, apart from every range data memory at the call), the callee's frame (`LoW`
bytes), the registry's entries at data memory kept and the callee-saved registers.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`__rust_alloc(n, 8)`** from a `top_layers` cut. -/
theorem tq_alloc {SX k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m : MachineData}
    {p : BitVec 64} {n : Nat} (hpre : Pre SX m) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) (hq : TQ SX m p st.data)
    (hpc : Stop.Ok env k st (.call raL i)) (hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 8)
    (hal : st.data.regs.get64 .rsi = BitVec.ofNat 64 8) (hsz : (st.data.regs.get64 .rdi).toNat = n) (hn : 0 < n)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = G m → TQ SX m p st'.data →
      Blk m.dmem st'.data.dmem (st'.data.regs.get64 .rax) n →
      (∀ a N, Mapped st.data.dmem a N → NoWrap a N → 0 < N → Apart (st'.data.regs.get64 .rax) n a N) →
      SameOutside st.data.dmem st'.data.dmem (LoW SX m st.data.dmem) → Kept st.data.dmem st'.data.dmem →
      (∀ x, (st.data.dmem.get? x).isSome → live st'.data.dmem x = live st.data.dmem x) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (RegInv st.data.dmem → RegInv st'.data.dmem) → Eventually stepX R st') :
    Eventually stepX R st := by
  have g := geo hpre (by omega)
  have hk1 := hq.fx.cf.kept
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) hk1
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32)).toNat = (B0 m).toNat + 8 - (stack + 32) := by
    rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
  have eWA : RustAlloc.W st.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32) := by
    unfold RustAlloc.W; rw [hrsp]
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 32))
    (n := stack + 40) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
  have hP : RustAlloc.Pre st.data := by
    refine ⟨?_, by rw [hrsp, e8]; omega_only [g.hB, g.sp, hS], by rw [eWA]; exact wM, by rw [eWA]; exact wN, ?_,
      hq.fx.cf.df.trans hpre.df⟩
    · unfold RustAlloc.alignOf; rw [reg, hal]
      exact (by decide : (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2)
    · rw [eWA]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
  have hXq : ∀ d' : MachineData, RustAlloc.Post st.data d' → reg d' .rax ≠ 0 →
      SameOutside st.data.dmem d'.dmem (LoW SX m st.data.dmem) := by
    intro d' hq' h0
    obtain ⟨-, hok, -⟩ := hq'
    obtain ⟨hF, -, -, hfr⟩ := hok h0
    refine hfr.mono fun q hq'' => ?_
    rcases hq'' with hq'' | hq'' | hq''
    · left
      cases hs : st.data.dmem.get? q with
      | none => rfl
      | some x => exact absurd hq'' (RustAlloc.not_fresh hF (by rw [hs]; rfl))
    · exact .inr (.inl hq'')
    · rw [eWA, inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq''
      exact .inr (.inr ⟨by omega_only [hq'', g.hB, g.hW, g.sp, hS], by omega_only [hq'', g.hB, g.hG, g.sp, hS]⟩)
  refine CallFrame.step hq.fx.cf hpc hra hP (X := LoW SX m st.data.dmem)
    (fun d' hq' => ⟨hXq d' hq'.1 hq'.2, hq'.1.2.2⟩) (lo_ws hpre (by omega) hk1 fun _ h => h)
    fun st' hpc' hsp' hq' hcf' hcs => ?_
  have hf' := hXq _ hq'.1 hq'.2
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq'
  obtain ⟨hF, -, hadd, -⟩ := hok h0
  have hsz' : RustAlloc.sizeOf st.data = n := hsz
  rw [hsz'] at hF hadd
  have hlv : ∀ x, (st.data.dmem.get? x).isSome → live st'.data.dmem x = live st.data.dmem x := fun x hx =>
    hadd.2 x fun e => by
      rw [e, ← BitVec.add_zero (reg st'.data .rax), hF.2.1 0 hn] at hx
      exact absurd hx (by decide)
  have hq2 := hq.keep hpre (by omega) hcf' hf' hsv.2.1 hlv
    (fun x hx => notTQ_lo hpre (by omega) hk1 hq.mf (by decide) hx)
    fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd
  refine cont st' hpc' ?_ hq2 ?_ (fun a N hm hnw hN => fresh_apart hm hnw hF.2.1 hN hn) hf' hsv.2.1 hlv hcs
    (fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by omega) hF hadd)
  · rw [hsp', hrsp, G_B0, BitVec.add_assoc]; rfl
  · refine ⟨h0, hF.1, hF.2.2.1, hF.2.2.2, fun j hj => ?_, hadd.1⟩
    cases hm' : m.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 j) with
    | none => rfl
    | some x =>
      have := hk1 _ (by rw [hm']; rfl)
      rw [hF.2.1 j hj] at this
      exact absurd this (by decide)

end

end

end X86.Pilot.WhirCommit
