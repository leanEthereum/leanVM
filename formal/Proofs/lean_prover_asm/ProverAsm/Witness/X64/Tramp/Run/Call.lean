module

public import ProverAsm.Witness.X64.Tramp.Run.Exit
public import Elf.X64.Sym.Cfg.Call2

/-!
# `run`'s trampoline: its calls

At every call of the trampoline (`calloc`, `free`, the `lanes` closure) RSP is the frame less `8`:
the callee's stack is the claim's stack below the frame's region, part of the outer memory.

- `Ok.regionMapped`: the bytes of a cut's regions were data memory at the entry;
- `Ok.callEff`: what a callee does, from its frame (its footprint the runtime's memory, its stack,
  the claim's blocks or what was not data memory), as `At2.call` asks for it (`CallEff`);
- `Ok.rtPre`: the runtime's precondition at a call, from the runtime now.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The bytes of a cut's regions from the head on were data memory at the entry.** -/
theorem Ok.regionMapped (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.σ0.own)) (hrs : c.rs = rs9) (hl : c.labels = labs)
    (hB : BaseG x g) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) : (x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨⟨f20, f21⟩, -, f22, f23, f24, -⟩ := hB
  have h17 := g17_of hA
  have h5 : g 5 = x.data := (hA.fixed.regs .rdi).trans hx.rdi
  have h18 : g 18 = gotAddr "calloc" := by
    have := hA.m.labels "calloc@GOTPCREL" 2 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 2 = g 18 by
      show (((c.regions g)[2]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  have h19 : g 19 = gotAddr "free" := by
    have := hA.m.labels "free@GOTPCREL" 3 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [show (c.envAt k g st.data).base 3 = g 19 by
      show (((c.regions g)[3]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, hrs]; rfl] at this
  rcases regions_rs9 hrs hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [h17]; exact hx.stackMapped (hx.pushByte hi).2
  · rw [h5]; exact (hx.words _ data_mem).1 i hi
  · rw [h18]; exact (hx.rtAt.2.2.1 _ calloc_mem).1.1 i hi
  · rw [h19]; exact (hx.rtAt.2.2.1 _ free_mem).1.1 i hi
  · rw [f20]; exact hx.stackMapped (hx.frameByte hi).2.1
  · rw [f21]
    obtain ⟨q, hq, j, hj, e⟩ := closureByte (x := x) hi
    rw [e]; exact (hx.wordByte hq hj).1
  · rw [f22]; exact (hx.words _ w_mem).1 i hi
  · rw [f23]; exact (hx.words _ dp_mem).1 i hi
  · rw [f24]; exact (hx.words _ sl_mem).1 i hi

/-- The callee's stack: the `x.S'` bytes below RSP at a call, the frame less `8`, are the outer
memory's. -/
theorem Ok.calleeStack (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratch m1 x.S' a) : InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratch, InRange, hr] at h ⊢
  rw [e, BitVec.toNat_sub]
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  simp only [Ctx.rsp0] at *
  omega

/-- **What a callee does, from the trampoline's call**: memory changed in its footprint `Rc`, the
runtime's memory at the entry, what was not data memory, the claim's blocks or the callee's stack;
the mapped memory and the callee-saved registers kept. -/
theorem Ok.callEff (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9) (hl : A.labels = labs)
    (hborn : A.born = []) (hB : BaseG x g) {S : SState} {st1 st2 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr - 8#64)
    {Rc : BitVec 64 → Prop} (hframe : SameOutside st1.data.dmem st2.data.dmem Rc)
    {K : BitVec 64 → Prop} (hsv : SavedOff K st1.data st2.data)
    (hK : ∀ a, K a → Rc a ∧ (x.σ0.own a ∨ Unm x.m0 a))
    (hRc : ∀ a, Rc a → x.σ0.own a ∨ Unm x.m0 a ∨ x.Cols x.start x.stop a ∨
      (st1.data.dmem.get? a).isNone ∨ scratch st1.data x.S' a)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p [] Rc st1.data st2.data (rtRel x.σ0.own) := by
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have rc : ∀ a, Rc a → x.Out a ∨ Unm x.m0 a := fun a h ↦ by
    rcases hRc a h with h | h | h | h | h
    · exact .inl (.inr (.inl h))
    · exact .inr h
    · exact .inl (.inr (.inr h))
    · exact (own_or_unm hk1 h).imp_left fun h ↦ .inr (.inl h)
    · exact .inl (.inl (hx.calleeStack hr h))
  refine ⟨hframe.mono fun a h ↦ .inr (.inl h), rc, fun r b n hb i hi hrc ↦ ?_, hsv.2.map_rt hK, hsv.1⟩
  have hout := hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil)
  rcases rc _ hrc with h | h
  · exact hout i hi h
  · unfold Unm at h
    have := hx.regionMapped hA hrs hl hB hb hi
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this

/-- A byte of the callee's stack, or its return address, is on the claim's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratchRet m1 x.S' a) : scratchRet x.m0 x.S a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratchRet, InRange, hr] at h
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega

/-- **The runtime's precondition at a call**: from the runtime at `σ` in memory, owning only what
it owned at the entry or what was not data memory then, with RSP the frame less `8`. -/
theorem Ok.rtPre (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64)
    (hk : KeptOff x.σ0.own x.m0.dmem m1.dmem) {σ : RtState} (hrt : RtAt x.rt σ m1.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) : RtPre x.rt x.S' σ m1 := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨⟨by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega,
      by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega,
      fun i hi ↦ hk _ (hx.stackOff (hx.calleeRet hr (by
        simp only [scratchRet, InRange]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi))).1 (hx.stackMapped (hx.calleeRet hr (by
        simp only [scratchRet, InRange]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)))⟩,
    hrt.1, hrt.2.1, fun p hp ho ↦ ?_, hrt.2.2, fun l hl i hi h ↦
      hx.gotOffStack hl hi (hx.calleeRet hr h) rfl⟩
  have hs := hx.calleeRet hr hp
  rcases hown p ho with h | h
  · exact (hx.stackOff hs).1 h
  · exact (hx.stackOff hs).2.1 h

/-- A byte of a worker's `SCRATCH` cell is not on a callee's stack. -/
theorem Ok.cellOff (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) :
    ∀ i < x.T, ∀ p, InRange (scratchCell (x.tbs i) x.off) scratchCellBytes p →
      ¬ scratch m1 x.S' p := fun i hi p hp hs ↦ by
  have h : scratchRet m1 x.S' p := by
    simp only [scratch, scratchRet, InRange] at hs ⊢; omega
  exact (hx.offStack p (hx.calleeRet hr h)).2.2 i hi (.inl hp)

end

end

end ProverAsm.Witness.X64.Tramp.Run
