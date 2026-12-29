module

public import ProverX64V3Clmul.Shim.Callees.Frame

/-!
# A callee's stack after calls that may have released memory

`rtpre_off`, `rtpre_callee_off` and `handed_up_off` are `rtpre_at`, `rtpre_callee` and `handed_up` of `Shim/Callees/Frame.lean` for a function whose calls may have
released memory that the runtime owned at the entry (`KeptRel` in the place of `Kept`), as `free` does. `scratchRet_stack`: a callee's stack is the function's.
-/

namespace ProverX64V3Clmul.Shim.Callees

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf fsz : Nat} {σ0 : RtState} {m0 : MachineData}
  {objs : List (Reg64 × Nat)} {old : List (BitVec 64 × Nat)}

/-- The stack of a callee entered with RSP `fsz` bytes below the entry's, its return address included, is the
function's. -/
theorem scratchRet_stack (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) (hf : 8 ≤ fsz) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} (ha : scratchRet d Sf a) :
    (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.2.1.1
  have hf' := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
      (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
  rw [hd, inRange_iff (by omega), h3] at ha
  omega

/-- **A callee's stack after the function's own calls**: entered with RSP `fsz` bytes below the
entry's, its `Sf` bytes and return address are the function's stack, none of it the runtime's at
`σ1` (`RtAt`: it owns only what it owned at the entry or what was not data memory); the function's calls may
have released memory the runtime owned at the entry. -/
theorem rtpre_off (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) (hf : 8 ≤ fsz)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {σ1 : RtState} (hrt : RtAt rt σ0 m0 [] σ1 d) : RtPre rt Sf σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hf' := rsp_sub (x := rspOf m0) (n := fsz) (by omega)
  have hin : ∀ a, scratchRet d Sf a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, hf']; omega, by rw [hd, hf']; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1,
    fun a ha ho => ?_, hrt.2.2.1.1, fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk.getRt (stack_ok hpre (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).2 (hmap (S - fsz - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hf']; omega), rsp_sub (by omega), hf',
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - fsz - Sf := by rw [rsp_sub (by omega), hf']
    rw [inRange_iff (by omega), h3] at ha
    have hst := stack_ok hpre (a := a) (by omega) (by omega)
    rcases hrt.2.2.2 a ho with h | h | ⟨_, hr, _⟩
    · exact hst.2 h
    · unfold Unm at h
      have := hst.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · cases hr

/-- `rtpre_callee` for a function whose calls may have released memory the runtime owned at the entry. -/
theorem rtpre_callee_off (hpre : FPre rt S σ0 objs m0) (hS : Sf + fsz ≤ S) (hf : 8 ≤ fsz)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) :
    RtPre rt Sf σ0 d :=
  rtpre_off hpre hS hf hd hk ⟨hinv, hpre.2.1.2.2.1.kept_rt hk, .refl hgs, fun _ h ↦ .inl h⟩

/-- **A block a callee handed out** is one handed out to the function, its gift `G` in `G'`, in
`old`; the function's calls may have released memory the runtime owned at the entry. -/
theorem handed_up_off (hpre : FPre rt S σ0 objs m0) (hold : OldOk S objs old m0)
    {G G' : BitVec 64 → Prop} (hG : ∀ a, G a → G' a) (hG' : ∀ a, G' a → InRegions old a)
    {σ1 : RtState} {d1 d2 : MachineData} (hk1 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) {q : BitVec 64} {n : Nat}
    (h : Handed Sf σ0 σ1 G d1 d2 q n) : Handed S σ0 σ1 G' m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      G' (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => (hk1.isNoneRt h).elim .inl fun h => .inr (.inl h)) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre hold (h1'.imp_right (Or.imp_right (hG' _))) (by omega) (by omega)

end

end ProverX64V3Clmul.Shim.Callees
