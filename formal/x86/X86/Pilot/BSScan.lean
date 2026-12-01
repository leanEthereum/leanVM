module

public import X86.Pilot.BSCuts

/-!
# `deferred::bytecode_sums`: the entry and the point's scan

`entry` (walk `w0`: the pushes, the arguments moved), `scan` (walk `w14`: the bytes left tested), `read` (walk `w17`:
coordinate `i`'s two words OR'd and tested). The frame's geometry (`geo`, `B_ok`) and `Fix` through a walk that
writes nothing (`Fix.walk0`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums_ccb8c562
open X86.Pilot.BSWalks

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame's numbers. -/
theorem geo {D : Nat} {m : MachineData} (hpre : Pre D m) :
    (B m).toNat = (rspOf m).toNat - 232 ∧ (W D m).toNat = (rspOf m).toNat - (Kw D + 224) ∧
      Kw D + 224 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e1 : (W D m).toNat = (rspOf m).toNat - (Kw D + 224) := toNat_below h
  refine ⟨toNat_below (by unfold Kw at h; omega), e1, h, by omega⟩

/-- The frame (region 0): data memory, not wrapping, apart from the registry. -/
theorem B_ok {D : Nat} {m : MachineData} (hpre : Pre D m) :
    Mapped m.dmem (B m) 240 ∧ NoWrap (B m) 240 ∧ Apart (B m) 240 base size := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  obtain ⟨hm, hn⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := B m) (n := 240)
    (by omega_only [hB, hW, h0, hk]) (by omega_only [hB, hW, h0, hk])
  refine ⟨hm, hn, ?_⟩
  have g := hpre.wG
  unfold Apart at g ⊢
  omega_only [g, hB, hW, h0, hk]

/-- `16 len` of `point` is below `2^64`: it ends at most at the stack, or starts past it. -/
theorem p16 {D : Nat} {m : MachineData} (hpre : Pre D m) : 16 * pN m < 2 ^ 64 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have a := hpre.pW
  have n := hpre.pNw
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  unfold Apart at a
  unfold NoWrap at n
  have := (rspOf m).isLt
  omega_only [a, n, hW, h0, h1, hk]

/-- The frame's base is 16-byte aligned. -/
theorem B_al {D : Nat} {m : MachineData} (hpre : Pre D m) : (B m).toNat % 16 = 0 := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hal := hpre.al
  have hk : 232 ≤ Kw D + 224 := by unfold Kw; omega
  omega_only [hB, hal, h0, hk]

omit [XHostV] [AllocModel] in
theorem ws_av (m : MachineData) : wordsAvoid (ws m) 0 240 [] = true := rfl

omit [AllocModel] in
/-- **`Fix` through a walk that writes nothing**, with the frame as region 0, RSP at 16, RCX and R8 kept. -/
theorem Fix.walk0 {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st1 : MachineState} (h : Fix m d) (hm : Match (Env.ofMachine d R vars ret) S st1.data)
    (hwf : (Env.ofMachine d R vars ret).WF) (hr : R[0]? = some (B m, 240)) (hmem : S.mem = [])
    (hcs : csOk S = true) {qs : List Reg64} (hk : keeps S qs = true) (hc : Reg64.rcx ∈ qs) (h8 : Reg64.r8 ∈ qs)
    (hsp : S.reg .rsp = some (.ptr 0 16)) :
    Fix m st1.data := by
  have hww : writesWithin S [] = true := by rw [writesWithin, hmem]; rfl
  have hf : SameOutside d.dmem st1.data.dmem (fun _ => False) :=
    (hm.sameOutside_within hwf hww).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
  refine ⟨?_, X86.Cfg.CallFrame.walk1 h.cf hm hwf hww hr (ws_av m) rfl,
    (h.fr.trans hf).mono fun q hq => hq.elim id False.elim, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((reg_of hm hsp).trans (eval_ptr hr 16))
  · exact (reg_cs hm hcs rfl).trans h.r12
  · exact (reg_cs hm hcs rfl).trans h.r13
  · exact (reg_cs hm hcs rfl).trans h.r15
  · exact (reg_all hm hk hc).trans h.rcx
  · exact (reg_all hm hk h8).trans h.r8

end

end X86.Pilot.BS
