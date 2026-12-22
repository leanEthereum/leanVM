module

public import NativeRustcX64.WotsLeaf.ChainExec
public import NativeRustcX64.WotsLeaf.Calls

/-!
# The frame's environment with `PK.seed`

`Run.envS`: the frame's regions and region 4, `PK.seed`'s 20 bytes. The step's blocks run in it
(`frameStateS`): the fresh state of the frame (`Run.match_frameS`), the invariant and the kept
bytes after a block (`Run.Frame.of_matchS`, `Run.AtCall.of_matchS`, `Run.bytesAt_keptS`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc

public section

namespace Run

variable (r : Run) [Labels]

/-- The frame's regions and `PK.seed`. -/
abbrev frameRegsS : List (BitVec 64 × Nat) := r.frameRegs ++ [(r.seedPtr, 20)]

/-- The environment of a state of the step. -/
abbrev envS (m : MachineData) (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) :
    Sym.Env :=
  Sym.Env.ofMachine m r.frameRegsS vars ret

theorem regsS_cases {i : Nat} {b : BitVec 64} {n : Nat} (h : r.frameRegsS[i]? = some (b, n)) :
    (r.frameRegs[i]? = some (b, n) ∧ i < 4) ∨ (i = 4 ∧ b = r.seedPtr ∧ n = 20) := by
  match i, h with
  | 0, h | 1, h | 2, h | 3, h => exact Or.inl ⟨by simpa [frameRegsS, frameRegs] using h, by omega⟩
  | 4, h =>
    simp only [frameRegsS, frameRegs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩
  | k + 5, h => simp [frameRegsS, frameRegs] at h

/-- `PK.seed` is apart from every region of the frame's environment. -/
theorem seed_apart (hpre : r.Pre) {i : Nat} {b : BitVec 64} {n : Nat}
    (h : r.frameRegs[i]? = some (b, n)) :
    b.toNat + n ≤ r.seedPtr.toNat ∨ r.seedPtr.toNat + 20 ≤ b.toNat := by
  have hs : Apart r.seedPtr 20 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ := hpre
    exact hs
  have hbelow := r.below_toNat hpre
  have hb := r.base_toNat hpre
  unfold Apart at hs
  simp only [wotsLeafStack_eq] at hs hbelow
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  match i, h with
  | 0, h =>
    simp only [frameRegs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [frameRegion_eq]
    omega
  | 1, h =>
    simp only [frameRegs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hlo]
    omega
  | 2, h =>
    simp only [frameRegs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := ((r.got hpre).1 "memcpy" (by simp)).2.2.2 (r.seedPtr, 20) (by simp)
    unfold Apart at this
    omega
  | 3, h =>
    simp only [frameRegs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := ((r.got hpre).1 "memset" (by simp)).2.2.2 (r.seedPtr, 20) (by simp)
    unfold Apart at this
    omega
  | k + 4, h => simp [frameRegs] at h

/-- **The step's environment is well formed.** -/
theorem frame_wfS (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (r.envS m vars ret).WF := by
  have hwf := r.frame_wf hpre hk vars ret
  obtain ⟨hMs, hNs⟩ := hpre.2.2.2.2.1 |> fun h ↦ (⟨h, hpre.2.2.2.2.2.1⟩ : _ ∧ _)
  have hMs' : Mapped m.dmem r.seedPtr 20 := fun i hi ↦ hk _ (hMs i hi)
  refine ⟨?_, ?_, ?_⟩
  · intro i b n h
    rcases r.regsS_cases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact hwf.noWrap i b n h
    · exact hNs
  · intro i b n h j hj
    rcases r.regsS_cases h with ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact hwf.mapped i b n h j hj
    · exact hMs' j hj
  · intro i i' b b' n n' hne h h'
    rcases r.regsS_cases h with ⟨h, hi⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases r.regsS_cases h' with ⟨h', hi'⟩ | ⟨rfl, rfl, rfl⟩
    · exact hwf.disjoint i i' b b' n n' hne h h'
    · exact r.seed_apart hpre h
    · exact (r.seed_apart hpre h').symm
    · exact absurd rfl hne

/-- A fresh symbolic state of the step: the frame, `PK.seed`, the registers `k`. -/
theorem match_frameS (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {k : List (Reg64 × Sym)}
    (hk : Sym.AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.envS m vars ret)) k)
    (hseed : (Sym.load 0 192 8).eval (r.envS m vars ret) = r.seedPtr) :
    Sym.Match (r.envS m vars ret) (frameStateS k) m := by
  apply Sym.Match.withKnownBytes
  · apply Sym.Match.withKnownBytes
    · apply Sym.match_ofMachine
      · exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      · exact ⟨by
          show rspOf m = r.base + BitVec.ofInt 64 0
          simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1, hk⟩
      · exact trivial
      · exact trivial
      · refine ⟨alias8 r, ?_, ?_, ?_, ?_, trivial⟩
        · change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 (-16) = -16#64 by native_decide, show BitVec.ofInt 64 0 = 0#64 by native_decide]
          bv_omega
        · simp [Sym.eval, Sym.Env.base, gotAddr]
        · simp [Sym.eval, Sym.Env.base, gotAddr]
        · show Sym.eval (r.envS m vars ret) (Sym.load 0 192 8) = r.seedPtr + BitVec.ofInt 64 0
          rw [hseed]
          simp
    · intro i hi
      simpa [Sym.eval, Sym.Env.base, envS, frameRegsS, frameRegs] using
        r.got_byte hpre hF.2.2.1 (by simp : "memcpy" ∈ _) hi
  · intro i hi
    simpa [Sym.eval, Sym.Env.base, envS, frameRegsS, frameRegs] using
      r.got_byte hpre hF.2.2.1 (by simp : "memset" ∈ _) hi

theorem bytesAt_keptS (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : Sym.SState} (hm : Sym.Match (r.envS m vars ret) S m')
    (hwf : (r.envS m vars ret).WF) {o : Nat} {bs : List UInt8} (ho : o + bs.length ≤ 2408)
    (h : BytesAt m.dmem (r.off o) bs) (hn : noWriteIn S o bs.length = true) :
    BytesAt m'.dmem (r.off o) bs := by
  have hb := r.base_toNat hpre
  have hoff := r.off_toNat hpre (a := o) (by omega)
  refine bytesAt_of_sameOutside h (hm.sameOutside hwf) fun i hi ⟨w, hwm, b, sz, hr, h1, h2⟩ ↦ ?_
  simp only [noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hn
  have hw := hn w hwm
  rw [Sym.toNat_add_ofNat _ _ (by omega), hoff] at h1 h2
  rcases hw with ⟨hr', hw⟩ | ⟨hr', hw⟩
  · rw [hr'] at hr
    cases hr
    omega
  · rw [hr'] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    rw [hlo] at h1 h2
    omega

theorem written_areaS (hpre : r.Pre) {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : Sym.SState} (hw : frameWrites S = true) :
    ∀ p, Sym.Written (r.envS m vars ret) S p → r.StackArea p ∧ ¬InRange (r.off 2360) 48 p := by
  have hb := r.base_toNat hpre
  rintro p ⟨w, hwm, b, sz, hr, h1, h2⟩
  simp only [frameWrites, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hw
  rcases hw w hwm with ⟨hw0, hwn⟩ | ⟨hw1, hwn⟩
  · rw [hw0] at hr
    cases hr
    exact r.inRange_off hpre (a := 0) (n := 2360) (by native_decide) (by
      rw [show r.off 0 = r.base by simp [off], Sym.inRange_iff (by omega)]
      omega)
  · rw [hw1] at hr
    cases hr
    have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
    have hs := r.off_toNat hpre (a := 2360) (by native_decide)
    rw [hlo] at h1 h2
    rw [r.stackArea_iff hpre, Sym.inRange_iff (by rw [hs]; omega), hs]
    omega

theorem Frame.of_matchS (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : Sym.SState}
    (hm : Sym.Match (r.envS m vars ret) S m') (hwf : (r.envS m vars ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hw : frameWrites S = true) : r.Frame m' :=
  Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2
    (by rw [rspOf, hm.regs .rsp _ hsp]; show r.base + BitVec.ofInt 64 0 = r.base; simp)
    (hm.sameOutside hwf) (r.written_areaS hpre hw) (hm.kept hwf)

theorem AtCall.of_matchS (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : Sym.SState}
    (hm : Sym.Match (r.envS m vars ret) S m') (hwf : (r.envS m vars ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 (-8))) (hw : frameWrites S = true) : r.AtCall m' := by
  have hF' := Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2 (m' := { m' with regs := m.regs }) hF.1
    (hm.sameOutside hwf) (r.written_areaS hpre hw) (hm.kept hwf)
  refine ⟨?_, hF'.2.1, hF'.2.2.1, hF'.2.2.2⟩
  rw [rspOf, hm.regs .rsp _ hsp]
  show r.base + BitVec.ofInt 64 (-8) + 8#64 = r.base
  rw [show BitVec.ofInt 64 (-8) = -8#64 by native_decide]
  bv_omega

end Run

end

end NativeRustcX64.WotsLeafProof
