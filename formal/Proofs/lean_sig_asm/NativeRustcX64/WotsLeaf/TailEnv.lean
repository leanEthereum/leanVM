module

public import NativeRustcX64.WotsLeaf.TailExec

/-!
# The environments of `b3`, `b4` and `b39` (x86-64)

`digS` in the seven-region environment (`match_tail`); the frame's invariant after a block of it
(`Frame.of_enc_match`, `bytesAt_kept_enc`); `b39`'s environment, the frame, the slots and the
output (`noneRegs`, `none_wf`, `match_none`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

namespace Run

variable (r : Run) [Labels]

/-- `b3` and `b4` leave RSP the base: **the invariant after a block** of the seven-region
environment whose writes (`frameWrites`) are in the frame below the saved registers. -/
theorem written_area_enc (hpre : r.Pre) {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hw : frameWrites S = true) :
    ∀ p, Sym.Written (r.encEnv m vars ret) S p → r.StackArea p ∧ ¬InRange (r.off 2360) 48 p := by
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

/-- **The invariant after a block** run in the seven-region environment. -/
theorem Frame.of_enc_match (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Sym.Match (r.encEnv m vars ret) S m') (hwf : (r.encEnv m vars ret).WF)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hw : frameWrites S = true) : r.Frame m' :=
  Frame.of_change hF.2.1 hF.2.2.1 hF.2.2.2
    (by rw [rspOf, hm.regs .rsp _ hsp]; show r.base + BitVec.ofInt 64 0 = r.base; simp)
    (hm.sameOutside hwf) (r.written_area_enc hpre hw) (hm.kept hwf)

/-- **Bytes a block does not write are kept**, in the seven-region environment. -/
theorem bytesAt_kept_enc (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Sym.Match (r.encEnv m vars ret) S m')
    (hwf : (r.encEnv m vars ret).WF) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 2408) (h : BytesAt m.dmem (r.off o) bs)
    (hn : noWriteIn S o bs.length = true) : BytesAt m'.dmem (r.off o) bs := by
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

/-- **`digS` describes a state of the frame** whose word at `80` is the key's address. -/
theorem match_tail (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    (hk : r.WordAt m 80 (UInt64.ofBitVec r.keyPtr)) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    Sym.Match (r.encEnv m vars ret) digS m := by
  apply Sym.Match.withKnownBytes
  · apply Sym.Match.withKnownBytes
    · apply Sym.match_ofMachine
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
      · exact ⟨by
          show rspOf m = r.base + BitVec.ofInt 64 0
          simpa only [BitVec.ofInt_ofNat, BitVec.add_zero] using hF.1, trivial⟩
      · trivial
      · trivial
      · refine ⟨alias8 r, ?_, ?_, ?_, ?_, trivial⟩
        · change r.base + BitVec.ofInt 64 (-16) = (r.base - 16#64) + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 (-16) = -16#64 by native_decide,
            show BitVec.ofInt 64 0 = 0#64 by native_decide]
          bv_omega
        · simp [Sym.eval, Sym.Env.base, gotAddr]
        · simp [Sym.eval, Sym.Env.base, gotAddr]
        · have := load_word (env := r.encEnv m vars ret) (r := r) (o := 80)
            (w := UInt64.ofBitVec r.keyPtr) (n := frameRegion) rfl (by exact hk)
          show Sym.eval (r.encEnv m vars ret) (.load 0 80 8) =
            (r.encEnv m vars ret).base 5 + BitVec.ofInt 64 0
          rw [this]
          show r.keyPtr = r.keyPtr + BitVec.ofInt 64 0
          simp
    · intro i hi
      simpa [Sym.eval, Sym.Env.base, Run.encEnv, Run.encRegs] using
        r.got_byte hpre hF.2.2.1 (by simp : "memcpy" ∈ _) hi
  · intro i hi
    simpa [Sym.eval, Sym.Env.base, Run.encEnv, Run.encRegs] using
      r.got_byte hpre hF.2.2.1 (by simp : "memset" ∈ _) hi

/-- `b39`'s regions: the frame, the slots, the output. -/
abbrev noneRegs : List (BitVec 64 × Nat) :=
  [(r.base, frameRegion), (r.base - 16#64, 16), (r.outPtr, 61)]

/-- `b39`'s environment. -/
abbrev noneEnv (m : MachineData) (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) :
    Sym.Env :=
  Sym.Env.ofMachine m r.noneRegs vars ret

/-- **`b39`'s environment is well formed.** -/
theorem none_wf (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (r.noneEnv m vars ret).WF := by
  have hb := r.base_toNat hpre
  have hbl := r.below_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  have F : ∀ {a : BitVec 64} {n : Nat},
      Apart a n (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) → Apart r.base frameRegion a n :=
    fun h ↦ (apart_of_sub h (y := r.base) (n' := frameRegion) (by omega)
      (by simp only [frameRegion_eq, wotsLeafStack_eq] at hbl ⊢; omega)).symm
  have G : ∀ {a : BitVec 64} {n : Nat},
      Apart a n (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) →
        Apart (r.base - 16#64) 16 a n :=
    fun h ↦ (apart_of_sub h (y := r.base - 16#64) (n' := 16) (by omega)
      (by simp only [wotsLeafStack_eq] at hbl ⊢; omega)).symm
  have hfs : Apart r.base frameRegion (r.base - 16#64) 16 := by
    unfold Apart; rw [frameRegion_eq]; omega
  have hfr : Mapped m.dmem r.base frameRegion ∧ NoWrap r.base frameRegion := by
    refine ⟨fun i hi ↦ r.area_mapped hpre hk ?_ ?_, ?_⟩
    · rw [Sym.toNat_add_ofNat _ _ (by rw [frameRegion_eq] at hi; omega)]
      omega
    · rw [Sym.toNat_add_ofNat _ _ (by rw [frameRegion_eq] at hi; omega)]
      rw [frameRegion_eq] at hi
      omega
    · unfold NoWrap
      rw [frameRegion_eq]
      omega
  have hsl : Mapped m.dmem (r.base - 16#64) 16 ∧ NoWrap (r.base - 16#64) 16 := by
    refine ⟨fun i hi ↦ r.area_mapped hpre hk ?_ ?_, ?_⟩
    · rw [Sym.toNat_add_ofNat _ _ (by omega), hlo]
      omega
    · rw [Sym.toNat_add_ofNat _ _ (by omega), hlo]
      omega
    · unfold NoWrap
      omega
  unfold Run.Pre WotsLeafPre at hpre
  obtain ⟨-, -, mo, wo, -, -, -, -, -, -, -, -, ao, -⟩ := hpre
  change Mapped r.m0.dmem r.outPtr 61 at mo
  change NoWrap r.outPtr 61 at wo
  change Apart r.outPtr 61 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at ao
  refine Sym.Env.wf_of ⟨hfr, hsl, ⟨fun i hi ↦ hk _ (mo i hi), wo⟩, trivial⟩ ?_
  change List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) r.noneRegs
  simp only [Run.noneRegs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨hfs, F ao⟩, G ao, fun _ h ↦ h.elim⟩

end Run

end

end NativeRustcX64.WotsLeafProof
