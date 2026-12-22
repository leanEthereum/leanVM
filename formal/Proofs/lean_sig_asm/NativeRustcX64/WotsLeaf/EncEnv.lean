module

public import NativeRustcX64.WotsLeaf.Exec

/-!
# The environment of the entry block (x86-64)

The frame, the slots below it, the loader's `memcpy` and `memset` slots, and the seed, key and
message (`Run.encRegs`, regions 0 to 6), well formed in a state that keeps the entry's mapped bytes.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc

public section

namespace Run

variable (r : Run) [Kraken.Labels]

/-- The entry block's regions. -/
abbrev encRegs : List (BitVec 64 × Nat) :=
  [(r.base, frameRegion), (r.base - 16#64, 16), (gotAddr "memcpy", 8), (gotAddr "memset", 8),
    (r.seedPtr, 20), (r.keyPtr, 24), (r.msgPtr, 20)]

/-- The entry block's environment. -/
abbrev encEnv (m : MachineData) (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) :
    Sym.Env :=
  Sym.Env.ofMachine m r.encRegs vars ret

/-- **The entry block's environment is well formed**, in a state keeping the entry's mapped bytes. -/
theorem enc_wf (hpre : r.Pre) {m : MachineData} (hk : Kept r.m0.dmem m.dmem)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (r.encEnv m vars ret).WF := by
  have hb := r.base_toNat hpre
  have hbl := r.below_toNat hpre
  have hlo : (r.base - 16#64).toNat = r.base.toNat - 16 := toNat_sub_ofNat (by omega)
  have F : ∀ {a : BitVec 64} {n : Nat},
      Apart a n (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) → Apart r.base frameRegion a n :=
    fun h ↦ (apart_of_sub h (y := r.base) (n' := frameRegion) (by omega)
      (by simp only [frameRegion_eq, wotsLeafStack_eq] at hbl ⊢; omega)).symm
  have G : ∀ {a : BitVec 64} {n : Nat},
      Apart a n (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) → Apart (r.base - 16#64) 16 a n :=
    fun h ↦ (apart_of_sub h (y := r.base - 16#64) (n' := 16) (by omega)
      (by simp only [wotsLeafStack_eq] at hbl ⊢; omega)).symm
  have hfs : Apart r.base frameRegion (r.base - 16#64) 16 := by
    unfold Apart; rw [frameRegion_eq]; omega
  have hg := r.got hpre
  obtain ⟨hmc, hnc, hsc, hac⟩ := hg.1 "memcpy" (by simp)
  obtain ⟨hms, hns, hss, has⟩ := hg.1 "memset" (by simp)
  have hgp := hg.2
  change Apart (gotAddr "memcpy") 8 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at hsc
  change Apart (gotAddr "memset") 8 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at hss
  have hgp' : Apart (gotAddr "memcpy") 8 (gotAddr "memset") 8 := by
    simpa [List.pairwise_cons] using hgp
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
  obtain ⟨-, -, -, -, ms, ws, mk, wk, mg, wg, -, -, -, as, ak, ag, -, -, -, -, -, ask, asg, akg, -⟩ := hpre
  change Mapped r.m0.dmem r.seedPtr 20 at ms
  change Mapped r.m0.dmem r.keyPtr 24 at mk
  change Mapped r.m0.dmem r.msgPtr 20 at mg
  change NoWrap r.seedPtr 20 at ws
  change NoWrap r.keyPtr 24 at wk
  change NoWrap r.msgPtr 20 at wg
  change Apart r.seedPtr 20 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at as
  change Apart r.keyPtr 24 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at ak
  change Apart r.msgPtr 20 (stackBelow r.m0 wotsLeafStack) (wotsLeafStack + 8) at ag
  have hac' : ∀ a ∈ [(r.outPtr, 61), (r.seedPtr, 20), (r.keyPtr, 24), (r.msgPtr, 20), (r.sigPtr, 800)],
      Apart (gotAddr "memcpy") 8 a.1 a.2 := hac
  have has' : ∀ a ∈ [(r.outPtr, 61), (r.seedPtr, 20), (r.keyPtr, 24), (r.msgPtr, 20), (r.sigPtr, 800)],
      Apart (gotAddr "memset") 8 a.1 a.2 := has
  have c1 := hac' (r.seedPtr, 20) (by simp)
  have c2 := hac' (r.keyPtr, 24) (by simp)
  have c3 := hac' (r.msgPtr, 20) (by simp)
  have s1 := has' (r.seedPtr, 20) (by simp)
  have s2 := has' (r.keyPtr, 24) (by simp)
  have s3 := has' (r.msgPtr, 20) (by simp)
  refine Sym.Env.wf_of ⟨hfr, hsl,
    ⟨fun i hi ↦ hk _ (hg.mapped (by simp : "memcpy" ∈ _) i hi), hnc⟩,
    ⟨fun i hi ↦ hk _ (hg.mapped (by simp : "memset" ∈ _) i hi), hns⟩,
    ⟨fun i hi ↦ hk _ (ms i hi), ws⟩, ⟨fun i hi ↦ hk _ (mk i hi), wk⟩,
    ⟨fun i hi ↦ hk _ (mg i hi), wg⟩, trivial⟩ ?_
  change List.Pairwise (fun e e' : BitVec 64 × Nat => Apart e.1 e.2 e'.1 e'.2) r.encRegs
  simp only [Run.encRegs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  change Apart r.seedPtr 20 r.keyPtr 24 at ask
  change Apart r.seedPtr 20 r.msgPtr 20 at asg
  change Apart r.keyPtr 24 r.msgPtr 20 at akg
  change Apart (gotAddr "memcpy") 8 r.seedPtr 20 at c1
  change Apart (gotAddr "memcpy") 8 r.keyPtr 24 at c2
  change Apart (gotAddr "memcpy") 8 r.msgPtr 20 at c3
  change Apart (gotAddr "memset") 8 r.seedPtr 20 at s1
  change Apart (gotAddr "memset") 8 r.keyPtr 24 at s2
  change Apart (gotAddr "memset") 8 r.msgPtr 20 at s3
  exact ⟨⟨hfs, F hsc, F hss, F as, F ak, F ag⟩, ⟨G hsc, G hss, G as, G ak, G ag⟩,
    ⟨hgp', c1, c2, c3⟩, ⟨s1, s2, s3⟩, ⟨ask, asg⟩, akg, fun _ h ↦ h.elim⟩

end Run

end

end NativeRustcX64.WotsLeafProof
