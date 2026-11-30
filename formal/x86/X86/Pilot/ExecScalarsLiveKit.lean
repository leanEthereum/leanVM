module

public import X86.Pilot.ExecScalarsKeep

/-!
# `cpu::execute::execute_scalars`: structures through a callee that changes the registry

`VecAt`, `PagesAt` and `MapOk` kept by a change that keeps the structure's header and blocks byte for byte and each
block's registry entry, the rest of the registry free to change (a callee that allocates or frees other blocks).
-/

namespace X86.Pilot.ExecScalarsLiveKit

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem Agree.mapped {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) (hm : Mapped d a n) :
    Mapped d' a n := fun i hi => by rw [h i hi]; exact hm i hi

/-- **A vector** through a change keeping its header, its block and the block's registry entry. -/
theorem vecAt_keepL {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hA : Agree d d' v 24)
    (hb : capAt d v ≠ 0 → Agree d d' (ptrAt d v) (capAt d v * e))
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) : VecAt d' v e := by
  have ⟨a, b, c⟩ := vec_hdr hA
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [a]
  refine ⟨by rw [c, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [b]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hl h0]; exact o2, Agree.mapped (hb h0) o3, o4, o5, o6⟩

/-- **The pages** through a change outside them (`Outside`) keeping each block's registry entry. -/
theorem pagesAt_keepL {d d' : DataMem} {M : BitVec 64} {X : BitVec 64 → Prop} (h : PagesAt d M)
    (hs : SameOutside d d' X) (hX : Outside d M X) (hla : capAt d M ≠ 0 → live d' (ptrAt d M) = live d (ptrAt d M))
    (hlp : ∀ j < lenAt d M, live d' (pptr d M j) = live d (pptr d M j)) :
    PagesAt d' M ∧ ptrAt d' M = ptrAt d M ∧ lenAt d' M = lenAt d M ∧
      ∀ j < lenAt d M, pptr d' M j = pptr d M j := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (M + BitVec.ofNat 64 o) = word d (M + BitVec.ofNat 64 o) := fun o ho =>
    hs.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hX.m _ (by omega)
  have h0 : word d' M = word d M := by
    have := hw 0 (by decide)
    simpa only [BitVec.add_zero] using this
  have hp : ptrAt d' M = ptrAt d M := hw 8 (by decide)
  have hlen : lenAt d' M = lenAt d M := by unfold lenAt; rw [hw 16 (by decide)]
  have hcap : capAt d' M = capAt d M := by unfold capAt; rw [h0]
  have harr : ∀ o, o + 8 ≤ 24 * lenAt d M → word d' (ptrAt d M + BitVec.ofNat 64 o) =
      word d (ptrAt d M + BitVec.ofNat 64 o) := fun o ho => hs.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hle := h.vec.le
    have hc : capAt d M ≠ 0 := by intro hc; rw [hc] at hle; omega
    exact hX.a _ (by rw [blk_eq hc]; omega)
  have hpp : ∀ j < lenAt d M, pptr d' M j = pptr d M j := fun j hj => by
    unfold pptr; rw [hp]; exact harr _ (by omega)
  have hA : Agree d d' M 24 := fun i hi => hs _ (hX.m i hi)
  have hvec : VecAt d' M 24 := vecAt_keepL h.vec hA (fun hc i hi => hs _ (hX.a i (by rw [blk_eq hc]; exact hi))) hla
  refine ⟨⟨hvec, by rw [hcap]; exact h.cap, by rw [hlen]; exact h.len, fun j hj => ?_,
    fun j hj => ?_, fun i j hi hj hne => ?_, fun hc => ?_⟩, hp, hlen, hpp⟩
  · rw [hlen] at hj
    rw [hp, harr _ (by omega), harr _ (by omega)]
    exact h.desc j hj
  · rw [hlen] at hj
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.own j hj
    rw [hpp j hj, hlp j hj, hp, hcap]
    exact ⟨o1, o2, fun i hi => by rw [hs _ (hX.p j hj i hi)]; exact o3 i hi, o4, o5, o6, o7⟩
  · rw [hlen] at hi hj
    rw [hpp i hi, hpp j hj]
    exact h.pp i j hi hj hne
  · rw [hcap] at hc ⊢
    rw [hp]
    exact h.am hc

end

end X86.Pilot.ExecScalarsLiveKit
