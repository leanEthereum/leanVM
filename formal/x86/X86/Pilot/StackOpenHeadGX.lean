module

public import X86.Pilot.StackOpenHead118p
public import X86.Pilot.GFrGrind
public import X86.Pilot.ImageFacts2

/-!
# `stack_open::open`'s head: `GrindX` from the precondition

`GrindN.Pre'` at `grind(13)`'s call: `dispatch`'s `D` bytes within the grind's `KG`, the passing nonce (`Pre.exG`, the
transcript at the call the entry's), the round constants and `first_nonce`'s mask tables (`Pre.ro .rc`, `Pre.m0`,
`Pre.m1`, their bytes from the image kept by every write before the call, `tab_at`), their alignments
(`ImageFacts2.Aligned`), the registry's `Reg0` (`r0At`: `RegInv` carried by the cuts from `Pre.reg0`, through
`derive_config` by `WdcRg.PostRg`). The single-thread ambient state at the call (`Amb`, for `grind`'s `dispatch`) is
`GrindX`'s premise: `stack_open::open`'s cuts do not carry it yet.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`Reg0` at `grind(13)`'s call**: what `GrindX` still assumes. -/
def R0At (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ st, At118 C K k m (clN m + 1) st → ∀ d, C118 K m st d →
    ∀ q, d.dmem.get? q = none → live d.dmem q = none

/-- **`R0At`**: `RegInv` at cut 118 (`Body.ri`), the walk to the call keeping the registry and data memory. -/
theorem r0At {C : Callees} {K k : Nat} : R0At C K k := fun _ _ _ a _ c =>
  (Reg0Alloc.regInv_same a.fx.bd.ri c.lv c.kp).r0

/-- **An image table at a cut**: read-only and in no freed or reallocated block, its bytes the entry's. -/
theorem tab_at {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {st : MachineState} (bd : Body K m st)
    {a : BitVec 64} {n : Nat} {bs : List UInt8} (hl : bs.length = n) (hro : RO K m a n)
    (hB : ∀ q, InRange a n q → ¬PsBlocks m q ∧ ¬Freed m q) (hb : BytesAt m.dmem a bs) :
    BytesAt st.data.dmem a bs := by
  obtain ⟨rM, rN, rS, rG, rP⟩ := hro
  have hSn := stack_nw' hpre
  intro i hi
  rw [← hb i hi]
  have hi' : i < n := hl ▸ hi
  refine bd.fr _ fun hw => ?_
  rcases hw with h1 | h1 | h1 | h1 | h1 | h1
  · exact not_inRange_of_apart rP rN hpre.psN hi' h1
  · exact not_inRange_of_apart rS rN hSn hi' h1
  · exact not_inRange_of_apart rG rN base_nw hi' h1
  · have := rM i hi'; rw [h1] at this; exact absurd this (by decide)
  · exact (hB _ (inRange_add rN hi')).2 h1
  · exact (hB _ (inRange_add rN hi')).1 h1

/-- **`GrindX`** from the precondition. -/
theorem grindX {C : Callees} {K k KG D : Nat} (hD : D + 3696 ≤ KG) (hK : KG ≤ K + 8) (hal : ImageFacts2.Aligned) :
    GrindX C K k KG D := by
  intro m hpre st a d c hg hamb
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hSn := stack_nw' hpre
  have hd : (rspOf d).toNat = (rspOf m).toNat - 5424 := by
    rw [c.rsp, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 5424 - (stack + (KG + 32)) := by
    unfold W; rw [toNat_below (by omega), hd]
  have nS : ∀ {a : BitVec 64} {n : Nat}, RO K m a n → ∀ i < n, ¬InStk K m (a + BitVec.ofNat 64 i) :=
    fun hro i hi hs => not_inRange_of_apart hro.2.2.1 hro.2.1 hSn hi (inStk_stack hpre hs)
  have mv : ∀ {a : BitVec 64} {bs : List UInt8}, RO K m a bs.length →
      (∀ q, InRange a bs.length q → ¬PsBlocks m q ∧ ¬Freed m q) → BytesAt m.dmem a bs →
      BytesAt d.dmem a bs :=
    fun hro hB hb => (tab_at hpre a.fx.bd rfl hro hB hb).of_sameOutside c.fr fun i hi => nS hro i hi
  have wA : ∀ {a : BitVec 64}, RO K m a 32 → Apart a 32 (W (KG + 32) d) (stack + KG + 40) := fun hro => by
    have h := hro.2.2.1
    unfold Apart at h ⊢
    rw [hS1, hS2] at h
    rw [hW]
    omega
  have htIn : GrindN.tIn d = (psOf m.dmem (psP m)).t := by
    unfold GrindN.tIn
    rw [show AddScalar.selfOf d = psP m from c.rdi, ← psOf_t]
    exact congrArg (·.t) (psOf_congr fun q hq =>
      (c.fr q fun h => (hpre.psR q hq).2.1 (inStk_stack hpre h)).trans (a.fx.psb q hq))
  have hbits : GrindN.bitsOf d = 13 := by unfold GrindN.bitsOf; rw [c.rsi]; decide
  obtain ⟨hm0, hm1⟩ := ImageFacts.permute_masks hpre.img
  obtain ⟨n, hn, hpn⟩ := hpre.exG
  refine ⟨hg, hD, ⟨n, hn, by rw [htIn, hbits]; exact hpn⟩, r0At m hpre st a d c, (hpre.ro .rc trivial).2.2.2.1,
    mv hpre.m0 (fun q h => hpre.mB q (.inl h)) hm0, hpre.m0.2.1, hal.m0,
    mv hpre.m1 (fun q h => hpre.mB q (.inr h)) hm1, hpre.m1.2.1, hal.m1, wA hpre.m0, wA hpre.m1,
    hpre.m0.2.2.2.1, hpre.m1.2.2.2.1, hpre.rcM0, hpre.rcM1, hpre.m0M1, hamb⟩

end

end

end X86.Pilot.StackOpenHead
