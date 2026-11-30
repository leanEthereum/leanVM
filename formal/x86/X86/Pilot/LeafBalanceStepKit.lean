module

public import X86.Pilot.LeafBalanceCuts
public import X86.Pilot.StackOpenHeadKit3
public import X86.Pilot.LeafBalancePsKit

/-!
# `prove_balance`'s steps: what every cut keeps, through writes

`Body.keep`: `Body` through writes within `Wr` that avoid the caller's saves and the frame's fixed words.
`Body.stackOnly`: the same for writes within the stack alone, the prover state's vectors and the registry kept from the
precondition's apartness (`Pre.psS`, `Stk.wG`).
-/

namespace X86.Pilot.LeafBalanceStepKit

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (at' PSOk PsBytes)

@[expose] public section

/-- A byte of one range is outside a range apart from it. -/
theorem apart_notIn {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h : InRange a n q) : ¬InRange b n' q := by
  unfold NoWrap at ha hb
  rw [X86.Sym.inRange_iff ha] at h
  rw [X86.Sym.inRange_iff hb]
  unfold Apart at hA
  omega

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **`Body` through writes** within `Wr` that avoid the saves and the fixed words. -/
theorem Body.keep {K : Nat} {m : MachineData} {st st' : MachineState} (h : Body K m st) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → Wr K m q) (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hko : ∀ q, ¬PsBlk m q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hps : PSOk st'.data.dmem (psR m)) (hg : word st'.data.dmem (psR m) = 0) (hrsp : rspOf st'.data = B m)
    (hrbp : reg st'.data .rbp = rspOf m - 8#64) (hdf : st'.data.df = m.df)
    (hpsS : ∀ q, PsBytes st'.data.dmem (psR m) q → (st'.data.dmem.get? q).isSome ∧
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q)
    (hpsV : ∀ q, (StackOpenHead.MkBytes st'.data.dmem (psR m) q ∨ StackOpenHead.StBytes st'.data.dmem (psR m) q) →
      ¬InRange (psR m) 232 q) : Body K m st' :=
  ⟨hrsp, hrbp, h.saves.keep hf hsv, h.ws.keep hf hws, hdf, (h.fr.trans hf).mono fun q hq => hq.elim id (hX q),
    fun q hq hs => hko q hq (h.ko q hq hs), hps, hg, hpsS, hpsV⟩

/-- The stack does not wrap and is apart from the registry. -/
theorem stack_ok {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m) :
    NoWrap (Stack K m).1 (Stack K m).2 ∧ Apart (Stack K m).1 (Stack K m).2 base size := by
  have e : stack + (FR + K) + 8 = (Stack K m).2 := by simp only [Stack]; omega
  have h1 := hpre.stk.wNw
  have h2 := hpre.stk.wG
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- The registry is apart from the stack. -/
theorem stack_notBase {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {q : BitVec 64} (h : InRange (Stack K m).1 (Stack K m).2 q) : ¬InRange base size q :=
  apart_notIn (stack_ok hpre).2 (stack_ok hpre).1 base_nw h

/-- The prover state's 280 bytes are apart from the stack. -/
theorem stack_notPs {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {q : BitVec 64} (h : InRange (Stack K m).1 (Stack K m).2 q) : ¬InRange (psR m) 280 q :=
  apart_notIn hpre.psS.symm (stack_ok hpre).1 hpre.psN h

/-- **`Body` through writes within the stack** that keep data memory and avoid the saves and the fixed words. -/
theorem Body.stackOnly {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {st st' : MachineState} (h : Body K m st) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q) (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hk : Kept st.data.dmem st'.data.dmem)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = rspOf m - 8#64) (hdf : st'.data.df = m.df) :
    Body K m st' := by
  have hps : ∀ q, InRange (psR m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => stack_notPs hpre (hX q hx) hq
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hag : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (h.psS q hq).2.1 (hX q hx)
  have hpb : ∀ q, PsBytes st'.data.dmem (psR m) q ↔ PsBytes st.data.dmem (psR m) q :=
    ConstraintsProvePs.psBytes_congr hag
  have hmk : ∀ q, StackOpenHead.MkBytes st'.data.dmem (psR m) q ↔ StackOpenHead.MkBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.mk_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst : ∀ q, StackOpenHead.StBytes st'.data.dmem (psR m) q ↔ StackOpenHead.StBytes st.data.dmem (psR m) q :=
    LeafBalancePsKit.st_congr fun q hq => hag q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inr (.inl (.inl hq))))
  refine Body.keep h (fun q hq => .inr (.inl (hX q hq))) hf (fun q _ hs => hk q hs) hsv hws ?_ ?_ hrsp hrbp hdf
    (fun q hq => ?_) fun q hq => h.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h))
  · refine StackOpenHead.psOk_keep2 h.psOk (fun q hq => hps q ?_) hk fun q _ => hlv q
    exact StackOpenPs.inR_shift (o := 232) (m := 48) hq (by decide)
  · rw [← h.ground]
    exact word_congr fun i hi => hps _ (inRange_add hpre.psN (by omega))
  · have hq' := (hpb q).mp hq
    obtain ⟨h1, h2, h3⟩ := h.psS q hq'
    exact ⟨by rw [hf q fun hx => h2 (hX q hx)]; exact h1, h2, h3⟩

end

end

end X86.Pilot.LeafBalanceStepKit
