module

public import X86.Pilot.LeafBalanceRoundKit

/-!
# `prove_balance`: `Body` through a callee that allocates

`Body.fresh`: writes to the stack, the registry and bytes not data memory before, the registry's entries at data
memory kept: `Body` kept, the transcript's state and bytes, the prover state's vectors' blocks too.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`Body` through writes to the stack, the registry and fresh bytes** that avoid the saves and the fixed words,
data memory and the registry's entries at data memory kept: `Body`, the transcript, its bytes and the prover state's
vectors' blocks kept. -/
theorem Body.fresh {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {st st' : MachineState} (h : Body K m st) {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ st.data.dmem.get? q = none)
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hk : Kept st.data.dmem st'.data.dmem)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = reg st.data .rbp) (hdf : st'.data.df = st.data.df) :
    Body K m st' ∧ psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m) ∧
      (∀ q, PsBytes st'.data.dmem (psR m) q → PsBytes st.data.dmem (psR m) q) ∧
      (∀ q, PsCap st'.data.dmem (psR m) q → PsCap st.data.dmem (psR m) q) := by
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => by
      obtain ⟨h1, h2, h3⟩ := h.psS q hq
      rcases hX q hx with hx | hx | hx
      · exact h2 hx
      · exact h3 hx
      · rw [hx] at h1; exact absurd h1 (by decide)
  have hpsI := ConstraintsProvePs.psBytes_congr hpsA
  have hmk := LeafBalancePsKit.mk_congr (d := st.data.dmem) (d' := st'.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst := LeafBalancePsKit.st_congr (d := st.data.dmem) (d' := st'.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inl (.inl hq))))
  have h280 : ∀ q, InRange (psR m) 280 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl hq))
  have hpcE := LeafBalanceStepKit.psCap_congr (LeafBalanceStepKit.hdr_of_280 h280)
  have hWr : ∀ q, X q → Wr K m q := fun q hq => by
    rcases hX q hq with hx | hx | hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · by_cases hb : PsBlk m q
      · exact .inr (.inr (.inr (.inr (.inr hb))))
      · refine .inr (.inr (.inr (.inl ?_)))
        cases hm0 : m.dmem.get? q with
        | none => rfl
        | some v =>
          have := h.ko q hb (by rw [hm0]; rfl)
          rw [hx] at this
          exact absurd this (by decide)
  refine ⟨?_, StackOpenPs.psOf_congr hpsA, fun q hq => (hpsI q).mp hq, fun q hq => (hpcE q).mp hq⟩
  refine LeafBalanceStepKit.Body.keep h (X := X) hWr hf (fun q _ _ hs => hk q hs) hsv hws
    (StackOpenHead.psOk_keep2 h.psOk (fun q hq => hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inl (StackOpenPs.inR_shift hq (by decide))))) hk hl) ?_ hrsp (hrbp.trans h.rbp) (hdf.trans h.df)
    (fun q hq => ?_) (fun q hq => ?_) (LeafBalanceStepKit.Body.pc_n4 h h280).1
    (LeafBalanceStepKit.Body.pc_n4 h h280).2
    (LeafBalanceStepKit.Body.soMks h (LeafBalanceStepKit.hdr_of_280 h280) hmk).1
    (LeafBalanceStepKit.Body.soMks h (LeafBalanceStepKit.hdr_of_280 h280) hmk).2
  · rw [← h.ground]
    exact word_congr fun i hi => hpsA _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inl (inRange_add hpre.psN (by omega))))
  · obtain ⟨h1, h2, h3⟩ := h.psS q ((hpsI q).mp hq)
    exact ⟨hk q h1, h2, h3⟩
  · exact h.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h))

end

end

end X86.Pilot.LeafBalanceRound
