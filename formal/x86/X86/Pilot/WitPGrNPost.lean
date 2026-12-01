module

public import X86.Pilot.WitPGrNKit

/-!
# `Witness::prove`'s grind at nonzero bits: back from the callee

From `GrindN.Post` and what the frame keeps outside the old block: what every cut keeps (`bodyN`), the stream and
hints apart again, over the memory after the push (`sepN`), the grind's run from the entry's state (`runN`), the
state's vectors (`pokN`), the frame words above the call (`hwN`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.StackOpenModel (Runs Mv)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- What the entry and the grind's return agree on. -/
theorem f2N {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) :
    SameOutside m.dmem st2.data.dmem (fun q => InRange (Stack K m).1 (Stack K m).2 q ∨ XN KG st.data q) :=
  (a73_same hpre hK a).trans (grFr hq)

/-- The stream's length after the push. -/
theorem lenN {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) :
    lenAt st2.data.dmem (at' (psP m) 232) = lenAt m.dmem (at' (psP m) 232) + 1 := by
  obtain ⟨n, -, -, -, hel, -, -, -⟩ := hq
  have := congrArg List.length hel
  simp only [elems, List.length_map, List.length_range, List.length_append, List.length_cons,
    List.length_nil] at this
  unfold AddScalar.xsOf AddScalar.lenM at this
  simp only [elems, List.length_map, List.length_range] at this
  rw [v73 a] at this
  have := (hdr73 hpre hK a).2.2
  omega

/-- The new block is nonempty. -/
theorem capN {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st st2 : MachineState} (a : At73 k m st) (hq : GrindN.Post KG st.data st2.data) :
    VecAt st2.data.dmem (at' (psP m) 232) 16 ∧ capAt st2.data.dmem (at' (psP m) 232) ≠ 0 := by
  have hl := lenN hpre hK a hq
  obtain ⟨n, -, -, hvec, -, -, -, -⟩ := hq
  rw [v73 a] at hvec
  refine ⟨hvec, fun h0 => ?_⟩
  have := hvec.le
  omega

/-- **What every cut keeps**, back from the grind. -/
theorem bodyN {C : Callees} {R : Rep C} {K k KG : Nat} (hKG : KG + 64 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st2 : MachineState} (a : At73 k m st) (hsp2 : rspOf st2.data = rspOf st.data + 8#64)
    (hq : GrindN.Post KG st.data st2.data)
    (hcf2 : CallFrameOut m (PB m) (svWs m) (InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data)) st2.data) :
    Body K m st2 := by
  have hK : 32 ≤ K := by omega
  have hF := f2N hpre hK a hq
  obtain ⟨hvec, hc0⟩ := capN hpre hK a hq
  have hq0 := hq
  obtain ⟨n, -, -, -, -, hre, -, -⟩ := hq0
  refine ⟨?_, ⟨hcf2.words, hcf2.df, fun q hq' hm => hcf2.kept q (fun h => hq' (blkPs hpre hK a h)) hm⟩,
    hF.mono fun q h => ?_, fun q hq1 hb' => ?_⟩
  · rw [hsp2, a.rsp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
    exact below_add (B m) 32
  · rcases h with h | h
    · exact .inr (.inr (.inl h))
    · rcases xcls hpre hKG a h with h | h | h | h | h
      · exact .inr (.inl (Nat.lt_of_lt_of_le h (by decide)))
      · exact .inr (.inr (.inr (.inr (.inr h))))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
  · rw [← live_stk hpre hK (a73_same hpre hK a) q]
    refine hre.2.2 q (fun hn0 he => hb' ?_) (fun he => ?_)
    · rw [he]
      refine blkPs hpre hK a ?_
      have := StackOpenPs.inR (a := AddScalar.ptrM st.data) (o := 0) (Nat.pos_of_ne_zero hn0)
      rwa [BitVec.add_zero] at this
    · rw [v73 a] at he
      have hin : InRange (ptrAt st2.data.dmem (AddScalar.vOf st.data))
          (capAt st2.data.dmem (AddScalar.vOf st.data) * 16) q := by
        rw [v73 a, he]
        have := StackOpenPs.inR (a := ptrAt st2.data.dmem (at' (psP m) 232)) (o := 0)
          (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide) : 0 < capAt st2.data.dmem (at' (psP m) 232) * 16)
        rwa [BitVec.add_zero] at this
      rcases newB hpre hK a hq hin with h | h
      · exact hb' (sbPs h)
      · have := a.cf.kept q hq1
        rw [h] at this
        exact absurd this (by decide)

end

end

end X86.Pilot.WitPChal
