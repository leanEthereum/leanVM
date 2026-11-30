module

public import X86.Pilot.SOCS52c

/-!
# `stack_open::commit`: `grind`'s writes as a transcript step's, `A55`, the step `S52`
-/

namespace X86.Pilot.SOCS52

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.StackOpenModel X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `grind`'s frame without its new block, whose bytes outside the old one were not data memory. -/
def X52 (KG : Nat) (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (AddScalar.selfOf d) 256 q ∨ InRange (AddScalar.ptrM d) (AddScalar.blkM d) q ∨ InRange base size q ∨
    InRange (W (KG + 32) d) (stack + KG + 32) q ∨ d.dmem.get? q = none

omit [XHost] in
theorem fr52 {KG : Nat} {d d' : MachineData} (hq : GrindN.Post KG d d') : SameOutside d.dmem d'.dmem (X52 KG d) := by
  obtain ⟨n, -, -, -, -, hre, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
    · exact .inr (.inl ho)
    · refine .inr (.inr (.inr (.inr ?_)))
      have e := add_sub_q (ptrAt d'.dmem (AddScalar.vOf d)) q
      have := hre.1 _ h (by rw [e]; exact ho)
      rwa [e] at this
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- **`grind`'s writes**, with the walk's, as a transcript step's; none at the frame from 24 on. -/
theorem tx52 {K KG : Nat} {m : MachineData} (hpre : Pre K m) (hK : KG + 16 ≤ K) {st : MachineState}
    (bd : Body K m st) {d : MachineData} (c : C52 m st d) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X52 KG d q) :
    TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 200 ≤ q.toNat → False) := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hsel : AddScalar.selfOf d = psA m := c.rdi
  have hW : (W (KG + 32) d).toNat = (rspOf m).toNat - 224 + 16 - (stack + (KG + 32)) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega_only [h0, hK]), eB 16 (by decide)]
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat - 224 + 24 → InRange b n q →
      TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 200 ≤ q.toNat → False) :=
    fun {b} {n} h1 h2 hq => by
      obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
      have := stack_wr hpre (b := b) (n := n) h1 (by omega) hq
      rw [inRange_iff hn] at hq
      refine ⟨.inr (.inr (.inl ⟨this, fun h' => ?_, fun h' => ?_⟩)), fun _ _ => by omega⟩
      · rw [inRange_iff (by rw [eB 32 (by decide)]; omega), eB 32 (by decide)] at h'; omega
      · rw [inRange_iff (by rw [eB 96 (by decide)]; omega), eB 96 (by decide)] at h'; omega
  rcases h with h | h | h | h | h | h
  · exact low (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega) h
  · rw [hsel] at h
    refine ⟨.inl h, fun hs _ => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 (h.mono (by decide)) hs⟩
  · rw [blk52 hpre c] at h
    refine ⟨.inr (.inl h), fun hs _ => (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 h⟩
  · exact ⟨.inr (.inr (.inr (.inl h))), fun hs _ => stk_notG hpre hs h⟩
  · exact low (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h
  · have hn : st.data.dmem.get? q = none := by
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := c.cf.kept q (by rw [e]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    refine ⟨.inr (.inr (.inr (.inr hn))), fun hs _ => ?_⟩
    have := stk_data hpre bd.cf hs
    rw [hn] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.SOCS52
