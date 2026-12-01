module

public import X86.Pilot.WitPChalCuts
public import X86.Pilot.ImageFacts

/-!
# `Witness::prove`'s challenges: more of the kit

`seg_log` is at most 5 (`segLog_le`); a fresh range is apart from a mapped one (`apart_fresh`); the round constants
at every cut (`rc_at`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

theorem segLog_le {s : Shape} (h : s.Ok) : s.segLog ≤ 5 := by
  have hm := seg_mem h
  unfold Shape.segLog
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

/-- A range that was not data memory is apart from one that was. -/
theorem apart_fresh {d : DataMem} {p a : BitVec 64} {n k : Nat} (hp : NoWrap p n)
    (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (ha : Mapped d a k) (hn : 0 < n)
    (hk : 0 < k) : Apart p n a k := by
  unfold Apart
  unfold NoWrap at hp
  refine Classical.byContradiction fun hc => ?_
  have h1 : ¬(p.toNat + n ≤ a.toNat) := fun h => hc (.inl h)
  have h2 : ¬(a.toNat + k ≤ p.toNat) := fun h => hc (.inr h)
  rcases Nat.lt_or_ge p.toNat a.toNat with hl | hl
  · have e : p + BitVec.ofNat 64 (a.toNat - p.toNat) = a + BitVec.ofNat 64 0 := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h3 := hf (a.toNat - p.toNat) (by omega)
    rw [e] at h3
    have h4 := ha 0 hk
    rw [h3] at h4
    exact absurd h4 (by decide)
  · have e : p + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (p.toNat - a.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    have h3 := hf 0 hn
    rw [e] at h3
    have h4 := ha (p.toNat - a.toNat) (by omega)
    rw [h3] at h4
    exact absurd h4 (by decide)

section
variable [XHostV] [AllocModel]

/-- **The round constants at a cut**: read-only, outside everything `Wr` names. -/
theorem rc_at {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (bd : Body K m st) :
    BytesAt st.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
  have h := (ImageFacts.keccakF_tables hpre.img).1
  obtain ⟨rM, rN, rS, rG, rO, rP⟩ := hpre.rc
  have gm := geo hpre hK
  have hSn : NoWrap (Stack K m).1 (Stack K m).2 := by
    unfold NoWrap; rw [gm.s1, gm.s2]; have := gm.h0; have := gm.h8; omega
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  intro i hi
  rw [← h i hi]
  have hi' : i < 192 := hl ▸ hi
  refine bd.fr _ fun hw => ?_
  rcases hw with h1 | h1 | h1 | h1 | h1 | h1
  · exact not_inRange_of_apart rO rN hpre.oN hi' h1
  · exact not_inRange_of_apart rP rN hpre.psN hi' h1
  · exact not_inRange_of_apart rS rN hSn hi' h1
  · exact not_inRange_of_apart rG rN base_nw hi' h1
  · have := rM i hi'; rw [h1] at this; exact absurd this (by decide)
  · exact hpre.rcB _ (inRange_add rN hi') h1

end

end

end X86.Pilot.WitPChal
