module

public import X86.Pilot.LeafBalanceL835

/-!
# `prove_balance`: steps that write the prover state's first 232 bytes

`ps_keep`: through writes to the stack and the state's first 232 bytes the stream's and the hints' bytes, the
transcript's bytes, the stream and the hints are kept (`Body.psS`, `Body.psV`). `rc_at`: Keccak's round constants at
every cut, read only (`Pre.rc`). `out_lc`: bytes outside the stack miss what `LC` reads.
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- A byte outside the stack. -/
theorem ps_notStack (hpre : Pre C I K m) {q : BitVec 64} (h : InRange (psR m) 280 q) :
    ¬InRange (Stack K m).1 (Stack K m).2 q :=
  LeafBalanceStepKit.apart_notIn hpre.psS hpre.psN (LeafBalanceStepKit.stack_ok hpre).1 h

omit [XHost] [AllocModel] in
theorem in232 {q : BitVec 64} (h : InRange (psR m) 232 q) : InRange (psR m) 280 q := by
  unfold InRange at *; omega

/-- **The prover state's parts through writes to the stack and its first 232 bytes.** -/
theorem ps_keep (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {d' : DataMem}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d' X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 232 q) :
    (∀ q, StBytes d' (psR m) q ↔ StBytes st.data.dmem (psR m) q) ∧
    (∀ q, MkBytes d' (psR m) q ↔ MkBytes st.data.dmem (psR m) q) ∧
    (∀ q, PsBytes d' (psR m) q ↔ PsBytes st.data.dmem (psR m) q) ∧
    (psOf d' (psR m)).stream = (psOf st.data.dmem (psR m)).stream ∧
    (psOf d' (psR m)).merkle = (psOf st.data.dmem (psR m)).merkle := by
  have hN := hpre.psN
  have hv : ∀ q, (MkBytes st.data.dmem (psR m) q ∨ StBytes st.data.dmem (psR m) q) →
      d'.get? q = st.data.dmem.get? q := fun q hq => hf q fun hx => by
    have hp : PsBytes st.data.dmem (psR m) q := (LeafBalancePsKit.psBytes_split _ _ _).mpr
      (hq.elim (fun h => .inr (.inr h)) fun h => .inr (.inl h))
    rcases hX q hx with h | h
    · exact (hbd.psS q hp).2.1 h
    · exact hbd.psV q hq h
  have hst := LeafBalancePsKit.st_congr (d := st.data.dmem) (d' := d') (p := psR m) fun q hq => hf q fun hx => by
    have h280 : InRange (psR m) 280 q := StackOpenPs.inR_shift hq (by decide)
    rcases hX q hx with h | h
    · exact ps_notStack hpre h280 h
    · unfold NoWrap at hN
      rw [X86.Sym.inRange_iff (by omega)] at h
      rw [inRange_add_iff (by omega)] at hq
      omega
  have hmk := LeafBalancePsKit.mk_congr (d := st.data.dmem) (d' := d') (p := psR m) fun q hq => hv q (.inl hq)
  refine ⟨hst, hmk, fun q => ?_, StackOpenHead.stream_congr fun q hq => hv q (.inr hq),
    StackOpenHead.merkle_congr fun q hq => hv q (.inl hq)⟩
  rw [LeafBalancePsKit.psBytes_split, LeafBalancePsKit.psBytes_split, hst, hmk]

/-- Keccak's round constants at a cut, as the image has them. -/
theorem rc_at (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) :
    BytesAt st.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
  have h := (ImageFacts.keccakF_tables hpre.img).1
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  intro i hi
  rw [← h i hi]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpre.rc.2 i (hl ▸ hi)
  refine hbd.fr _ fun hw => ?_
  rcases hw with hw | hw | hw | hw | hw | hw
  · exact h4 hw
  · exact h2 hw
  · exact h3 hw
  · rw [hw] at h1; exact absurd h1 (by decide)
  · exact h5 hw
  · exact h7 hw

/-- A byte outside the stack misses what `LC` reads. -/
theorem out_lc (hpre : Pre C I K m) (hK : 32 ≤ K) {q : BitVec 64} (h : ¬InRange (Stack K m).1 (Stack K m).2 q) :
    ¬InRange (fa m 80) 24 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 400) 144 q ∧ ¬InRange (fa m 1728) 72 q ∧
      ¬InRange (fa m 2080) 264 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  rw [inStack_iff hpre, g4, g5] at h
  rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
    inF_iff hpre (by decide)]
  omega

/-- A frame byte is in the stack. -/
theorem fa_stack (hpre : Pre C I K m) (hK : 32 ≤ K) {o : Nat} (ho : o < 2368) :
    InRange (Stack K m).1 (Stack K m).2 (fa m o) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  rw [inStack_iff hpre, g4, g5, fa_toNat hpre (by omega)]
  omega

/-- The saves are in the stack. -/
theorem sv_stack (hpre : Pre C I K m) :
    ∀ p ∈ svWs m, ∀ i < 8, InRange (Stack K m).1 (Stack K m).2 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have ho : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inStack_iff hpre, sa_toNat hpre (by omega), g4, g5]
  omega

/-- The fixed words are in the stack. -/
theorem fix_stack (hpre : Pre C I K m) (hK : 32 ≤ K) :
    ∀ p ∈ fixW m, ∀ i < 8, InRange (Stack K m).1 (Stack K m).2 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi
  have ho : p.1 ≤ 624 := by
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  rw [b_add]
  exact fa_stack hpre hK (by omega)

end

end

end X86.Pilot.LeafBalanceLayer
