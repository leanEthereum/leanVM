module

public import X86.Pilot.WitPGrNPost2
public import X86.Pilot.WitPGr0

/-!
# `Witness::prove`'s grind (73 to 74)

At nonzero bits (`g73n`): `grind` by `CallFrame.free` (its old stream block freed), cut 74 from `bodyN`, `sepN`,
`runN`, `pokN`, `hwN`. The bits are 0 for segment counts up to 8 and 1 for 12 and 24 (`gb01`): `G73Ok` from both
cases (`g73`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The grind's bits: 0 or 1. -/
theorem gb01 {s : Shape} (h : s.Ok) :
    Prove2Model.grindBits (s.segLog + laneBits) = 0 ∨ Prove2Model.grindBits (s.segLog + laneBits) = 1 := by
  unfold Shape.segLog
  rcases seg8 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

section
variable [XHostV] [AllocModel]

/-- **The stream's block after the grind**: the entry's or a new one. -/
theorem sfN {C : Callees} {R : Rep C} {K k KG : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (a : At73 k m st) {d' : MachineData} (hq : GrindN.Post KG st.data d') : SFr m d'.dmem := by
  intro _ i hi
  have hv : AddScalar.vOf st.data = at' (psP m) 232 := v73 a
  rcases newB hpre hK a hq (q := ptrAt d'.dmem (at' (psP m) 232) + BitVec.ofNat 64 i)
    (by rw [hv]; exact StackOpenPs.inR hi) with h | h
  · exact .inr (by unfold PsBlocks; rw [Nat.mul_comm]; exact .inl h)
  · exact .inl (none_of_kept a.cf.kept h)

/-- **The grind at nonzero bits** (73 to 74). -/
theorem g73n {C : Callees} {R : Rep C} {K k KG D : Nat} (hKG : KG + 64 ≤ K) (hD : D + 3696 ≤ KG)
    (hgr : Spec (Labels.label grL) (GrindN.Pre' KG D) (GrindN.Post KG)) {m : MachineData} (hpre : Pre C R K m)
    {st : MachineState} (a : At73 k m st) (hfs : st.data.regs.fsBase = m.regs.fsBase)
    (hb : Prove2Model.grindBits ((shapeOf m).segLog + laneBits) = 1) :
    Eventually stepX (At74 C R K k m) st := by
  have hK : 32 ≤ K := by omega
  have gm := geo hpre hK
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  obtain ⟨-, hW, w1, w2, w3⟩ := stk73 hpre hKG a
  refine CallFrame.free (env := Env.ofMachine st.data [] (fun _ => 0) 0) a.cf ⟨a.pc, a.ret⟩ hgr
    (preN hpre hKG hD a hfs hb) (X := XN KG st.data)
    (Rf := InRange (AddScalar.ptrM st.data) (AddScalar.blkM st.data))
    (fun _ hq => ⟨grFr hq, by obtain ⟨_, -, -, -, -, -, -, hsv⟩ := hq; exact hsv⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro p hp j hj hx
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e : (PB m + BitVec.ofNat 64 (p.1 + j)).toNat = (PB m).toNat + (p.1 + j) :=
      toNat_add_ofNat _ _ (by omega)
    have hs : InRange (Stack K m).1 (Stack K m).2 (PB m + BitVec.ofNat 64 (p.1 + j)) :=
      stack_in hpre hK (b := PB m + BitVec.ofNat 64 (p.1 + j)) (n := 1) (by rw [e]; omega) (by rw [e]; omega)
        (by have := StackOpenPs.inR (a := PB m + BitVec.ofNat 64 (p.1 + j)) (o := 0) (n := 1) (by decide)
            rwa [BitVec.add_zero] at this)
    have hw := xn_stk hpre hKG a hs hx
    rw [inRange_iff (by rw [hW]; omega), hW, e] at hw
    omega
  have bd2 := bodyN hKG hpre a hsp2 hq hcf2
  exact .done _ (toA74 hpre a hpc2 bd2 (sepN hKG hpre a hq bd2) (runN hKG hpre a hb hq bd2) (pokN hKG hpre a hq hcf2)
    (hwN hKG hpre a hq) hcs2 (sfN hpre (by omega) a hq) (mksN hKG hpre a hq))

/-- **The grind** (73 to 74), both cases. -/
theorem g73 {C : Callees} {R : Rep C} {K k KG D : Nat} (hKG : KG + 64 ≤ K) (hD : D + 3696 ≤ KG)
    (h0s : Spec (Labels.label grL) GrindZero.Pre GrindZero.Post)
    (hgr : Spec (Labels.label grL) (GrindN.Pre' KG D) (GrindN.Post KG)) : G73Ok C R K k := by
  intro m hpre st a hfs
  rcases gb01 hpre.sh with hb | hb
  · exact g73z (by omega) h0s hpre a hb
  · exact g73n hKG hD hgr hpre a hfs hb

end

end

end X86.Pilot.WitPChal
