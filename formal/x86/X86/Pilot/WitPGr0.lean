module

public import X86.Pilot.WitPGrK
public import X86.Pilot.GrindZero

/-!
# `Witness::prove`'s grind at zero bits (segments up to 8)

`grind(0)` writes only its stack below the call (`GrindZero.Post`): the state, the stream and the hints are the
entry's, the run is `Runs.grind0`.
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' PsBytes psOf PSOk)
open X86.Pilot.StackOpenModel (Runs Mv)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The grind at zero bits** (73 to 74). -/
theorem g73z {C : Callees} {R : Rep C} {K k : Nat} (hK : 656 ≤ K)
    (h0s : Spec (Labels.label grL) GrindZero.Pre GrindZero.Post) {m : MachineData} (hpre : Pre C R K m)
    {st : MachineState} (a : At73 k m st) (hb : Prove2Model.grindBits ((shapeOf m).segLog + laneBits) = 0) :
    Eventually stepX (At74 C R K k m) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have pb := gm.pb
  have hr : (rspOf st.data).toNat = (G m).toNat + 24 := by rw [a.rsp, toNat_add_ofNat _ _ (by omega)]
  have hS : (GrindZero.St st.data).toNat = (G m).toNat + 24 - 648 := by
    unfold GrindZero.St; rw [toNat_below (by omega), hr]
  obtain ⟨sM, sN, -⟩ := stackPart hpre (b := GrindZero.St st.data) (n := 656) (by rw [hS]; omega)
    (by rw [hS]; omega)
  have hsS : ∀ q, InRange (GrindZero.St st.data) 648 q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre (by omega) (b := GrindZero.St st.data) (n := 648) (by rw [hS]; omega) (by rw [hS]; omega) h
  refine CallFrame.step (env := Env.ofMachine st.data [] (fun _ => 0) 0) a.cf ⟨a.pc, a.ret⟩ h0s
    ⟨by rw [a.bits, hb], sM.of_kept a.cf.kept, sN⟩ (X := InRange (GrindZero.St st.data) 648) (fun _ hq => hq) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · intro p hp j hj hx
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hp48 : p.1 ≤ 48 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [hS]; omega), hS,
      toNat_add_ofNat _ _ (by omega), pb] at hx
    omega
  have hS2 : SameOutside m.dmem st2.data.dmem (InRange (Stack K m).1 (Stack K m).2) :=
    ((a73_same hpre (by omega) a).trans hq.1).mono fun q h => h.elim id (hsS q)
  have hk2 : Kept m.dmem st2.data.dmem := hcf2.kept
  have hlv := live_stk hpre (by omega) hS2
  have hps : ∀ q, PsBytes m.dmem (psP m) q → st2.data.dmem.get? q = m.dmem.get? q := fun q h =>
    hS2 q (hpre.psR q h).2.1
  have bd2 : Body K m st2 := by
    refine ⟨?_, ⟨hcf2.words, hcf2.df, fun q _ hm => hcf2.kept q hm⟩, hS2.mono fun q h => .inr (.inr (.inl h)),
      fun q _ _ => hlv q⟩
    rw [hsp2, a.rsp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
    exact below_add (B m) 32
  have sep2 : ∃ dg, Sep K m dg st2.data.dmem := by
    refine ⟨m.dmem, fun q hq => ?_⟩
    obtain ⟨i1, i2, i3⟩ := hpre.psR q (hq.elim mk_ps st_ps)
    refine ⟨hS2 q i2, i1, i2, i3, ?_⟩
    rcases hq with hq | hq | hq
    · exact fun h => (hpre.mkA q hq).1 (Nat.lt_of_lt_of_le h (by decide))
    · exact hdr232 hpre.psN (by decide) (by decide) hq
    · exact fun h => hpre.psB q (Nat.lt_of_lt_of_le h (by decide))
        (.inl (Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left 16 hpre.psOk.stream.le)))
  have e : psOf st2.data.dmem (psP m) = psOf m.dmem (psP m) := StackOpenPs.psOf_congr hps
  have hrun : Runs (Mv.grindE (Prove2Model.grindBits ((shapeOf m).segLog + laneBits))) (psOf m.dmem (psP m)) ()
      (psOf st2.data.dmem (psP m)) := by
    rw [e, hb]
    exact .grind0 .ret
  have pok := StackOpenHead.psOk_keep2 hpre.psOk
    (fun q hq => hps q (.inl (StackOpenPs.inR_shift (o := 232) hq (by decide)))) hk2 fun q _ => hlv q
  refine .done _ (toA74 hpre a hpc2 bd2 sep2 hrun pok (fun o h1 h2 => hq.1.word fun j hj hx => ?_) hcs2
    (SFr.keep (fun i _ _ => hps _ (.inl (StackOpenPs.inR (by omega)))) (sfr_entry m))
    (MkS.keep (fun q hq => hps q (hq.elim WitPHead.st_ps SOCKit.mk_sub)) (mks_entry hpre)))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [hS]; omega), hS,
    toNat_add_ofNat _ _ (by omega)] at hx
  omega

end

end

end X86.Pilot.WitPChal
