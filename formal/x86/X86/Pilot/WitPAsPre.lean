module

public import X86.Pilot.WitPAsKit
public import X86.Pilot.WitPGrNPre

/-!
# `Witness::prove`'s `add_scalar` calls: the precondition at a call site

`asPre`: `AddScalar.Pre` at a call site reached from a cut by a walk on the frame (`CS`), `ps` in RDI, given the
transcript's tag word zero at the cut (`tg`). The rest comes from the cut: the stream's block (`SFr`) apart from
the stack and the state, at most four scalars pending (`FsZ`), the stream shorter than `2 ^ 56` (`tr_len`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)
open X86.Pilot.StackOpenModel (PS Runs Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps aG stkR nb2 ap_stk rc_at mapped_get)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`add_scalar`'s precondition at a call site.** -/
theorem asPre {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {rest : Mv Openings} (tr : TrW C R m rest st)
    (fz : FsZ m st.data.dmem) (tg : word st.data.dmem (psP m) = 0) {L : Nat} (cs : CS m L st st1)
    (hdi : reg st1.data .rdi = psP m) : AddScalar.Pre st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hga := gm.ga
  have hL := cs.L2
  have hsel : AddScalar.selfOf st1.data = psP m := hdi
  have hv : AddScalar.vOf st1.data = at' (psP m) 232 := by unfold AddScalar.vOf; rw [hsel]
  have h280 := cs_ps hK hpre cs
  have k32 : 32 ≤ K := by omega_only [hK]
  have g1 : stack + 384 ≤ (G m).toNat + 24 := by omega_only [hg, a1, a2, h0, hK]
  have g2 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - (stack + 384) := by
    omega_only [hg, a1, a2, h0, hK]
  have g3 : (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2]
  have g4 : (G m).toNat + 24 < 2 ^ 64 := by omega_only [g3, h8]
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [cs.sp, toNat_add_ofNat _ _ g4]
  have hW : (W 384 st1.data).toNat = (G m).toNat + 24 - (stack + 384) := by
    unfold W; rw [toNat_below (by rw [hr1]; exact g1), hr1]
  have w1 : (rspOf m).toNat - (stack + 87976 + K) ≤ (W 384 st1.data).toNat := by rw [hW]; exact g2
  have w2 : (W 384 st1.data).toNat + (stack + 392) ≤ (rspOf m).toNat + 8 := by rw [hW]; omega_only [g1, g3]
  obtain ⟨wM, wN, wG⟩ := bd_stk hpre k32 bd (b := W 384 st1.data) (n := stack + 384 + 8) w1 w2
  have wS : ∀ q, InRange (W 384 st1.data) (stack + 392) q → InRange (Stack K m).1 (Stack K m).2 q := fun q h =>
    stack_in hpre k32 w1 w2 h
  have wE : ∀ q, InRange (W 384 st1.data) (stack + 392) q → (m.dmem.get? q).isSome ∧ ¬PsBlocks m q := fun q h =>
    ⟨mapped_get (stkR hpre k32).1 (wS q h), hpre.stkB q (wS q h)⟩
  have pE : ∀ q, InRange (psP m) 232 q → (m.dmem.get? q).isSome ∧ ¬PsBlocks m q := fun q h =>
    ⟨mapped_get hpre.psM (Nat.lt_of_lt_of_le h (by decide)), hpre.psB q (Nat.lt_of_lt_of_le h (by decide))⟩
  have hvS := tr.2.stream
  obtain ⟨hpt, hln⟩ := StackOpenPs.hdr_in (a := psP m) (o := 232) (by decide) h280
  have hcw := StackOpenPs.word_in (a := psP m) (o := 232) (by decide) h280
  have hcap : capAt st1.data.dmem (at' (psP m) 232) = capAt st.data.dmem (at' (psP m) 232) := by
    unfold capAt; rw [hcw]
  have hvS1 : VecAt st1.data.dmem (at' (psP m) 232) 16 :=
    hvS.keep hcw hpt hln (hcWalkLive hK hpre cs) cs.k1
  have hsS : ∀ q, InRange (G m + BitVec.ofNat 64 24) L q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre k32 (by rw [toNat_add_ofNat _ _ g4]; omega_only [hg, a1, a2, h0, hK])
      (by rw [toNat_add_ofNat _ _ g4]; omega_only [hg, a1, a2, hL, h0]) hq
  have rc := hpre.rc
  refine ⟨⟨by rw [hr1]; exact g1, wM.of_kept cs.k1, wN, wG, cs.df.trans (bd.cf.df.trans hpre.stk.df)⟩,
    by rw [hr1]; omega_only [hga], ?_, ?_, ?_, by rw [hsel]; exact hpre.psN.mono (by decide),
    by rw [hsel]; exact hpre.psG.mono (by decide) (Nat.le_refl _), ?_, by rw [hv]; exact hvS1, ?_, ?_,
    ?_, rc.2.1, ?_, ?_, ?_⟩
  · rw [hsel]
    have := StackOpenPs.word_in (a := psP m) (o := 0) (by decide) h280
    simp only [at', BitVec.add_zero] at this
    rw [this, tg]
  · unfold FsAbsorb.nOf FsAbsorb.selfOf
    rw [show st1.data.regs.get64 .rdi = psP m from hdi,
      show psP m + BitVec.ofNat 64 224 = at' (psP m) 224 from rfl,
      StackOpenPs.word_in (a := psP m) (o := 224) (by decide) h280]
    exact Nat.le_succ_of_le fz.1
  · rw [hsel]; exact fun i hi => cs.k1 _ (bd_ps hpre bd i (by omega_only [hi]))
  · rw [hsel]
    exact ap_stk hpre k32 (hpre.psS.mono (by decide) (Nat.le_refl _)) w1 w2
  · intro hc
    unfold AddScalar.capM at hc
    unfold AddScalar.capM AddScalar.ptrM
    rw [hv, hcap] at hc ⊢
    rw [hpt]
    exact sfr_apart fz.2.2 hvS hc (by omega_only []) wE
  · intro hc
    unfold AddScalar.capM at hc
    unfold AddScalar.capM AddScalar.ptrM
    rw [hv, hcap] at hc ⊢
    rw [hpt, hsel]
    exact sfr_apart fz.2.2 hvS hc (by decide) pE
  · intro i hi
    refine (cs.f1 _ fun hx => nb2 rc.2.2.1 rc.2.1 (stkR hpre k32).2.1 (inRange_add rc.2.1 ?_)
      (hsS _ hx)).trans (rc_at hpre k32 bd i hi)
    rwa [KeccakF.rcBytes_length] at hi
  · rw [hsel]; exact rc.2.2.2.2.2.mono (Nat.le_refl _) (by decide)
  · exact ap_stk hpre k32 rc.2.2.1 w1 w2
  · intro he
    have hlt := tr_len hpre tr
    unfold AddScalar.lenM AddScalar.capM at he
    rw [hv, hln, hcap] at he
    unfold AddScalar.capM ncap GrowAmortized.minNZ
    rw [hv, hcap, ← he]
    simp only [show ¬(16 = 1) by decide, show 16 < 1025 by decide, ite_true, ite_false]
    omega_only [hlt]

end

end

end X86.Pilot.WitPHead
