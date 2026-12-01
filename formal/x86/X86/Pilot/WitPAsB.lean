module

public import X86.Pilot.WitPAsT

/-!
# `Witness::prove`'s `add_scalar` call: `Body` and `Sep` after it

`asBody`: what every cut keeps, the stream's old block freed (it was not data memory at the entry or lay in the
prover state's old blocks, `SFr`). `asSep`: the stream and hints apart over the memory after the call.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)
open X86.Pilot.ConstraintsProveCuts (SBk MBk PsCap)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps bd_gone aG stkR nb2 mapped_get none_of_kept)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **What every cut keeps**, back from `add_scalar`. -/
theorem asBody {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (fz : FsZ m st.data.dmem) (h : AsC m st st1 st2.data)
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hcf2 : CallFrameOut st.data (PB m) (svWs m) (InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data))
      st2.data) : Body K m st2 := by
  have hz := fz.2.2.1
  have toWr : ∀ q, (InRange (G m + BitVec.ofNat 64 24) 8 q ∨ AsX m st.data.dmem st1.data q) → Wr K m q :=
    fun q hx => by
      rcases hx with hx | (hx | hx | hx | hx) | hx | hx
      · exact .inr (.inr (.inl (as_stk hK hpre (.inl hx))))
      · exact (inRange_zero hx).elim
      · rcases bd_gone bd (none_of_kept h.cs.k1 hx) with h' | h'
        · exact .inr (.inr (.inr (.inr (.inl h'))))
        · exact .inr (.inr (.inr (.inr (.inr h'))))
      · exact .inr (.inr (.inr (.inl hx)))
      · exact .inr (.inr (.inl (as_stk hK hpre (.inr hx))))
      · exact .inr (.inl (StackOpenPs.inR_shift (o := 24) hx (by decide)))
      · rcases sbk_sfr hz hx with h' | h'
        · exact .inr (.inr (.inr (.inr (.inl h'))))
        · exact .inr (.inr (.inr (.inr (.inr h'))))
  refine ⟨?_, ⟨hcf2.words, hcf2.df.trans bd.cf.df, fun q hq hm => ?_⟩,
    (bd.fr.trans (h.cs.f1.trans (as_fr hK hpre h))).mono fun q hx => hx.elim id (toWr q), fun q hq1 hb => ?_⟩
  · rw [hsp2, h.cs.sp, BitVec.add_assoc, show BitVec.ofNat 64 24 + 8#64 = BitVec.ofNat 64 32 by decide]
    exact below_add (B m) 32
  · have hs := bd.cf.kept q hq hm
    by_cases hr : InRange (AddScalar.ptrM st1.data) (AddScalar.blkM st1.data) q
    · rcases sbk_sfr hz (as_old hK hpre h hr) with h' | h'
      · rw [h'] at hm; exact absurd hm (by decide)
      · exact absurd h' hq
    · exact hcf2.kept q hr hs
  · have hs := bd.cf.kept q hb hq1
    have hS : ¬SBk st.data.dmem (psP m) q := fun hx => (sbk_sfr hz hx).elim
      (fun h' => by rw [h'] at hq1; exact absurd hq1 (by decide)) hb
    rw [as_live hK hpre h hs hS]
    exact bd.lv q hq1 hb

/-- **The stream and hints apart** over the memory after `add_scalar`. -/
theorem asSep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) (fz : FsZ m st.data.dmem)
    (h : AsC m st st1 st2.data) (bd2 : Body K m st2) : ∃ dg, Sep K m dg st2.data.dmem := by
  have hmk : ∀ q, MkBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    as_mk hK hpre sep fz h hq
  have hk := Prove2BodyKit.mk_congr hmk
  obtain ⟨dg, hs⟩ := sep
  obtain ⟨-, -, hvec, -, -, -, -⟩ := h.post
  rw [as_v h] at hvec
  obtain ⟨-, -, oM, oN, oG, -⟩ := hvec.own (as_cap h).1
  obtain ⟨sM, sN, -⟩ := stkR hpre (by omega)
  refine ⟨st2.data.dmem, fun q hq => ?_⟩
  rcases hq with hq | hq
  · have hm := (hk q).mp hq
    have hg : MkBytes dg (psP m) q ∨ StBytes dg (psP m) q :=
      .inl ((Prove2BodyKit.mk_congr (fun q h => (hs q (.inl h)).1) q).mp hm)
    obtain ⟨e, s1, s2, s3, s4⟩ := hs q hg
    exact ⟨rfl, by rw [hmk q hm, e]; exact s1, s2, s3, s4⟩
  · rcases hq with hq | hq
    · have hp : InRange (psP m) 280 q := StackOpenPs.inR_shift hq (by decide)
      exact ⟨rfl, mapped_get (bd_ps hpre bd2) hp, nb2 hpre.psS hpre.psN sN hp, nb2 hpre.psG hpre.psN base_nw hp,
        WitPChal.hdr_lo hpre.psN (by decide) (by decide) hq⟩
    · have hin : InRange (ptrAt st2.data.dmem (at' (psP m) 232)) (capAt st2.data.dmem (at' (psP m) 232) * 16) q :=
        Nat.lt_of_lt_of_le hq (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right 16 hvec.le)
      have hnew := as_new hK hpre h hin
      refine ⟨rfl, mapped_get oM hin, fun hst => ?_, nb2 oG oN base_nw hin, fun hp => ?_⟩
      · rcases hnew with h' | h'
        · exact stk_notS (by omega) hpre fz.2.2.1 hst h'
        · have := h.cs.k1 q (bd.cf.kept q (hpre.stkB q hst) (mapped_get sM hst))
          rw [h'] at this
          exact absurd this (by decide)
      · have hp' : InRange (psP m) 280 q := Nat.lt_of_lt_of_le hp (by decide)
        rcases hnew with h' | h'
        · exact ps_notS hpre fz.2.2.1 hp' h'
        · have := h.cs.k1 q (mapped_get (bd_ps hpre bd) hp')
          rw [h'] at this
          exact absurd this (by decide)

end

end

end X86.Pilot.WitPHead
