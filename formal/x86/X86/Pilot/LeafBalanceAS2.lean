module

public import X86.Pilot.LeafBalanceAS

/-!
# `prove_balance`: after a call to `add_scalar` from the body, the bytes

`AsX`: what a walk in the frame and `add_scalar` write (the walk's bytes, the window below the frame, the state's bytes
from 24 to 256, the stream's old block, bytes not data memory then, the registry). `AF`: what the caller sees of the
call: those writes, the registry and data memory kept outside the old block, the new block's bytes the old block's or
new, the stream a vector (`af_of`, with the registers and the transcript one send further).
-/

namespace X86.Pilot.LeafBalanceAS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **The bytes a walk in the frame and `add_scalar` write.** -/
def AsX (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  FW m lim q ∨ BW K m q ∨ InRange (at' (psR m) 24) 232 q ∨ StBlk d (psR m) q ∨ d.get? q = none ∨
    InRange base size q

/-- **What the caller sees of `add_scalar`** from `d` to `d2`. -/
structure AF (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d d2 : DataMem) : Prop where
  fr : SameOutside d d2 (AsX K m lim d)
  lv : ∀ q, (d.get? q).isSome → ¬StBlk d (psR m) q → live d2 q = live d q
  ko : ∀ q, ¬StBlk d (psR m) q → (d.get? q).isSome → (d2.get? q).isSome
  nb : ∀ q, StBlk d2 (psR m) q → StBlk d (psR m) q ∨ d.get? q = none
  vec : VecAt d2 (at' (psR m) 232) 16

omit [XHost] [AllocModel] in
theorem inR_self {p : BitVec 64} {n : Nat} (hn : 0 < n) : InRange p n p := by
  unfold InRange; rw [BitVec.sub_self]; exact hn

/-- **After `add_scalar`**: what the caller sees, the registers, the transcript one send further. -/
theorem af_of (hpre : Pre C I K m) (hK : 392 ≤ K) {st : MachineState} (hbd : Body K m st)
    {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = psR m) {x : V}
    (hlo : FieldPowers.lo x = AddScalar.c0Of d1) (hhi : FieldPowers.hi x = AddScalar.c1Of d1)
    {d2 : MachineData} (hq : AddScalar.Post d1 d2) :
    AF K m lim st.data.dmem d2.dmem ∧ (∀ r, calleeSaved r = true → reg d2 r = reg d1 r) ∧ d2.df = d1.df ∧
      psOf d2.dmem (psR m) = (psOf st.data.dmem (psR m)).send x := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hself : AddScalar.selfOf d1 = psR m := hdi
  have hv : AddScalar.vOf d1 = at' (psR m) 232 := by unfold AddScalar.vOf; rw [hself]
  have h280 := ps_walk hpre (by omega_only [hK]) hlim hf1
  have c0 : word d1.dmem (at' (psR m) 232) = word st.data.dmem (at' (psR m) 232) :=
    StackOpenPs.word_in (o := 232) (by decide) h280
  obtain ⟨p0, l0⟩ := StackOpenPs.hdr_in (o := 232) (by decide) h280
  have hcap : capAt d1.dmem (at' (psR m) 232) = capAt st.data.dmem (at' (psR m) 232) := by unfold capAt; rw [c0]
  have hl1 : ∀ q, live d1.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fwF_stack hpre (by omega_only [hK]) hlim hx) (inRange_add base_nw hi)
  have hq' := hq
  obtain ⟨-, -, hvec, hel, hre, hfr, hsv⟩ := hq
  rw [hv] at hvec hel hre
  have hold : ∀ q, InRange (AddScalar.ptrM d1) (AddScalar.blkM d1) q ↔ StBlk st.data.dmem (psR m) q := fun q => by
    unfold AddScalar.ptrM AddScalar.blkM StBlk
    rw [hv, p0, blkAt_eq, hcap, Nat.mul_comm]
  have hnew : ∀ q, InRange (ptrAt d2.dmem (at' (psR m) 232)) (capAt d2.dmem (at' (psR m) 232) * 16) q →
      StBlk st.data.dmem (psR m) q ∨ st.data.dmem.get? q = none := fun q h => by
    by_cases ho : StBlk st.data.dmem (psR m) q
    · exact .inl ho
    refine .inr ?_
    have e := LeafBalanceFree.at_off (p := ptrAt d2.dmem (at' (psR m) 232)) (q := q)
    have h1 := hre.1 _ h (by rw [e, hold]; exact ho)
    rw [e] at h1
    cases e2 : st.data.dmem.get? q with
    | none => rfl
    | some b =>
      have := hk1 q (by rw [e2]; rfl)
      rw [h1] at this
      exact absurd this (by decide)
  -- the writes
  have hWB : ∀ q, InRange (W 384 d1) (stack + 384) q → BW K m q := fun q hq => by
    have hW : (W 384 d1).toNat = (B m).toNat - 8 - (stack + 384) := by
      have h0 : stack + 384 ≤ (rspOf d1).toNat := by rw [hs1]; omega_only [g1, g2, hK]
      unfold W
      rw [toNat_below h0]
      omega_only [hs1]
    have hN : NoWrap (W 384 d1) (stack + 384) := by unfold NoWrap; rw [hW]; omega_only [g1, g2, g3, hK]
    rw [X86.Sym.inRange_iff hN, hW] at hq
    refine ⟨?_, by omega_only [hq, g1, g2, hK]⟩
    rw [inStack_iff hpre, g4, g5]
    omega_only [hq, g1, g2, hK]
  have hfr' : SameOutside st.data.dmem d2.dmem (AsX K m lim st.data.dmem) := by
    refine (hf1.trans hfr).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inl h
    · rw [hself] at h; exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ((hold q).mp h))))
    · rw [hv] at h
      rcases hnew q h with h' | h'
      · exact .inr (.inr (.inr (.inl h')))
      · exact .inr (.inr (.inr (.inr (.inl h'))))
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inl (hWB q h))
  -- the new block is nonempty
  have hlen : lenAt d2.dmem (at' (psR m) 232) = (AddScalar.xsOf d1).length + 1 := by
    have := congrArg List.length hel
    simp only [elems, List.length_map, List.length_range, List.length_append, List.length_singleton] at this
    exact this
  have hcap2 : 0 < capAt d2.dmem (at' (psR m) 232) * 16 := by
    have := hvec.le; omega_only [this, hlen]
  have hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬StBlk st.data.dmem (psR m) q →
      live d2.dmem q = live st.data.dmem q := fun q hs hb => by
    refine (hre.2.2 q (fun hn he => hb ?_) fun he => ?_).trans (hl1 q)
    · rw [he, ← hold]; exact inR_self (Nat.pos_of_ne_zero hn)
    · rcases hnew q (by rw [he]; exact inR_self hcap2) with h' | h'
      · exact hb h'
      · rw [h'] at hs; exact absurd hs (by decide)
  have hko : ∀ q, ¬StBlk st.data.dmem (psR m) q → (st.data.dmem.get? q).isSome → (d2.dmem.get? q).isSome :=
    fun q hb hs => hsv.2.1 q (fun h => hb ((hold q).mp h)) (hk1 q hs)
  have hnb : ∀ q, StBlk d2.dmem (psR m) q → StBlk st.data.dmem (psR m) q ∨ st.data.dmem.get? q = none :=
    fun q h => hnew q (by unfold StBlk at h; rw [Nat.mul_comm] at h; exact h)
  -- the transcript
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => (hbd.psS q hq).2.1 (fwF_stack hpre (by omega_only [hK]) hlim hx)
  have hps1 : psOf d1.dmem (psR m) = psOf st.data.dmem (psR m) := StackOpenPs.psOf_congr hpsA
  have hpM : Mapped st.data.dmem (psR m) 280 := fun i hi =>
    (hbd.psS _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl (inRange_add hpre.psN hi)))).1
  have hmk1 := LeafBalancePsKit.mk_congr (d := st.data.dmem) (d' := d1.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hmkE : ∀ q, MkBytes st.data.dmem (psR m) q → d2.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hfr' q fun hx => by
      have hp : PsBytes st.data.dmem (psR m) q := (LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq))
      obtain ⟨hs, hS, hG⟩ := hbd.psS q hp
      obtain ⟨n256, nSB⟩ := (hbd.mks q).1 hq
      rcases hx with h | h | h | h | h | h
      · exact hS (fwF_stack hpre (by omega_only [hK]) hlim h)
      · exact hS h.1
      · exact n256 (StackOpenPs.inR_shift h (by decide))
      · exact nSB h
      · rw [h] at hs; exact absurd hs (by decide)
      · exact hG h
  have h24 : ∀ q, InRange (psR m) 24 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => by
    have hq280 : InRange (psR m) 280 q := by unfold InRange at *; omega_only [hq]
    refine (hfr' q fun hx => ?_).trans (h280 q hq280).symm
    have hpN := hpre.psN
    unfold NoWrap at hpN
    rcases hx with h | h | h | h | h | h
    · exact ps_notStack hpre hq280 (fwF_stack hpre (by omega_only [hK]) hlim h)
    · exact ps_notStack hpre hq280 h.1
    · rw [inRange_add_iff (by omega_only [hpN])] at h
      rw [X86.Sym.inRange_iff (by omega_only [hpN])] at hq
      omega_only [h, hq]
    · exact (hbd.pc q (.inl h)).2.1 hq280
    · have := hpM _ (show (q - psR m).toNat < 280 from hq280)
      rw [LeafBalanceFree.at_off, h] at this
      exact absurd this (by decide)
    · exact LeafBalanceStepKit.apart_notIn hpre.psG hpre.psN base_nw hq280 h
  have hsend := StackOpenHead.addScalar_ps hself (by rw [hps1]; exact hbd.n4) hq' hlo hhi h24 fun q hq =>
    (hmkE q ((hmk1 q).mp hq)).trans (hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
      (.inr (.inr ((hmk1 q).mp hq))))).symm
  rw [hps1] at hsend
  exact ⟨⟨hfr', hlv, hko, hnb, hvec⟩, hsv.1, hsv.2.2, hsend⟩

end

end

end X86.Pilot.LeafBalanceAS
