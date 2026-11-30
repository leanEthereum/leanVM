module

public import X86.Pilot.LeafBalanceAS2

/-!
# `prove_balance`: after a call to `add_scalar` from the body, what every cut keeps

From what the caller sees of the call (`AF`): `Body` (`body_of_af`, with the prover state's bytes and blocks after the
call within its bytes, blocks and bytes new then), the owned blocks (`own_of_af`).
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

/-- A byte of the stack is data memory at a cut. -/
theorem stack_data (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {q : BitVec 64}
    (h : InRange (Stack K m).1 (Stack K m).2 q) : (st.data.dmem.get? q).isSome := by
  have := stack_mapped hpre hbd _ h; rwa [LeafBalanceFree.at_off] at this

/-- A byte of the prover state's 280 is data memory at a cut. -/
theorem ps_data (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {q : BitVec 64}
    (h : InRange (psR m) 280 q) : (st.data.dmem.get? q).isSome := by
  refine hbd.ko q (fun hb => (hpre.pbX q hb).2 h) ?_
  have := hpre.psM _ h; rwa [LeafBalanceFree.at_off] at this

/-- A byte of the slot is data memory at a cut. -/
theorem out_data (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) {q : BitVec 64}
    (h : InRange (outOf m) 312 q) : (st.data.dmem.get? q).isSome := by
  refine hbd.ko q (fun hb => (hpre.pbX q hb).1 h) ?_
  have := hpre.oMap _ h; rwa [LeafBalanceFree.at_off] at this

/-- A byte of the state's first 24 or last 24 is outside `add_scalar`'s writes to it. -/
theorem not24 (hpre : Pre C I K m) {q : BitVec 64}
    (h : q.toNat < (psR m).toNat + 24 ∨ (psR m).toNat + 256 ≤ q.toNat) : ¬InRange (at' (psR m) 24) 232 q := by
  have hpN := hpre.psN
  unfold NoWrap at hpN
  show ¬InRange (psR m + BitVec.ofNat 64 24) 232 q
  rw [inRange_add_iff (by omega_only [hpN])]
  omega_only [h]

/-- **`Body` after `add_scalar`**, and the prover state's bytes and blocks within the ones before or new. -/
theorem body_of_af (hpre : Pre C I K m) (hK : 392 ≤ K) {st st2 : MachineState} (hbd : Body K m st)
    {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) (af : AF K m lim st.data.dmem st2.data.dmem)
    (hrsp : rspOf st2.data = B m) (hrbp : reg st2.data .rbp = reg st.data .rbp) (hdf : st2.data.df = st.data.df)
    (hn4 : (psOf st2.data.dmem (psR m)).t.n ≤ 4) :
    Body K m st2 ∧ ∀ q, (PsBytes st2.data.dmem (psR m) q ∨ PsCap st2.data.dmem (psR m) q) →
      PsBytes st.data.dmem (psR m) q ∨ PsCap st.data.dmem (psR m) q ∨ st.data.dmem.get? q = none := by
  have hK32 : 32 ≤ K := by omega_only [hK]
  have hpN := hpre.psN
  unfold NoWrap at hpN
  -- bytes of the state outside `add_scalar`'s writes
  have hnot : ∀ q, InRange (psR m) 280 q → ¬InRange (at' (psR m) 24) 232 q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq h24 => af.fr q fun hx => by
    rcases hx with h | h | h | h | h | h
    · exact ps_notStack hpre hq (fwF_stack hpre hK32 hlim h)
    · exact ps_notStack hpre hq h.1
    · exact h24 h
    · exact (hbd.pc q (.inl h)).2.1 hq
    · have := ps_data hpre hbd hq; rw [h] at this; exact absurd this (by decide)
    · exact LeafBalanceStepKit.apart_notIn hpre.psG hpre.psN base_nw hq h
  have h256 : ∀ q, InRange (at' (psR m) 256) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    have hq' : InRange (psR m + BitVec.ofNat 64 256) 24 q := hq
    rw [inRange_add_iff (by omega_only [hpN])] at hq'
    refine hnot q (StackOpenPs.inR_shift hq (by decide)) (not24 hpre (.inr hq'.1))
  have c2 : word st2.data.dmem (at' (psR m) 256) = word st.data.dmem (at' (psR m) 256) := by
    have := StackOpenPs.word_in (o := 0) (by decide) h256; rwa [LeafBalancePsKit.at_zero'] at this
  obtain ⟨p2, l2⟩ := StackOpenPs.hdr_in (o := 0) (by decide) h256
  rw [LeafBalancePsKit.at_zero'] at p2 l2
  have hcap2 : capAt st2.data.dmem (at' (psR m) 256) = capAt st.data.dmem (at' (psR m) 256) := by
    unfold capAt; rw [c2]
  have hint : ∀ q, InRange (ptrAt st2.data.dmem (at' (psR m) 256)) (24 * capAt st2.data.dmem (at' (psR m) 256)) q ↔
      InRange (ptrAt st.data.dmem (at' (psR m) 256)) (24 * capAt st.data.dmem (at' (psR m) 256)) q := fun q => by
    rw [p2, hcap2]
  -- the hints kept
  have hmkE : ∀ q, MkBytes st.data.dmem (psR m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    af.fr q fun hx => by
      have hp : PsBytes st.data.dmem (psR m) q := (LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq))
      obtain ⟨hs, hS, hG⟩ := hbd.psS q hp
      obtain ⟨n256, nSB⟩ := (hbd.mks q).1 hq
      rcases hx with h | h | h | h | h | h
      · exact hS (fwF_stack hpre hK32 hlim h)
      · exact hS h.1
      · exact n256 (StackOpenPs.inR_shift h (by decide))
      · exact nSB h
      · rw [h] at hs; exact absurd hs (by decide)
      · exact hG h
  have hmk := LeafBalancePsKit.mk_congr hmkE
  -- the new stream block
  have hsb : ∀ q, StBlk st2.data.dmem (psR m) q → (st2.data.dmem.get? q).isSome ∧
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange (psR m) 280 q ∧ ¬InRange (outOf m) 312 q ∧
      ¬InRange base size q ∧ (PsBlk m q ∨ m.dmem.get? q = none) := fun q h => by
    have hm := LeafBalanceStepKit.vec_mapped af.vec h
    have hc : capAt st2.data.dmem (at' (psR m) 232) ≠ 0 := fun h0 => by
      unfold StBlk InRange at h; rw [h0] at h; omega
    obtain ⟨-, -, -, nw, ab, -⟩ := af.vec.own hc
    have hB : ¬InRange base size q := LeafBalanceStepKit.apart_notIn ab nw base_nw (by
      unfold StBlk at h; rw [Nat.mul_comm] at h; exact h)
    rcases af.nb q h with h' | h'
    · obtain ⟨n1, n2, n3⟩ := hbd.pc q (.inl h')
      exact ⟨hm, n1, n2, n3, hB, (hbd.so q (.inl h')).elim .inl .inr⟩
    · have nn : ∀ {P : Prop}, (st.data.dmem.get? q).isSome → P := fun hs => by
        rw [h'] at hs; exact absurd hs (by decide)
      refine ⟨hm, fun hs => nn (stack_data hpre hbd hs), fun hs => nn (ps_data hpre hbd hs),
        fun hs => nn (out_data hpre hbd hs), hB, ?_⟩
      by_cases hb : PsBlk m q
      · exact .inl hb
      · cases e : m.dmem.get? q with
        | none => exact .inr rfl
        | some b => exact nn (hbd.ko q hb (by rw [e]; rfl))
  have hst2 : ∀ q, StBytes st2.data.dmem (psR m) q → InRange (at' (psR m) 232) 24 q ∨
      StBlk st2.data.dmem (psR m) q := fun q h => by
    rcases h with h | h
    · exact .inl h
    · refine .inr ?_
      have := af.vec.le
      unfold StBlk InRange at *
      omega_only [h, this]
  have hcl : ∀ q, PsCap st2.data.dmem (psR m) q → StBlk st2.data.dmem (psR m) q ∨
      InRange (ptrAt st.data.dmem (at' (psR m) 256)) (24 * capAt st.data.dmem (at' (psR m) 256)) q := fun q h =>
    h.elim .inl fun h => .inr ((hint q).mp h)
  have hhdr : ∀ q, InRange (at' (psR m) 232) 24 q → InRange (psR m) 280 q := fun q h =>
    StackOpenPs.inR_shift h (by decide)
  have hpsS : ∀ q, InRange (psR m) 280 q → (st2.data.dmem.get? q).isSome ∧
      ¬InRange (Stack K m).1 (Stack K m).2 q ∧ ¬InRange base size q := fun q h =>
    ⟨af.ko q (fun hs => (hbd.pc q (.inl hs)).2.1 h) (ps_data hpre hbd h), ps_notStack hpre h,
      LeafBalanceStepKit.apart_notIn hpre.psG hpre.psN base_nw h⟩
  -- `Body`
  have hnS : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → ¬FW m lim q → ¬BW K m q →
      ¬AsX K m lim st.data.dmem q := fun q hS h1 h2 hx => by
    rcases hx with h | h | h | h | h | h
    · exact h1 h
    · exact h2 h
    · exact ps_notStack hpre (StackOpenPs.inR_shift h (by decide)) hS
    · exact (hbd.pc q (.inl h)).1 hS
    · have := stack_data hpre hbd hS; rw [h] at this; exact absurd this (by decide)
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
  have hmerk : VecAt st2.data.dmem (at' (psR m) 256) 24 := by
    have hv := hbd.psOk.merkle
    refine vecAt_move hv (by decide) c2 p2 (Nat.le_of_eq l2) (fun hc => ?_) (fun q hq => ?_)
      fun hc => (hv.own hc).2.2.2.2.2
    · have h0 : InRange (ptrAt st.data.dmem (at' (psR m) 256)) (24 * capAt st.data.dmem (at' (psR m) 256))
          (ptrAt st.data.dmem (at' (psR m) 256)) := inR_self (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hc))
      exact af.lv _ (LeafBalanceStepKit.psCap_mapped hbd.psOk (.inr h0)) fun hs => (hbd.mks _).2 hs h0
    · have hc : capAt st.data.dmem (at' (psR m) 256) ≠ 0 := fun h0 => by unfold InRange at hq; rw [h0] at hq; omega
      obtain ⟨-, -, -, nw, ab, -⟩ := hv.own hc
      have hq' : PsCap st.data.dmem (psR m) q := .inr (by rw [Nat.mul_comm]; exact hq)
      refine af.fr q fun hx => ?_
      rcases hx with h | h | h | h | h | h
      · exact (hbd.pc q hq').1 (fwF_stack hpre hK32 hlim h)
      · exact (hbd.pc q hq').1 h.1
      · exact (hbd.pc q hq').2.1 (StackOpenPs.inR_shift h (by decide))
      · exact (hbd.mks q).2 h (by rw [Nat.mul_comm]; exact hq)
      · have := LeafBalanceStepKit.psCap_mapped hbd.psOk hq'; rw [h] at this; exact absurd this (by decide)
      · exact LeafBalanceStepKit.apart_notIn ab nw base_nw hq h
  refine ⟨LeafBalanceStepKit.Body.keep hbd (X := AsX K m lim st.data.dmem) (fun q hx => ?_) af.fr
    (fun q hb hm hs => ?_) (fun p hp i hi => hnS _ (sv_stack hpre p hp i hi) (fwF_sv hpre hK32 hlim p hp i hi)
      (bw_sv hpre (X := BW K m) (fun q h => h.2) p hp i hi))
    (fun p hp i hi => hnS _ (fix_stack hpre hK32 p hp i hi) (fwF_fix hpre hK32 hlim p hp i hi)
      (bw_fix hpre (X := BW K m) (fun q h => h.2) p hp i hi))
    ⟨af.vec, hmerk⟩ ?_ hrsp (hrbp.trans hbd.rbp) (hdf.trans hbd.df) (fun q hq => ?_) (fun q hq => ?_)
    (fun q hq => ?_) hn4 (fun q hq => ?_) ?_, fun q hq => ?_⟩
  · rcases hx with h | h | h | h | h | h
    · exact .inr (.inl (fwF_stack hpre hK32 hlim h))
    · exact .inr (.inl h.1)
    · exact .inr (.inr (.inr (.inr (.inl (StackOpenPs.inR_shift h (by decide))))))
    · exact (hbd.so q (.inl h)).elim (fun h => .inr (.inr (.inr (.inr (.inr h)))))
        fun h => .inr (.inr (.inr (.inl h)))
    · by_cases hb : PsBlk m q
      · exact .inr (.inr (.inr (.inr (.inr hb))))
      · cases e : m.dmem.get? q with
        | none => exact .inr (.inr (.inr (.inl e)))
        | some b =>
          have := hbd.ko q hb (by rw [e]; rfl)
          rw [h] at this; exact absurd this (by decide)
    · exact .inr (.inr (.inl h))
  · by_cases hS : StBlk st.data.dmem (psR m) q
    · rcases hbd.so q (.inl hS) with h | h
      · exact absurd h hb
      · rw [h] at hm; exact absurd hm (by decide)
    · exact af.ko q hS hs
  · rw [← hbd.ground]
    refine word_congr fun i hi => ?_
    have e : (psR m + BitVec.ofNat 64 i).toNat = (psR m).toNat + i :=
      X86.Sym.toNat_add_ofNat _ _ (by omega_only [hpN, hi])
    exact hnot _ (inRange_add hpre.psN (by omega_only [hi])) (not24 hpre (.inl (by rw [e]; omega_only [hi])))
  · rcases (LeafBalancePsKit.psBytes_split _ _ _).mp hq with h | h | h
    · exact hpsS q h
    · rcases hst2 q h with h | h
      · exact hpsS q (hhdr q h)
      · obtain ⟨a1, a2, -, -, a5, -⟩ := hsb q h; exact ⟨a1, a2, a5⟩
    · have h' := (hmk q).mp h
      obtain ⟨a1, a2, a3⟩ := hbd.psS q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr h')))
      exact ⟨by rw [hmkE q h']; exact a1, a2, a3⟩
  · rcases hq with h | h
    · exact hbd.psV q (.inl ((hmk q).mp h))
    · rcases hst2 q h with h | h
      · have h' : InRange (psR m + BitVec.ofNat 64 232) 24 q := h
        rw [inRange_add_iff (by omega_only [hpN])] at h'
        rw [X86.Sym.inRange_iff (by omega_only [hpN])]
        omega_only [h']
      · exact fun h' => (hsb q h).2.2.1 (in232 h')
  · rcases hcl q hq with h | h
    · obtain ⟨-, a2, a3, a4, -, -⟩ := hsb q h; exact ⟨a2, a3, a4⟩
    · exact hbd.pc q (.inr h)
  · rcases hcl q hq with h | h
    · exact (hsb q h).2.2.2.2.2
    · exact hbd.so q (.inr h)
  · unfold MkSep
    intro q
    refine ⟨fun h => ?_, fun h hh => ?_⟩
    · have h' := (hmk q).mp h
      obtain ⟨n256, nSB⟩ := (hbd.mks q).1 h'
      refine ⟨n256, fun hs => ?_⟩
      rcases af.nb q hs with hs | hs
      · exact nSB hs
      · have := (hbd.psS q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr h')))).1
        rw [hs] at this; exact absurd this (by decide)
    · have hh' := (hint q).mp hh
      rcases af.nb q h with hs | hs
      · exact (hbd.mks q).2 hs hh'
      · have := LeafBalanceStepKit.psCap_mapped hbd.psOk (.inr hh')
        rw [hs] at this; exact absurd this (by decide)
  · rcases hq with hq | hq
    · rcases (LeafBalancePsKit.psBytes_split _ _ _).mp hq with h | h | h
      · exact .inl ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl h))
      · rcases hst2 q h with h | h
        · exact .inl ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl (hhdr q h)))
        · exact (af.nb q h).elim (fun h => .inr (.inl (.inl h))) fun h => .inr (.inr h)
      · exact .inl ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr ((hmk q).mp h))))
    · rcases hcl q hq with h | h
      · exact (af.nb q h).elim (fun h => .inr (.inl (.inl h))) fun h => .inr (.inr h)
      · exact .inr (.inl (.inr h))

/-- **The owned blocks after `add_scalar`**: kept, and agreeing. -/
theorem own_of_af (hpre : Pre C I K m) (hK : 32 ≤ K) {d d2 : DataMem} {lim : List (Nat × Nat × Nat)}
    (hlim : limFix lim = true) (af : AF K m lim d d2)
    (hcl : ∀ q, (PsBytes d2 (psR m) q ∨ PsCap d2 (psR m) q) →
      PsBytes d (psR m) q ∨ PsCap d (psR m) q ∨ d.get? q = none)
    {rs : List (BitVec 64 × Nat)} (hown : Own K m d rs) : Own K m d2 rs ∧ ∀ r ∈ rs, Ag d d2 r.1 r.2 := by
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  have hag : ∀ r ∈ rs, Ag d d2 r.1 r.2 := fun r hr q hq => by
    have h0 : r.2 ≠ 0 := by unfold InRange at hq; omega
    obtain ⟨-, hM, rN⟩ := hown.live r hr h0
    have hi : (q - r.1).toNat < r.2 := hq
    refine af.fr q fun hx => ?_
    rcases hx with h | h | h | h | h | h
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := Stack K m) (by simp) hSb) rN
        (LeafBalanceStepKit.stack_ok hpre).1 hq (fwF_stack hpre hK hlim h)
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := Stack K m) (by simp) hSb) rN
        (LeafBalanceStepKit.stack_ok hpre).1 hq h.1
    · exact LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := (psR m, 280)) (by simp) (by simp)) rN
        hpre.psN hq (StackOpenPs.inR_shift (n := 280) h (by decide))
    · have := hown.pc r hr _ hi; rw [show at' r.1 _ = q from LeafBalanceFree.at_off] at this; exact this (.inl h)
    · have := hM _ hi; rw [LeafBalanceFree.at_off, h] at this; exact absurd this (by decide)
    · have hs0 : size ≠ 0 := by unfold InRange at h; omega
      exact LeafBalanceStepKit.apart_notIn (Own.apart hown hr h0 (b := (base, size)) (by simp) hs0) rN base_nw hq h
  refine ⟨⟨fun r hr h0 => ?_, hown.new, hown.sep, fun r hr i hi hp => ?_, fun r hr i hi hp => ?_⟩, hag⟩
  · obtain ⟨o1, o2, o3⟩ := hown.live r hr h0
    have hs : (d.get? r.1).isSome := by have := o2 0 (Nat.pos_of_ne_zero h0); rwa [BitVec.add_zero] at this
    have hnb : ¬StBlk d (psR m) r.1 := fun h => by
      have := hown.pc r hr 0 (Nat.pos_of_ne_zero h0); rw [show at' r.1 0 = r.1 from BitVec.add_zero _] at this
      exact this (.inl h)
    exact ⟨by rw [af.lv _ hs hnb]; exact o1, (hag r hr).mapped o2, o3⟩
  · have hM := (hown.live r hr (by omega)).2.1 i hi
    rcases hcl _ (.inl hp) with h | h | h
    · exact hown.ps r hr i hi h
    · exact hown.pc r hr i hi h
    · have h' : d.get? (r.1 + BitVec.ofNat 64 i) = none := h
      rw [h'] at hM
      exact absurd hM (by decide)
  · have hM := (hown.live r hr (by omega)).2.1 i hi
    rcases hcl _ (.inr hp) with h | h | h
    · exact hown.ps r hr i hi h
    · exact hown.pc r hr i hi h
    · have h' : d.get? (r.1 + BitVec.ofNat 64 i) = none := h
      rw [h'] at hM
      exact absurd hM (by decide)

end

end

end X86.Pilot.LeafBalanceAS
