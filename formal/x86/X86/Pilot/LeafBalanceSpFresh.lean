module

public import X86.Pilot.LeafBalanceSpKit
public import X86.Pilot.LeafBalanceR872Call

/-!
# `prove_balance`: a round's point through calls that make a fresh block

`freshStep`: from a point of a round (`RC`, its blocks owned), through writes to frame words outside `RC`'s, the
stack below the frame, the registry and bytes not data memory, with a fresh block `(p, n)` in the registry at the
end: `RC` kept, the block owned besides the others, the transcript kept.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The bytes a step with calls may write: frame words, the stack below the frame, the registry, bytes not data
memory at its start. -/
def SW (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  FW m lim q ∨ BW K m q ∨ InRange base size q ∨ d.get? q = none

/-- **Through writes and a fresh block.** -/
theorem freshStep (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st' : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st) {Z : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z)) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk lim = true) (hlR : limR lim = true)
    (hf : SameOutside st.data.dmem st'.data.dmem (SW K m lim st.data.dmem)) (hk : Kept st.data.dmem st'.data.dmem)
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q)
    (hrsp : rspOf st'.data = B m) (hrbp : reg st'.data .rbp = reg st.data .rbp) (hdf : st'.data.df = st.data.df)
    {p : BitVec 64} {n : Nat} (hn : 0 < n) (hfr : ∀ i < n, st.data.dmem.get? (p + BitVec.ofNat 64 i) = none)
    (hlive : live st'.data.dmem p = some n) (hmap : Mapped st'.data.dmem p n) (hnw : NoWrap p n)
    (hG : Apart p n base size) :
    RC C I K m al be point ls lam j r L chi st' ∧ rcBlks st'.data.dmem m = rcBlks st.data.dmem m ∧
      Own K m st'.data.dmem ((p, n) :: (rcBlks st.data.dmem m ++ Z)) ∧
      (∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st'.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st'.data.dmem r.1 = live st.data.dmem r.1)) ∧
      psOf st'.data.dmem (psR m) = psOf st.data.dmem (psR m) := by
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hsM := stack_mapped hpre hbd
  have hSm : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have := hsM _ hq
    rwa [LeafBalanceFree.at_off] at this
  have hYc : ∀ q, SW K m lim st.data.dmem q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none := fun q hq => by
    rcases hq with h | h | h | h
    · exact .inl (fw_stack hpre hK hlim h)
    · exact .inl h.1
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hsvY : ∀ p ∈ svWs m, ∀ i < 8,
      ¬SW K m lim st.data.dmem (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := sv_stack hpre p hp i hi
    rcases hy with h | h | h | h
    · exact fw_sv hpre hK hlim p hp i hi h
    · exact bw_sv hpre (X := BW K m) (fun q hq => hq.2) p hp i hi h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · have := hSm _ hS; rw [h] at this; exact absurd this (by decide)
  have hwsY : ∀ p ∈ fixW m, ∀ i < 8,
      ¬SW K m lim st.data.dmem (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := fix_stack hpre hK p hp i hi
    rcases hy with h | h | h | h
    · exact fw_fix hpre hK hlim p hp i hi h
    · exact bw_fix hpre (X := BW K m) (fun q hq => hq.2) p hp i hi h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · have := hSm _ hS; rw [h] at this; exact absurd this (by decide)
  obtain ⟨hb2, hps2, hpb2, hpc2⟩ := Body.fresh hpre hbd hYc hf hk hl hsvY hwsY hrsp hrbp hdf
  obtain ⟨hrc2, hrcE, hagL⟩ := RC.keep hpre hrc hb2 hown hf (fun q hq => (hYc q hq).elim .inl fun h =>
      .inr (.inr h)) (fun q hq => by
      rcases hq with h | h | h | h
      · exact fw_rc hpre hK hlim hlR h
      · have := h.2
        rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
          inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide)]
        omega
      · exact rc_out hpre fun hs => LeafBalanceStepKit.stack_notBase hpre hs h
      · exact rc_out hpre fun hs => by have := hSm _ hs; rw [h] at this; exact absurd this (by decide))
    (fun q hs _ _ => hl q hs) hps2
  have hm0 : ∀ q, st.data.dmem.get? q = none → m.dmem.get? q = none ∨ PsBlk m q := fun q hq => by
    by_cases hb : PsBlk m q
    · exact .inr hb
    · refine .inl ?_
      cases hm0 : m.dmem.get? q with
      | none => rfl
      | some v =>
        have := hbd.ko q hb (by rw [hm0]; rfl)
        rw [hq] at this
        exact absurd this (by decide)
  have hown2 := Own.keep hown (fun r hr => (hagL r hr).2) (fun r hr => (hagL r hr).1) hpb2 hpc2
  have hpsM : ∀ q, InRange (psR m) 280 q → (st.data.dmem.get? q).isSome := fun q hq =>
    (hbd.psS q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl hq))).1
  have houtM : ∀ q, InRange (outOf m) 312 q → (st.data.dmem.get? q).isSome := fun q hq => by
    have hq' := hpre.oMap (q - outOf m).toNat (by unfold InRange at hq; exact hq)
    rw [LeafBalanceFree.at_off] at hq'
    exact hbd.ko q (fun hb => (hpre.pbX q hb).1 hq) hq'
  refine ⟨hrc2, hrcE, ?_, hagL, hps2⟩
  refine Own.cons hown2 (fun _ => ⟨hlive, hmap, hnw⟩) (fun i hi => hm0 _ (hfr i hi)) (fun r hr _ h0 => ?_)
    (fun i hi hps => ?_) (fun i hi hpc => ?_)
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨-, o2, o3⟩ := hown.live r hr h0
      exact fresh_apart hfr o3 (Nat.pos_of_ne_zero h0) hn fun q hq => by
        have := o2 (q - r.1).toNat (by unfold InRange at hq; exact hq)
        rwa [LeafBalanceFree.at_off] at this
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact fresh_apart hfr hpre.oNw (by show (0 : Nat) < 312; decide) hn houtM
      · exact fresh_apart hfr (LeafBalanceStepKit.stack_ok hpre).1 (Nat.pos_of_ne_zero h0) hn hSm
      · exact hG
      · exact fresh_apart hfr hpre.psN (by show (0 : Nat) < 280; decide) hn hpsM
  · have := (hbd.psS _ (hpb2 _ hps)).1
    rw [show at' p i = p + BitVec.ofNat 64 i from rfl, hfr i hi] at this
    exact absurd this (by decide)
  · have := LeafBalanceStepKit.psCap_mapped hbd.psOk (hpc2 _ hpc)
    rw [show at' p i = p + BitVec.ofNat 64 i from rfl, hfr i hi] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.LeafBalanceRound
