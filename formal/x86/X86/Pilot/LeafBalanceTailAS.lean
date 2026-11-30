module

public import X86.Pilot.LeafBalanceTailDefs

/-!
# `prove_balance`: the roots' tail, a send

`rtAS`: `RT` through a walk in the frame (away from `mu`, the levels' headers, the trees' fields and `ζ`'s words) and
a call to `add_scalar` of the rest's first send, with `add_scalar`'s precondition at the call (`rtPre`).
-/

namespace X86.Pilot.LeafBalanceTail

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRoot X86.Pilot.LeafBalanceAS
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Pilot.StackOpenModel.Mv (sendE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **`add_scalar`'s precondition** at a send of the tail. -/
theorem rtPre (hpre : Pre C I K m) (hK : 392 ≤ K) {al : List V} {be : V} {x : V} {f : Unit → Mv Out}
    {st : MachineState} (h : RT C I K m al be ((sendE x).bind f) st) {lim : List (Nat × Nat × Nat)}
    (hlim : LeafBalanceDrop.limD lim = true) {d1 : MachineData} (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim))
    (hk1 : Kept st.data.dmem d1.dmem) (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = psR m)
    (hdf : d1.df = st.data.df) : AddScalar.Pre d1 :=
  asPre hpre hK h.bd (LeafBalanceDrop.limD_fix hlim) hf1 hk1 hs1 hdi hdf (by
    have := cont_len hpre h.cont; omega_only [this])

/-- **The tail through a send**: `RT` of the rest after it, the callee-saved registers the call's. -/
theorem rtAS (hpre : Pre C I K m) (hK : 392 ≤ K) {al : List V} {be : V} {x : V} {f : Unit → Mv Out}
    {st : MachineState} (h : RT C I K m al be ((sendE x).bind f) st) {lim : List (Nat × Nat × Nat)}
    (hlim : LeafBalanceDrop.limD lim = true) (h80 : ∀ p ∈ lim, p.2.2 ≤ 112 ∨ 120 ≤ p.2.1) {d1 : MachineData}
    (hf1 : SameOutside st.data.dmem d1.dmem (FW m lim)) (hk1 : Kept st.data.dmem d1.dmem)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8) (hdi : reg d1 .rdi = psR m) (hrbp1 : reg d1 .rbp = reg st.data .rbp)
    (hdf1 : d1.df = st.data.df) (hlo : FieldPowers.lo x = AddScalar.c0Of d1)
    (hhi : FieldPowers.hi x = AddScalar.c1Of d1) {st2 : MachineState} (hq : AddScalar.Post d1 st2.data)
    (hrsp2 : rspOf st2.data = B m) :
    RT C I K m al be (f ()) st2 ∧ ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r := by
  have hK32 : 32 ≤ K := by omega_only [hK]
  have hlF := LeafBalanceDrop.limD_fix hlim
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨af, hcs, hdf2, hsend⟩ := af_of hpre hK h.bd hlF hf1 hk1 hs1 hdi hlo hhi hq
  have hn4 : (psOf st2.data.dmem (psR m)).t.n ≤ 4 := by rw [hsend]; exact ProverTr.absorb_n h.bd.n4
  obtain ⟨hb2, hcl⟩ := body_of_af hpre hK h.bd hlF af hrsp2 ((hcs .rbp rfl).trans hrbp1) (hdf2.trans hdf1) hn4
  obtain ⟨hown2, hag⟩ := own_of_af hpre hK32 hlF af hcl h.own
  -- the frame's bytes the walk keeps
  have hnot : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 2368 → ¬FW m lim q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 hw => af.fr q fun hx => by
    have hS : InRange (Stack K m).1 (Stack K m).2 q := by
      rw [inStack_iff hpre, g4, g5]; omega_only [h1, h2, g1, g2, g3, hK]
    rcases hx with h' | h' | h' | h' | h' | h'
    · exact hw h'
    · exact absurd h'.2 (by omega_only [h1])
    · exact ps_notStack hpre (StackOpenPs.inR_shift h' (by decide)) hS
    · exact (h.bd.pc q (.inl h')).1 hS
    · have := stack_data hpre h.bd hS; rw [h'] at this; exact absurd this (by decide)
    · exact LeafBalanceStepKit.stack_notBase hpre hS h'
  have hF : ∀ q, (InRange (fa m 1728) 72 q ∨ InRange (fa m 2080) 264 q) →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    have hw : ¬FW m lim q := fun hw => (LeafBalanceDrop.fwD hpre hK32 hlim hw) (.inr hq)
    rcases hq with hq | hq
    · rw [inF_iff hpre (by decide)] at hq; exact hnot q (by omega_only [hq]) (by omega_only [hq]) hw
    · rw [inF_iff hpre (by decide)] at hq; exact hnot q (by omega_only [hq]) (by omega_only [hq]) hw
  have hlB : ∀ r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m, r.2 ≠ 0 →
      live st2.data.dmem r.1 = live st.data.dmem r.1 := fun r hr h0 =>
    (hown2.live r hr h0).1.trans (h.own.live r hr h0).1.symm
  have mT : ∀ r ∈ treeBlks st.data.dmem (fa m 2080),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m := fun r hr => List.mem_append_left _ hr
  have mL : ∀ t' < 3, ∀ r ∈ levBlks st.data.dmem (fa m (1728 + 24 * t')),
      r ∈ treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m :=
    fun t' ht r hr => List.mem_append_right _ (mem_levs ht hr)
  have hL : ∀ t' < 3, LevelsAt st2.data.dmem (fa m (1728 + 24 * t')) (stackOf (muP I al be) (levelsT I al be t')) ∧
      levBlks st2.data.dmem (fa m (1728 + 24 * t')) = levBlks st.data.dmem (fa m (1728 + 24 * t')) :=
    fun t' ht => by
      refine LevelsAt.keep (h.lvs t' ht) (fun q hq => hF q (.inl ?_)) (fun r hr => hag r (mL t' ht r hr))
        (fun r hr => hlB r (mL t' ht r hr))
      refine StackOpenPs.inR_shift (o := 24 * t') (m := 24) ?_ (by omega)
      rwa [fa_add]
  have hT := TreesAt.congr h.tr (fun q hq => hF q (.inr hq)) (fun r hr => hag r (mT r hr))
    (fun r hr => hlB r (mT r hr))
  have hls : levsBlks st2.data.dmem m = levsBlks st.data.dmem m :=
    flatMap_congr' fun t' ht => (hL t' (List.mem_range.mp ht)).2
  have w80 : word st2.data.dmem (fa m 80) = word st.data.dmem (fa m 80) := by
    refine word_congr fun i hi => ?_
    have e : B m + BitVec.ofNat 64 80 + BitVec.ofNat 64 i = fa m (80 + i) := b_add m 80 i
    have ht := fa_toNat hpre (o := 80 + i) (by omega)
    have := hnot (fa m (80 + i)) (by omega_only [ht]) (by omega_only [ht, hi])
      (e ▸ fw_word hpre hK32 (o := 80) (by decide) h80 i hi)
    rw [fa_add]; exact this
  have hm8 : Mapped st.data.dmem (psR m) 8 := fun i hi =>
    (h.bd.psS _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl (inRange_add hpre.psN (by omega))))).1
  refine ⟨⟨hb2, fun p hp => ?_, hT.1, fun t' ht => (hL t' ht).1, ?_, ?_⟩, hcs⟩
  · rw [List.mem_singleton] at hp
    subst hp
    exact w80.trans (h.ws _ (List.mem_singleton.mpr rfl))
  · rw [hT.2, hls]; exact hown2
  · unfold CT0
    rw [hsend]
    exact LeafBalanceKit.ContO.bind h.cont
      (StackOpenSpec.runs_sendE (StackOpenHead.ground_none hm8 h.bd.ground))

end

end

end X86.Pilot.LeafBalanceTail
