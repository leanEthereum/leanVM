module

public import X86.Pilot.LeafBalanceLayerPs

/-!
# `prove_balance`: `λ`'s `sample` (850 to 852, `L850`)

Walk `w850` calls `sample(ps)`, which writes the state's first 232 bytes and 312 bytes below the call's return slot:
`Body` and `LC` kept, the stream and the hints too, so the transcript moves by one sample (`sample_runs2`) and the
rest is the layer's first round (`cg_cs`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

/-- `sample`'s precondition at the call: the state, its window below the return slot, the round constants. -/
theorem samplePre {m : MachineData} (hpre : Pre C I K m) (hK : 656 ≤ K) {st : MachineState} (hbd : Body K m st)
    {d1 : MachineData} (hk1 : Kept st.data.dmem d1.dmem) (hself : Sample.selfOf d1 = psR m)
    (hs1 : (rspOf d1).toNat = (B m).toNat - 8)
    (hrc : BytesAt d1.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes) : Sample.Pre d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hF : (Sample.F d1).toNat = (B m).toNat - 312 := by
    unfold Sample.F; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨fM, fN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
    (b := Sample.F d1) (n := 312) (by rw [hF, g4]; omega) (by rw [hF, g4, g5]; omega)
  have hpM : Mapped st.data.dmem (psR m) 280 := fun i hi =>
    (hbd.psS _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl (inRange_add hpre.psN hi)))).1
  have hpS := hpre.psS
  have hpN := hpre.psN
  unfold Apart at hpS
  unfold NoWrap at hpN
  rw [g4, g5] at hpS
  have hrN := hpre.rc.1
  have hrd := hpre.rc.2
  have hFS : ∀ q, InRange (Sample.F d1) 312 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    rw [X86.Sym.inRange_iff fN, hF] at hq
    rw [inStack_iff hpre, g4, g5]
    omega
  refine ⟨by rw [hself]; exact (hpM.mono (by decide)).of_kept hk1, by rw [hself]; exact hpre.psN.mono (by decide),
    by omega, fM, fN, by rw [hself]; unfold Apart; rw [hF]; omega, hrc, hrN, ?_, ?_⟩
  · rw [hself]
    exact (apart_of_out (hpre.psN.mono (by decide)) (by decide) (by decide) fun i hi h =>
      (hrd i hi).2.2.2.2.1 (in232 h)).symm
  · exact (apart_of_out fN (by decide) (by decide) fun i hi h => (hrd i hi).2.1 (hFS _ h)).symm

/-- **`λ`'s sample.** -/
theorem l850 (hK : 656 ≤ K) : L850 C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls st a
  have hbd := a.lc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 852)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S850 st.data := by match_with using [S850] [hrsp] [hal]
  ok_split w850_ok with cs kp di sp l24 ww rg
  walk_open hp w850 hwf a.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww (r := 0) rfl rfl
  have hlim : limOk [(0, 24, 32)] = true := by decide
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hself : Sample.selfOf st1.data = psR m := (reg_of hm1 di).trans a.rbx
  have hrc : BytesAt st1.data.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := fun i hi => by
    rw [← rc_at hpre hbd i hi]
    refine hf1 _ fun hx => ?_
    have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
    exact (hpre.rc.2 i (hl ▸ hi)).2.1 (fw_stack hpre (by omega) hlim hx)
  have hP := samplePre hpre hK hbd hk1 hself hs1 hrc
  have hF : (Sample.F st1.data).toNat = (B m).toNat - 312 := by
    unfold Sample.F; rw [toNat_below (by omega), hs1]; omega
  have fN := hP.fNw
  refine call_leaf hpc1 hc.sm hP fun st2 hpc2 hsp2 hq => ?_
  -- `sample`'s frame
  let X : BitVec 64 → Prop := fun q => InRange (psR m) 232 q ∨ InRange (Sample.F st1.data) 304 q
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := by
    obtain ⟨-, hH, hN, -⟩ := hq
    rcases Nat.mod_two_eq_zero_or_one (Sample.tagOf st1.data) with h | h
    · refine (hN h).2.2.2.2.2.mono fun q hq => ?_
      rw [hself] at hq
      exact hq
    · refine (hH h).2.2.mono fun q hq => ?_
      rw [hself] at hq
      exact .inl (Nat.lt_of_lt_of_le hq (by decide))
  have hsv2 := hq.2.2.2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  have hFb : ∀ q, InRange (Sample.F st1.data) 304 q → BW K m q := fun q hq => by
    rw [X86.Sym.inRange_iff (fN.mono (by decide)), hF] at hq
    refine ⟨?_, by omega⟩
    rw [inStack_iff hpre, g4, g5]
    omega
  let Y : BitVec 64 → Prop := fun q => FW m [(0, 24, 32)] q ∨ X q
  have hf : SameOutside st.data.dmem st2.data.dmem Y := hf1.trans hf2
  have hk : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hYS : ∀ q, Y q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 232 q := fun q hq => by
    rcases hq with h | h | h
    · exact .inl (fw_stack hpre (by omega) hlim h)
    · exact .inr h
    · exact .inl (hFb q h).1
  obtain ⟨hst, hmk, hps, hS, hM⟩ := ps_keep hpre hbd hf hYS
  have hl : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hy => by
    rcases hYS _ hy with h | h
    · exact LeafBalanceStepKit.stack_notBase hpre h (inRange_add base_nw hi)
    · exact LeafBalanceStepKit.apart_notIn hpre.psG hpre.psN base_nw (in232 h) (inRange_add base_nw hi)
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  have hrbp : reg st2.data .rbp = reg st.data .rbp := (hcs .rbp rfl).trans (reg_cs hm1 cs rfl)
  have hr12 : reg st2.data .r12 = reg st.data .r12 := (hcs .r12 rfl).trans (reg_cs hm1 cs rfl)
  have hr14 : reg st2.data .r14 = reg st.data .r14 := (hcs .r14 rfl).trans (reg_cs hm1 cs rfl)
  have hdf : st2.data.df = st.data.df := hsv2.2.2.trans hm1.df
  -- what every cut keeps
  have hsvY : ∀ p ∈ svWs m, ∀ i < 8, ¬Y (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    rcases hy with h | h | h
    · exact fw_sv hpre (by omega) hlim p hp i hi h
    · exact ps_notStack hpre (in232 h) (sv_stack hpre p hp i hi)
    · exact bw_sv hpre (X := InRange (Sample.F st1.data) 304) (fun q hq => (hFb q hq).2) p hp i hi h
  have hwsY : ∀ p ∈ fixW m, ∀ i < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    rcases hy with h | h | h
    · exact fw_fix hpre (by omega) hlim p hp i hi h
    · exact ps_notStack hpre (in232 h) (fix_stack hpre (by omega) p hp i hi)
    · exact bw_fix hpre (X := InRange (Sample.F st1.data) 304) (fun q hq => (hFb q hq).2) p hp i hi h
  have hYS' : ∀ q, Y q → ¬InRange (Stack K m).1 (Stack K m).2 q → InRange (psR m) 232 q := fun q hq hn =>
    (hYS q hq).elim (fun h => absurd h hn) id
  have h48 : ∀ q, InRange (at' (psR m) 232) 48 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hy => by
      have h280 : InRange (psR m) 280 q := StackOpenPs.inR_shift hq (by decide)
      have h232 := hYS' q hy (ps_notStack hpre h280)
      have hN := hpre.psN
      unfold NoWrap at hN
      rw [X86.Sym.inRange_iff (by omega)] at h232
      rw [inRange_add_iff (by omega)] at hq
      omega
  have hps1 : psOf st1.data.dmem (psR m) = psOf st.data.dmem (psR m) :=
    StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => (hbd.psS q hq).2.1 (fw_stack hpre (by omega) hlim hx)
  have hm8 : Mapped st1.data.dmem (psR m) 8 := by have := hP.sMap; rw [hself] at this; exact this.mono (by decide)
  have hrun := StackOpenHead.sample_runs2 hself hm8 (hpre.psN.mono (by decide)) hq
    (hS.trans (congrArg PS.stream hps1).symm) (hM.trans (congrArg PS.merkle hps1).symm)
  have hpcE := LeafBalanceStepKit.psCap_congr h48
  have hb2 : Body K m st2 := by
    refine LeafBalanceStepKit.Body.keep hbd (X := Y) (fun q hq => ?_) hf (fun q _ _ hs => hk q hs) hsvY hwsY
      (StackOpenHead.psOk_keep2 hbd.psOk h48 hk fun q _ => hl q) (by rw [← hself]; exact hq.1) hrsp2
      (hrbp.trans hbd.rbp) (hdf.trans hbd.df) (fun q hq => ?_) (fun q hq => ?_)
      (fun q hq => hbd.pc q ((hpcE q).mp hq)) ?_ (LeafBalanceStepKit.Body.soMks hbd h48 hmk).1
      (LeafBalanceStepKit.Body.soMks hbd h48 hmk).2
    · rcases hYS q hq with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr (.inl (in232 h)))))
    · obtain ⟨h1, h2, h3⟩ := hbd.psS q ((hps q).mp hq)
      exact ⟨hk q h1, h2, h3⟩
    · exact hbd.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h))
    · rcases LeafBalanceKit.sample_n hrun with h | h
      · rw [h, hps1]; exact hbd.n4
      · rw [h]; decide
  have hlc : LC I K m al be point ls st2 := by
    refine (LC.keep hpre a.lc hb2 hf (fun q hq => ?_) (fun q hq => ?_) (LiveK.of_eq hl) (fun q h => (hps q).mp h)
      (fun q h => (hpcE q).mp h) hr12 hr14).1
    · rcases hYS q hq with h | h
      · exact .inl h
      · exact .inr (.inl (in232 h))
    · rcases hq with h | h | h
      · exact fw_lc hpre (by omega) hlim h
      · exact out_lc hpre (by omega) (ps_notStack hpre (in232 h))
      · exact bw_lc hpre (hFb q h).2
  have kw : ∀ o, 544 ≤ o → o + 8 ≤ 616 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o h1 h2 => hf.word fun j hj hy => by
      rw [fa_add] at hy
      have hS : InRange (Stack K m).1 (Stack K m).2 (fa m (o + j)) := fa_stack hpre (by omega) (by omega)
      have e : (fa m (o + j)).toNat = (B m).toNat + (o + j) := fa_toNat hpre (by omega)
      rcases hy with h | h | h
      · obtain ⟨w, hw, h1, h2⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw
        simp only [] at h1 h2
        omega
      · exact ps_notStack hpre (in232 h) hS
      · have := (hFb _ h).2
        omega
  refine .done _ ⟨pair (reg st2.data .rdx) (reg st2.data .rax), hpc2, hlc, (lo_pair _ _).symm, (hi_pair _ _).symm,
    fun t ht => ?_, ?_⟩
  · obtain ⟨s0, s8, s16⟩ := a.sp t ht
    exact ⟨(kw _ (by omega) (by omega)).trans s0, (kw _ (by omega) (by omega)).trans s8,
      (kw _ (by omega) (by omega)).trans s16⟩
  · obtain ⟨n, hn⟩ := a.cont
    unfold CT0 at hn
    rw [← hps1] at hn
    exact LeafBalanceKit.cg_cs a.lc.ne hn hrun

end

end

end X86.Pilot.LeafBalanceLayer
