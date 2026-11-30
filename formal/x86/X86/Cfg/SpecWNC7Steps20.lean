module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps20
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps20`

`n306` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps20

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The round latch**: the round head with `r + 1`, or (the last round) both `free`s, at 44. -/
theorem n306W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP oP : BitVec 64}
    {r : Nat} (st : MachineState) (hN : N306 k m g sP uP oP r st)
    (hfr : SpecWX Alloc.Reg (Labels.label "free") FreePre Alloc.OldWin FreePost) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H314 k m g sP uP oP (r + 1) st' ∨ F44 k m g sP uP oP st') st := by
  have hP := hpre.toPre
  have htf := hN.rf.tf
  have hcf := htf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l80 : E.load 0 80 8 = BitVec.ofNat 64 r := (load_eq (r := 0) rfl hmG (by decide)).trans hN.w80
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (lastOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, lastOf]))
  have l96 : E.load 0 96 8 = BitVec.ofNat 64 (r + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hN.w96
  have l72 : E.load 0 72 8 = sP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l40 : E.load 0 40 8 = uP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have l48 : E.load 0 48 8 = BitVec.ofNat 64 g :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB, wsG]))
  have hrl := hN.rl
  have hl24 := last_le m
  walk_leavesWX hp yN hwf
    (allWithin_box yN yN_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hN.pc hm [] as st1 hm1 hc1 hpc1
  · -- The last round: `free(u)`, `free(state)`.
    ok_split yN_0 with ax bx di sp r10 r12 r15 k1 k2 ra ww rg
    have hlast : r = lastOf m := by
      have h1 := congrArg BitVec.toNat (NC7Conds.eq_t hc1.1)
      rw [show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
        show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, l80, l64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h1
      exact h1
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hX1 : ∀ q, InRange (G m + BitVec.ofNat 64 0) (8 - 0) q → InRange (WB m) (WIN + 41712) q :=
      fun q h => fr_in0 hP h (by decide)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m := by reg_auto []
    have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
    have hdi : reg st1.data .rdi = uP := (reg_of hm1 di).trans l40
    have hl1 := MallocKit.live_eq hf1 (reg_notG hP (by decide))
    have huB1 : Blk m st1.data.dmem uP 102400 :=
      Blk.so htf.uB hf1 (fun i hi h => blk_out hP htf.uB hi (.inl (hX1 _ h))) (hl1 uP)
    have hsB1 : Blk m st1.data.dmem sP 102400 :=
      Blk.so htf.sB hf1 (fun i hi h => blk_out hP htf.sB hi (.inl (hX1 _ h))) (hl1 sP)
    have hbx1 : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := by reg_auto [l48]
    have hr12 : st1.data.regs.get64 .r12 = sP := by reg_auto [l72]
    have hout : OutAt m g oP (wrOf m (lastOf m + 1)) st.data.dmem := hlast ▸ hN.out
    obtain ⟨pf1, hw1⟩ := PF.step hP (pf_of hP hN.rf hout) hcf.kept (by decide) htf.uB.nw htf.uB.fresh
      hN.rf.ou.symm htf.uD hf1 (fun q h => .inl (.inl (hX1 q h))) fun q _ => hl1 q
    refine free_stepW (env := E) hP hcf1 hws hpc1 hfr hsp1 (hdi ▸ huB1) (by decide)
      fun st2 hpc2 hsp2 hcf2 hf2 hl2 hcs => ?_
    rw [hdi] at hf2 hl2
    have hsu : sP ≠ uP := apart_ne htf.su (by decide) (by decide)
    obtain ⟨pf2, hw2⟩ := PF.step hP pf1 hcf1.kept (by decide) htf.uB.nw htf.uB.fresh hN.rf.ou.symm
      (fun g' h1 h2 => by rw [hw1 g' h1 h2]; exact htf.uD g' h1 h2) hf2
      (fun q h => h.elim (fun h => .inr h) fun h => .inl (ax_out hP hsp1 h)) hl2
    have hsB2 : Blk m st2.data.dmem sP 102400 :=
      Blk.so hsB1 hf2 (fun i hi h => h.elim (fun h => not_inRange_of_apart htf.su htf.sB.nw htf.uB.nw hi h)
        fun h => blk_out hP hsB1 hi (ax_out hP hsp1 h)) (hl2 sP hsu)
    -- At 42: `free(state)`.
    obtain ⟨hmG2, -⟩ := mapG hP hcf2.kept
    let E2 := Env.ofMachine st2.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 44)).toBitVec
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SF st2.data := by match_auto using [SF] [hsp2]
    walk_leavesWX hp yF2 hwf2
      (allWithin_box yF2 yF2_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hpc2 hm2 [] as
          st3 hm3 hc3 hpc3
    ok_split yF2_0 with di3 sp3 k31 k32 ra3 ww3 rg3
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm3.sameOutside_range hwf2 ww3 (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hcf3 : CallFrame m (G m) (wsR m g sP uP oP) st3.data := by cf_walk hcf2 hm3 hwf2 ww3
    have hsp3 : rspOf st3.data = G m := by reg_auto [hsp2]
    have h2r12 : st2.data.regs.get64 .r12 = sP := (hcs .r12 rfl).trans hr12
    have h2bx : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := (hcs .rbx rfl).trans hbx1
    have hdi3 : reg st3.data .rdi = sP := (reg_of hm3 di3).trans h2r12
    have hl3 := MallocKit.live_eq hf3 (reg_notG hP (by decide))
    have hsB3 : Blk m st3.data.dmem sP 102400 :=
      Blk.so hsB2 hf3 (fun i hi h => blk_out hP hsB2 hi (.inl (hX1 _ h))) (hl3 sP)
    obtain ⟨pf3, hw3⟩ := PF.step hP pf2 hcf2.kept (by decide) htf.uB.nw htf.uB.fresh hN.rf.ou.symm
      (fun g' h1 h2 => by rw [hw2 g' h1 h2, hw1 g' h1 h2]; exact htf.uD g' h1 h2) hf3
      (fun q h => .inl (.inl (hX1 q h))) fun q _ => hl3 q
    have hbx3 : st3.data.regs.get64 .rbx = BitVec.ofNat 64 (3 * g) := by reg_auto [h2bx]
    refine free_stepW (env := E2) hP hcf3 hws hpc3 hfr hsp3 (hdi3 ▸ hsB3) (by decide)
      fun st4 hpc4 hsp4 hcf4 hf4 hl4 hcs4 => ?_
    rw [hdi3] at hf4 hl4
    obtain ⟨pf4, -⟩ := PF.step hP pf3 hcf3.kept (by decide) htf.sB.nw htf.sB.fresh hN.rf.os.symm
      (fun g' h1 h2 => by rw [hw3 g' h1 h2, hw2 g' h1 h2, hw1 g' h1 h2]; exact htf.sD g' h1 h2) hf4
      (fun q h => h.elim (fun h => .inr h) fun h => .inl (ax_out hP hsp3 h)) hl4
    exact .done _ (.inr ⟨hpc4, hcf4, hsp4, (hcs4 .rbx rfl).trans hbx3, pf4⟩)
  · -- Not the last round: the round head with `r + 1`.
    ok_split yN_1 with ax bx sp r10 r12 r15 k1 k2 mm rg
    have hne : r ≠ lastOf m := fun h => NC7Conds.eq_f hc1.1
      (by rw [show (Sym.load 0 80 8).eval E = E.load 0 80 8 from rfl,
        show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, l80, l64, h])
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    refine .done _ (.inl ⟨hpc1, RF.of_eq hN.rf hd hm1.df (by reg_auto [htf.rsp]), by omega, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩)
    · show st1.data.regs.get64 .r10 = _
      reg_auto [l96]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hN.r14]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx]
      rfl
    · rw [show reg st1.data .r15 = _ from reg_of hm1 r15]
      rfl
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hN.rbp]
    · rw [hd, Nat.add_sub_cancel]
      exact hN.sat
    · rw [hd]
      exact hN.out

end

end X86.Pilot.NC7Steps20

end
