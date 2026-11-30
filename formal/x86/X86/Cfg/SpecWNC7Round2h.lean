module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round2h
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Spec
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
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round2h`

`h314` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round2h

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1
  X86.Pilot.NC7Round2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The round head**: the latch (round 0, `keep`), 533 (round 0, not `keep`), or `memset(C)` and θ's first `x`. -/
theorem h314W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) {g : Nat} {sP uP oP :
        BitVec 64} {r : Nat}
    (st : MachineState) (hH : H314 k m g sP uP oP r st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => N306 k m g sP uP oP r st' ∨ M533 k m g sP uP oP r st' ∨
      C327 k m g sP uP oP r 0 st') st := by
  have hP := hpre.toPre
  have htf := hH.rf.tf
  have hcf := htf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hrl := hH.rl
  have hl24 := NC7Steps20.last_le m
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 324)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l23 : E.load 0 23 1 = BitVec.ofNat 64 (keepB m).toNat :=
    (load_eqN (r := 0) rfl hmG (by decide)).trans (wordN1_of htf.keep)
  have hr10 : ((Sym.reg .r10).eval E).toNat = r := by
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r10 = _ from hH.r10, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsat0 : SAt m g sP (r - 1) st.data.dmem := hH.sat
  walk_leavesWX hp yH hwf
    (allWithin_box yH yH_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hH.pc hm [] as st1 hm1 hc1 hpc1
  · -- round 0, `keep`: the latch
    ok_split yH_0 with ax sp k1 k2 w80 w96 ww rg
    have hr0 : r = 0 := by
      have h0 := NC7Conds.zero_t hc1.2.1
      rwa [hr10] at h0
    have hkt : keepOf m = true := by
      have h := hc1.1
      change (!(SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)).eval E) = true at h
      have := keep_c l23 (c := false) (by simpa only [Bool.not_eq_true'] using h)
      simpa only [Bool.not_false] using this
    subst hr0
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 80) (104 - 80)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 80) (hi := 104) rfl (by unfold NoWrap; omega)
        (by decide)
    have hX1 : ∀ q, InRange (G m + BitVec.ofNat 64 80) (104 - 80) q → InRange (WB m) (WIN + 41712) q :=
      fun q h => fr_in0 hP h (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yH.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    refine .done _ (.inl ⟨hpc1, RF.step hP hH.rf hcf1 hsp1 hf1 (fun q h => .inl (hX1 q h)) (hm1.kept hwf)
      (notIn_fr2 hP (by decide) (by decide) (by decide)), Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hw1 80 (by decide), w80]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
      exact hH.r10
    · rw [hw1 96 (by decide), w96]
      all_goals exact add1_val hH.r10
    · refine ((show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_auto []).trans hH.r14).trans ?_
      simp only [atOf, hkt, ↓reduceIte]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hH.rbp]
    · exact SAt.keepF hP htf.sB hsat0 hf1 hX1
    · have h := OutAt.keepF hP hH.rf.oB hH.out hf1 hX1
      simp only [wrOf, hkt, ↓reduceIte] at h ⊢
      exact h
  · -- round 0, not `keep`: 533
    ok_split yH_0 with ax sp k1 k2 w80 w96 ww rg
    have hr0 : r = 0 := by
      have h0 := NC7Conds.zero_t hc1.2.1
      rwa [hr10] at h0
    have hkf : keepOf m = false := by
      have h := hc1.1
      change (!(SBool.cmp .eq .W8 (.load 0 23 1) (.lit 0)).eval E) = false at h
      have := keep_c l23 (c := true) (by simpa only [Bool.not_eq_false'] using h)
      simpa only [Bool.not_true] using this
    subst hr0
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 80) (104 - 80)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 80) (hi := 104) rfl (by unfold NoWrap; omega)
        (by decide)
    have hX1 : ∀ q, InRange (G m + BitVec.ofNat 64 80) (104 - 80) q → InRange (WB m) (WIN + 41712) q :=
      fun q h => fr_in0 hP h (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yH.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    refine .done _ (.inr (.inl ⟨hpc1, RF.step hP hH.rf hcf1 hsp1 hf1 (fun q h => .inl (hX1 q h)) (hm1.kept hwf)
      (notIn_fr2 hP (by decide) (by decide) (by decide)), Nat.zero_le _, hkf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · rw [hw1 80 (by decide), w80]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
      exact hH.r10
    · rw [hw1 96 (by decide), w96]
      all_goals exact add1_val hH.r10
    · show st1.data.regs.get64 .r10 = _
      reg_auto [hH.r10]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hH.r14]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hH.r12]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hH.rbp]
    · exact SAt.keepF hP htf.sB hsat0 hf1 hX1
    · have h := OutAt.keepF hP hH.rf.oB hH.out hf1 hX1
      simp only [wrOf, hkf, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  · -- round `r ≥ 1`: `memset(C)`, then θ's first `x`
    ok_split yH_1 with ax dx si di sp k1 k2 ra w80 w96 ww rg
    have hr1 : 1 ≤ r := by
      have h0 := NC7Conds.zero_f hc1.1
      rw [hr10] at h0
      omega
    have hfX := X86.Match.sameOutside_lim hm1 hwf ww (r := 0) (b := G m) (sz := 41720) rfl
      (by unfold NoWrap; omega) (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yH.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m := by reg_auto []
    have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 704 := by
      show st1.data.regs.get64 .rdi = _
      reg_auto []
    have hsi1 : reg st1.data .rsi = 0 := by rw [show reg st1.data .rsi = _ from reg_of hm1 si]; rfl
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 20480 := by
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx]; rfl
    have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
    have h80 : word st1.data.dmem (G m + BitVec.ofNat 64 80) = BitVec.ofNat 64 r := by
      rw [hw1 80 (by decide), w80]
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
      exact hH.r10
    have h96 : word st1.data.dmem (G m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (r + 1) := by
      rw [hw1 96 (by decide), w96]
      all_goals exact add1_val hH.r10
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
        (exfalso; revert hq; decide)
    refine mset_callW (E := E) hpre hms hws hcf1 hpc1 hsp1 hdi1 hsi1 hdx1 (by decide) (by decide)
      (by simp [wsOff, wsR, wsB, wsG, wsE, wsX]) fun st2 hpc2 hsp2 hcf2 hf2 hk2 hdf2 hcs hz => ?_
    have hf12 : SameOutside st.data.dmem st2.data.dmem (X314 m) := hfX.trans hf2
    have hX12 : ∀ q, X314 m q → InRange (WB m) (WIN + 41712) q := fun q h => x314_in hP h
    have hrf2 : RF m g sP uP oP st2.data := RF.step hP hH.rf hcf2 hsp2 hf12 (fun q h => .inl (hX12 q h))
      ((hm1.kept hwf).trans hk2) (x314_23 hP)
    have hcs2 : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q hq).trans (hrg q hq)
    -- At 324: θ's setup.
    have hsB2 := hrf2.tf.sB
    have hsG := s_frame hP hsB2
    have hsnw := hsB2.nw
    unfold NoWrap at hsnw
    obtain ⟨hmG2, -⟩ := mapG hP hcf2.kept
    have hmS2 := hsB2.map
    let E2 := Env.ofMachine st2.data [(G m, 41720), (sP, 102400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hr12 : st2.data.regs.get64 .r12 = sP := (hcs2 .r12 rfl).trans hH.r12
    have hm2 : Match E2 SS st2.data := by match_auto using [SS] [hsp2, hr12]
    have l88 : E2.load 0 88 8 = sP + BitVec.ofNat 64 20512 :=
      (load_eq (r := 0) rfl hmG2 (by decide)).trans (hcf2.word_at (by simp [wsR]))
    walk_leavesWX hp yC0 hwf2
      (allWithin_box yC0 yC0_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hpc2 hm2 [] as
          st3 hm3 hc3 hpc3
    ok_split yC0_0 with ax3 cx3 sp3 r123 k31 k32 mm3 rg3
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 mm3
    have hrg3 : ∀ q, calleeSaved q = true → st3.data.regs.get64 q = st2.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm3 k31 ?_; simp; done) | (refine reg_all hm3 k32 ?_; simp; done) |
        (rw [show st3.data.regs.get64 .r12 = _ from reg_of hm3 r123]
         exact ((eval_ptr rfl 0).trans (BitVec.add_zero _)).trans hr12.symm) |
        (exfalso; revert hq; decide)
    refine .done _ (.inr (.inr ⟨hpc3, ⟨RF.of_eq hrf2 hd3 hm3.df (by reg_auto [hsp2]), hr1, hrl, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_⟩))
    · rw [hd3, fw_mset hP hf2 (by decide) (by decide) (by decide)]
      exact h80
    · rw [hd3, fw_mset hP hf2 (by decide) (by decide) (by decide)]
      exact h96
    · exact ((hrg3 .r14 rfl).trans (hcs2 .r14 rfl)).trans hH.r14
    · rw [hd3]
      exact OutAt.keepF hP hH.rf.oB hH.out hf12 hX12
    · exact ((hrg3 .r12 rfl).trans (hcs2 .r12 rfl)).trans hH.r12
    · exact ((hrg3 .rbx rfl).trans (hcs2 .rbx rfl)).trans hH.rbx
    · exact ((hrg3 .r15 rfl).trans (hcs2 .r15 rfl)).trans hH.r15
    · exact ((hrg3 .rbp rfl).trans (hcs2 .rbp rfl)).trans hH.rbp
    · rw [show reg st3.data .rcx = _ from reg_of hm3 cx3]
      rfl
    · rw [show 20512 + 4096 * 0 = 20512 from rfl]
      show st3.data.regs.get64 .rax = _
      reg_auto [l88]
    · rw [hd3]
      exact SAt.keepF hP htf.sB hsat0 hf12 hX12
    · intro x' hx' z' hz' w hw
      simp only [Nat.not_lt_zero, and_false, or_false, ↓reduceIte]
      rw [hd3, show 704 + 4096 * x' + 64 * z' + 8 * w = 704 + (4096 * x' + 64 * z' + 8 * w) by omega]
      exact hz _ (by omega)

end

end X86.Pilot.NC7Round2h

end
