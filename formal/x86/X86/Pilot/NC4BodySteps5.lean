module

public import X86.Pilot.NC4BodySteps4
public import X86.Pilot.NC4Steps2

/-!
# `skip::sums`' fold body (`New_call_4`), stage 1: `extended` zeroed

Back from `Layer::state` (110): the block's slice stored, the weights' words loaded, `memset` of `extended` (frame
6752, 51840 bytes), back at 117 (`lstep`).
-/

namespace X86.Pilot.NC4BodySteps5

open X86.Sym X86.Cfg X86.Code.F.New_call_4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyWalks1 X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps2

@[expose] public section

section
variable [Host]

/-- **`memset` of `extended`**: from 110 to 117. -/
theorem lstep {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP1 m) {i j : Nat} (st : MachineState) (hR : R110 k c m i j st) :
    Eventually (step1 Host.exe) (M117 k c m i j) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hR.bk
  have hI := hB.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmC := hb.fMap.of_kept hk
  have hc8 := rdW hpre hle hI.dn.frame hb.fNw hb.fK hb.fO (o := 8) (by decide)
  have nC := hb.fNw
  have aC := hb.fK
  rw [NoWrap] at hnF hnS nC
  unfold Apart at aC
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (fcP m, 40)] (fun _ => 0) (Host.addrOf (k + 117)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SL st.data := by
    have h0 : Match E (init [92032, 56, 40] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40)]) st.data := by
      match_auto [hI.rsp, hI.fx.rbp]
    exact (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withAlias
      (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)
  ok_split wL_ok with hc hdi hsi hdx h13 hkp h136 hww hrg
  unfold kp at hkp
  walk_leaves hp wL hwf hR.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrdi : st1.data.regs.get64 .rdi = F m + BitVec.ofNat 64 6752 := by reg_auto []
  have hdst : Memset.dst st1.data = F m + BitVec.ofNat 64 6752 := hrdi
  have hlen : Memset.len st1.data = 51840 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hz := zoneP hpre
  have hP : Memset.Pre st1.data := by
    pre_auto hk1 [hdst, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      (F m).toNat + 6752 ≤ p.toNat ∧ p.toNat < (F m).toNat + 58592 ∨
        (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := fun p h => by
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · rw [inRange_iff (by rw [f_add hpre (by omega)]; omega), f_add hpre (by omega)] at h; omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega
  have hXb : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Bw m p := fun p h => by have := hX p h; unfold Bw Lo Cs; omega
  refine CallFrame.step (env := E) hF1.cf hpc1 hms hP (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hXb p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hf2 : SameOutside st.data.dmem st2.data.dmem
      (fun p => limF m [(0, 24, 32), (0, 136, 144)] p ∨ (InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨
        InRange (Memset.zone st1.data) 40 p)) := (hf1.trans hq.2.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hw : ∀ o, (144 ≤ o ∧ o + 8 ≤ 6752 ∨ 58592 ≤ o ∧ o + 8 ≤ 92032 ∨ 40 ≤ o ∧ o + 8 ≤ 136) →
      fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => fw_keep hpre hf2 (by omega) fun p hp => by
    rcases hp with ⟨q, hq, a, b⟩ | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at a b <;> omega
    · have := hX p hp; omega
  have hW136 : fw m st2.data.dmem 136 = blkT m j := by
    rw [fw_keep hpre hq.2.2.1 (by omega) fun p hp => by have := hX p hp; omega]
    unfold fw
    rw [hm1.word hwf (r := 0) (sz := 92032) (by rw [hrg]; rfl) rfl (o := 136) (by decide), h136]
    exact hR.rax
  refine ⟨hpc2, bk_keep hpre hB hf2 (fun p hp => hp.elim (limF_bw g1 (by decide) (by decide) (by decide)
    (by decide) p) (hXb p)) (rsp_back hsp1 hsp2) (by rw [hcs2 .r12 rfl]; reg_auto [hI.r12])
    (by rw [hcs2 .rbp rfl]; exact hrbp1) (hcf2.df.trans hI.fx.cf.df.symm) hk2, ?_,
    (hw 64 (by omega)).trans hR.w64, (hw 72 (by omega)).trans hR.w72, hW136,
    fun t' ht' x hx => (hw _ (by omega)).trans (hR.rows t' ht' x hx), fun w hw' => ?_⟩
  · rw [hcs2 .r13 rfl, reg_of hm1 h13, show (Sym.load 2 8 8).eval E = E.load 2 8 8 from rfl,
      load_eq rfl hmC (by decide), hc8]; rfl
  · have hmA : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := by
      rw [hdst, hlen]; mapped_auto hk2
    have hb0 : Memset.byte st1.data = 0 := by
      unfold Memset.byte reg; rw [reg_of hm1 hsi, show (Sym.lit 0).eval E = 0 from rfl]; decide
    have hz0 := hq.1
    rw [hb0] at hz0
    have h0 := word_zero_of (o := 8 * w) hz0 hmA (by rw [hlen]; omega)
    rw [hdst, BitVec.add_assoc, ← BitVec.ofNat_add] at h0
    exact h0

end

end

end X86.Pilot.NC4BodySteps5
