module

public import X86.Cfg.SpecWNC3A

/-!
# `product::polynomial`'s pool task, every step's writes confined: `memset`, `block`, the output

The pilot's `astep`, `mstep`, `bstep`, `nstep` over `wstepX Alloc.Reg (Wt m)`: `memset` the fresh block and its stack
(`hWs`), `block` nothing, the last walk slot `i` (`covO`).
-/

namespace X86.Pilot.NC3Zero

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Back from `posix_memalign`**: the sums zeroed by `memset`. -/
theorem astepW {k : Nat} (hp : Placed code k) (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt
    Memset.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {sp : BitVec 64} (st : MachineState)
    (hA : A43 k c m i d0 sp st) : Eventually (wstepX Alloc.Reg (Wt m)) (A52 k c m i d0 sp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 52)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SQ st.data := by match_auto using [SQ, fr] [hI.rsp, hI.fx.rbp]
  have hl : E.load 0 10984 8 = BitVec.ofNat 64 sp.toNat := by
    rw [load_eq (r := 0) rfl hmF (by decide)]
    exact hA.slot.trans (toN sp)
  have hsp0 : sp.toNat ≠ 0 := fun h => hA.nb.ne (BitVec.eq_of_toNat_eq h)
  have hspl := sp.isLt
  walk_openWX hp wA hwf
    (allWithin_box wA wA_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hA.pc hm [hl, andZ] [hsp0,
        hspl] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      0)) = true at h
    rw [eax0 hA.rax] at h
    exact absurd h (by simp)
  ok_split wA_ok with hc hdi hsi hdx hkp hs80 hww hrg
  unfold kp at hkp
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32), (0, 80, 88)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hdst : Memset.dst st1.data = sp := by
    unfold Memset.dst reg; rw [reg_of hm1 hdi]; exact hl.trans (toN sp).symm
  have hlen : Memset.len st1.data = 49152 := by
    unfold Memset.len reg; rw [reg_of hm1 hdx]; rfl
  have hz := zoneP hpre
  have hzone : Memset.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memset.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have k0 := hpre.kNw
  unfold NoWrap KN at k0
  have hmz0 : Mapped d0 (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 :=
    (mapped_sub hpre.kMap hpre.kNw (by rw [hz]; omega_only [g1]) (by rw [hz]; unfold KN; omega_only [g1, g2, g3, g4]))
      |>.of_kept hI.k0
  have hnz : NoWrap (F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40) 48 := by
    unfold NoWrap; rw [hz]; omega_only [g1, g2, g3, g4, g5]
  have hP : Memset.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hdf1⟩
    · rw [hdst, hlen]; exact hA.nb.map.of_kept hk1
    · rw [hdst, hlen]; exact hA.nb.nw
    · rw [hzone]; exact hmz0.of_kept (hI.kd.trans hk1)
    · rw [hzone]; exact hnz
    · rw [hdst, hlen, hzone]
      exact fresh_apart hA.nb.fresh hA.nb.nw hmz0 (by decide) (by decide)
    · rw [hsp1, f_add hpre (by decide)]; omega_only [g0]
  have hX : ∀ p, InRange (Memset.dst st1.data) (Memset.len st1.data) p ∨ InRange (Memset.zone st1.data) 40 p →
      Z m d0 p ∧ (Lo m p → p.toNat < (F m).toNat + 72 ∨ (F m).toNat + 80 ≤ p.toNat) := by
    intro p h
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := in_off h
      have h0 := hA.nb.fresh j hj
      exact ⟨.inr (.inr h0), fun hl => absurd h0 (stk_some hpre hI.k0 hl)⟩
    · rw [inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
      exact ⟨.inl ⟨⟨by omega_only [h, g1], by omega_only [h, g1]⟩, by unfold Cs; omega_only [h, g1]⟩,
        fun _ => by omega_only [h, g1]⟩
  have hWs : ∀ p, Memset.Wt st1.data p → Wt m p := by
    rintro p (h | h)
    · rw [hdst, hlen] at h
      obtain ⟨j, hj, rfl⟩ := in_off h
      exact .inr (.inr (NC15Model.none_back hI.k0 (hA.nb.fresh j hj)))
    · rw [hzone, inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
      exact .inr (.inl (inRange_of_nat (by unfold KN; omega_only [g5]) (by omega_only [h, g1])
        (by unfold KN; omega_only [h, g1, g2, g3, g4])))
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hms hP hWs (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoidZ hpre hI.k0 fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hw80 : fw m st1.data.dmem 80 = sp := by
    rw [show fw m st1.data.dmem 80 = _ from hm1.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl
      (show 80 + 8 ≤ 35584 by decide), hs80]
    exact hl.trans (toN sp).symm
  refine ⟨hpc2, it_keep hpre hI (hf1.trans hq.2.2.1) (fun q h => h.elim (fun h => .inl (hX1 q h))
      fun h => (hX q h).1) (fun q h hl => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h)
      fun h => (hX q h).2 hl) (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1)
      (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    (fw_keep hpre hq.2.2.1 (by decide) fun p hp => ?_).trans hw80,
    ⟨nb_kept hA.nb hk2, hA.al, fun w hw => ?_⟩⟩
  · rcases (hX p hp).1 with ⟨hl, -⟩ | hx | hx
    · rcases hp with h | h
      · obtain ⟨j, hj, rfl⟩ := in_off (by rw [hdst, hlen] at h; exact h)
        exact absurd (hA.nb.fresh j hj) (stk_some hpre hI.k0 hl)
      · rw [hzone, inRange_iff (by rw [hz]; omega_only [g1, g2, g3, g4, g5]), hz] at h
        omega_only [h, g1]
    · have bw := base_nw (self := ‹AllocModel›)
      have gK := hpre.gK
      unfold Apart KN at gK
      unfold NoWrap at bw
      rw [inRange_iff bw] at hx
      omega_only [hx, gK, g1, g2, g3, g4]
    · by_cases hc : (F m).toNat + 80 ≤ p.toNat ∧ p.toNat < (F m).toNat + 88
      · exact absurd hx (stk_some hpre hI.k0 ⟨by omega_only [hc, g1], by omega_only [hc]⟩)
      · omega_only [hc]
  · have hmA : Mapped st2.data.dmem (Memset.dst st1.data) (Memset.len st1.data) := by
      rw [hdst, hlen]; exact hA.nb.map.of_kept hk2
    have hb : Memset.byte st1.data = 0 := by
      unfold Memset.byte reg; rw [reg_of hm1 hsi, show (Sym.lit 0).eval E = 0 from rfl]; decide
    have hz0 := hq.1
    rw [hb] at hz0
    have h0 := word_zero_of (o := 8 * w) hz0 hmA (by rw [hlen]; omega_only [hw])
    rw [hdst] at h0
    exact h0

end

end

end X86.Pilot.NC3Zero

namespace X86.Pilot.NC3Block

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Back from `memset`**: `block(i, n_tasks, blocks)`. -/
theorem mstepW {k : Nat} (hp : Placed code k) (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt
    Block.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {sp : BitVec 64} (st : MachineState)
    (hA : A52 k c m i d0 sp st) : Eventually (wstepX Alloc.Reg (Wt m)) (A58 k c m i d0 sp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF0⟩ := mapF hpre hk
  obtain ⟨hmS, hnS0⟩ := mapSA hpre hk
  have hmN := hpre.nMap.of_kept hk
  have hmB := hpre.bMap.of_kept hk
  have hnF : (F m).toNat + 35584 ≤ 2 ^ 64 := hnF0
  have n0 := hpre.nNw
  have b0 := hpre.bNw
  have k0 := hpre.kNw
  have nK := hpre.nK
  have bK := hpre.bK
  have nb := hpre.nb
  unfold NoWrap at n0 b0 k0
  unfold Apart at nK bK nb
  unfold KN at k0 nK bK
  have hl128 : (Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 58)).toBitVec).load 0 128 8 = nP m := by
    rw [load_eq (r := 0) rfl hmF (by decide)]; exact hI.fx.c128
  have hl120 : (Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 58)).toBitVec).load 0 120 8 = bP m := by
    rw [load_eq (r := 0) rfl hmF (by decide)]; exact hI.fx.c120
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmF, hnF0⟩, ⟨hmS, hnS0⟩, ⟨hmN, hpre.nNw⟩, ⟨hmB, hpre.bNw⟩] [g1, g2, g3, g4, nK, bK, nb]
  have hm : Match E SM st.data := by match_auto using [SM, fr] [hI.rsp, hI.fx.rbp, hl128, hl120]
  ok_split wM_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leavesWX hp wM hwf
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hA.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hnw := rdI hpre hI hpre.nMap hpre.nNw hpre.nK hpre.nO hpre.gN (o := 0) (by decide)
  have hbw := rdI hpre hI hpre.bMap hpre.bNw hpre.bK hpre.bO hpre.gB (o := 0) (by decide)
  rw [BitVec.add_zero] at hnw hbw
  have hrsi : st1.data.regs.get64 .rsi = nV m := by
    rw [reg_of hm1 hsi, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, hnw]; rfl
  have hrdx : st1.data.regs.get64 .rdx = bV m := by
    rw [reg_of hm1 hdx, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmB (by decide),
      BitVec.add_zero, hbw]; rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 i := by
    rw [reg_of hm1 hdi, show (Sym.load 0 72 8).eval E = E.load 0 72 8 from rfl, load_eq rfl hmF (by decide)]
    exact hI.w72
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; exact hpre.bPos, ?_, ?_⟩
    · rw [hsp1]
      exact (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [f_add hpre (by decide)]; omega_only [])
        (by rw [f_add hpre (by decide)]; omega_only [])).of_kept hk1
    · rw [NoWrap, hsp1, f_add hpre (by decide)]; omega_only [hnF]
  refine CallFrame.stepWX (env := E) hF1.cf hpc1 hbl hP (fun _ h => h.elim) (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) := fun p _ => by rw [hd2]
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans (by rw [hd2]; exact Kept.refl _)
  have hf12 := hf1.trans hf2
  refine ⟨hpc2, it_keep hpre hI hf12 (fun q h => h.elim (fun h => .inl (hX1 q h)) False.elim)
      (fun q h _ => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h) False.elim)
      (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1)
      (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    (fw_keep hpre hf12 (by decide) fun p hp => hp.elim (fun h => limF_av (lo := 80) (hi := 88) (by decide) p h)
      False.elim).trans hA.w80,
    sums_keep hA.sums hf12 (fun p hp => hp.elim (fun h => stk_some hpre hI.k0 (hX1 p h).1) False.elim) hk2,
    by rw [hax, hrsi, hrdi, hrdx]; rfl, by rw [hdx2, hrsi, hrdi, hrdx]; rfl⟩

/-- **Back from `block`**: the first task's head, or the fold's end for an empty block. -/
theorem bstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {sp : BitVec 64} (st : MachineState) (hA : A58 k c m i d0 sp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => T67 k c m i (loN m i) d0 sp 0 8 st' ∨ A385 k c m i d0 sp 0 8 st')
        st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SB st.data := by match_auto using [SB, fr] [hI.rsp, hI.fx.rbp]
  ok_split wB_ok with f0 r150 kp0 w560 w640 w1440 ww0 f1 r151 rcx1 kp1 w561 w641 w1441 ww1 rg0 rg1
  unfold kp at kp0 kp1
  have hrax := hA.rax
  have hrdx := hA.rdx
  have common : ∀ (st' : MachineState) {S : SState}, Match E S st'.data → frOk S = true →
      S.reg .r15 = some (.lit 0) →
      ([Reg64.rbx, .r12, .r13, .r14].all fun q => S.reg q == some (.reg q)) = true →
      writesWithin S [(0, 56, 72), (0, 144, 152)] = true → S.regions = [35584, 56] →
      loadSym S.mem 0 56 8 = .lit 8 → loadSym S.mem 0 64 8 = .lit 0 → loadSym S.mem 0 144 8 = .reg .rdx →
      It c m i d0 st' ∧ st'.data.regs.get64 .r15 = 0 ∧ fw m st'.data.dmem 56 = 8 ∧ fw m st'.data.dmem 64 = 0 ∧
        fw m st'.data.dmem 80 = sp ∧ fw m st'.data.dmem 144 = hiV m i ∧
        Sums c m i 0 d0 st'.data.dmem sp := by
    intro st' S hm' hf hr15 hkp hww hrg h56 h64 h144
    unfold frOk at hf
    ok_split hf with hsp hbp
    have hf1 := frW hm' hwf hww rfl (by decide)
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hX1 : ∀ p, limF m [(0, 56, 72), (0, 144, 152)] p → Lo m p ∧ Cs m p := fun p hp =>
      ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' hkp hq
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym S.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
    refine ⟨it_keep hpre hI hf1 (fun q h => .inl (hX1 q h))
      (fun q h _ => limF_av (lo := 72) (hi := 80) (by decide) q h) ((reg_of hm' hsp).trans (eval_ptr rfl 32))
      ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1, reg_of hm' hr15,
      by rw [hW 56 (by decide), h56]; rfl, by rw [hW 64 (by decide), h64]; rfl,
      (fw_keep hpre hf1 (by decide) fun p hp => limF_av (lo := 80) (hi := 88) (by decide) p hp).trans hA.w80,
      by rw [hW 144 (by decide), h144]; exact hrdx,
      sums_keep hA.sums hf1 (fun p hp => stk_some hpre hI.k0 (hX1 p hp).1) hk1⟩
  walk_leavesWX hp wB hwf
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 35584) rfl (by decide) (covF hpre)) hA.pc hm []
  · -- An empty block.
    have hes : hiN m i ≤ loN m i := by unfold hiN loN; leaf_nat hc [hrax, hrdx]
    obtain ⟨hI', h15, h56, h64, h80, -, hS⟩ := common st' hm' f0 r150 kp0 ww0 rg0 w560
      w640 w1440
    refine .done _ (.inr ⟨hpc', hI', h15, h56, h64, h80, by rw [Nat.sub_eq_zero_of_le hes]; exact hS,
      .inl ⟨hes, rfl, rfl⟩⟩)
  · -- The first task.
    have hlt : loN m i < hiN m i := by unfold hiN loN; leaf_nat hc [hrax, hrdx]
    obtain ⟨hI', h15, h56, h64, h80, h144, hS⟩ := common st' hm' f1 r151 kp1 ww1 rg1 w561
      w641 w1441
    refine .done _ (.inl ⟨hpc', hI', Nat.le_refl _, hlt, ?_, h15, h56, h64, h80, h144,
      by rw [Nat.sub_self]; exact hS, .inl ⟨rfl, rfl⟩⟩)
    rw [reg_of hm' rcx1, show (Sym.reg .rax).eval E = st.data.regs.get64 .rax from rfl, hrax]
    exact toN _

end

end

end X86.Pilot.NC3Block

namespace X86.Pilot.NC3Out

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The fold's end**: `out[i]` written, then the next item's head or the exit. -/
theorem nstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {sp bc bp : BitVec 64} (st : MachineState) (hA : A385 k c m i d0 sp bc bp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H36 k c m (i + 1) st' ∨ X403 k c m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hge := hI.ge
  have hlt := hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF0⟩ := mapF hpre hk
  obtain ⟨hmS, hnS0⟩ := mapSA hpre hk
  have hmO := slot_map hpre hge hlt hk
  have hnO := slot_nw hpre hge hlt
  obtain ⟨si1, si2, si3⟩ := slot_nat hpre hge hlt
  have oK := hpre.oK
  unfold Apart KN at oK
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (slotA m i, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF0⟩, ⟨hmS, hnS0⟩, ⟨hmO, hnO⟩] [g1, g2, g3, g4, si1, si2, si3, oK]
  have hl : ∀ o, o + 8 ≤ 35584 → E.load 0 o 8 = fw m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmF ho
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 i := (hl 72 (by decide)).trans hI.w72
  have hl112 : E.load 0 112 8 = outB m := (hl 112 (by decide)).trans hI.fx.c112
  have hm0 : Match E (fr [48]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  have hm : Match E SN st.data := hm0.withAlias (by
    rw [Env.base_eq (b := slotA m i) (n := 48) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    show BinOp.apply .add .W64 (E.load 0 112 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 72 8)
      (BinOp.apply .mul .W64 (E.load 0 72 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [hl112, hl72, slot_val]
    rfl)
  ok_split wN_ok with f0 kp0 s72 s0 s8 s16 s24 s32 s40 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hi64 : i + 1 < 2 ^ 64 := by
    have he : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    unfold eOf at hlt; omega_only [he, hlt]
  have hl136 : E.load 0 136 8 = BitVec.ofNat 64 (eOf m) :=
    (hl 136 (by decide)).trans (hI.fx.c136.trans (toN _))
  have common : ∀ st' : MachineState, Match E wN.S0 st'.data →
      Fx m st' ∧ rspOf st'.data = F m + BitVec.ofNat 64 32 ∧ fw m st'.data.dmem 72 = BitVec.ofNat 64 (i + 1) ∧
        Dn c m (i + 1) st'.data.dmem ∧ Kept m.dmem st'.data.dmem := by
    intro st' hm'
    have hf := (hm'.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact (Or.inl ⟨h1, h2⟩ : ((F m).toNat + 72 ≤ q.toNat ∧ q.toNat < (F m).toNat + 80) ∨
          ((slotA m i).toNat ≤ q.toNat ∧ q.toNat < (slotA m i).toNat + 48))
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inr ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hW2 : ∀ o, o + 8 ≤ 48 → word st'.data.dmem (slotA m i + BitVec.ofNat 64 o) =
        (loadSym wN.S0.mem 2 o 8).eval E := fun o ho => hm'.word hwf (r := 2) (sz := 48) (by rw [rg0]; rfl) rfl ho
    have hW0 : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym wN.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [rg0]; rfl) rfl ho
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' kp0 hq
    have hdn := dn_next hpre hA hf (fun q h => h) hk1
      (by rw [show slotA m i = slotA m i + BitVec.ofNat 64 0 from (BitVec.add_zero _).symm, hW2 0 (by decide), s0]
          exact (hl 64 (by decide)).trans hA.w64)
      (by rw [hW2 8 (by decide), s8]; exact (hl 56 (by decide)).trans hA.w56)
      (by rw [hW2 16 (by decide), s16]; exact hA.r15)
      (by rw [hW2 24 (by decide), s24]; rfl)
      (by rw [hW2 32 (by decide), s32]; exact (hl 80 (by decide)).trans hA.w80)
      (by rw [hW2 40 (by decide), s40]; rfl)
    have hF := fx_keepO hpre hI.fx hf (fun q h => by
        rcases h with h | h
        · exact .inl ⟨⟨by omega, by omega⟩, by unfold Cs; omega⟩
        · exact .inr fun h' => by omega)
      ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1
    refine ⟨hF, (reg_of hm' hsp).trans (eval_ptr rfl 32), ?_, hdn, hk.trans hk1⟩
    rw [hW0 72 (by decide), s72]
    show BinOp.apply .add .W64 (E.load 0 72 8) (BitVec.ofNat 64 1) = _
    rw [hl72, addN]
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  walk_leavesWX hp wN hwf
    (NC15Model.cov2 wN wN_w rfl rfl (covF hpre) (covO hpre hge hlt)) hA.pc hm []
  · -- The next item.
    have hne : i + 1 ≠ eOf m := by leaf_nat hc [hl72, hl136, addN, eqN]
    obtain ⟨hF, hrsp, h72, hdn, hk0⟩ := common st' hm'
    exact .done _ (.inl ⟨hpc', Nat.le_trans hge (Nat.le_succ _), by omega, hrsp, hF, h72, hdn, hk0, Kept.refl _,
      SameOutside.refl _ _⟩)
  · -- The exit.
    have heq : i + 1 = eOf m := by leaf_nat hc [hl72, hl136, addN, eqN]
    obtain ⟨hF, hrsp, -, hdn, -⟩ := common st' hm'
    exact .done _ (.inr ⟨hpc', hrsp, hF.rbp, hF.cf, heq ▸ hdn⟩)

end

end

end X86.Pilot.NC3Out
