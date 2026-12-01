module

public import X86.Pilot.RVKcLvDefs
public import X86.Pilot.RVKcStepA
public meta import X86.Code.F.Keccak_replay_keccak_72c08093
public meta import X86.Sym

/-!
# `keccak::replay_keccak` with the registry kept: before the loop

`s43Lv`, `s48Lv`: `RVKc.s43`, `RVKc.s48` carrying `Lv` (`skip_samples` by `lvSks`, `next_scalar` by `lvNs`).
-/

namespace X86.Pilot.RVKc

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RVKcWalks X86.Code.F.Keccak_replay_keccak_72c08093
open X86.Pilot.RVKcLv

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from the first grind**, the registry carried. -/
theorem s43Lv {k : Nat} (hp : Placed code k) (hss : Spec (Labels.label sksL) SkipSamples.Pre RVSkipS.Post2)
    {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hB : Back k m 43 (grindCheck (zOf m) (gb0 m) (x0 m)) (hd1 (pOf m) (sbOf m) (depOf m)) (RA m)
      (decide (gb0 m = 0)) st) (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => RetLv m st' ∨ ∃ x, At k m 48 x (K48 m) (RA m) st' ∧ Lv m st'.data.dmem) st := by
  have hwf := E1_wf hpre hB.b (Host.addrOf (k + 48)).toBitVec
  have hm := E1_match hB.b (Host.addrOf (k + 48)).toBitVec
  have hok := w43_ok
  simp only [errCall, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hret, hkax⟩, hcall⟩, hkp⟩, hsi⟩ := hok
  refine walk_then hp w43 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl
    ⟨errLeaf hpre hB hm' hret hkax hpc' hc'.1, lv_ret hpre hB.b hm' hret hlv⟩), fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  obtain ⟨x, hx⟩ := back_ok hB hc1.1
  obtain ⟨hMx, -⟩ := hB.ok x hx
  obtain ⟨hf1, hk1, hdi1, hsp1, hdf1⟩ := callFacts hpre hB.b hm1 hcall
  have hM1 := hMx.slot hpre hf1 hk1
  have hcs : ∀ q ∈ allCs, reg st1.data q = reg st.data q := fun q hq => reg_all hm1 hkp hq
  have hc : SkipSamples.cntOf st1.data = sbOf m + 5 := by
    unfold SkipSamples.cntOf
    rw [show st1.data.regs.get64 .rsi = _ from reg_of hm1 hsi,
      show (Sym.reg .r13).eval (E1 m st.data (Host.addrOf (k + 48)).toBitVec) = reg st.data .r13 from rfl,
      hB.regs.2.1, segB_eq, r13_tab _ (seg_le _), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := (rbp_tab _ (seg_le (depOf m))).2; show _ < 2 ^ 64; omega)]
    rfl
  refine call_leaf hpc1 hss (sksPre hpre hM1 hdi1 hsp1 (hdf1.trans (hB.b.df.trans hpre.stk.df)))
    fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨(skip (sbOf m + 5) x.1, x.2), ?_,
      hlv.call hpre hf1 (lvSks hpre hdi1 hsp1 hq)⟩)
  obtain ⟨hM2, hg2, hxc, hsv⟩ := sksStep hpre hM1 hdi1 hsp1 hc (by omega) hq
  exact ⟨hpc2, ptb_call hpre hB.b hf1 hk1 hsp1 hdf1 (hcs .rbx (by simp [allCs])) hxc hsv hsp2,
    by rw [hB.run, hx]; rfl, hB.regs.call hcs hsv, hM2, hg2⟩

/-- **After `skip_samples`**, the registry carried: with more than one segment `next_scalar`, else the loop's
head. -/
theorem s48Lv {k : Nat} (hp : Placed code k) (hns : Spec (Labels.label nsL) NextScalar.Pre NextScalar.Post)
    {m : MachineData} (hpre : Pre m) (hsh : ShOk m) {x : TS} {st : MachineState} (hA : At k m 48 x (K48 m) (RA m) st)
    (hlv : Lv m st.data.dmem) :
    Eventually stepX (fun st' => (Hd k m (depOf m) st' ∧ Lv m st'.data.dmem) ∨
      (BackN k m 54 (nextScalar (zOf m) x) (body (pOf m) (depOf m)) (RB m) st' ∧ Lv m st'.data.dmem)) st := by
  have hwf := E1_wf hpre hA.b (Host.addrOf (k + 54)).toBitVec
  have hm := E1_match hA.b (Host.addrOf (k + 54)).toBitVec
  ok_split w48_ok with asp a12 a13 akp amem bsi bdi bsp b13 bkp bret bww brg
  have hdep := hpre.dep
  refine walk_then hp w48 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc', hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hbig : 12 < depOf m := by
      have h := hc'.1
      dsimp only at h
      rw [big_eval, show (E1 m st.data _).regs .r15 = reg st.data .r15 from rfl, hA.regs.2.2.2.1] at h
      exact of_decide_eq_true h
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf amem
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r14, .r15], reg st'.data q = reg st.data q := fun q hq => reg_all hm' akp hq
    refine ⟨⟨Nat.pos_of_ne_zero hdep, Nat.le_refl _, x, hpc', ⟨(hcs .rbx (by simp)).trans hA.b.rbx,
      (reg_of hm' asp).trans (eval_ptr rfl 8), by rw [hd]; exact hA.b.words, hm'.df.trans hA.b.df,
      by rw [hd]; exact hA.b.fr, by rw [hd]; exact hA.b.ko⟩, ?_, ?_, by rw [hd]; exact hA.mem,
      by rw [hd]; exact hA.gnd⟩, hlv.eq hd⟩
    · rw [hA.run]
      unfold K48
      simp only [show (pOf m).segs = 24 / depOf m from rfl,
          show ¬1 < 24 / depOf m from fun h => (seg_iff hdep).mp h hbig, ↓reduceIte]
    · obtain ⟨r12, r13, r14, r15, rbp⟩ := hA.regs
      refine rl_entry hsh ((reg_of hm' a12).trans ?_) ((reg_of hm' a13).trans r15)
        ((hcs .r14 (by simp)).trans r14) ((hcs .r15 (by simp)).trans r15)
      show BinOp.apply .add .W64 _ (BinOp.apply .sub .W64 (reg st.data .r12) (reg st.data .rbp)) = _
      rw [r12, rbp]
      rfl
  · have hsmall : ¬12 < depOf m := by
      have h := hc1.1
      dsimp only at h
      rw [big_eval, show (E1 m st.data _).regs .r15 = reg st.data .r15 from rfl, hA.regs.2.2.2.1] at h
      intro h'
      rw [decide_eq_true (show 12 < (reg m .rdx).toNat from h')] at h
      exact absurd h (by decide)
    have hf1 := slot_of hpre hA.b hm1 bww
    have hk1 := hm1.kept hwf
    have hM1 := hA.mem.slot hpre hf1 hk1
    have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 bsi).trans hA.b.rbx
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 8 := (reg_of hm1 bdi).trans (eval_ptr rfl 8)
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 bsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hA.b.df.trans hpre.stk.df)
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [hf1.word fun i hi h => self_notW hpre (by omega) (by omega) (slot_W hpre h)]
      exact hA.gnd
    refine call_leaf hpc1 hns (nsPre hpre hM1 hg1 hsi1 hdi1 hsp1 hdf1) fun st2 hpc2 hsp2 hq => .done _ (.inr
      ⟨?_, hlv.call hpre hf1 (lvNs hpre hsi1 hdi1 hsp1 hq)⟩)
    obtain ⟨hok, herr, hg2, hxc, hsv⟩ := nsStep hpre hM1 hg1 hsi1 hdi1 hsp1 hq
    have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 bkp hq
    obtain ⟨r12, r13, r14, r15, rbp⟩ := hA.regs
    refine ⟨hpc2, ptb_call hpre hA.b hf1 hk1 hsp1 hm1.df (hcs .rbx (by simp)) hxc hsv hsp2, ?_,
      ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans r12), (hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans r14),
        (hsv.1 .r15 rfl).trans ((hcs .r15 (by simp)).trans r15),
            (hsv.1 .rbp rfl).trans ((hcs .rbp (by simp)).trans rbp),
        (hsv.1 .r13 rfl).trans ((reg_of hm1 b13).trans (eval_ptr rfl 8))⟩,
      fun y hy => ?_, fun e he => ?_⟩
    · rw [hA.run]
      unfold K48
      simp only [show (pOf m).segs = 24 / depOf m from rfl, show 1 < 24 / depOf m from (seg_iff hdep).mpr hsmall,
        ↓reduceIte]
    · by_cases hlt : x.2 < lenN m
      · obtain ⟨h0, hn, hM⟩ := hok hlt
        have hn' : nextScalar (zOf m) x = _ := hn
        rw [hn'] at hy
        cases hy
        exact ⟨h0, hM, hg2⟩
      · have hn' : nextScalar (zOf m) x = _ := (herr (by omega)).2.2
        rw [hn'] at hy
        cases hy
    · by_cases hlt : x.2 < lenN m
      · have hn' : nextScalar (zOf m) x = _ := (hok hlt).2.1
        rw [hn'] at he
        cases he
      · obtain ⟨h1, h2, hn⟩ := herr (by omega)
        have hn' : nextScalar (zOf m) x = _ := hn
        rw [hn'] at he
        cases he
        refine ⟨h1, ?_⟩
        rw [show B m + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 by
          rw [BitVec.add_assoc]; rfl]
        exact h2

end

end X86.Pilot.RVKc
