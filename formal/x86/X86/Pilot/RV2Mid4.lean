module

public import X86.Pilot.RV2Mid3
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: a level below the last, its end

`s133`: back from `merkle_paths`, its error to the queries' `free` and the exit (`At178`), or the queries freed
(`A139`);
a zero capacity refuted by the count. `s139`: the next level's head (`Hd`), the last exit refuted below the last level.
`freeWords`: frame words through the queries' `free`; `Mem.self`: the replay's memory from the transcript's bytes.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

/-- Frame words through the queries' `free`. -/
theorem freeWords {m : MachineData} (hpre : Pre m) {d1 d2 : MachineData} (hsp : rspOf d1 = B m) {q : BitVec 64}
    {qs : List (BitVec 64)} (hq : QB m q qs d1.dmem) (hdi : reg d1 .rdi = q)
    (hp : FreePost d1 d2) {t : List (Nat × BitVec 64)} (hok : offOk t = true) (hw : WordsAt d1.dmem (B m) t) :
    WordsAt d2.dmem (B m) t := by
  obtain ⟨-, hp2⟩ := hp
  rw [hdi] at hp2
  obtain ⟨-, -, -, hfr2, -⟩ := hp2 (8 * qs.length) hq.live hq.nz
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have h1128 := sp_B hpre hsp
  have hwin : (win d1).toNat = (rspOf m).toNat - 272 - stack := by
    show (rspOf d1 - BitVec.ofNat 64 stack).toNat = _; rw [win_e hpre hsp (by omega)]
  have hBm := (B_ok hpre (Kept.refl m.dmem)).1
  have g := wG hpre.stk
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at g
  unfold NoWrap at b0
  exact hw.keep hfr2 fun p hp i hi h => by
    have hpa := List.all_eq_true.mp hok p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpa
    have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 := by omega
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 272 + p.1 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho, hi]), hB,
        Nat.add_assoc]
    rcases h with h | h | h
    · obtain ⟨j, hj, he⟩ := in_split h
      have h1 := hBm (p.1 + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, he, hq.fr j hj] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff base_nw, e] at h
      omega_only [h, g, hW, h0, w0, ho, hi, b0]
    · rw [inRange_iff (by rw [hwin]; omega_only [h0, w0, hW]), hwin, e] at h
      omega_only [h, ho, hi, h0]

omit [XHostV] in
/-- **The replay's memory from the transcript's bytes** and the point's frame. -/
theorem Mem.self {m : MachineData} {s : Sponge} {o oo : Nat} {d1 d2 : DataMem} (hM : Mem m s o oo d1)
    (hb : ∀ i < 360, d2.get? (selfOf m + BitVec.ofNat 64 i) = d1.get? (selfOf m + BitVec.ofNat 64 i))
    (hfr : SameOutside m.dmem d2 (Fr m)) (hko : Kept m.dmem d2) (hlv : Lv m d2) : Mem m s o oo d2 := by
  have hw : ∀ j, j + 8 ≤ 360 →
      X86.word d2 (selfOf m + BitVec.ofNat 64 j) = X86.word d1 (selfOf m + BitVec.ofNat 64 j) :=
    fun j hj => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)
  have hn4 : (X86.word d1 (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
    rw [← len_pending, hM.sp]; exact hM.pend
  exact ⟨by rw [spongeOf_congr hn4 fun i hi => hb i (by omega)]; exact hM.sp, hM.pend,
    by rw [hw 336 (by decide)]; exact hM.off, hM.olt, by rw [hw 344 (by decide)]; exact hM.oow, hM.oolt, hfr, hko,
    hlv⟩

/-- The registers after the queries' `free` at a level below the last. -/
def R139 (m : MachineData) (l : Nat) (d : MachineData) : Prop :=
  reg d .r13 = BitVec.ofNat 64 l ∧ WordsAt d.dmem (B m) (lvW m (l + 1))

def A139 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ x, At k m c 139 x (Kl m l) (R139 m l) st

omit [AllocModel] in
theorem lvW_of_mW {m : MachineData} {l : Nat} {d : DataMem} (h : WordsAt d (B m) (mW m l)) :
    WordsAt d (B m) (lvW m (l + 1)) := fun p hp => by
  simp only [lvW, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact h (8, _) (by simp [mW])
  · have := h (56, BitVec.ofNat 64 (6 + 4 * l)) (by simp [mW])
    rw [show fb (l + 1) = 6 + 4 * l by unfold fb; simp only [Nat.add_one_ne_zero, ite_false]; omega]
    exact this

theorem s133 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat} {st : MachineState}
    (hA : A133 k m c l st) : Eventually stepX (fun st' => At178 k m c st' ∨ A139 k m c l st') st := by
  obtain ⟨hl, y, q, hP⟩ := hA
  have hlL : l < LOf m := by unfold LOf; exact Nat.lt_succ_of_lt hl
  obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 139)).toBitVec
  have hm := E1_match hP.b (Host.addrOf (k + 139)).toBitVec
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .r12)) (BitVec.ofNat 64 0)
      = false := by
    rw [andZ, eqN, hP.r12, lt64 (n := (wpOf m).qc l) (by omega), lt64 (n := 0) (by decide)]
    simp only [decide_eq_false_iff_not]
    omega
  have hlen0 : 0 < (sq (wpOf m) l y).1.length := by rw [hP.len]; omega
  ok_split w133_ok with k0 di0 bp0 sp0 r15' mem0 rg0 k1 cx1 dx1 di1 bp1 sp1 r13' mem1 rg1 cs2 k2 di2 sp2 ra2 ww2 rg2
  refine walk_then hp w133 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exact absurd (hz.symm.trans hc1.1) (by decide)
  · -- the error: the queries' `free`, then the exit
    have hc : CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 139)).toBitVec))
        (BitVec.ofNat 64 1) = true := hc1.2.1
    obtain ⟨e, he⟩ : ∃ e, merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) = .error e := by
      cases h : merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) with
      | ok z => rw [tag4 hpre hP.b.ko _ (v := 0) (by decide) (hP.ok z h).1] at hc; exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine .done _ (.inl ⟨hpc1, hP.b.same hd (reg_all hm1 k0 (q := .r14) (by simp))
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) hm1.df, ⟨q, (sq (wpOf m) l y).1, (reg_of hm1 di0).trans hP.rbp,
      by rw [hd]; exact hP.qb, hP.qa, hlen0⟩, e, ?_, by rw [hP.run, he]; rfl⟩)
    rw [show reg st1.data .rbp = _ from reg_of hm1 bp0, E1_load hpre hP.b.ko _ (by decide)]
    exact (hP.err e he).2
  · exact absurd (hz.symm.trans hc1.2.1) (by decide)
  · exact absurd (hz.symm.trans hc1.2.1) (by decide)
  · -- `Ok`: the queries' `free`
    have hc : CmpOp.apply .eq .W32 ((Sym.load 0 64 4).eval (E1 m st.data (Host.addrOf (k + 139)).toBitVec))
        (BitVec.ofNat 64 1) = false := hc1.2.1
    obtain ⟨x, hx⟩ : ∃ x, merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) = .ok x := by
      cases h : merk (wpOf m) l (sq (wpOf m) l y).1 (zq m l y) with
      | ok x => exact ⟨x, rfl⟩
      | error e => rw [tag4 hpre hP.b.ko _ (v := 1) (by decide) (hP.err e h).1] at hc; exact absurd hc (by decide)
    obtain ⟨-, hMx, hgx⟩ := hP.ok x hx
    have hf1 := slot_of hpre hP.b.ko hm1 ww2
    have hk1 := hm1.kept hwf
    have hcs1 := hm1.calleeSaved cs2
    obtain ⟨hw1, hfr1, hko1, hlv1, hcf1⟩ := hP.b.slot hpre hf1 hk1
    have hqb1 := hP.qb.xt hpre hf1 (fun _ => slot_xt hpre) hk1
    have hdi1 : reg st1.data .rdi = q := (reg_of hm1 di2).trans hP.rbp
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp2).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hP.b.df.trans hpre.stk.df)
    have hM1 := hMx.slot hpre hf1 hk1
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by
      rw [gnd_frame hpre (hf1.mono fun q h => by unfold InRange at *; omega)]; exact hgx
    refine call_leaf hpc1 hfree (freePre hpre hsp1 hko1 hdf1 hqb1 hdi1 hlen0) fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hw2, hfr2, hko2, hlv2, hcf2, hsv2, hdf2, hself⟩ :=
      freeAfter hpre hsp1 hw1 hfr1 hko1 hlv1 hcf1 hqb1 hP.qa hlen0 hdi1 hq
    have hlvw : WordsAt st1.data.dmem (B m) (lvW m (l + 1)) :=
      words_xt hpre (lvW_off m (l + 1)) (lvW_of_mW hP.words) hf1 fun _ => slot_xt hpre
    have hgw : ∀ j, j + 8 ≤ 360 → X86.word st2.data.dmem (selfOf m + BitVec.ofNat 64 j) =
        X86.word st1.data.dmem (selfOf m + BitVec.ofNat 64 j) :=
      fun j hj => word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
    refine .done _ (.inr ⟨hl, x, hpc2, ⟨(hsv2 .r14 rfl).trans ((hcs1 .r14 rfl).trans hP.b.r14),
      by rw [hsp2, hsp1], hw2, hdf2.trans (hm1.df.trans hP.b.df), hfr2, hko2, hlv2, hcf2⟩,
      by rw [hP.run, hx]; rfl, ⟨(hsv2 .r13 rfl).trans ((hcs1 .r13 rfl).trans hP.r13),
        freeWords hpre hsp1 hqb1 hdi1 hq (lvW_off m (l + 1)) hlvw⟩, hM1.self hself hfr2 hko2 hlv2, ?_⟩)
    have := hgw 0 (by decide)
    rw [add_ofNat_zero] at this
    rw [this]
    exact hg1

theorem s139 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat}
    {st : MachineState} (hA : A139 k m c l st) : Eventually stepX (Hd k m c (l + 1)) st := by
  obtain ⟨hl, x, hA⟩ := hA
  obtain ⟨r13, hw⟩ := hA.regs
  have hwf := E1_wf hpre hA.b.ko 0
  have hm := E1_match hA.b 0
  have hL6 := LOf_le hok.1
  have hlL : l + 1 < LOf m := by unfold LOf; exact Nat.succ_lt_succ hl
  ok_split w139_ok with k0 cx0 dx0 bp0 sp0 r0 mem0 rg0
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data 0) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hA.b.ko _ ho
  have hr13 : BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (l + 1) := by
    rw [r13, addN]
  refine walk_then hp w139 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine .done _ ⟨hlL, x, hpc1, hA.b.same hd (reg_all hm1 k0 (q := .r14) (by simp))
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) hm1.df, ?_, ⟨?_, ?_, (reg_of hm1 r0).trans hr13,
        by rw [hd]; exact hw⟩, by rw [hd]; exact hA.mem, by rw [hd]; exact hA.gnd⟩
    · rw [hA.run, show LOf m - (l + 1) = (wpOf m).R - l by
        unfold LOf; show WdcModel.rounds (nOf m) + 1 - (l + 1) = WdcModel.rounds (nOf m) - l; omega]
    · rw [show reg st1.data .rcx = _ from reg_of hm1 cx0, el (by decide)]; exact w136 hA.b.words
    · rw [show reg st1.data .rbp = _ from reg_of hm1 bp0, el (by decide)]; exact w152 hA.b.words
  · have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 1))
        ((Sym.load 0 144 8).eval (E1 m st.data 0)))) = false := hc1.1
    rw [hr13, el (by decide), w144 hA.b.words, eqN, lt64 (n := l + 1) (by omega), lt64 (n := LOf m) (by omega)] at hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    omega

end

end X86.Pilot.RV2
