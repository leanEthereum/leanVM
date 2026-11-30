module

public import X86.Pilot.NC35FinFree
public import X86.Pilot.NC35FinWalks
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the vector's move and the frees

From the row done (835): the row's `Vec` moved to frame 1696, `free(q)` if its capacity is nonzero, to 846
(`step835`); `free(runs)` if there are rings, RBX and R13 reloaded, to the task's end (852, `step846`).
-/

namespace X86.Pilot.NC35FinS835

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinFree X86.Pilot.NC35FinWalks

@[expose] public section

variable [AllocModel] [XHost]

/-- **Between the frees** (846): R14 frame 1696, RDI the runs. -/
structure F846 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (rc rp : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 846)
  r14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544
  rdi : st.data.regs.get64 .rdi = A.rp
  rsp : rspOf st.data = G m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  mm : M846 m t d0 A rc rp st.data.dmem
  rb : rgN m ≠ 0 → NB d0 st.data.dmem A.rp (3136 * rgN m)
  rr : rc ≠ 0 → rgN m ≠ 0 → Apart rp (16 * rc.toNat) A.rp (3136 * rgN m)

/-- `At852` from the frees' invariant. -/
theorem at852_of {k : Nat} {m : MachineData} {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 852)) (h : M846 m t d0 A rc rp st.data.dmem)
    (hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 t) (h13 : st.data.regs.get64 .r13 = m.regs.get64 .rdx)
    (h14 : st.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696)
    (h15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 544) (hsp : rspOf st.data = G m)
    (hbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40) (hcf : CallFrame m (SA m) (svWs m) st.data) :
    At852 k m V35 t d0 st := by
  have w1696 : fwd m st.data.dmem 1696 = rc := h.wv (1696, rc) (by simp [wvT])
  have w1704 : fwd m st.data.dmem 1704 = rp := h.wv (1704, rp) (by simp [wvT])
  refine ⟨hpc, hbx, h13, h14, h15, hsp, hbp, hcf, h.cst, h.fr, h.kp, h.lv,
    ⟨h.wv (1712, nTW m) (by simp [wvT]), by rw [w1696]; exact h.rcap, by rw [w1696]; exact h.r63,
      fun h0 => by rw [w1696, w1704]; rw [w1696] at h0; exact h.rb h0, fun i hi => by rw [w1704]; exact h.row i hi⟩⟩

omit [XHost] in
/-- The stack window of a `free` called from 8 below the frame. -/
theorem base_free {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) (hdf : d.df = false) :
    Base d ∧ (Z m).toNat ≤ (win d).toNat ∧ (win d).toNat + stack = (F m).toNat + 24 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hr : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by decide)]
  have hw : (win d).toNat = (F m).toNat + 24 - stack := by
    have hFl := (F m).isLt
    unfold win; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr]; omega_only [f1, f2, g0, g1, hFl]
  have kG := hpre.kG
  unfold Apart at kG
  refine ⟨⟨by rw [hr]; omega_only [f1], (mapped_sub hpre.kMap hpre.kNw (by rw [hw]; omega_only [f1])
    (by rw [hw]; omega_only [f1, f2, g0, g1])).of_kept hk, by unfold NoWrap; rw [hw]; omega_only [f1, f2, g0, g1, g5],
    by unfold Apart; rw [hw]; omega_only [kG, f1, f2, g0, g1], hdf⟩, by rw [hw]; omega_only [f1],
    by rw [hw]; omega_only [f1]⟩

omit [XHost] in
/-- A block fresh at `d0`, live and data memory, owned at a `free` called from 8 below the frame. -/
theorem owned_of {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {d : MachineData}
    {p : BitVec 64} {n : Nat} (hn : 0 < n) (h : NB d0 d.dmem p n) (hw1 : (Z m).toNat ≤ (win d).toNat)
    (hw2 : (win d).toNat + stack = (F m).toNat + 24) : Owned d p n := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hmw : Mapped d0 (win d) (stack + 8) :=
    (mapped_sub hpre.kMap hpre.kNw (by omega_only [hw1]) (by omega_only [hw2, f1, f2, g0, g1])).of_kept hk0
  have := apart_fresh hmw (by unfold NoWrap; omega_only [hw2, f2, g0, g1, g5]) (by omega_only []) h.fresh h.nw hn
  exact ⟨h.lv, h.map, h.nw, h.rg, by unfold Apart at this ⊢; omega_only [this]⟩

/-- **The runs' `free`** (846 to 852). -/
theorem step846 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} (st : MachineState)
    (hF : F846 k m t d0 A rc rp st) : Eventually (stepX) (At852 k m V35 t d0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hM := hF.mm
  have hk0 := hM.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hM.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 852)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ wvT m rc rp → E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h <;> simp only [tbl, wvT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    exact h.elim (hM.ws (o, v)) (hM.wv (o, v))
  have l512 : E.load 0 512 8 = ew m (tmP m) 64 := ld 480 _ (.inr (by simp [wvT]))
  have l368 : E.load 0 368 8 = BitVec.ofNat 64 t := ld 336 _ (.inl (by simp [tbl]))
  have l344 : E.load 0 344 8 = m.regs.get64 .rdx := ld 312 _ (.inl (by simp [tbl]))
  walk_open hp w846 hwf hF.pc hm [] [] as st1 hm1 hc1 hpc1
  · ok_split w846_ok with a0sp a0bx a013 a0kp a0mem a0rg a1sp a1bx a113 a1kp a1ww a1rg
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a0mem
    refine .done _ (at852_of hpc1 (by rw [hd]; exact hM) ((reg_of hm1 a0bx).trans l368) ((reg_of hm1 a013).trans l344)
      ((reg_all hm1 a0kp (q := .r14) (by simp)).trans hF.r14) ((reg_all hm1 a0kp (q := .r15) (by simp)).trans hF.r15)
      ((reg_of hm1 a0sp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 a0kp (q := .rbp) (by simp)).trans hF.rbp)
      ⟨by rw [hd]; exact hF.cf.words, hm1.df.trans hF.cf.df, by rw [hd]; exact hF.cf.kept⟩)
  · ok_split w846_ok with a0sp a0bx a013 a0kp a0mem a0rg a1sp a1bx a113 a1kp a1ww a1rg
    have hr0 : rgN m ≠ 0 := by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.load 0 512 8).eval E = E.load 0 512 8 from rfl, l512] at h
      have h0 : ew m (tmP m) 64 ≠ 0 := by intro e; rw [e] at h; simp [Sym.eval] at h
      exact fun e => h0 (BitVec.eq_of_toNat_eq (e.trans rfl))
    have hf1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hX1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 32 :=
      fun q h => inLim (by decide) h
    have hcf1 := hF.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (by have := hX1 q h; omega_only [this, f2]))
      hm1.df hk1
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 a1sp).trans (eval_ptr rfl 24)
    have hdi1 : reg st1.data .rdi = A.rp := (reg_all hm1 a1kp (q := .rdi) (by simp)).trans hF.rdi
    have hdf1 : st1.data.df = false := hm1.df.trans (hF.cf.df.trans hpre.df)
    obtain ⟨hbase, hw1, hw2⟩ := base_free hpre (hk.trans hk1) hsp1 hdf1
    have hbw := AllocModel.base_nw
    have hlw : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi h =>
      stk_reg hpre (by have := hX1 _ h; exact ⟨by omega_only [this], by omega_only [this, f2]⟩) (in_at hbw hi)
    have hrb := hF.rb hr0
    have hrb1 : NB d0 st1.data.dmem A.rp (3136 * rgN m) := nb_keep hrb hk1 (hlw _)
    have hn0 : 0 < 3136 * rgN m := by omega_only [hr0]
    have hown := owned_of hpre hk0 hn0 hrb1 hw1 hw2
    have hP : FreePre st1.data := ⟨hbase, .inr ⟨_, by rw [hdi1]; exact hown⟩⟩
    have hlv1 : live st1.data.dmem (reg st1.data .rdi) = some (3136 * rgN m) := by rw [hdi1]; exact hrb1.lv
    have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi1]; exact hrb.ne
    have hSl := (SA m).isLt
    have hwin : ∀ q, InRange (win st1.data) stack q → q.toNat < (F m).toNat + 24 := fun q h => by
      rw [inRange_iff (by omega_only [hw2, f2, hSl])] at h; omega_only [h, hw2]
    refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q => InRange (reg st1.data .rdi) (3136 * rgN m) q ∨
      InRange base size q ∨ InRange (win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (3136 * rgN m))
      (fun d' hq => ⟨(hq.2 _ hlv1 hnz).2.2.2.1, (hq.2 _ hlv1 hnz).2.2.2.2⟩)
      (sv_safe hpre hk0 (X := fun q => InRange (reg st1.data .rdi) (3136 * rgN m) q ∨ InRange base size q ∨
        InRange (win st1.data) stack q) fun q h => ?_)
      fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · rcases h with h | h | h
      · rw [hdi1] at h; obtain ⟨i, hi, rfl⟩ := in_off h; exact .inr (.inr (hrb.fresh i hi))
      · exact .inr (.inl h)
      · exact .inl (by have := hwin q h; omega_only [this, f2])
    obtain ⟨-, -, hlo, hfr2, hsv2⟩ := hq.2 _ hlv1 hnz
    have hf : SameOutside st.data.dmem st2.data.dmem (fun q => InRange A.rp (3136 * rgN m) q ∨
        InRange base size q ∨ InRange (win st1.data) (stack + 8) q) := (hf1.trans hfr2).mono fun q h => by
      rcases h with h | h | h | h
      · have := hX1 q h
        exact .inr (.inr (by rw [inRange_iff (by omega_only [hw2, f2, hSl])]; omega_only [this, hw2]))
      · rw [hdi1] at h; exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by
          rw [inRange_iff (by omega_only [hw2, f2, hSl])] at h ⊢; omega_only [h]))
    have hM2 := m846_free hpre hM (p := A.rp) (n := 3136 * rgN m) (w := win st1.data) (sz := stack + 8) hn0 hrb.nw
      hrb.fresh (fun h => hF.rr h hr0) hw1 (by omega_only [hw2, f0, g3]) hf
      (fun q hnq hq => hsv2.2.1 q (by rw [hdi1]; exact hnq) (hk1 q hq))
      (fun q hne => (hlo q (by rw [hdi1]; exact hne)).trans (hlw q))
    have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0 => hcfo.kept q (fun hr => by
      rw [hdi1] at hr
      obtain ⟨i, hi, rfl⟩ := in_off hr
      have := hk0 _ hq0
      rw [hrb.fresh i hi] at this
      exact absurd this (by decide)) hq0
    have hr : ∀ r, calleeSaved r = true → r ∈ [Reg64.rbp, .r14, .r15] →
        st2.data.regs.get64 r = st.data.regs.get64 r := fun r hc hm' => by
      rw [hcs2 r hc, reg_all hm1 a1kp (List.mem_cons_of_mem _ hm')]; rfl
    exact .done _ (at852_of hpc2 hM2 (by rw [hcs2 .rbx rfl]; exact (reg_of hm1 a1bx).trans l368)
      (by rw [hcs2 .r13 rfl]; exact (reg_of hm1 a113).trans l344) ((hr .r14 rfl (by simp)).trans hF.r14)
      ((hr .r15 rfl (by simp)).trans hF.r15) (by rw [rsp_back hsp1 hsp2]; exact f32 m)
      ((hr .rbp rfl (by simp)).trans hF.rbp) (CallFrame.rebase hcfo rfl hkm2))

/-- The frees' invariant from the row done, through a change in the stack below the frame or the vector's window
(frame 1696 to 1720) that leaves the vector there. -/
theorem m846_stk {k : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64}
    {st : MachineState} (hC : C835 k m t d0 A rc rp st) {d' : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem d' X) (hX : ∀ q, X q → StkW m [(1696, 1720)] q) (hk : Kept st.data.dmem d')
    (hv : WordsAt d' (G m) [(1696, rc), (1704, rp), (1712, nTW m)]) :
    M846 m t d0 A rc rp d' ∧ (rgN m ≠ 0 → NB d0 d' A.rp (3136 * rgN m)) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hF := hC.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  have hw : ∀ q, X q → (∃ w ∈ [(1696, 1720)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
      q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => (hX q h).2
  have hlv : ∀ q, live d' q = live st.data.dmem q := MallocKit.live_eq hf fun i hi h => by
    have := (hX _ h).1
    rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
    omega_only [this, kG, hi, g0, g1]
  have hO : ∀ q, X q → Out m st.data.dmem q := fun q h => .inl (hX q h).1
  have h480 := ws_keep hpre hF.ws hf _ hw fOffs rfl (by decide)
  refine ⟨⟨ws_keep hpre hB.ws hf _ hw tOffs rfl (by decide), fun p hp => ?_,
    ws_cst (ws_keep hpre (cst_ws hB.cst) hf _ hw cOffs rfl (by decide)),
    (hB.fr.trans hf).mono fun q h => h.elim id fun h => .inl (stk_z hpre
      (X := fun q => (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) (fun _ h => h) (hX q h).1),
    hB.kp.trans hk, fun q hq => (hlv q).trans (hB.lv q hq), hk0, hF.rcap, hF.r63,
    fun h => nb_keep (hF.rb h) hk (hlv _), row_gen hpre hk0 hf hO hF.rcap hF.rb hC.row⟩,
    fun h => nb_keep (hB.heap.rb h) hk (hlv _)⟩
  simp only [wvT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h480 (480, ew m (tmP m) 64) (by simp [ftb])
  · exact hv (1696, rc) (by simp)
  · exact hv (1704, rp) (by simp)
  · exact hv (1712, nTW m) (by simp)

/-- **The vector moved and `q`'s `free`** (835 to 846). -/
theorem step835 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} (st : MachineState)
    (hC : C835 k m t d0 A rc rp st) : Eventually (stepX) (F846 k m t d0 A rc rp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hC.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) (Host.addrOf (k + 845)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ ftb m A rc rp → E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h <;> simp only [tbl, ftb, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    exact h.elim (hB.ws (o, v)) (hF.ws (o, v))
  have hbw := AllocModel.base_nw
  have hSl := (SA m).isLt
  have hv : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → movOk S = true →
      WordsAt st1.data.dmem (G m) [(1696, rc), (1704, rp), (1712, nTW m)] := fun S st1 hm1 hmv => by
    simp only [movOk, Bool.and_eq_true, beq_iff_eq] at hmv
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, hrg⟩ := hmv
    have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl ho
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 1696) = _
      rw [← f_g m 1696, hw1 _ (by decide), show 1696 + 32 = 1728 from rfl, h1]
      exact ld 192 rc (.inr (by simp [ftb]))
    · show word _ (G m + BitVec.ofNat 64 1704) = _
      rw [← f_g m 1704, hw1 _ (by decide), show 1704 + 32 = 1736 from rfl, h2]
      exact ld 200 rp (.inr (by simp [ftb]))
    · show word _ (G m + BitVec.ofNat 64 1712) = _
      rw [← f_g m 1712, hw1 _ (by decide), show 1712 + 32 = 1744 from rfl, h3]
      exact ld 208 (nTW m) (.inr (by simp [ftb]))
  have hr14 : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → movOk S = true →
      st1.data.regs.get64 .r14 = G m + BitVec.ofNat 64 1696 := fun S st1 hm1 hmv => by
    simp only [movOk, Bool.and_eq_true, beq_iff_eq] at hmv
    exact (reg_of hm1 hmv.1.2).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
  have hXw : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 1728, 1752)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → StkW m [(1696, 1720)] q := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨by omega_only [a, f1], by omega_only [b, f2]⟩, .inr (.inl (by omega_only [b, f0, g3]))⟩
    · exact ⟨⟨by omega_only [a, f1], by omega_only [b, f2]⟩,
        .inl ⟨(1696, 1720), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩⟩
  walk_open hp w835 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  · ok_split w835_ok with a0sp a0kp a0mv a0ww a1sp a1di a1kp a1mv a1ww
    have hf1 := frR hm1 hwf a0ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hX0 : ∀ q : BitVec 64, (∃ p ∈ [(0, 1728, 1752)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → StkW m [(1696, 1720)] q :=
      fun q ⟨p, hp, h⟩ => hXw q ⟨p, List.mem_cons_of_mem _ hp, h⟩
    obtain ⟨hM1, hrb1⟩ := m846_stk hpre hC hf1 hX0 hk1 (hv _ _ hm1 a0mv)
    have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hX0 q h).1.2) hm1.df hk1
    exact .done _ ⟨hpc1, hr14 _ _ hm1 a0mv, (reg_all hm1 a0kp (q := .r15) (by simp)).trans hB.r15,
      (reg_all hm1 a0kp (q := .rdi) (by simp)).trans hC.rdi,
      (reg_of hm1 a0sp).trans ((eval_ptr rfl 32).trans (f32 m)),
      (reg_all hm1 a0kp (q := .rbp) (by simp)).trans hB.rbp, hcf1, hM1, hrb1, hF.rr⟩
  · ok_split w835_ok with a0sp a0kp a0mv a0ww a1sp a1di a1kp a1mv a1ww
    have hq0 : A.qc ≠ 0 := by
      have h := hc1.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.load 0 480 8).eval E = E.load 0 480 8 from rfl, ld 448 A.qc (.inr (by simp [ftb]))] at h
      intro e; rw [e] at h; simp [Sym.eval] at h
    have hf1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hM1, hrb1⟩ := m846_stk hpre hC hf1 hXw hk1 (hv _ _ hm1 a1mv)
    have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hXw q h).1.2) hm1.df hk1
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 a1sp).trans (eval_ptr rfl 24)
    have hdi1 : reg st1.data .rdi = A.qp := (reg_of hm1 a1di).trans (ld 56 A.qp (.inl (by simp [tbl])))
    have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
    obtain ⟨hbase, hw1, hw2⟩ := base_free hpre (hk.trans hk1) hsp1 hdf1
    have hXf : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 1728, 1752)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := inLim (lo := 24) (hi := 1752) (by decide) h; exact ⟨by omega_only [this], by omega_only [this, f2]⟩
    have hlw : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi h =>
      stk_reg hpre (hXf _ h) (in_at hbw hi)
    have hqb := hB.heap.qb hq0
    have hqb1 : NB d0 st1.data.dmem A.qp (16 * A.qc.toNat) := nb_keep hqb hk1 (hlw _)
    have hn0 : 0 < 16 * A.qc.toNat := by
      have : A.qc.toNat ≠ 0 := fun e => hq0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega_only [this]
    have hP : FreePre st1.data := ⟨hbase, .inr ⟨_, by rw [hdi1]; exact owned_of hpre hk0 hn0 hqb1 hw1 hw2⟩⟩
    have hlv1 : live st1.data.dmem (reg st1.data .rdi) = some (16 * A.qc.toNat) := by rw [hdi1]; exact hqb1.lv
    have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi1]; exact hqb.ne
    have hwin : ∀ q, InRange (win st1.data) stack q → q.toNat < (F m).toNat + 24 := fun q h => by
      rw [inRange_iff (by omega_only [hw2, f2, hSl])] at h; omega_only [h, hw2]
    refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q => InRange (reg st1.data .rdi) (16 * A.qc.toNat) q ∨
      InRange base size q ∨ InRange (win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (16 * A.qc.toNat))
      (fun d' hq => ⟨(hq.2 _ hlv1 hnz).2.2.2.1, (hq.2 _ hlv1 hnz).2.2.2.2⟩)
      (sv_safe hpre hk0 (X := fun q => InRange (reg st1.data .rdi) (16 * A.qc.toNat) q ∨ InRange base size q ∨
        InRange (win st1.data) stack q) fun q h => ?_)
      fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · rcases h with h | h | h
      · rw [hdi1] at h; obtain ⟨i, hi, rfl⟩ := in_off h; exact .inr (.inr (hqb.fresh i hi))
      · exact .inr (.inl h)
      · exact .inl (by have := hwin q h; omega_only [this, f2])
    obtain ⟨-, -, hlo, hfr2, hsv2⟩ := hq.2 _ hlv1 hnz
    have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange A.qp (16 * A.qc.toNat) q ∨
        InRange base size q ∨ InRange (win st1.data) (stack + 8) q) := hfr2.mono fun q h => by
      rcases h with h | h | h
      · rw [hdi1] at h; exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by rw [inRange_iff (by omega_only [hw2, f2, hSl])] at h ⊢; omega_only [h]))
    have hkept : ∀ q, ¬InRange A.qp (16 * A.qc.toNat) q → (st1.data.dmem.get? q).isSome →
        (st2.data.dmem.get? q).isSome := fun q hnq hq => hsv2.2.1 q (by rw [hdi1]; exact hnq) hq
    have hlive : ∀ q, q ≠ A.qp → live st2.data.dmem q = live st1.data.dmem q := fun q hne =>
      hlo q (by rw [hdi1]; exact hne)
    have hM2 := m846_free hpre hM1 (p := A.qp) (n := 16 * A.qc.toNat) (w := win st1.data) (sz := stack + 8) hn0
      hqb.nw hqb.fresh (fun h => hF.rq h hq0) hw1 (by omega_only [hw2, f0, g3]) hf2 hkept hlive
    have hrb2 : rgN m ≠ 0 → NB d0 st2.data.dmem A.rp (3136 * rgN m) := fun hr0 => by
      have hb := hrb1 hr0
      have ap := hB.heap.qr hq0 hr0
      have hqn := hqb.nw
      have hrn := hb.nw
      unfold Apart at ap
      unfold NoWrap at hqn hrn
      have hnot : ∀ q, InRange A.rp (3136 * rgN m) q → ¬InRange A.qp (16 * A.qc.toNat) q := fun q h1 h2 => by
        rw [inRange_iff hrn] at h1; rw [inRange_iff hqn] at h2; omega_only [h1, h2, ap]
      have hrn0 : 0 < 3136 * rgN m := by omega_only [hr0]
      have hne : A.rp ≠ A.qp := fun e => hnot A.rp (by unfold InRange; rw [BitVec.sub_self]; exact hrn0)
        (by rw [e]; unfold InRange; rw [BitVec.sub_self]; exact hn0)
      exact ⟨hb.ne, hb.nw, fun i hi => hkept _ (hnot _ (in_at hb.nw hi)) (hb.map i hi), hb.rg, hb.fresh,
        (hlive _ hne).trans hb.lv⟩
    have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0' => hcfo.kept q (fun hr => by
      rw [hdi1] at hr
      obtain ⟨i, hi, rfl⟩ := in_off hr
      have := hk0 _ hq0'
      rw [hqb.fresh i hi] at this
      exact absurd this (by decide)) hq0'
    have hcf2 := CallFrame.rebase hcfo rfl hkm2
    -- To 846.
    obtain ⟨hmF2, hnF2⟩ := mapF hpre hkm2
    let E2 := Env.ofMachine st2.data [(F m, 5920)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨hmF2, hnF2⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hsp2' : st2.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, rsp_back hsp1 hsp2]
    have hm2 : Match E2 SF st2.data := by match_with using [SF] [hsp2'] [hal]
    walk_open hp w845 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    ok_split w845_ok with b0sp b0di b0kp b0mem b0rg
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 b0mem
    have hr : ∀ r, calleeSaved r = true → r ∈ [Reg64.rbp, .r14, .r15] →
        st3.data.regs.get64 r = st1.data.regs.get64 r := fun r hc hm' => by
      have hm'' : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm' ⊢
        rcases hm' with rfl | rfl | rfl <;> simp
      rw [reg_all hm3 b0kp hm'']
      exact hcs2 r hc
    refine .done _ ⟨hpc3, (hr .r14 rfl (by simp)).trans (hr14 _ _ hm1 a1mv),
      (hr .r15 rfl (by simp)).trans ((reg_all hm1 a1kp (q := .r15) (by simp)).trans hB.r15), ?_,
      (reg_of hm3 b0sp).trans ((eval_ptr rfl 32).trans (f32 m)),
      (hr .rbp rfl (by simp)).trans ((reg_all hm1 a1kp (q := .rbp) (by simp)).trans hB.rbp),
      ⟨by rw [hd3]; exact hcf2.words, hm3.df.trans hcf2.df, by rw [hd3]; exact hcf2.kept⟩,
      by rw [hd3]; exact hM2, by rw [hd3]; exact hrb2, hF.rr⟩
    rw [reg_of hm3 b0di]
    show E2.load 0 56 8 = _
    rw [load_eq (r := 0) rfl hmF2 (by decide), f_g m 24]
    exact hM2.ws (24, A.rp) (by simp [tbl])

/-- **`S835`**: the vector moved and both frees. -/
theorem s835 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S835 k :=
  fun _ hpre _ _ _ _ _ _ st h => Eventually.bind (step835 hp hfree hpre st h) fun st' h' =>
    step846 hp hfree hpre st' h'

end

end X86.Pilot.NC35FinS835
