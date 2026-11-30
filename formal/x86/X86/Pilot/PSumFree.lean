module

public import X86.Pilot.PSumFreeKit
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the old blocks freed (195 to 199, 214 to 218)

`w195` (`w214`): `a`'s (`b`'s) capacity zero, nothing; else `free` of its block (`freeCall`, by `afterFree`). The
cuts after keep the other vectors (`Mem.perm` puts `b` first).
-/

namespace X86.Pilot.PSumFree

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR)

@[expose] public section

section
variable [AllocModel]

omit [AllocModel] in
theorem _root_.X86.Pilot.PSumCuts.Mem.perm [XHost] [AllocModel] {m : MachineData} {d : DataMem}
    {vs vs' : List (BitVec 64)} (h : Mem m d vs) (hp : vs.Perm vs') : Mem m d vs' := by
  refine ⟨fun v hv => h.vec v (hp.mem_iff.mpr hv), h.ps, ?_, fun v hv => h.nb v (hp.mem_iff.mpr hv), h.ground, h.n4⟩
  exact (List.Perm.pairwise_iff (fun h hy hx => (h hx hy).symm) ((hp.map _).append_left _)).mp h.sep

variable [XHost]

/-- A walk's writes in region 0 below 16 are below the body's RSP. -/
theorem blw_r0 {m : MachineData} (hpre : Pre m) {lo hi : Nat} (h : lo ≤ hi) (h16 : hi ≤ 16) {q : BitVec 64}
    (hq : InRange (r0 m + BitVec.ofNat 64 lo) (hi - lo) q) : Blw m q := by
  obtain ⟨hsp, hhi, -, hr, hs, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hr]; omega), toNat_add_ofNat _ _ (by omega), hr] at hq
  rw [Blw, inRange_iff (by rw [hw]; omega), hw]
  omega

/-- **No block**: nothing written. -/
theorem freeSkip {m : MachineData} (hpre : Pre m) {st : MachineState} {d : DataMem} {v0 : BitVec 64}
    {vs : List (BitVec 64)} (bd : Body m st) (hmem : Mem m st.data.dmem (v0 :: vs)) (hvs : ∀ v ∈ vs, v ∈ hd5 m)
    (hsv : sV m ∈ vs) (hd : d = st.data.dmem) : FreeOut m st.data.dmem d vs := by
  subst hd
  exact afterFree hpre bd hmem hvs hsv (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ h => h

/-- **`free` of `v0`'s block**, called from the body (RSP 8 below `B`) after a walk below it. -/
theorem freeCall {k i : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData}
    (hpre : Pre m) {st st2 : MachineState} {v0 : BitVec 64} {vs : List (BitVec 64)} (bd : Body m st)
    (hmem : Mem m st.data.dmem (v0 :: vs)) (hvs : ∀ v ∈ vs, v ∈ hd5 m) (hsv : sV m ∈ vs)
    (hc : capAt st.data.dmem v0 ≠ 0) (hf2 : SameOutside st.data.dmem st2.data.dmem (Blw m))
    (hk2 : Kept st.data.dmem st2.data.dmem) (hsp2 : rspOf st2.data = r0 m + BitVec.ofNat 64 8)
    (hdf2 : st2.data.df = st.data.df) (hdi : reg st2.data .rdi = ptrAt st.data.dmem v0)
    (hpc : Stop.Ok env k st2 (.call "free" i)) {R : MachineState → Prop}
    (cont : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + i) → rspOf st3.data = B m → st3.data.df = m.df →
      (∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) → FreeOut m st.data.dmem st3.data.dmem vs →
      Eventually stepX R st3) : Eventually stepX R st2 := by
  obtain ⟨hsp0, hhi, -, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hv0 := hmem.vec v0 (List.mem_cons_self ..)
  obtain ⟨-, hlv0, hM0, hN0, hG0, -⟩ := hv0.own hc
  have hR0 : blkR st.data.dmem v0 16 = (ptrAt st.data.dmem v0, capAt st.data.dmem v0 * 16) := by
    simp only [blkR, blkAt, hc, ↓reduceIte]
  have hSB : Apart (Stack m).1 (Stack m).2 (ptrAt st.data.dmem v0) (capAt st.data.dmem v0 * 16) := by
    have h := (List.pairwise_append.mp hmem.sep).2.2 (Stack m) (by simp [wrL]) _
      (List.mem_map_of_mem (List.mem_cons_self ..))
    rw [hR0] at h
    exact h (by simp [Stack]) (by have := hv0.capOk; omega)
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  unfold Apart at hSB
  rw [hs0, hsz0] at hSB
  have hs2 : (rspOf st2.data).toNat = (rspOf m).toNat - 208 := by
    rw [hsp2, toNat_add_ofNat _ _ (by omega), hr0]; omega
  have hwin : (win st2.data).toNat = (rspOf m).toNat - 208 - stack := by
    unfold win; rw [toNat_below (by omega), hs2]
  have hl2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := (inStk_blw hpre).live hpre hf2
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb hN0
  have hP : FreePre st2.data := by
    refine ⟨⟨by omega, stack_part hpre ((stack_ok hpre bd).1.of_kept hk2) (by rw [hwin, hs0]; omega)
      (by rw [hwin, hs0, hsz0]; omega), by unfold NoWrap; omega, ?_, by rw [hdf2, bd.df]; exact hpre.df⟩,
      .inr ⟨capAt st.data.dmem v0 * 16, ?_⟩⟩
    · unfold Apart; rw [hwin]; omega
    · rw [hdi]
      exact ⟨(hl2 _).trans hlv0, hM0.of_kept hk2, hN0, hG0, by unfold Apart; rw [hwin]; omega⟩
  have hnz : reg st2.data .rdi ≠ 0 := by rw [hdi]; exact (hv0.own hc).1
  refine call_leaf hpc hfree hP fun st3 hpc3 hsp3 hq => ?_
  have e := hq.2 (capAt st.data.dmem v0 * 16) (by rw [hdi, hl2]; exact hlv0) hnz
  rw [hdi] at e
  obtain ⟨-, -, hlo, hfr3, hcs3, hko3, hdf3⟩ := e
  refine cont st3 hpc3 (by rw [hsp3, hsp2, b_r0, BitVec.add_assoc]; rfl) (hdf3.trans (hdf2.trans bd.df)) hcs3 ?_
  refine afterFree hpre bd hmem hvs hsv ((hf2.trans hfr3).mono fun q h => ?_) (fun q hq => ?_) fun q hq hs => ?_
  · rw [hR0]
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · refine .inl ?_
      have hw : (W KS m).toNat = (rspOf m).toNat - (stack + KS) := hs0
      rw [Blw, inRange_iff (by rw [hw]; omega), hw]
      rw [inRange_iff (by rw [hwin]; omega), hwin] at h
      omega
  · rw [hR0] at hq
    exact (hlo q (hq (by have := hv0.capOk; omega))).trans (hl2 q)
  · rw [hR0] at hq
    exact hko3 q hq (hk2 q hs)

/-- **`free(a)`.** -/
theorem freeAOk {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    FreeAOk k := by
  intro m g c st hpre hA
  have bd := hA.tl.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have haM : Mapped st.data.dmem (aV m) 24 :=
    mapped_wr hpre bd (r := (aV m, 24)) (by simp [wrL]) (hpre.wMap (aV m, 24) (by simp)).1
  have haN : NoWrap (aV m) 24 := (hpre.wMap (aV m, 24) (by simp)).2
  obtain ⟨a1, -, -⟩ := PSumHead.sep3 hpre
  unfold Apart at a1
  rw [hs0, hsz0] at a1
  let E := Env.ofMachine st.data [(r0 m, 232), (aV m, 24)] (fun _ => 0) (Host.addrOf (k + 199)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨r0_ok hpre bd, ⟨haM, haN⟩, trivial⟩
    (List.Pairwise.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; show Apart (r0 m) 232 (aV m) 24; unfold Apart; rw [hr0]; omega)
      (List.Pairwise.cons (fun _ h => by cases h) .nil))
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have hm0 : Match E (init [232, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S195 st.data := (hm0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias (x := .reg .r13)
    (r := 1) (o := 0) (by rw [Env.base_eq (r := 1) rfl]; show reg st.data .r13 = _; rw [hA.tl.r13]; simp)
  ok_split w195_ok with c0 k0 sp0 mem0 rg0 c1 k1 di1 sp1 w81 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k1
  obtain ⟨-, b0, -, -, -, -, -, -, -, -, -, q0, r0', s0, t0⟩ := k0
  obtain ⟨-, b1, -, -, -, -, -, -, -, -, q1, r1, s1, t1⟩ := k1
  have hcap : E.load 1 0 8 = word st.data.dmem (aV m) := by
    rw [load_eq (r := 1) rfl haM (by decide), BitVec.add_zero]
  have hvs : ∀ v ∈ [bV m, sV m, pV m, oV m], v ∈ hd5 m := by simp [hd5, vs0]
  have hsv : sV m ∈ [bV m, sV m, pV m, oV m] := by simp
  have hmem : Mem m st.data.dmem (aV m :: [bV m, sV m, pV m, oV m]) := hA.mem
  have fin : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + 199) → rspOf st3.data = B m →
      st3.data.df = m.df → reg st3.data .rbx = reg st.data .rbx → reg st3.data .r12 = reg st.data .r12 →
      reg st3.data .r13 = reg st.data .r13 → reg st3.data .r14 = reg st.data .r14 →
      reg st3.data .r15 = reg st.data .r15 → FreeOut m st.data.dmem st3.data.dmem [bV m, sV m, pV m, oV m] →
      At199 k m g c st3 := by
    intro st3 hpc3 hsp3 hdf3 hbx h12 h13 h14 h15 fo
    have vp := fo.vec (pV m) (by simp)
    have vs := fo.vec (sV m) (by simp)
    have hlen : lenAt st3.data.dmem (sV m) = lenAt st.data.dmem (sV m) := by
      have := congrArg List.length vs.1
      simpa only [vecP, elP, List.length_map, List.length_range] using this
    refine ⟨hpc3, ⟨⟨hsp3, fo.ws, hdf3, fo.fr, fo.ko, fo.lv⟩, hA.tl.gk, vp.1.trans hA.tl.ep, fo.lp.trans hA.tl.lp,
      by unfold capAt; rw [vp.2]; exact hA.tl.pcap, ⟨hlen.trans hA.tl.tr.slen, fun r s' h => hA.tl.tr.cont r s'
      (fo.ps ▸ h)⟩, h13.trans hA.tl.r13, h14.trans hA.tl.r14, h15.trans hA.tl.r15⟩, fo.mem,
      (fo.vec (oV m) (by simp)).1.trans hA.ea, (fo.vec (bV m) (by simp)).1.trans hA.eb, hbx.trans hA.rbx,
      h12.trans hA.r12⟩
  refine walk_then hp w195 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ ?_,
    fun st2 ⟨hm2, hc2, hpc2⟩ => ?_, trivial⟩
  · -- no block
    have hd : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf mem0
    have h0 : capAt st.data.dmem (aV m) = 0 := by
      have h : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = true := hc2.1
      rw [hcap] at h
      simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
      unfold capAt; rw [h]; rfl
    exact fin st2 hpc2 ((hm2.regs .rsp _ sp0).trans ((eval_ptr rfl 16).trans (b_r0 m).symm))
      (hm2.df.trans bd.df) (hm2.regs _ _ b0) (hm2.regs _ _ q0) (hm2.regs _ _ r0') (hm2.regs _ _ s0)
      (hm2.regs _ _ t0) (freeSkip hpre bd hmem hvs hsv hd)
  · -- `free`
    have h0 : capAt st.data.dmem (aV m) ≠ 0 := by
      have h : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = false := hc2.1
      rw [hcap] at h
      simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
      intro hc
      exact h (by apply BitVec.eq_of_toNat_eq; unfold capAt at hc; rw [hc]; rfl)
    have hf2 : SameOutside st.data.dmem st2.data.dmem (Blw m) :=
      (hm2.sameOutside_range hwf ww1 (r := 0) (sz := 232) (lo := 8) (hi := 16) rfl
        ((r0_ok hpre bd).2.mono (by decide)) (by simp [List.all_cons])).mono fun _ hq =>
        blw_r0 hpre (by decide) (by decide) hq
    refine freeCall hfree hpre bd hmem hvs hsv h0 hf2 (hm2.kept hwf)
      ((hm2.regs .rsp _ sp1).trans (eval_ptr rfl 8)) hm2.df ((reg_of hm2 di1).trans hA.rbp) hpc2
      fun st3 hpc3 hsp3 hdf3 hcs fo => .done _ ?_
    exact fin st3 hpc3 hsp3 hdf3 ((hcs .rbx rfl).trans (hm2.regs _ _ b1)) ((hcs .r12 rfl).trans (hm2.regs _ _ q1))
      ((hcs .r13 rfl).trans (hm2.regs _ _ r1)) ((hcs .r14 rfl).trans (hm2.regs _ _ s1))
      ((hcs .r15 rfl).trans (hm2.regs _ _ t1)) fo

/-- **`free(b)`.** -/
theorem freeBOk {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    FreeBOk k := by
  intro m g c st hpre hA
  have bd := hA.tl.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, -⟩ := geo hpre
  have hK : KS = 856 := rfl
  have hbM : Mapped st.data.dmem (bV m) 24 :=
    mapped_wr hpre bd (r := (bV m, 24)) (by simp [wrL]) (hpre.wMap (bV m, 24) (by simp)).1
  have hbN : NoWrap (bV m) 24 := (hpre.wMap (bV m, 24) (by simp)).2
  obtain ⟨-, a1, -⟩ := PSumHead.sep3 hpre
  unfold Apart at a1
  rw [hs0, hsz0] at a1
  let E := Env.ofMachine st.data [(r0 m, 232), (bV m, 24)] (fun _ => 0) (Host.addrOf (k + 218)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨r0_ok hpre bd, ⟨hbM, hbN⟩, trivial⟩
    (List.Pairwise.cons (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; show Apart (r0 m) 232 (bV m) 24; unfold Apart; rw [hr0]; omega)
      (List.Pairwise.cons (fun _ h => by cases h) .nil))
  have hsp : rspOf st.data = r0 m + BitVec.ofNat 64 16 := bd.rsp.trans (b_r0 m)
  have hm0 : Match E (init [232, 24] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S214 st.data := (hm0.withAlign (r := 0) (k := 4) (r0_al hpre)).withAlias (x := .reg .rbx)
    (r := 1) (o := 0) (by rw [Env.base_eq (r := 1) rfl]; show reg st.data .rbx = _; rw [hA.rbx]; simp)
  ok_split w214_ok with c0 k0 sp0 mem0 rg0 c1 k1 di1 sp1 w81 ww1 rg1
  simp only [PSumWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at k0 k1
  obtain ⟨-, b0, -, -, -, -, -, -, -, -, -, q0, r0', s0, t0⟩ := k0
  obtain ⟨-, b1, -, -, -, -, -, -, -, -, q1, r1, s1, t1⟩ := k1
  have hcap : E.load 1 0 8 = word st.data.dmem (bV m) := by
    rw [load_eq (r := 1) rfl hbM (by decide), BitVec.add_zero]
  have hvs : ∀ v ∈ [aV m, sV m, pV m, oV m], v ∈ hd5 m := by simp [hd5, vs0]
  have hsv : sV m ∈ [aV m, sV m, pV m, oV m] := by simp
  have hmem : Mem m st.data.dmem (bV m :: [aV m, sV m, pV m, oV m]) :=
    hA.mem.perm (List.Perm.swap (bV m) (aV m) [sV m, pV m, oV m])
  have fin : ∀ st3 : MachineState, st3.pc = Host.addrOf (k + 218) → rspOf st3.data = B m →
      st3.data.df = m.df → reg st3.data .rbx = reg st.data .rbx → reg st3.data .r12 = reg st.data .r12 →
      reg st3.data .r13 = reg st.data .r13 → reg st3.data .r14 = reg st.data .r14 →
      reg st3.data .r15 = reg st.data .r15 → FreeOut m st.data.dmem st3.data.dmem [aV m, sV m, pV m, oV m] →
      At218 k m g c st3 := by
    intro st3 hpc3 hsp3 hdf3 hbx h12 h13 h14 h15 fo
    have vp := fo.vec (pV m) (by simp)
    have vs := fo.vec (sV m) (by simp)
    have hlen : lenAt st3.data.dmem (sV m) = lenAt st.data.dmem (sV m) := by
      have := congrArg List.length vs.1
      simpa only [vecP, elP, List.length_map, List.length_range] using this
    refine ⟨hpc3, ⟨⟨hsp3, fo.ws, hdf3, fo.fr, fo.ko, fo.lv⟩, hA.tl.gk, vp.1.trans hA.tl.ep, fo.lp.trans hA.tl.lp,
      by unfold capAt; rw [vp.2]; exact hA.tl.pcap, ⟨hlen.trans hA.tl.tr.slen, fun r s' h => hA.tl.tr.cont r s'
      (fo.ps ▸ h)⟩, h13.trans hA.tl.r13, h14.trans hA.tl.r14, h15.trans hA.tl.r15⟩, fo.mem,
      (fo.vec (aV m) (by simp)).1.trans hA.ea, (fo.vec (oV m) (by simp)).1.trans hA.eb, hbx.trans hA.rbx⟩
  refine walk_then hp w214 hwf (by walk_ret) hA.pc hm ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ ?_,
    fun st2 ⟨hm2, hc2, hpc2⟩ => ?_, trivial⟩
  · -- no block
    have hd : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf mem0
    have h0 : capAt st.data.dmem (bV m) = 0 := by
      have h : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = true := hc2.1
      rw [hcap] at h
      simp only [CmpOp.apply, low_W64, beq_iff_eq] at h
      unfold capAt; rw [h]; rfl
    exact fin st2 hpc2 ((hm2.regs .rsp _ sp0).trans ((eval_ptr rfl 16).trans (b_r0 m).symm))
      (hm2.df.trans bd.df) (hm2.regs _ _ b0) (hm2.regs _ _ q0) (hm2.regs _ _ r0') (hm2.regs _ _ s0)
      (hm2.regs _ _ t0) (freeSkip hpre bd hmem hvs hsv hd)
  · -- `free`
    have h0 : capAt st.data.dmem (bV m) ≠ 0 := by
      have h : CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 0) = false := hc2.1
      rw [hcap] at h
      simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
      intro hc
      exact h (by apply BitVec.eq_of_toNat_eq; unfold capAt at hc; rw [hc]; rfl)
    have hf2 : SameOutside st.data.dmem st2.data.dmem (Blw m) :=
      (hm2.sameOutside_range hwf ww1 (r := 0) (sz := 232) (lo := 8) (hi := 16) rfl
        ((r0_ok hpre bd).2.mono (by decide)) (by simp [List.all_cons])).mono fun _ hq =>
        blw_r0 hpre (by decide) (by decide) hq
    refine freeCall hfree hpre bd hmem hvs hsv h0 hf2 (hm2.kept hwf)
      ((hm2.regs .rsp _ sp1).trans (eval_ptr rfl 8)) hm2.df ((reg_of hm2 di1).trans hA.rbp) hpc2
      fun st3 hpc3 hsp3 hdf3 hcs fo => .done _ ?_
    exact fin st3 hpc3 hsp3 hdf3 ((hcs .rbx rfl).trans (hm2.regs _ _ b1)) ((hcs .r12 rfl).trans (hm2.regs _ _ q1))
      ((hcs .r13 rfl).trans (hm2.regs _ _ r1)) ((hcs .r14 rfl).trans (hm2.regs _ _ s1))
      ((hcs .r15 rfl).trans (hm2.regs _ _ t1)) fo

end

end

end X86.Pilot.PSumFree
