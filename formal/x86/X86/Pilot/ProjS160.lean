module

public import X86.Pilot.ProjFin
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the last free and the return

`w160`: no tasks (the array's capacity zero), the epilogue and the return; else `free(parts)` and `w165`, the
epilogue and the return (`step160`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)

@[expose] public section

theorem cs_pop {q : Reg64} (hq : calleeSaved q = true) : q ∈ popL.map Prod.fst := by
  cases q <;> simp_all [calleeSaved, popL]

theorem mem8 {m : MachineData} {c q : BitVec 64} : (8, BitVec.ofNat 64 (tot m)) ∈ ws5 m c q := by
  simp [ws5, ws4]

theorem memR {m : MachineData} {c q : BitVec 64} : (160, word m.dmem (rspOf m)) ∈ ws5 m c q := by
  simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS]

theorem b168 (m : MachineData) : B m + BitVec.ofNat 64 168 = rspOf m + 8#64 := by
  rw [show (168 : Nat) = 160 + 8 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc, b160]

theorem popW {m : MachineData} {c q : BitVec 64} {d : DataMem} (hw : WordsAt d (B m) (ws5 m c q)) :
    ∀ x ∈ popL, x.2 + 8 ≤ 168 ∧ word d (B m + BitVec.ofNat 64 x.2) = m.regs.get64 x.1 := by
  intro x hx
  simp only [popL, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hw (112, reg m .rbx) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (120, reg m .r12) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (128, reg m .r13) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (136, reg m .r14) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (144, reg m .r15) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩
  · exact ⟨by decide, hw (152, reg m .rbp) (by simp [ws5, ws4, ws3, ws2, ws1, ws0, wsS])⟩

section
variable [AllocModel] [XHost]

/-- **The last free and the return.** -/
theorem step160 {D k : Nat} {X : PIx} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {st92 : MachineState} (hA : A92 D k X m p c q st92)
    {st : MachineState} (hC : C160 D k X m p c q st92.data.dmem st) : Eventually stepX (Ret D X m) st := by
  have hN := nums h
  have zR := hN.zR
  have z456 := hN.z456
  have bN := hN.bN
  have kN := hN.kN
  have r8 := hN.r8
  have hw := h.wNw
  unfold NoWrap at hw
  obtain ⟨b0m, b0n, b0g, -, -⟩ := reg0 h
  have b0m' := b0m.of_kept hC.fs.cf.kept
  have hP := hA.parts
  have hR := hA.rows
  have tC := h.totC
  let E := Env.ofMachine st.data [(B m, 168)] (fun _ => 0) (Host.addrOf (k + 165)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m', b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := hC.fs.rsp
  have hm : Match E S160 st.data := by match_with using [S160] [hrsp] []
  have h8 : E.load 0 8 8 = BitVec.ofNat 64 (tot m) :=
    (load_eq (r := 0) rfl b0m' (by decide)).trans (hC.fs.cf.words (8, BitVec.ofNat 64 (tot m)) mem8)
  ok_split w160_ok with a_k a_bx a_bp a_sp a_12 a_13 a_14 a_15 a_mem a_rg b_cs b_k b_di b_sp b_ret b_ww b_rg
  ok_split pop_ok with p0 p1
  refine walk_then hp w160 hwf (by walk_ret) hC.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- No tasks: the return.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf a_mem
    refine ⟨exit_ret (r := 0) rfl b0m' (o := 160) (by decide) (hC.fs.cf.words (160, word m.dmem (rspOf m)) memR) hpc1,
      exit_rsp hm1 rfl a_sp (k := 168) (b168 m), post_of h hA hC.fs (by rw [hd]; exact fun _ _ => rfl)
        (fun a ha _ => by rw [hd]; exact ha) (fun a _ => by rw [hd])
        (exit_saved hm1 rfl b0m' p0 (popW hC.fs.cf.words) fun q hq hn => absurd (cs_pop hq) hn)
        (hm1.df.trans hC.fs.cf.df)⟩
  · -- `free(parts)`.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
    rw [h8, eqN] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    have ht : 0 < tot m := by
      refine Nat.pos_of_ne_zero fun e => hc1 ?_
      rw [e]
    obtain ⟨hp0, hFa, hla⟩ := hP.arr ht
    have pnw := hFa.1
    unfold NoWrap at pnw
    have hww : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf b_ww (r := 0) (sz := 168) (lo := 0) (hi := 8) rfl (b0n.mono (by decide))
        (by decide)
    rw [BitVec.add_zero, Nat.sub_zero] at hww
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 b_sp).trans (ptr0 rfl)
    have hdi : reg st1.data .rdi = p := (reg_of hm1 b_di).trans hC.r15
    have cf1 : CallFrame m (B m) (ws5 m c q) st1.data :=
      X86.Cfg.CallFrame.walk1 hC.fs.cf hm1 hwf b_ww (r := 0) (sz := 168) rfl rfl rfl
    have fK : ∀ a, InRange (B m) 8 a → InRange (K D X m) (Z D X) a := fun a ha =>
      inK h (InRange.mono ha (by decide))
    have hlv1 : ∀ a, live st1.data.dmem a = live st.data.dmem a := live_eq hww fun i hi hx => notK h hi (fK _ hx)
    have selfp : InRange p (24 * tot m) p := (inRange_iff hFa.1).mpr ⟨Nat.le_refl _, by omega⟩
    have hnp : ∀ b' < tot m, pcap st92.data.dmem p b' ≠ 0 → p ≠ pptr st92.data.dmem p b' :=
        fun b' hb' hc' e => by
      obtain ⟨-, hF', -⟩ := (hP.each b' hb').blk hc'
      have self' : InRange (pptr st92.data.dmem p b') (16 * (pcap st92.data.dmem p b').toNat)
          (pptr st92.data.dmem p b') := (inRange_iff hF'.1).mpr ⟨Nat.le_refl _, by have := pos16 hc'; omega⟩
      exact nboth (hP.ap b' hb' hc') hF'.1 hFa.1 self' (by rw [← e]; exact selfp)
    have aM : Mapped st1.data.dmem p (24 * tot m) := fun i hi => by
      have hin : InRange p (24 * tot m) (p + BitVec.ofNat 64 i) :=
        (inRange_iff hFa.1).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      exact hk1 _ (hC.fs.kept _ (hFa.2.2.1 i hi) (arr_nf hP (Nat.le_refl _) hin))
    have eWin : (Alloc.win st1.data).toNat = (B m).toNat - stack := by
      unfold Alloc.win
      rw [toNat_below (by rw [hsp1, bN]; omega), hsp1]
    have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
      mapped_sub h.wMap h.wNw (by rw [eWin, kN, bN]; omega) (by rw [eWin, kN, bN]; omega)
    have wNw : NoWrap (Alloc.win st1.data) (stack + 8) := by unfold NoWrap; rw [eWin, bN]; omega
    have hwK : ∀ a, InRange (Alloc.win st1.data) stack a → InRange (K D X m) (Z D X) a := fun a ha => by
      have := inN (wNw.mono (by omega)) ha
      rw [eWin, bN] at this
      exact (inRange_iff (by omega)).mpr (by omega)
    have hlv : live st1.data.dmem (reg st1.data .rdi) = some (24 * tot m) := by
      rw [hdi, hlv1, hC.fs.lv _ hnp, hla]
    have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hp0
    have hP1 : FreePre st1.data := by
      refine ⟨⟨by rw [hsp1, bN]; omega, wM.of_kept cf1.kept, wNw, ?_, cf1.df.trans h.df⟩,
        .inr ⟨24 * tot m, ?_⟩⟩
      · have wg := h.wG
        unfold Apart at wg ⊢
        rw [eWin, bN]
        omega
      · rw [hdi]
        exact ⟨by rw [← hdi]; exact hlv, aM, hFa.1, hFa.2.2.2, apart_ns (by omega) (by omega) hFa.2.1 wM⟩
    have pnone : ∀ a, InRange (reg st1.data .rdi) (24 * tot m) a → m.dmem.get? a = none :=
      fun a ha => by rw [hdi] at ha; exact fresh_none hFa ha
    refine CallFrame.free cf1 hpc1 hfree hP1 (X := fun a => InRange (reg st1.data .rdi) (24 * tot m) a ∨
      InRange base size a ∨ InRange (Alloc.win st1.data) stack a)
      (Rf := InRange (reg st1.data .rdi) (24 * tot m)) (fun d' hq => ?_) (fun w hw' i hi hx => ?_)
      fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · have h' := hq.2 _ hlv hnz
      exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
    · have ho := ws5_le w hw'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have hbn : (B m + BitVec.ofNat 64 (w.1 + i)).toNat = (B m).toNat + (w.1 + i) := frame_nat b0n (by omega)
      rcases hx with hx | hx | hx
      · have := b0m _ (show w.1 + i < 168 by omega)
        rw [pnone _ hx] at this
        exact absurd this (by decide)
      · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
      · have := inN (by rw [eWin, bN]; omega) hx
        rw [hbn, eWin] at this
        omega
    obtain ⟨-, -, hlq, hfr2, hso⟩ := hq.2 _ hlv hnz
    have b0m2 : Mapped st2.data.dmem (B m) 168 := hcfo.kept_of b0m fun i hi hr => by
      have := b0m i hi
      rw [pnone _ hr] at this
      exact absurd this (by decide)
    let E2 := Env.ofMachine st2.data [(B m, 168)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨b0m2, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hrsp2 : st2.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := by
      show rspOf st2.data = _
      rw [hsp2, hsp1]
    have hm2 : Match E2 S165 st2.data := by match_with using [S165] [hrsp2] []
    ok_split w165_ok with c_k c_bx c_bp c_sp c_12 c_13 c_14 c_15 c_mem c_rg
    refine walk_then hp w165 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 c_mem
    refine ⟨exit_ret (r := 0) rfl b0m2 (o := 160) (by decide) (hcfo.words (160, word m.dmem (rspOf m)) memR) hpc3,
      exit_rsp hm3 rfl c_sp (k := 168) (b168 m), post_of h hA hC.fs ?_ (fun a ha hn => ?_) (fun a ha => ?_)
        (exit_saved hm3 rfl b0m2 p1 (popW hcfo.words) fun q hq hn => absurd (cs_pop hq) hn)
        (hm3.df.trans hcfo.df)⟩
    · rw [hd3]
      refine (hww.trans hfr2).mono fun a ha => ?_
      rcases ha with ha | ha | ha | ha
      · exact .inr (.inr (fK a ha))
      · rw [hdi] at ha
        exact .inl ⟨ht, ha⟩
      · exact .inr (.inl ha)
      · exact .inr (.inr (hwK a ha))
    · rw [hd3]
      exact hso.2.1 a (by rw [hdi]; exact fun h' => hn ⟨ht, h'⟩) (hk1 a ha)
    · rw [hd3, hlq a (by rw [hdi]; exact ha ht), hlv1]

end

end

end X86.Pilot.Proj
