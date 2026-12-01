module

public import X86.Pilot.GrpOrdEnd3

/-!
# `child::group_order`: from 180 to the return

`fin`: the assertion's panic refuted, `free(order)` when `order` has a block, the return.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Cfg
  X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

theorem fin {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {st : MachineState} (hA : At180 k m ob rb st) :
    Eventually (stepX) (Ret m) st := by
  have hk := hA.mem.cf.kept
  have hwf := wf180 (k := k) h hk
  have hm := match180 (k := k) h hk hA.rsp hA.mem.cf
  have hn24 := h.n24
  have hgl := gN_le h
  ok_split w180_ok with ret1 di2 sp2 cs2 ww2 rr2 ret185
  let E := E180 k m st.data
  have hr : E.regs .r12 = E.regs .r8 := hA.r12.trans hA.r8.symm
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (nOf m) :=
    (load_eq (r := 0) rfl (hwf.mapped 0 _ _ rfl) (by decide)).trans (hA.mem.vec (24, BitVec.ofNat 64 (nOf m)) (by simp))
  have c24 : ∀ b, (SBool.cmp .eq .W64 (.load 0 24 8) (.lit 0)).eval E = b → (b = true ↔ nOf m = 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [hl24] at hb
    rw [← hb, beq_iff_eq]
    exact ⟨fun e => ofNat_inj64 (by omega_only [hn24]) (by decide) e, fun e => by rw [e]⟩
  refine walk_then hp w180 hwf (by walk_ret) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (exitE h (memE0 hA rfl rfl ((c24 _ hc.2.1).mp rfl)) ret1 hm1 hpc),
    fun st1 ⟨hm1, hc, hpc⟩ => ?_, trivial⟩
  · exfalso
    exact absurd ((neq_r E hr).symm.trans hc.1) (by decide)
  have hn : nOf m ≠ 0 := fun e => absurd ((c24 _ hc.1).mpr e) (by decide)
  have g := h.geo
  have fn := h.frame.2.1
  unfold NoWrap at fn
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)) :=
    hm1.sameOutside_range hwf ww2 (r := 0) (b := B m) (sz := 160) (lo := 8) (hi := 16) rfl
      (h.frame.2.1.mono (by decide)) (by decide)
  have hk1 := hm1.kept hwf
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (hm1.regs _ _ sp2).trans (eval_ptr rfl 8)
  have hcf1 : CallFrame m (B m) (ws m) st1.data := hA.mem.cf.walk hm1 hwf ww2 (r := 0) (sz := 160) rfl
    (avoid_ws m (by decide)) fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne
  have hdi : reg st1.data .rdi = ob := (hm1.regs _ _ di2).trans hA.rbx
  obtain ⟨o0, hFo, hlo⟩ := hA.mem.blk.onz hn
  have hlive : live st1.data.dmem ob = some (24 * nOf m) :=
    (live_W h hf1 (fun q hq => inW h (by decide) (by decide) hq) ob).trans hlo
  have e8 : (rspOf st1.data).toNat = (B m).toNat + 8 := by rw [hsp1, toNat_add_ofNat _ _ (by omega_only [fn])]
  have ew : (win st1.data).toNat = (B m).toNat + 8 - stack := by
    unfold win
    rw [toNat_below (by omega_only [e8, g.b, g.lo]), e8]
  obtain ⟨wM, wN, wG, -, -⟩ := h.sub (b := win st1.data) (k := stack + 8) (by omega_only [ew, g.w, g.b, g.lo])
    (by omega_only [ew, g.w, g.b, g.lo])
  have hkk : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hP : FreePre st1.data := ⟨⟨by omega_only [e8, g.b, g.lo], wM.of_kept hkk, wN, wG,
    (hm1.df.trans hA.mem.cf.df).trans h.df⟩, .inr ⟨24 * nOf m, by rw [hdi]; exact
      ⟨hlive, hFo.2.2.1.of_kept hk1, hFo.1, hFo.2.2.2, AllocZeroed.fresh_apart hFo (by omega) wM (by omega) wN⟩⟩⟩
  refine CallFrame.free hcf1 hpc hfree hP (X := fun q => InRange ob (24 * nOf m) q ∨ InRange base size q ∨
    InRange (win st1.data) stack q) (Rf := InRange ob (24 * nOf m)) (fun d' hq => ?_) (fun pr hpr j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, -, -, hfr, hso⟩ := hq.2 (24 * nOf m) (by rw [hdi]; exact hlive) (by rw [hdi]; exact o0)
    rw [hdi] at hfr hso
    exact ⟨hfr, hso⟩
  · have ho := ws_off hpr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact ob_fr h hFo hn (by omega) hx
    · exact not_inRange_of_apart h.frame.2.2.1 h.frame.2.1 base_nw (by omega) hx
    · rw [inRange_iff (wN.mono (by omega_only [])), ew, toNat_add_ofNat _ _ (by omega_only [fn, ho, hj])] at hx
      omega_only [hx, ho, g.b, g.lo]
  · obtain ⟨-, hob, hlo2, hfr, hso⟩ := hq.2 (24 * nOf m) (by rw [hdi]; exact hlive) (by rw [hdi]; exact o0)
    rw [hdi] at hob hlo2 hfr hso
    have hE := afterFree h hA hn hf1 hk1 hsp1 hob hlo2 hfr hso hcfo
    have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := hsp2.trans (by rw [hsp1, BitVec.add_assoc]; rfl)
    have hwf2 := wf180 (k := k) h hE.cf.kept
    have hm2 := match180 (k := k) h hE.cf.kept hsp2' hE.cf
    have h12 : reg st2.data .r12 = BitVec.ofNat 64 (gN m) :=
      (hcs .r12 rfl).trans ((hm1.calleeSaved cs2 .r12 rfl).trans hA.r12)
    have h16 : (E180 k m st2.data).load 0 16 8 = BitVec.ofNat 64 (gN m) :=
      (load_eq (r := 0) rfl (hwf2.mapped 0 _ _ rfl) (by decide)).trans (hE.vec (16, BitVec.ofNat 64 (gN m)) (by simp))
    refine walk_then hp w185 hwf2 (by walk_ret) hpc2 hm2 ⟨fun _ ⟨_, hc2, _⟩ => ?_,
      fun st3 ⟨hm3, _, hpc3⟩ => .done _ (exitE h hE ret185 hm3 hpc3), trivial⟩
    exfalso
    have e := hc2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at e
    rw [show (E180 k m st2.data).regs .r12 = _ from h12, h16] at e
    simp at e

end

end

end X86.Pilot.GrpOrd
