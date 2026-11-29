module

public import X86.Pilot.LeavesHeadF
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: a column or product term with `n < 8`

`partial::<F64>` of a column's words past `n` (`partPre`: its precondition from the frame's facts and what its contract
gives); from the term head, a column (`wQc`, to `CQ`) or a product's first column (`wQp`, to `P1`).
-/

namespace X86.Pilot.LeavesHeadQ

open X86.Sym X86.Code.F.Leaves X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls X86.Pilot.LeavesLoop X86.Pilot.LeavesTail X86.Pilot.LeavesVec
  X86.Pilot.LeavesHeadKit

@[expose] public section

theorem wQc_ok1 : (wQc.S1.reg .rsp == some (.ptr 0 120) && wQc.S1.reg .rdi == some (.ptr 0 256) &&
    wQc.S1.reg .rsi == some (.load 2 0 8) && wQc.S1.reg .rdx == some (.load 2 8 8) &&
    wQc.S1.reg .rcx == some (.load 0 144 8) && wQc.S1.reg .r8 == some (.load 0 176 8) &&
    wQc.S1.reg .r12 == some (.ptr 0 256) && wQc.S1.reg .r14 == some (.load 1 24 8) &&
    wQc.S1.reg .rbx == some (.load 1 32 8) && wQc.S1.reg .r15 == some (.reg .r14) && keeps wQc.S1 [.r13, .rbp] &&
    spillS wQc.S1 && writesWithin wQc.S1 [(0, 120, 128), (0, 736, 992)] && wQc.S1.regions == [1024, 40, 16]) = true :=
  by decide +kernel

theorem wQp_ok7 : (wQp.S7.reg .rsp == some (.ptr 0 120) && wQp.S7.reg .rdi == some (.ptr 0 256) &&
    wQp.S7.reg .rsi == some (.load 2 0 8) && wQp.S7.reg .rdx == some (.load 2 8 8) &&
    wQp.S7.reg .rcx == some (.load 0 144 8) && wQp.S7.reg .r8 == some (.load 0 176 8) &&
    wQp.S7.reg .r12 == some (.load 1 16 8) && wQp.S7.reg .r14 == some (.load 0 176 8) &&
    wQp.S7.reg .r15 == some (.load 1 32 8) && wQp.S7.reg .rbx == some (.ptr 0 192) && keeps wQp.S7 [.r13, .rbp] &&
    loadSym wQp.S7.mem 0 224 8 == .load 1 24 8 && spillS wQp.S7 &&
    writesWithin wQp.S7 [(0, 120, 128), (0, 224, 232), (0, 736, 992)] && wQp.S7.regions == [1024, 40, 16]) = true := by
  decide +kernel

variable [Host]

/-- **`partial` of column `c`'s words from `z`, `n < 8`**: its precondition, and its words `load_k` reads at 256. -/
theorem partPre {m : MachineData} (hpre : Pre m) {t c : Nat} (hC : ColOk m t c) (hsmall : nN m < 8) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (InRange (T m) 1104))
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 256) (hsi : d.regs.get64 .rsi = colData m c)
    (hdx : d.regs.get64 .rdx = word m.dmem (hA m c + BitVec.ofNat 64 8)) (hcx : d.regs.get64 .rcx = zW m)
    (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 (nN m)) (hsp : rspOf d = FB m + BitVec.ofNat 64 120) :
    Partial.Pre d ∧ ∀ d' : MachineData, Partial.Post d d' →
      (∀ e < 8, fwd m d'.dmem (256 + 8 * e) = ld m c e) ∧
      SameOutside d.dmem d'.dmem (fun q => InRange (FB m + BitVec.ofNat 64 256) 64 q ∨
        InRange (FB m + BitVec.ofNat 64 56) 64 q) ∧ Saved d d' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hwn : wn m = nN m := Nat.min_eq_left (by omega)
  have dT := hC.dT
  have d0 := hC.dNw
  rw [hwn] at dT d0
  unfold Apart at dT
  unfold NoWrap at d0
  have eO := fb_add hpre (o := 256) (by decide)
  have eZ := fb_add hpre (o := 56) (by decide)
  have hn8 : Partial.nOf d = nN m := by unfold Partial.nOf; rw [h8, lt64 (by omega)]
  have hz : Partial.zoneOf d = FB m + BitVec.ofNat 64 56 := by
    unfold Partial.zoneOf
    rw [hsp, show (120 : Nat) = 56 + 64 from rfl, ← fb_off, BitVec.add_sub_cancel]
  have hval : Partial.valOf d = dataA m c := by unfold Partial.valOf dataA; rw [hsi, hcx]
  have hout : Partial.outOf d = FB m + BitVec.ofNat 64 256 := hdi
  have hlen := hC.len
  rw [hwn] at hlen
  have dMap := hC.dMap
  rw [hwn] at dMap
  refine ⟨⟨hn8 ▸ hsmall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun d' hQ => ?_⟩
  · unfold Partial.iOf Partial.lenOf
    rw [hn8, hcx, hdx]
    unfold colLen zN at hlen
    omega
  · rw [hsp, fb_add hpre (by decide)]; omega
  · rw [hout]; exact (mapF hpre hk (by decide)).1
  · rw [hout]; exact (mapF hpre hk (by decide)).2
  · rw [hz]; exact (mapF hpre hk (by decide)).1
  · rw [hz]; exact (mapF hpre hk (by decide)).2
  · rw [hval, hn8]; exact dMap.of_kept hk
  · rw [hval, hn8]; exact d0
  · unfold Apart; rw [hout, hz, eO, eZ]; omega
  · unfold Apart; rw [hout, hval, hn8, eO]; omega
  · unfold Apart; rw [hz, hval, hn8, eZ]; omega
  obtain ⟨hw, hfr, hsv⟩ := hQ
  rw [hout, hz] at hfr
  refine ⟨fun e he => ?_, hfr, hsv⟩
  have h := hw e he
  rw [hout, hn8, hval] at h
  rw [fb_off] at h
  unfold fwd ld
  rw [h]
  split
  · rename_i hlt
    exact keepIn hpre hf (n := 8 * nN m) (by unfold NoWrap; omega) (by unfold Apart; omega) (by omega)
  · rfl

/-- **A column term, `n < 8`**: `partial` of its words, to `CQ`. -/
theorem hStepQc {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk0 : tag m t = 0)
    (hsmall : nN m < 8) : Eventually (step1 Host.exe) (CQ k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  have hC := hT.colI (by omega)
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  have a2 := fbApart hpre hC.hT
  let R := [(FB m, 1024), (tA m t, 40), (hA m (tI m t), 16)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 216)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, ⟨hC.hMap.of_kept hk, hC.hNw⟩, trivial⟩
    (by simp [E, R, a1, a2, hC.ht.symm])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl hC.hMap hC.hNw hC.hT ho
  have hm : Match E SHq st.data := by
    have h0 : Match E (init [1024, 40, 16] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc (((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_) fun r hr => hH.acc r hr
    · show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hv.c184, hv.t8, shl4, Env.base_eq (b := hA m (tI m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have hnn : nN m < 2 ^ 64 := by omega
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have eI := cUlt (E := E) hv.t8 hv.c152 (by unfold tI; exact (tw m t 8).isLt) hcn
  have eN7 := cN7 (E := E) hv.c176 hnn
  have hi := hC.lt
  have hk0' : (tw m t 0).toNat = 0 := hk0
  ok_split wQc_ok1 with q_sp q_di q_si q_dx q_cx q_8 q_12 q_14 q_bx q_15 q_kp q_sl q_ww q_rg
  refine walk_then hp wQc hwf (by walk_ret) hH.pc hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · -- `partial`.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 q_kp (by simp))
    have h20 := hhd 0 (by decide)
    rw [BitVec.add_zero] at h20
    obtain ⟨hP, hQ⟩ := partPre hpre hC hsmall hB1.cf.kept hB1.fr ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256))
      ((hm1.regs .rsi _ q_si).trans h20) ((hm1.regs .rdx _ q_dx).trans (hhd 8 (by decide)))
      ((hm1.regs .rcx _ q_cx).trans hv.c144) ((hm1.regs .r8 _ q_8).trans hv.c176)
      ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
    refine call_leaf hpc1 hpart hP fun st2 hpc2 hsp2 hQ2 => .done _ ?_
    obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
    have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
        p.toNat < (FB m).toNat + 736 := fun p hp => hp.elim (fun h => by have := inF hpre (by decide) h; omega)
      (fun h => by have := inF hpre (by decide) h; omega)
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 q_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [q_rg]; rfl) q_sl) hfr hX,
      base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
        fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
          (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
      hk0, rsp_back ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120)) hsp2,
      (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ q_12).trans (eval_ptr rfl 256)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ q_14).trans hv.t24),
      (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ q_bx).trans hv.t32),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ q_15).trans hH.r14), hld⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN7] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega

/-- **A product term, `n < 8`**: `partial` of its first column's words, to `P1`. -/
theorem hStepQp {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hH : LH k m t st) (hk1 : tag m t = 1)
    (hsmall : nN m < 8) : Eventually (step1 Host.exe) (P1 k m t) st := by
  have hB := hH.base
  have hk := hB.cf.kept
  have hT := hpre.terms hH.zr t hH.tl
  have hC := hT.colI (by omega)
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have a1 := fbApart hpre hT.tT
  have a2 := fbApart hpre hC.hT
  let R := [(FB m, 1024), (tA m t, 40), (hA m (tI m t), 16)]
  let E := Env.ofMachine st.data R (accV m t) (Host.addrOf (k + 161)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hT.tMap.of_kept hk, hT.tNw⟩, ⟨hC.hMap.of_kept hk, hC.hNw⟩, trivial⟩
    (by simp [E, R, a1, a2, hC.ht.symm])
  have hv : HV m t E := hv_of hpre hB hH.zr hT rfl rfl
  have hhd : ∀ o, o + 8 ≤ 16 → (Sym.load 2 o 8).eval E = word m.dmem (hA m (tI m t) + BitVec.ofNat 64 o) :=
    fun o ho => loadIn hpre hB.fr hk (r := 2) rfl hC.hMap hC.hNw hC.hT ho
  have hm : Match E SHq st.data := by
    have h0 : Match E (init [1024, 40, 16] [(.rsp, .ptr 0 128), (.rbx, .ptr 0 192)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 128).symm,
        hH.rbx.trans (eval_ptr rfl 192).symm, trivial⟩ trivial trivial trivial
    refine match_withAcc (((h0.withAlign (alignF hpre rfl)).withAlias ?_).withAlias ?_) fun r hr => hH.acc r hr
    · show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hv.c232, hH.r13, mul40, Env.base_eq (b := tA m t) (n := 40) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.load 0 184 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 1 8 8).eval E)
        (BitVec.ofNat 64 4)) = _
      rw [hv.c184, hv.t8, shl4, Env.base_eq (b := hA m (tI m t)) (n := 16) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact (BitVec.add_zero _).symm
  have hcn : colsN m < 2 ^ 64 := (m.regs.get64 .rcx).isLt
  have hnn : nN m < 2 ^ 64 := by omega
  have eT0 := cT0 (E := E) hv.t0
  have eT1 := cT1 (E := E) hv.t0 hT.kind
  have eI := cUlt (E := E) hv.t8 hv.c152 (by unfold tI; exact (tw m t 8).isLt) hcn
  have eN7 := cN7 (E := E) hv.c176 hnn
  have hi := hC.lt
  have hk1' : (tw m t 0).toNat = 1 := hk1
  ok_split wQp_ok7 with q_sp q_di q_si q_dx q_cx q_8 q_12 q_14 q_15 q_bx q_kp q_224 q_sl q_ww q_rg
  have eJ := cUlt (E := E) hv.t16 hv.c152 (by unfold tJ; exact (tw m t 16).isLt) hcn
  have eN8 := cN8 (E := E) hv.c176 hnn
  refine walk_then hp wQp hwf (by walk_ret) hH.pc hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.2.1
    dsimp only at h
    rw [eT0] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eT1] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.1
    dsimp only at h
    rw [eI] at h
    simp at h
    omega
  · -- `partial` of the first column.
    intro st1 ⟨hm1, hc, hpc1⟩
    have hB1 : Base m st1 := base_walk hpre hB hm1 hwf rfl q_ww (by decide) (by rw [wordsAvoid_cws]; decide)
      (keeps_reg hm1 q_kp (by simp))
    have h20 := hhd 0 (by decide)
    rw [BitVec.add_zero] at h20
    obtain ⟨hP, hQ⟩ := partPre hpre hC hsmall hB1.cf.kept hB1.fr ((hm1.regs .rdi _ q_di).trans (eval_ptr rfl 256))
      ((hm1.regs .rsi _ q_si).trans h20) ((hm1.regs .rdx _ q_dx).trans (hhd 8 (by decide)))
      ((hm1.regs .rcx _ q_cx).trans hv.c144) ((hm1.regs .r8 _ q_8).trans hv.c176)
      ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120))
    have h224 : fwd m st1.data.dmem 224 = tw m t 24 := by
      unfold fwd
      rw [hm1.word hwf (r := 0) (o := 224) (sz := 1024) (by rw [q_rg]; rfl) rfl (by decide), q_224]
      exact hv.t24
    refine call_leaf hpc1 hpart hP fun st2 hpc2 hsp2 hQ2 => .done _ ?_
    obtain ⟨hld, hfr, hsv⟩ := hQ st2.data hQ2
    have hX : ∀ p, (InRange (FB m + BitVec.ofNat 64 256) 64 p ∨ InRange (FB m + BitVec.ofNat 64 56) 64 p) →
        p.toNat < (FB m).toNat + 736 := fun p hp => hp.elim (fun h => by have := inF hpre (by decide) h; omega)
      (fun h => by have := inF hpre (by decide) h; omega)
    refine ⟨hpc2, ⟨hH.zr, hH.tl, (hsv.1 .r13 rfl).trans ((keeps_reg hm1 q_kp (by simp)).trans hH.r13),
      spill_keep hpre (spill_of hm1 hwf rfl (by rw [q_rg]; rfl) q_sl) hfr hX,
      base_call hpre hB1 hsv hfr (fun p hp => hp.elim (inF_fb hpre (by decide)) (inF_fb hpre (by decide)))
        fun q hq j hj hx => hx.elim (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)
          (cws_off hpre (by rw [wordsOff_cws]; decide) (by decide) q hq j hj)⟩,
      hk1, hsmall, rsp_back ((hm1.regs .rsp _ q_sp).trans (eval_ptr rfl 120)) hsp2,
      (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ q_bx).trans (eval_ptr rfl 192)),
      (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ q_12).trans (hv.t16.trans (toN _).symm)),
      (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ q_14).trans hv.c176),
      (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ q_15).trans hv.t32), ?_, hld⟩
    unfold fwd at h224 ⊢
    have g := fbNw hpre
    unfold NoWrap at g
    have e1 := fb_add hpre (o := 224) (by decide)
    rw [hfr.word fun i hi hx => by
      rcases hx with h | h <;>
        (have := inF hpre (by decide) h; rw [toNat_add_ofNat _ _ (by omega), e1] at this; omega)]
    exact h224
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega
  · intro st' ⟨_, hc, _⟩
    have h := hc.2.2.2.1
    dsimp only at h
    rw [eN8] at h
    simp at h
    omega

end

end X86.Pilot.LeavesHeadQ
