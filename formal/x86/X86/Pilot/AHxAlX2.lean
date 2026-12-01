module

public import X86.Pilot.AHxAlX
public import X86.Pilot.AHxCaExt

/-!
# `cpu::execute::alloc`: `w28` and `extend`

`step28`: `w28` writes `next_free = nf`; when `nf` is below the powers' length, the point 37 with the memory after the
walk; else `extend(g, nf)` (`extPre`), its return (`gstep`, the powers' length `nf + 1`, the coarse map's length by
`crsM_len`, the index's header by `idxKeep`) and the point 37 with `extend`'s memory.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The frame and the `GPow`'s header are apart. -/
theorem fr_g {m : MachineData} (hp : Pre m) : Apart (R 112 m) 120 (gOf m) 24 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hp.mem
  have hNc : N = 4296 := rfl
  exact apart_symm ((LogBelow.apart_in hp.aw.hs (b := R 112 m) (k := 120) (by rw [g1, g2]; omega_only [g3, hNc])
    (by rw [g1, g2]; omega_only [g3, hNc])).mono (by decide) (Nat.le_refl _))

/-- **`extend`'s call and return**, from `w28`'s call leaf, to the point 37. -/
theorem extStep {k : Nat} (hext : Spec (Labels.label GPowN.extL) GPowX.Pre GPowX.Post) {m : MachineData}
    (hpre : Pre m) (hnfle : nfA m ≤ 2 ^ 28) (hclt : clA m < 2 ^ 28) (hge : lenW m.dmem (gOf m) ≤ nfA m)
    {env : Env} {st1 : MachineState}
    (hpc1 : Stop.Ok env k st1 (.call GPowN.extL 37))
    (hfA : SameOutside m.dmem st1.data.dmem fun q => WinN N m q ∨ InRange (pOf m) 4 q)
    (hkA : Kept m.dmem st1.data.dmem) (hnf1 : wordN st1.data.dmem (pOf m) 4 = BitVec.ofNat 64 (nfA m))
    (hrsp : rspOf st1.data = R 112 m) (hrdi : reg st1.data .rdi = gOf m)
    (hrsi : reg st1.data .rsi = BitVec.ofNat 64 (nfA m)) (hdf : st1.data.df = m.df)
    (hbx : reg st1.data .rbx = MOf m) (hbp : reg st1.data .rbp = reg m .rbp)
    (h12 : reg st1.data .r12 = BitVec.ofNat 64 (bA m)) (h13 : reg st1.data .r13 = BitVec.ofNat 64 (nfA m))
    (h14 : reg st1.data .r14 = BitVec.ofNat 64 (clA m)) (h15 : reg st1.data .r15 = gOf m)
    (hws : WordsAt st1.data.dmem (R 112 m) (ws m))
    (cont : ∀ e st', L37 m e → H37 k m e st' → Eventually (stepX) (Ret m) st') :
    Eventually (stepX) (Ret m) st1 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre.mem
  have hNc : N = 4296 := rfl
  obtain ⟨gs1, -, -, el, epw, ecl, eil⟩ := gs0 hpre hfA hkA
  have hdf0 : st1.data.df = false := hdf.trans hpre.mem.stk.df
  have hP := extPre hpre gs1 hrsp hrdi hrsi hnfle hdf0 (by rw [ecl]; have := hpre.cl; omega)
  refine call_leaf hpc1 hext hP fun st2 hpc2 hsp2 hq => ?_
  have hq0 := hq
  obtain ⟨gp2, hlen2, hpw2, hcrs2, hpNew, hcNew, hgl2, hcs2, hdf2⟩ := hq
  have hself : GPowX.selfOf st1.data = gOf m := hrdi
  have hup : GPowX.upOf st1.data = nfA m := by
    show (reg st1.data .rsi).toNat = _
    rw [hrsi, BitVec.toNat_ofNat]; omega
  rw [hself] at gp2 hlen2 hpw2 hcrs2 hpNew hcNew hgl2
  rw [hup] at hlen2 hpw2 hcrs2
  have eWE : (GPowX.WE st1.data).toNat = (rspOf m).toNat - 112 - (stack + 280) := by
    unfold GPowX.WE; rw [hrsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have weN : NoWrap (GPowX.WE st1.data) (stack + 280) := by unfold NoWrap; rw [eWE]; omega_only [g3, g4, g1, hNc]
  have weA : Apart (gOf m) 88 (GPowX.WE st1.data) (stack + 280) :=
    LogBelow.apart_in gs1.aw.hs (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g1]; omega_only [g3, hNc])
  have iK : ∀ o, o + 8 ≤ 32 → word st2.data.dmem (gOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) =
      word st1.data.dmem (gOf m + BitVec.ofNat 64 24 + BitVec.ofNat 64 o) := fun o ho =>
    idxKeep gs1.gp weA weN hgl2 ho
  have iP : GPowX.mP st2.data.dmem (gOf m + BitVec.ofNat 64 24) =
      GPowX.mP st1.data.dmem (gOf m + BitVec.ofNat 64 24) := iK 8 (by decide)
  have iN : GPowX.mN st2.data.dmem (gOf m + BitVec.ofNat 64 24) =
      GPowX.mN st1.data.dmem (gOf m + BitVec.ofNat 64 24) := by
    unfold GPowX.mN; rw [iK 16 (by decide)]
  have iL : GPowX.mL st2.data.dmem (gOf m + BitVec.ofNat 64 24) =
      GPowX.mL st1.data.dmem (gOf m + BitVec.ofNat 64 24) := by
    unfold GPowX.mL; rw [iK 24 (by decide)]
  have n3 : GPowN.NewInN st1.data.dmem (gOf m) (GPowX.mP st2.data.dmem (gOf m + BitVec.ofNat 64 24))
      (24 * GPowX.mN st2.data.dmem (gOf m + BitVec.ofNat 64 24)) := fun i hi => by
    rw [iP]
    rw [iN] at hi
    have hn : GPowX.mN st1.data.dmem (gOf m + BitVec.ofNat 64 24) ≠ 0 := by omega
    exact .inl (.inr (inRange_add (gs1.gp.idx.tbl hn).2.1 hi))
  obtain ⟨gs2, slotK, frK⟩ := gstep hpre gs1 (d := st1.data) ⟨hrsp, fun _ _ => rfl, Kept.refl _, hdf0⟩
    (by rw [eWE, g1]; omega_only [g3, hNc]) (by rw [eWE, g2]; omega_only [g3, hNc])
    (GPowN.GlN.of_gl hgl2 hpre.gp.sNw) gp2 (fun i hi => (hpNew i hi).imp_left .inl)
    (fun i hi => (hcNew i hi).imp_left .inl) n3
  have hnf2 : wordN st2.data.dmem (pOf m) 4 = BitVec.ofNat 64 (nfA m) := (wordN_congr slotK).trans hnf1
  have hcl2 : GPowX.mL st2.data.dmem (gOf m + BitVec.ofNat 64 56) < 2 ^ 36 := by
    have e1 := hcrs2.2.1
    have e2 := crsM_len (GPowX.stOf st1.data.dmem (gOf m + BitVec.ofNat 64 56)) (GPowX.pw st1.data.dmem (gOf m))
      (lenW st1.data.dmem (gOf m)) (nfA m + 1 - lenW st1.data.dmem (gOf m))
    have e3 : (GPowX.stOf st1.data.dmem (gOf m + BitVec.ofNat 64 56)).2.2 =
      GPowX.mL st1.data.dmem (gOf m + BitVec.ofNat 64 56) := rfl
    have := hpre.cl
    rw [e1]
    omega
  have hX : XC m st1.data st2.data := ⟨hfA, hkA, hnf1, fun _ => ⟨hrsp, hrdi, hrsi, hdf0, hq0⟩,
    fun h => absurd hge (by omega)⟩
  refine cont st2.data.dmem st2 ⟨gs2, hnf2, by omega, fun j hj => ?_, hcl2,
    by rw [iL, eil]; exact hpre.il, ⟨_, _, hX, rfl⟩, hnfle, hclt⟩
    ⟨hpc2, hsp2.trans (by rw [hrsp]), (hcs2 .rbx rfl).trans hbx, (hcs2 .rbp rfl).trans hbp,
      (hcs2 .r12 rfl).trans h12, (hcs2 .r13 rfl).trans h13, (hcs2 .r14 rfl).trans h14, (hcs2 .r15 rfl).trans h15,
      fun p hp => ?_, hdf2.trans hdf, fun _ _ => rfl, Kept.refl _⟩
  · rw [hpw2 j hj, el]
    exact AHxCa.powM_congr (fun j hj => epw j (Nat.lt_of_lt_of_le hj hpre.gp.lenle))
      (Nat.lt_of_lt_of_le (by decide) hpre.gp.len1) _
  · have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans (hws p hp)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frK _ (by omega) (by omega)

theorem step28 {k : Nat} (hp : Placed code k) (hext : Spec (Labels.label GPowN.extL) GPowX.Pre GPowX.Post)
    {m : MachineData} (hpre : Pre m) {st : MachineState} (h : H28 k m st)
    (cont : ∀ e st', L37 m e → H37 k m e st' → Eventually (stepX) (Ret m) st') :
    Eventually (stepX) (Ret m) st := by
  have hA := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hA
  have hNc : N = 4296 := rfl
  obtain ⟨fM, fN⟩ := fr_map hA (d := st.data.dmem) (fun q _ hq => h.kp q hq)
  have pM : Mapped st.data.dmem (pOf m) 4 := hpre.pM.of_kept h.kp
  have gM : Mapped st.data.dmem (gOf m) 24 := hpre.gp.sMap.of_kept h.kp
  have gN : NoWrap (gOf m) 24 := hpre.gp.sNw.mono (by decide)
  let E := Env.ofMachine st.data [(R 112 m, 120), (pOf m, 4), (gOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨pM, hpre.pN⟩, ⟨gM, gN⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fr_slot hpre
      · exact fr_g hpre)
      (.cons (fun x hx => by
        simp only [List.mem_singleton] at hx; subst hx; exact hpre.pS.mono (Nat.le_refl _) (show 24 ≤ 88 by decide))
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S28 st.data := by
    have h0 : Match E (init [120, 4, 24] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have a1 : (Sym.reg .rdx).eval E = E.base 1 + BitVec.ofInt 64 0 := h.rdx.trans (by
      rw [Env.base_eq (b := pOf m) (n := 4) rfl]; exact (BitVec.add_zero _).symm)
    have a2 : (Sym.reg .rsi).eval E = E.base 2 + BitVec.ofInt 64 0 := h.rsi.trans (by
      rw [Env.base_eq (b := gOf m) (n := 24) rfl]; exact (BitVec.add_zero _).symm)
    exact (h0.withAlias a1).withAlias a2
  have hw16 : word st.data.dmem (gOf m + BitVec.ofNat 64 16) = word m.dmem (gOf m + BitVec.ofNat 64 16) :=
    h.so.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact not_inRange_of_apart (fr_g hpre).symm gN fN (by omega)
  have hl16 : (Sym.load 2 16 8).eval E = BitVec.ofNat 64 (lenW m.dmem (gOf m)) := by
    show E.load 2 16 8 = _
    rw [load_eq (r := 2) rfl gM (by decide), hw16]
    apply BitVec.eq_of_toNat_eq
    have := (word m.dmem (gOf m + BitVec.ofNat 64 16)).isLt
    simp only [lenW, BitVec.toNat_ofNat]
    omega
  have hlen64 : lenW m.dmem (gOf m) < 2 ^ 64 := (word m.dmem (gOf m + BitVec.ofNat 64 16)).isLt
  have hnf32 : nfA m < 2 ^ 32 := by have := h.nfle; omega
  have hcond : CmpOp.apply .ult .W64 (E.regs .r13) ((Sym.load 2 16 8).eval E) =
      decide (nfA m < lenW m.dmem (gOf m)) := by
    show CmpOp.apply .ult .W64 (reg st.data .r13) _ = _
    rw [h.r13, hl16, ult_ofNat (by omega) hlen64]
  have hfm : ∀ q, InRange (R 112 m) 120 q → WinN N m q := fun q hq => fr_winR hA hq
  have hr13 : E.regs .r13 = BitVec.ofNat 64 (nfA m) := h.r13
  have hslot : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data →
      loadSym S.mem 1 0 4 = .un .trunc .W32 (.reg .r13) →
      wordN st1.data.dmem (pOf m) 4 = BitVec.ofNat 64 (nfA m) := fun hm1 h5 => by
    have h1 := (hm1.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
    rw [h5, show (Sym.un .trunc .W32 (.reg .r13)).eval E = BitVec.ofNat 64 (nfA m) from
      (congrArg (UnOp.apply .trunc .W32) hr13).trans (AHxLc.trunc_n hnf32), BitVec.add_zero] at h1
    exact wordN_of_load h1
  walk_open hp w28 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `nf` below the powers' length: no call
    have hlt : nfA m < lenW m.dmem (gOf m) := by
      have hc : CmpOp.apply .ult .W64 (E.regs .r13) ((Sym.load 2 16 8).eval E) = true := hc1.1
      rw [hcond] at hc
      simpa using hc
    ok_split w28_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (pOf m) 4) := by
      have h1 := hm1.sameOutside_range hwf a6 (r := 1) (sz := 4) (lo := 0) (hi := 4) rfl hpre.pN rfl
      simp only [BitVec.add_zero, Nat.sub_zero] at h1
      exact h1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hnf1 := hslot hm1 a5
    have hfA : SameOutside m.dmem st1.data.dmem fun q => WinN N m q ∨ InRange (pOf m) 4 q :=
      (h.so.trans hf1).mono fun q hq => hq.imp (hfm q) id
    have hkA : Kept m.dmem st1.data.dmem := h.kp.trans hk1
    obtain ⟨gs, -, -, el, epw, ecl, eil⟩ := gs0 hpre hfA hkA
    have hX : XC m st1.data st1.data := ⟨hfA, hkA, hnf1, fun hle => absurd hlt (by omega), fun _ => rfl⟩
    refine cont st1.data.dmem st1 ⟨gs, hnf1, by rw [el]; exact hlt, fun j hj => ?_,
      by rw [ecl]; have := hpre.cl; omega, by rw [eil]; exact hpre.il, ⟨_, _, hX, rfl⟩, h.nfle, h.clt⟩
      ⟨hpc1, (hm1.regs .rsp _ a3).trans (eval_ptr rfl 8), (hm1.regs .rbx _ a2).trans h.rdi,
        (reg_all hm1 a1 (q := .rbp) (by simp)).trans h.rbp, (reg_all hm1 a1 (q := .r12) (by simp)).trans h.r12,
        (reg_all hm1 a1 (q := .r13) (by simp)).trans h.r13, (reg_all hm1 a1 (q := .r14) (by simp)).trans h.r14,
        (hm1.regs .r15 _ a4).trans h.rsi,
        ws_keep hf1 (fun t _ ht hx => by
          obtain ⟨i1, i2⟩ := inRange_eq hx
          exact not_inRange_of_apart (fr_slot hpre) fN hpre.pN ht (by rw [← i2]; exact inRange_add hpre.pN i1))
          h.ws, hm1.df.trans h.df, fun _ _ => rfl, Kept.refl _⟩
    have hjl : j < lenW m.dmem (gOf m) := by omega
    rw [epw j (Nat.lt_of_lt_of_le hjl hpre.gp.lenle), AHxCa.powM_lt hjl]
  · -- `extend(g, nf)`
    have hge : lenW m.dmem (gOf m) ≤ nfA m := by
      have hc : CmpOp.apply .ult .W64 (E.regs .r13) ((Sym.load 2 16 8).eval E) = false := hc1.1
      rw [hcond] at hc
      simpa using hc
    ok_split w28_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => InRange (R 112 m) 8 q ∨ InRange (pOf m) 4 q := by
      refine (hm1.sameOutside_within hwf b9).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · have e : E.regions[0]? = some (R 112 m, 120) := rfl
        rw [e] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        left
        rw [X86.Sym.inRange_iff (fN.mono (by decide))]
        dsimp only at h1 h2
        omega
      · have e : E.regions[1]? = some (pOf m, 4) := rfl
        rw [e] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        right
        rw [X86.Sym.inRange_iff hpre.pN]
        dsimp only at h1 h2
        omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hfA : SameOutside m.dmem st1.data.dmem fun q => WinN N m q ∨ InRange (pOf m) 4 q :=
      (h.so.trans hf1).mono fun q hq => by
        rcases hq with hq | hq | hq
        · exact .inl (hfm q hq)
        · exact .inl (hfm q (hq.mono (by decide)))
        · exact .inr hq
    refine extStep hext hpre h.nfle h.clt hge hpc1 hfA (h.kp.trans hk1) (hslot hm1 b8)
      ((hm1.regs .rsp _ b5).trans (ptr0 rfl)) ((hm1.regs .rdi _ b4).trans h.rsi)
      ((hm1.regs .rsi _ b3).trans h.r13) (hm1.df.trans h.df) ((hm1.regs .rbx _ b2).trans h.rdi)
      ((reg_all hm1 b1 (q := .rbp) (by simp)).trans h.rbp) ((reg_all hm1 b1 (q := .r12) (by simp)).trans h.r12)
      ((reg_all hm1 b1 (q := .r13) (by simp)).trans h.r13) ((reg_all hm1 b1 (q := .r14) (by simp)).trans h.r14)
      ((hm1.regs .r15 _ b6).trans h.rsi) (ws_keep hf1 (fun t ht1 ht2 hx => ?_) h.ws) cont
    rcases hx with hx | hx
    · rw [X86.Sym.inRange_iff (fN.mono (by decide)), frame_nat fN (o := t) ht2] at hx
      omega
    · obtain ⟨i1, i2⟩ := inRange_eq hx
      exact not_inRange_of_apart (fr_slot hpre) fN hpre.pN ht2 (by rw [← i2]; exact inRange_add hpre.pN i1)

end

end X86.Pilot.AHxAl
