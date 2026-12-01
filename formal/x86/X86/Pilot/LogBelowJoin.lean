module

public import X86.Pilot.LogBelowNote

/-!
# `GPow::log_below`: from `dlog` to the exit

`step59`: back from `dlog`, `w59`: none returns, some joins (`At67`). `step67`: `w67`: a candidate at or past `bound`
returns, else `note(K)` (`At73`). `step73`: `w73`, the tag 1, to the exit.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

/-- The label of `GPow::note`. -/
def noteL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4note"

/-- `bound ≤ K` as `CMP` then `JBE` leaves it. -/
theorem le_val (B X : BitVec 64) :
    (CmpOp.apply .ult .W64 B X || CmpOp.apply .eq .W64 B X) = decide (B.toNat ≤ X.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : B.toNat < X.toNat
  · have h2 : B.toNat ≤ X.toNat := by omega_only [h]
    simp only [h, h2, decide_true, Bool.true_or]
  · by_cases h' : B = X
    · subst h'
      simp only [h, decide_false, beq_self_eq_true, Bool.or_true, Nat.le_refl, decide_true]
    · have h2 : ¬B.toNat ≤ X.toNat := fun h3 => h' (BitVec.eq_of_toNat_eq (by omega_only [h, h3]))
      simp only [h, h2, decide_false, Bool.false_or, beq_eq_false_iff_ne, ne_eq, h', not_false_eq_true]

/-- The result is below `bound`. -/
theorem resM_lt {m : MachineData} {K : Nat} (h : resM m = some K) : K < (bndL m).toNat := by
  unfold resM notedM at h
  cases e1 : getS (siOf m) (xL m) with
  | some v =>
    rw [e1] at h
    simp only at h
    by_cases hv : v.toNat < (bndL m).toNat
    · simp only [hv, ↓reduceIte, Option.some.injEq] at h
      omega_only [h, hv]
    · simp only [hv, ↓reduceIte, reduceCtorEq] at h
  | none =>
    rw [e1] at h
    simp only at h
    cases e2 : candM (scOf m) (xL m) (bndL m) with
    | none =>
      rw [e2] at h
      simp only [reduceCtorEq] at h
    | some K' =>
      rw [e2] at h
      simp only at h
      by_cases hv : K' < (bndL m).toNat
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h
        omega_only [h, hv]
      · simp only [hv, ↓reduceIte, reduceCtorEq] at h

section
variable [AllocModel] [XHostV]

/-- The box word kept by a change inside the window. -/
theorem box_win {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (WL m) (stack + 424))) : Dlog.boxOf d' (selfOf m) = Dlog.boxOf d (selfOf m) :=
  hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack)) hpre.sNw
      (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)) (by omega_only [hi])

/-- `Mid` through a change inside the window. -/
theorem Mid.win {m : MachineData} {d d' : DataMem} (h : Mid m d) (hpre : Pre m)
    (hf : SameOutside d d' (InRange (WL m) (stack + 424))) (hk : Kept d d') : Mid m d' := by
  have hb := box_win hpre hf
  have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have hkeep : Dlog.boxOf d (selfOf m) ≠ 0 → BoxOk m d' (Dlog.boxOf d (selfOf m)) ∧
      mP d' (Dlog.boxOf d (selfOf m)) = mP d (Dlog.boxOf d (selfOf m)) ∧
      mN d' (Dlog.boxOf d (selfOf m)) = mN d (Dlog.boxOf d (selfOf m)) := fun hB => by
    have bx := h.bOk hB
    exact bx.keep hf
      (fun i hi => not_inRange_of_apart (bx.w.b.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack))
        bx.ok.nw wn hi)
      (fun i hi => not_inRange_of_apart (bx.w.t.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) stack))
        bx.ok.tnw wn hi)
      fun _ => hpre.live hf _
  refine ⟨(h.so.trans hf).mono fun q hq => ?_, h.kp.trans hk, fun q hq => (hpre.live hf q).trans (h.lv q hq),
    fun h0 => hb.trans (h.bk h0), fun hB => ?_, fun h0 hB => ?_⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inr (.inl hq)
  · rw [hb] at hB ⊢
    exact (hkeep hB).1
  · rw [hb] at hB ⊢
    obtain ⟨-, hP, hN⟩ := hkeep hB
    rw [hP, hN]
    exact h.bNew h0 hB

/-- **Back from `dlog`**: none returns, a value joins. -/
theorem step59 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hA : At59 k m st) : Eventually (stepX) (fun st' => At77 k m st' ∨ ∃ K, At67 k m K st') st := by
  have hk0 := hA.cf.kept
  obtain ⟨fM, fN⟩ := hpre.frame hk0
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr15 : st.data.regs.get64 .r15 = FL m + BitVec.ofNat 64 24 := hA.r15
  have hm : Match E S59 st.data := by match_auto using [S59] [hA.rsp, hr15]
  have hl1 : E.load 0 24 1 = wordN st.data.dmem (FL m + BitVec.ofNat 64 24) 1 := load_eqN (r := 0) rfl fM (by decide)
  have hm8 : Mapped st.data.dmem (FL m + BitVec.ofNat 64 24) 8 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fM _ (by omega_only [hi])
  have hres := hA.res
  have htag : ∀ b, (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 24 1) (.lit 1)) (.lit 0)).eval E = b →
      b = (Dlog.dlogM (xL m) (nbM (bndL m))).isNone := fun b h => by
    subst h
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.load 0 24 1) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [hl1]
    cases e : Dlog.dlogM (xL m) (nbM (bndL m)) with
    | none =>
      rw [e] at hres
      rw [GetOrInsert.wordN1_tag hm8 (v := 0) (by decide) hres.1]
      decide
    | some p =>
      rw [e] at hres
      rw [GetOrInsert.wordN1_tag hm8 (v := 1) (by decide) hres.1]
      rfl
  ok_split w59_ok with a1 a2 a3 a4 b1 b2 b3 b4 b5
  walk_leaves hp w59 hwf hA.pc hm []
  · -- none
    have hd0 : (Dlog.dlogM (xL m) (nbM (bndL m))).isNone = true := (htag _ hc.1).symm
    have hd : Dlog.dlogM (xL m) (nbM (bndL m)) = none := Option.isNone_iff_eq_none.mp hd0
    have hn : notedM m = none := by simp only [notedM, hA.miss, candM, hA.rmiss, hd, dlogK, Option.map_none]
    have hr : resM m = none := by simp only [resM, hA.miss, hn]
    have hdm : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a3
    refine .done _ (.inl ⟨hpc', by rauto [], ?_, fun K hK => (nomatch hr.symm.trans hK),
      by rw [hdm]; exact hA.cf.words, by rw [hm'.df]; exact hA.cf.df, by rw [hdm]; exact fM,
      MemPost.ofMid hpre (by rw [hdm]; exact hA.mid) hn⟩)
    rw [show reg st'.data .rbp = _ from hm'.regs .rbp _ (keeps_mem a2 (by simp)), hr]
    exact hA.rbp
  · -- some
    have hd0 : (Dlog.dlogM (xL m) (nbM (bndL m))).isNone = false := (htag _ hc.1).symm
    have hsome : (Dlog.dlogM (xL m) (nbM (bndL m))).isSome = true := by
      cases e : Dlog.dlogM (xL m) (nbM (bndL m)) with
      | none => rw [e] at hd0; cases hd0
      | some p => rfl
    obtain ⟨⟨a, jv⟩, hd⟩ := Option.isSome_iff_exists.mp hsome
    rw [hd] at hres
    have hdm : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf b4
    have hcand : candM (scOf m) (xL m) (bndL m) = some ((BitVec.ofNat 64 a <<< 17) ||| jv).toNat := by
      simp only [candM, hA.rmiss, hd, dlogK, Option.map_some]
    refine .done _ (.inr ⟨_, hpc', by rauto [], ?_, ?_, ?_, BitVec.isLt _, hA.miss, hcand,
      ⟨by rw [hdm]; exact hA.cf.words, by rw [hm'.df]; exact hA.cf.df, by rw [hdm]; exact hA.cf.kept⟩,
      by rw [hdm]; exact hA.mid⟩)
    · rw [show reg st'.data .rbx = _ from hm'.regs .rbx _ (keeps_mem b3 (by simp))]
      exact hA.rbx
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ (keeps_mem b3 (by simp))]
      exact hA.r14
    · rw [show reg st'.data .r15 = _ from reg_of hm' b1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show E.load 0 40 8 = _
      rw [load_eq (r := 0) rfl fM (by decide), ← hres.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The join**: `K ≥ bound` returns, else `note(K)`. -/
theorem step67 {k : Nat} (hp : Placed code k) (hnote : Spec (Labels.label noteL) GPowN.Pre GPowN.Post)
    {m : MachineData} (hpre : Pre m) {K : Nat} {st : MachineState} (hA : At67 k m K st) :
    Eventually (stepX) (fun st' => At77 k m st' ∨ At73 k m K st') st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have al := hpre.al
  have hk0 := hA.cf.kept
  obtain ⟨fM, fN⟩ := hpre.frame hk0
  have fN' := fN
  unfold NoWrap at fN'
  have hKl := hA.lt
  have hbn := hpre.bnd
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) (Host.addrOf (k + 73)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S30 st.data := by match_auto using [S30] [hA.rsp]
  have hle : ∀ b, (SBool.or (.cmp .ult .W64 (.reg .rbx) (.reg .r15)) (.cmp .eq .W64 (.reg .rbx) (.reg
    .r15))).eval E = b →
      b = decide ((bndL m).toNat ≤ K) := fun b h => by
    subst h
    show (CmpOp.apply .ult .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r15) ||
      CmpOp.apply .eq .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r15)) = _
    rw [le_val, show st.data.regs.get64 .rbx = bndL m from hA.rbx,
      show st.data.regs.get64 .r15 = BitVec.ofNat 64 K from hA.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKl]
  ok_split w67_ok with a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7
  walk_leaves hp w67 hwf hA.pc hm []
  · -- `K ≥ bound`
    have hge : (bndL m).toNat ≤ K := of_decide_eq_true (hle _ hc.1).symm
    have hn : notedM m = none := by
      simp only [notedM, hA.miss, hA.cand, show ¬K < (bndL m).toNat by omega_only [hge], ↓reduceIte]
    have hr : resM m = none := by simp only [resM, hA.miss, hn]
    have hdm : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a4
    refine .done _ (.inl ⟨hpc', by rauto [], ?_, fun K hK => (nomatch hr.symm.trans hK),
      by rw [hdm]; exact hA.cf.words, by rw [hm'.df]; exact hA.cf.df, by rw [hdm]; exact fM,
      MemPost.ofMid hpre (by rw [hdm]; exact hA.mid) hn⟩)
    rw [show reg st'.data .rbp = _ from reg_of hm' a1, hr]
    rfl
  · -- `note(K)`
    have hlt : K < (bndL m).toNat := by
      have h := hle _ hc.1
      by_cases e : (bndL m).toNat ≤ K
      · simp only [e, decide_true] at h
        cases h
      · omega_only [e]
    have hK : K < 2 ^ 30 := by omega_only [hlt, hbn]
    have hn : notedM m = some K := by simp only [notedM, hA.miss, hA.cand, hlt, ↓reduceIte]
    have hr : resM m = some K := by simp only [resM, hA.miss, hn]
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (FL m) 8) := by
      have h := hm'.sameOutside_range hwf b6 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have hcf1 : CallFrame m (FL m) (wsL m) st'.data := by cf_walk hA.cf hm' hwf b6
    have hsp1 : rspOf st'.data = FL m := by rauto []
    have hS1 : selfOf st'.data = selfOf m := by
      unfold selfOf
      rw [show reg st'.data .rdi = _ from reg_of hm' b1]
      exact hA.r14
    have hup : upOf st'.data = K := by
      unfold upOf
      rw [show reg st'.data .rsi = _ from reg_of hm' b2]
      show (st.data.regs.get64 .r15).toNat = K
      rw [show st.data.regs.get64 .r15 = BitVec.ofNat 64 K from hA.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hKl]
    have hWN : GPowN.WN st'.data = WL m := by
      unfold GPowN.WN WL
      rw [hsp1]
      apply BitVec.eq_of_toNat_eq
      rw [toNat_below (by omega_only [gf, glo]), toNat_below (by omega_only [glo]), gf]
      omega_only [glo]
    have hfW : SameOutside st.data.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := hf1.mono fun q hq => by
      rw [inRange_iff (fN.mono (by decide))] at hq
      rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack))]
      omega_only [hq, gf, gw, glo]
    have hmid : Mid m st'.data.dmem := hA.mid.win hpre hfW hk1
    obtain ⟨gp1, e8, ec, -, -, hiIs, hiP, hcIs, hcP⟩ := hmid.gpow hpre
    have hiN : mN st'.data.dmem (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) := hiIs.1
    have hcN : mN st'.data.dmem (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := hcIs.1
    have hkm : Kept m.dmem st'.data.dmem := hcf1.kept
    have hPre : GPowN.Pre st'.data := by
      refine ⟨by rw [hsp1, gf]; omega_only [glo], by rw [hsp1, gf]; omega_only [glo, al], ?_, ?_, ?_,
        by rw [hcf1.df]; exact hpre.df, by rw [hS1]; exact gp1, ?_, by rw [hup]; exact hK, ?_, ?_⟩ <;>
        try rw [hWN]
      · exact (hpre.wMap.of_kept hkm).mono (Nat.add_le_add_left (by decide) stack)
      · exact hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
      · exact hpre.wG.mono (Nat.add_le_add_left (by decide) stack) (Nat.le_refl _)
      · rw [hS1]
        exact GPowN.awaySub (GPowN.awayCongr hpre.aw e8 ec hiP hiN hcP hcN) (Nat.le_refl _)
          (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)
      · rw [hS1, hcIs.2.1]
        exact hpre.cl
      · rw [hS1, hiIs.2.1]
        exact hpre.il
    have wG := hpre.wG
    have sW := hpre.sW
    unfold Apart at wG sW
    have hFr := notChgN hpre hmid (a := FL m) (n := 120) fN (fM.of_kept hk1) (by unfold Apart; omega_only [sW, gf, gw,
      glo])
      (by unfold Apart; omega_only [gf, gw, glo]) (by unfold Apart; omega_only [wG, gf, gw, glo, gtop])
      (apart_out hpre.aw.hp.symm (by omega_only [gf, gw, glo]) (by omega_only [gf, gw, glo]))
      (fun hn => apart_out (hpre.aw.hi hn).symm (by omega_only [gf, gw, glo]) (by omega_only [gf, gw, glo]))
      (fun hn => apart_out (hpre.aw.hc hn).symm (by omega_only [gf, gw, glo]) (by omega_only [gf, gw, glo]))
    have hX : ∀ p ∈ wsL m, ∀ j < 8,
        ¬GPowN.ChgN st'.data.dmem (selfOf m) (WL m) (stack + 312)
          (FL m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
      intro p hp j hj
      have ho : p.1 + 8 ≤ 120 := by
        simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hFr _ (by omega_only [ho, hj])
    refine CallFrame.free (env := E) hcf1 hpc' hnote hPre
      (X := GPowN.ChgN st'.data.dmem (selfOf m) (WL m) (stack + 312)) (Rf := GPowN.FrN st'.data.dmem (selfOf m))
      (fun d' hq => ?_) hX fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ (.inr ?_)
    · obtain ⟨-, -, -, -, -, -, -, -, hgl, hcs, hdf⟩ := hq
      rw [hS1, hWN] at hgl
      exact ⟨hgl.so, hcs, fun q h1 h2 => hgl.mp q h1 h2, hdf⟩
    refine ⟨hpc2, by rw [hsp2, hsp1], ?_, hr, hcfo.words, hcfo.df,
      fun i hi => hcfo.kept _ ?_ ((hpre.frame (fun _ h => h)).1 i hi), noteMem hpre hmid hn hK hS1 hup hWN hq⟩
    · rw [show reg st2.data .r15 = _ from hcs2 .r15 rfl, hm'.regs .r15 _ (keeps_mem b4 (by simp))]
      exact hA.r15
    · intro h
      exact hFr i hi (.inr (.inl h))

/-- **The tag 1**: from `At73`, `w73` to the exit. -/
theorem step73 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {K : Nat} {st : MachineState}
    (hA : At73 k m K st) : Eventually (stepX) (At77 k m) st := by
  have g := hpre.geo
  have gf := g.f
  have glo := g.lo
  have gtop := g.top
  have fM := hA.fM
  have fN : NoWrap (FL m) 120 := by unfold NoWrap; omega_only [gf, glo, gtop]
  have fN' := fN
  unfold NoWrap at fN'
  have hKl : K < 2 ^ 32 := by have := resM_lt hA.res; have := hpre.bnd; omega
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E S30 st.data := by match_auto using [S30] [hA.rsp]
  ok_split w73_ok with a1 a2 a3 a4 a5
  walk_leaves hp w73 hwf hA.pc hm []
  have hdm : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a4
  refine .done _ ⟨hpc', by rauto [], ?_, fun K' hK' => ?_, by rw [hdm]; exact hA.words,
    by rw [hm'.df]; exact hA.df, by rw [hdm]; exact fM, by rw [hdm]; exact hA.mem⟩
  · rw [show reg st'.data .rbp = _ from reg_of hm' a1, hA.res]
    rfl
  · rw [hA.res] at hK'
    cases hK'
    rw [show reg st'.data .r15 = _ from hm'.regs .r15 _ (keeps_mem a3 (by simp))]
    show Dlog.trunc32 (st.data.regs.get64 .r15) = _
    rw [show st.data.regs.get64 .r15 = _ from hA.r15]
    exact trunc_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hKl])]; exact hKl)

end

end

end X86.Pilot.LogBelow
